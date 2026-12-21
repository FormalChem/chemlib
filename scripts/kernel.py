"""Lean environment probes shared by the catalog and the migration audit."""
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


def require(condition, message):
    if not condition:
        raise ValueError(message)


def lean_env():
    raw = subprocess.check_output(["lake", "env", "env", "-0"])
    return dict(item.decode().split("=", 1) for item in raw.split(b"\0") if item)


AXIOMS = r"""
import Lean
open Lean in
run_cmd do
  let env ← getEnv
  let lines := (← IO.FS.readFile (← IO.getEnv "CHECK_NAMES").get!).splitOn "\n"
  let mode := (← IO.getEnv "CHECK_MODE").get!
  let active := (← IO.getEnv "CHECK_REGISTRY").get!.splitOn "\n"
  let mut checked := 0
  for line in lines.filter (!·.isEmpty) do
    let [mod, decl] := line.splitOn "\t" | throwError "invalid input"
    let name := decl.toName
    let some info := env.find? name | throwError "unknown declaration {name}"
    let some idx := env.getModuleIdxFor? name | throwError "missing owner {name}"
    unless env.header.moduleNames[idx.toNat]! == mod.toName do
      throwError "wrong defining module for {name}, expected {mod}"
    if mode != "statement" then
      unless info matches .thmInfo _ do throwError "{name} is not a theorem"
      for ax in ← collectAxioms name do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          let some i := env.getModuleIdxFor? ax | throwError "unknown axiom {ax}"
          let owner := env.header.moduleNames[i.toNat]!
          unless mode == "megatheorems" && active.contains s!"{ax}\t{owner}" &&
              !([`sorryAx, `Lean.ofReduceBool, `Lean.trustCompiler].contains ax) do
            throwError "{name} depends on forbidden axiom {ax}"
    checked := checked + 1
  IO.println s!"{mode}: {checked} declarations"
"""


def verify(groups, env, mode="standard_only", active=None):
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "names"
        path.write_text("".join(f"{mod}\t{name}\n" for mod, name in groups))
        imports = "".join(f"import {m}\n" for m in sorted({m for m, _ in groups}))
        registry = "\n".join(f"{n}\t{m}" for n, m in (active or {}).items())
        result = subprocess.run(["lean", "--stdin"], input=imports + AXIOMS,
                                env=dict(env, CHECK_NAMES=str(path), CHECK_MODE=mode,
                                         CHECK_REGISTRY=registry), text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        require(result.returncode == 0 and result.stdout.strip() == f"{mode}: {len(groups)} declarations",
                result.stdout or "incomplete kernel check")
        print(result.stdout.strip())


ALL_DECLARATIONS = r"""
import Lean
open Lean in
run_cmd do
  let env ← getEnv
  let mut checked := 0
  for (name, info) in env.constants.map₁ do
    let some idx := env.getModuleIdxFor? name | continue
    unless (`Chemlib).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    match info with
    | .axiomInfo _ => throwError "forbidden axiom {name}"
    | .thmInfo _ | .defnInfo _ | .opaqueInfo _ => pure ()
    | _ => continue
    if isPrivateName name then continue
    for ax in ← collectAxioms name do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{name} depends on forbidden axiom {ax}"
    checked := checked + 1
  IO.println s!"all_chemlib: {checked} declarations"
"""


def verify_all_chemlib(modules, env):
    """Reject local axioms and check public theorems, definitions and opaques by owner."""
    modules = sorted(set(modules))
    require(modules and all(m.startswith("Chemlib.") for m in modules), "invalid Chemlib modules")
    imports = "".join(f"import {m}\n" for m in modules)
    result = subprocess.run(["lean", "--stdin"], input=imports + ALL_DECLARATIONS,
                            env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    match = re.fullmatch(r"all_chemlib: ([1-9]\d*) declarations", result.stdout.strip())
    require(result.returncode == 0 and match and int(match[1]) >= len(modules),
            result.stdout or "incomplete Chemlib declaration check")
    print(result.stdout.strip())


PREMISES = r"""
import Lean
open Lean Elab Command in
set_option pp.all true in
run_cmd do
  let env ← getEnv
  let decls := (← IO.getEnv "PREMISE_NAMES").get!.splitOn "\n"
  for decl in decls do
    let n := decl.toName
    let some info := env.find? n | throwError "missing {n}"
    let some i := env.getModuleIdxFor? n | throwError "missing owner {n}"
    unless env.header.moduleNames[i.toNat]! == n.getPrefix do throwError "wrong owner {n}"
    let ty ← liftTermElabM <| Meta.ppExpr info.type
    let body ← match info.value? (allowOpaque := true) with
      | some v => do
        unless info matches .thmInfo _ do throwError "unexpected value {n}"
        pure ((← liftTermElabM <| Meta.ppExpr v).pretty 1000000)
      | none => do
        unless isStructure env n do throwError "missing value {n}"
        pure ""
    IO.println (toJson [decl, ty.pretty 1000000, body]).compress
"""


def premises(old, new, names, fqn, env, *, snapshot=None):
    """Compile each snapshot separately so cached oleans cannot substitute for either file."""
    def inspect(folder, module, source, decls):
        path = Path(folder) / (module.replace(".", "/") + ".lean")
        path.parent.mkdir(parents=True)
        path.write_bytes(source)
        subprocess.run(["lean", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                        "--root", folder, "-o", path.with_suffix(".olean"), path],
                       env=env, check=True)
        local = dict(env, LEAN_PATH=folder + os.pathsep + env["LEAN_PATH"],
                     PREMISE_NAMES="\n".join(decls))
        result = subprocess.run(["lean", "--stdin"], input=f"import {module}\n" + PREMISES,
                                env=local, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        require(result.returncode == 0, result.stdout)
        return [json.loads(line) for line in result.stdout.splitlines()]

    with tempfile.TemporaryDirectory() as folder:
        left = (inspect(folder, "ChemPaperLib.Foundations.Premises", old, names)
                if old is not None else snapshot)
        right = inspect(folder, "Chemlib.Foundations.Premises", new,
                        [fqn[n]["new_fqn"] for n in names])
    require(len(left) == len(right) == len(set(names)) == 12, "incomplete Premises probe")
    require(sum(bool(row[2]) for row in left) == 6, "expected six theorem bodies")
    for before, after in zip(left, right):
        normalized = [re.sub(r"\bChemPaperLib(?=\.)", "Chemlib", s) for s in before]
        require(normalized == after, f"Premises mismatch: {before[0]}")
    print("Premises pp.all: 12/12 types, 6/6 theorem values, 6/6 structures without values")
    return left


WITNESS = r"""
import Lean
open Lean Meta Elab Command

-- Only inhabited scalar domains and their canonical positive-real guard
-- may introduce parameters. Existential variables never authorize guards.
partial def witnessHeads (t : Expr) (reals : Array Expr := #[]) : MetaM (List Name) := do
  let t := t.consumeMData
  let head (e : Expr) := e.consumeMData.getAppFn.constName?.toList
  match t with
  | .letE _ _ v b _ => witnessHeads (b.instantiate1 v) reals
  | .forallE n d b bi =>
    unless [`Real, `Nat, `Int].any d.isConstOf do
      let mut valid := false
      for x in reals do
        let zero ← mkNumeral (mkConst `Real) 0
        if d.consumeMData == (← mkLT zero x) then valid := true
      unless valid do return []
    withLocalDecl n bi d fun x =>
      witnessHeads (b.instantiate1 x) (if d.isConstOf `Real then reals.push x else reals)
  | _ =>
    if t.isAppOfArity ``Exists 2 then
      let d := t.appFn!.appArg!
      withLocalDeclD `w d fun x => do
        return head d ++ (← witnessHeads (t.appArg!.beta #[x]) reals)
    else if t.isAppOfArity ``And 2 then
      return (← witnessHeads t.appFn!.appArg! reals) ++ (← witnessHeads t.appArg! reals)
    else if t.isAppOfArity ``Nonempty 1 then return head t.appArg!
    else return head t
"""


INTERFACE = WITNESS + r"""
set_option pp.all true
set_option pp.maxSteps 10000000
set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  let owned := fun n => (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
  let localName := fun n => ((owned n).any fun m => (`Chemlib).isPrefixOf m)
  let render (e : Expr) : MetaM String := do return (← Meta.ppExpr e).pretty 1000000
  let inspect (n : Name) (c : ConstantInfo) : MetaM String := do
    let mod := (owned n).get!
    let publicDecl := !isPrivateName n
    let kind := match c with
      | .thmInfo _ => "theorem"
      | .defnInfo v => if v.hints matches .abbrev then "abbrev" else "def"
      | .opaqueInfo _ => "opaque"
      | .inductInfo _ => if isStructure env n then "structure" else "inductive"
      | .ctorInfo _ => "ctor"
      | .recInfo _ => "recursor"
      | _ => "other"
    let ty ← render c.type
    let mut body := ""
    let mut deps := []
    if c.isTheorem then
      deps := c.getUsedConstantsAsSet.toList.filter localName
    else if let some v := c.value? (allowOpaque := true) then
      body ← render v
    else if let .inductInfo v := c then
      body := (toJson (v.ctors.map toString)).compress
    let mut fields := #[]
    let mut parents := #[]
    let mut prop := false
    if kind == "structure" then
      for f in getStructureFields env n do
        if (getFieldInfo? env n f).get!.subobject?.isNone then fields := fields.push f.toString
      parents := (getStructureParentInfo env n).map (·.structName.toString)
      prop ← Meta.isPropFormerType c.type
      body := (toJson [body, (toJson fields).compress, (toJson parents).compress]).compress
    let mut heads := []
    let mut line := 0
    if publicDecl && !n.isInternal then
      if let some r ← findDeclarationRanges? n then
        line := r.selectionRange.pos.line
        if c.isTheorem || c.isDefinition then
          heads ← witnessHeads c.type
    let kind ← if kind == "structure" && isClass env n then pure "class"
               else if !c.isTheorem && (← Meta.isInstance n) then pure ("instance:" ++ kind)
               else pure kind
    return (Json.arr #[toJson mod.toString, toJson n.toString, toJson kind,
      toJson ty, toJson body, toJson (deps.map toString), toJson line, toJson fields,
      toJson parents, toJson prop, toJson (heads.map toString)]).compress
  let output ← IO.FS.Handle.mk (← IO.getEnv "INTERFACE_OUTPUT").get! .write
  let mut tasks : Array (Task (MetaM String)) := #[]
  for (n, c) in env.constants.map₁ do
    unless localName n do continue
    if c.isTheorem && isPrivateName n then continue
    tasks := tasks.push (← liftTermElabM <| MetaM.asTask' (inspect n c))
    if tasks.size == 2048 then
      for task in tasks do output.putStrLn (← liftTermElabM task.get)
      tasks := #[]
  for task in tasks do output.putStrLn (← liftTermElabM task.get)
"""


def inspect_modules(env):
    source = Path("scripts/Chemlib/LintAll.lean").read_text() + "\n" + INTERFACE
    # Keep large pp.all terms out of the command elaborator's captured stdout.
    with tempfile.TemporaryDirectory() as folder:
        output = Path(folder) / "interface.jsonl"
        result = subprocess.run(["lean", "--stdin"], input=source, text=True,
                                env=dict(env, INTERFACE_OUTPUT=str(output)),
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        require(result.returncode == 0 and not result.stdout.strip(),
                result.stdout[:3000] or f"Lean interface probe exited {result.returncode}")
        with output.open(encoding="utf-8") as rows:
            return [json.loads(s) for s in rows]


def canonical(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()


def meta_digest(path, source):
    from audit import lean_tokens, sha

    tokens = list(lean_tokens(source, literals=True))
    words = [w for w, _ in tokens]
    if path.startswith("Chemlib/Meta/"):
        return sha(canonical(words))
    commands = {"macro", "macro_rules", "elab", "elab_rules", "syntax", "notation",
                "infix", "infixl", "infixr", "prefix", "postfix", "declare_syntax_cat",
                "register_simp_attr", "run_cmd", "run_elab", "run_meta",
                "initialize", "builtin_initialize"}
    declarations = {"theorem", "lemma", "def", "abbrev", "opaque", "instance", "class",
                    "structure", "inductive", "example"}
    chunks = []
    attr_end = 0
    for i, word in enumerate(words):
        if i < attr_end:
            continue
        if word == "@[":
            j = i
            while j < len(words) and words[j] not in declarations | commands:
                if words[j] == "@[":
                    depth = 1
                    j += 1
                    while j < len(words) and depth:
                        depth += int(words[j] in {"[", "@["}) - int(words[j] == "]")
                        j += 1
                    attr_end = j
                else:
                    j += 1
            j += 2
            while words[j:j+1] == ["."]:
                j += 2
        elif word == "instance":
            j, depth = i + 1, 0
            while j < len(words):
                if depth == 0 and (words[j] == "where" or words[j:j+2] == [":", "="]):
                    break
                if words[j] in {"(", "[", "{"}:
                    depth += 1
                if words[j] in {")", "]", "}"}:
                    if not depth:
                        break
                    depth -= 1
                j += 1
        elif word in commands or word == "attribute":
            # Bound by the next command, retaining indented and multi-line syntax.
            j = i + 1
            while j < len(words):
                if (words[j] in commands | declarations | {"end", "namespace", "attribute", "@["}
                        and "\n" in source[tokens[j-1][1]:tokens[j][1]]):
                    break
                j += 1
        else:
            continue
        start = i - 1 if i and words[i-1] in {"local", "scoped", "private"} else i
        chunks.append(words[start:j])
    return sha(canonical(chunks))


def fingerprints(decls, groups):
    from audit import direct_imports, sha

    modules, others, theorems = {}, {}, {}
    for file in sorted(Path("Chemlib").rglob("*.lean")):
        path, text = file.as_posix(), file.read_text()
        modules[path] = dict(public_theorems={}, direct_imports=sorted(direct_imports(text)),
                             attribute_and_meta_sha256=meta_digest(path, text))
        others[path] = []
    registered = set(groups)
    for mod, name, kind, ty, body, deps, *_ in decls:
        path = mod.replace(".", "/") + ".lean"
        if kind == "theorem":
            digest = sha(ty.encode())
            modules[path]["public_theorems"][name] = digest
            if (mod, name) in registered:
                theorems[name] = dict(type_sha256=digest, chemlib_deps=sorted(deps))
        else:
            others[path].append((name, kind, ty, body))
    require(len(theorems) == len(groups), "missing registered fingerprints")
    for path, rows in others.items():
        modules[path]["non_theorem_decls_sha256"] = sha(canonical(sorted(rows)))
    return dict(format="chemlib_interface_v1", schema_version=1,
                toolchain=Path("lean-toolchain").read_text().strip(), modules=modules, theorems=theorems)


def structure_header(path, line, short, parents):
    """Use source spelling only for links and rendered parent arguments."""
    from audit import lean_tokens

    source = Path(path).read_text()
    tokens = list(lean_tokens(source))
    words = [w for w, _ in tokens]
    for i, (word, pos) in enumerate(tokens):
        if word != "structure" or words[i+1] != short or source.count("\n", 0, tokens[i+1][1]) + 1 != line:
            continue
        displays = []
        if parents:
            j = words.index("extends", i)
            for parent in parents:
                start = j + 1
                j = start
                while j < len(words) and words[j] not in {",", "where", "theorem", "end", "def", "lemma"}:
                    j += 1
                display = source[tokens[start][1]:tokens[j-1][1]+len(words[j-1])].strip()
                require(parent.endswith("." + display.split()[0]) or parent == display.split()[0],
                        f"wrong parent spelling: {parent} / {display}")
                displays.append(display)
        return source.count("\n", 0, pos) + 1, displays
    raise ValueError(f"missing structure keyword: {path}:{line} {short}")


def premise_metadata(decls):
    from audit import INFRA, load

    config = load(Path("catalog/premise_structures.yaml").read_bytes())
    require(config["schema_version"] == 1, "invalid premise registry")
    preferred = config["preferred_witnesses"]
    structs = {x[1]: x for x in decls if x[2] == "structure" and x[6]}
    candidates = {}
    for mod, name, kind, _, _, _, line, _, _, _, heads in decls:
        if line and kind in {"theorem", "def"}:
            for head in heads:
                candidates.setdefault((mod, head), []).append((line, name))

    def ancestors(name):
        seen, pending = set(), list(structs[name][8])
        while pending:
            parent = pending.pop()
            if parent in structs and parent not in seen:
                seen.add(parent)
                pending.extend(structs[parent][8])
        return seen

    rows = []
    for name, (mod, _, _, _, _, _, line, fields, parents, prop, _) in sorted(structs.items()):
        path = mod.replace(".", "/") + ".lean"
        short = name.rsplit(".", 1)[-1]
        if (path != INFRA and not short.endswith(tuple(config["suffixes"]))
                and short not in config["extra_structures"]):
            continue
        line, displays = structure_header(path, line, short, parents)
        inherited = sum(len(structs[p][7]) for p in ancestors(name)
                        if structs[p][0].replace(".", "/") + ".lean" == INFRA)
        targets = {name}
        if name in preferred:
            targets.update(child for child in structs if name in ancestors(child))
        options = [(num, fqn) for target in targets for num, fqn in candidates.get((mod, target), [])
                   if name not in preferred or fqn.rsplit(".", 1)[-1] == preferred[name]]
        require(options, f"missing public witness for {name}")
        # Prefer an explicit standalone result over a parameterized construction.
        lines = Path(path).read_text().splitlines()

        def rank(option):
            num, fqn = option
            standalone = re.search(r"\b" + re.escape(fqn.rsplit(".", 1)[-1]) + r"\s*:(?!=)", lines[num-1])
            # Keep the ledger's preference for a single existential binder.
            grouped = re.search(rf"∃\s*\(\w+\s*:\s*{re.escape(short)}\b[^,]*\)\s*\(",
                                " ".join(lines[num-1:num+1]))
            return (not standalone, bool(grouped), num, fqn)

        num, fqn = min(options, key=rank)
        rows.append(dict(fqn=name, name=short, domain=path.split("/")[1], file=path,
                         from_base=path == INFRA, line=line, field_names=fields, nfields=len(fields),
                         extends=displays, inherited=inherited, kind="prop" if prop else "data",
                         witness_fqn=fqn, witness_display=fqn.rsplit(".", 1)[-1], witness_line=num))
    require(preferred.keys() <= {r["fqn"] for r in rows}, "unknown preferred structure")
    return dict(schema_version=1, structures=rows)


def artifacts(env, groups, write=False):
    import time
    start = time.monotonic()
    decls = inspect_modules(env)
    interface = fingerprints(decls, groups)
    print(f"Interface: {len(groups)} theorems, {len(interface['modules'])} modules, "
          f"{time.monotonic() - start:.1f}s", flush=True)
    for name, build in (("interface_fingerprints", lambda: interface),
                        ("premise_metadata", lambda: premise_metadata(decls))):
        path = Path("catalog") / (name + ".json")
        value = build()
        data = canonical(value)
        if write:
            path.write_bytes(data)
        require(path.read_bytes() == data, f"stale artifact: {path}")
        if name == "premise_metadata":
            print(f"Kernel premises: {len(value['structures'])} structures")
