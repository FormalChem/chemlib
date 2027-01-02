"""Lean environment probes shared by the catalog and the migration audit."""
import gzip
import json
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
          let some _ := env.getModuleIdxFor? ax | throwError "unknown axiom {ax}"
          throwError "{name} depends on forbidden axiom {ax}"
    checked := checked + 1
  IO.println s!"{mode}: {checked} declarations"
"""


def verify(groups, env, mode="standard_only"):
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "names"
        path.write_text("".join(f"{mod}\t{name}\n" for mod, name in groups))
        imports = "".join(f"import {m}\n" for m in sorted({m for m, _ in groups}))
        result = subprocess.run(["lean", "--stdin"], input=imports + AXIOMS,
                                env=dict(env, CHECK_NAMES=str(path), CHECK_MODE=mode), text=True,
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
    require(modules and all(m == "Chemlib" or m.startswith("Chemlib.") for m in modules),
            "invalid Chemlib modules")
    imports = "".join(f"import {m}\n" for m in modules)
    result = subprocess.run(["lean", "--stdin"], input=imports + ALL_DECLARATIONS,
                            env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    match = re.fullmatch(r"all_chemlib: ([1-9]\d*) declarations", result.stdout.strip())
    require(result.returncode == 0 and match and int(match[1]) >= len(modules),
            result.stdout or "incomplete Chemlib declaration check")
    print(result.stdout.strip())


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
set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  let owned := fun n => (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
  let localName := fun n => ((owned n).any fun m => (`Chemlib).isPrefixOf m)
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
    let mut fields := #[]
    let mut parents := #[]
    let mut prop := false
    if kind == "structure" then
      for f in getStructureFields env n do
        if (getFieldInfo? env n f).get!.subobject?.isNone then fields := fields.push f.toString
      parents := (getStructureParentInfo env n).map (·.structName.toString)
      prop ← Meta.isPropFormerType c.type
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
      toJson "", toJson "", toJson ([] : List String), toJson line, toJson fields,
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
    from audit import direct_imports

    # Load full declaration bodies and source ranges for the kernel probe.
    modules = direct_imports(Path("scripts/Chemlib/LintAll.lean").read_text())
    source = "".join(f"import {m}\n" for m in modules) + INTERFACE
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
                while j < len(words) and words[j] not in {
                    ",", "where", "theorem", "end", "def", "lemma",
                    "structure", "class", "abbrev", "inductive", "instance",
                    "noncomputable", "private", "protected", "section", "namespace",
                }:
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


def artifacts(env, groups=None, write=False):
    import time
    start = time.monotonic()
    decls = inspect_modules(env)
    print(f"Kernel probe: {len(decls)} declarations, {time.monotonic() - start:.1f}s", flush=True)
    path = Path("catalog/premise_metadata.json")
    value = premise_metadata(decls)
    data = canonical(value)
    if write:
        path.write_bytes(data)
    require(path.read_bytes() == data, f"stale artifact: {path}")
    print(f"Kernel premises: {len(value['structures'])} structures")


TYPE_INDEX = r"""
import Lean
open Lean Meta Elab Command
set_option maxHeartbeats 0
-- Serialize the full kernel type as a postorder DAG. The last node is the root.
-- Sharing is essential for nested instances. Interning after normalization makes
-- numbering independent of compiler sharing, source metadata and binder spellings.
private structure TypeNodes where
  visited : ExprStructMap Nat := {}
  ids : Std.HashMap String Nat := {}
  nodes : Array String := #[]
  deriving Inhabited

private def binderKind : BinderInfo → String
  | .default => "e"
  | .implicit => "i"
  | .strictImplicit => "s"
  | .instImplicit => "c"

private partial def encodeType (e : Expr) : StateM TypeNodes Nat := do
  if let some i := (← get).visited[ExprStructEq.mk e]? then return i
  let node ← match e with
    | .bvar i => pure s!"#{i}"
    | .sort u => pure s!"sort {u}"
    | .const n us => pure ("const " ++ n.toString ++ " " ++ String.intercalate "," (us.map toString))
    | .app f a => pure s!"app {← encodeType f} {← encodeType a}"
    | .forallE _ d b bi => pure s!"forall {binderKind bi} {← encodeType d} {← encodeType b}"
    | .lam _ d b bi => pure s!"lam {binderKind bi} {← encodeType d} {← encodeType b}"
    | .letE _ d v b _ => pure s!"let {← encodeType d} {← encodeType v} {← encodeType b}"
    | .lit (.natVal n) => pure s!"nat {n}"
    | .lit (.strVal s) => pure ("str " ++ reprStr s)
    | .proj n i v => pure s!"proj {n} {i} {← encodeType v}"
    | .mdata _ v => return ← encodeType v
    | .fvar _ | .mvar _ => panic! "unexpected open kernel type"
  let i ← match (← get).ids[node]? with
    | some i => pure i
    | none => do
      let i := (← get).nodes.size
      modify fun s => { s with ids := s.ids.insert node i, nodes := s.nodes.push node }
      pure i
  modify fun s => { s with visited := s.visited.insert e i }
  return i

private def normalizedType (c : ConstantInfo) : String :=
  let params := c.levelParams.mapIdx fun i _ => mkLevelParam (.mkSimple ("u" ++ toString i))
  let type := c.type.instantiateLevelParams c.levelParams params
  let (_, state) := (encodeType type).run {}
  toString params.length ++ "\n" ++ String.intercalate "\n" state.nodes.toList

run_cmd do
  let env ← getEnv
  -- Lean resolves both declaration annotations and standalone attribute commands.
  let simps := simpExtension.getState env
  let output ← IO.FS.Handle.mk (← IO.getEnv "TYPE_ROWS").get! .write
  liftTermElabM do
    for (n, c) in env.constants.map₁ do
      unless (`Chemlib).isPrefixOf n && !isPrivateName n && !n.isInternal do continue
      let some idx := env.getModuleIdxFor? n | continue
      let mod := env.header.moduleNames[idx.toNat]!
      unless (`Chemlib).isPrefixOf mod do continue
      let kind := match c with
        | .thmInfo _ => "theorem"
        | .defnInfo v => if v.hints matches .abbrev then "abbrev" else "def"
        | .opaqueInfo _ => "opaque"
        | .inductInfo _ => if isClass env n then "class" else
            if isStructure env n then "structure" else "inductive"
        | .ctorInfo _ => "ctor"
        | .recInfo _ => "recursor"
        | .axiomInfo _ => "axiom"
        | .quotInfo _ => "quot"
      let kind ← if c.isDefinition && (← Meta.isInstance n) then pure "instance" else pure kind
      forallTelescope c.type fun xs body => do
        let mut classes := #[]
        let mut hyps := #[]
        for x in xs do
          let d ← x.fvarId!.getDecl
          if d.binderInfo.isInstImplicit then
            if let some h := d.type.getAppFn.constName? then classes := classes.push h
          if ← isProp d.type then
            hyps := hyps ++ d.type.getUsedConstants
          else if !d.binderInfo.isInstImplicit then
            -- Include typed parameters such as (N : ReactionNetwork S).
            if let some h := d.type.getAppFn.constName? then hyps := hyps.push h
        let names (a : Array Name) := toJson (a.map toString)
        output.putStrLn (Json.arr #[toJson n.toString, toJson mod.toString, toJson kind,
          names classes, names hyps, toJson (body.getAppFn.constName?.map toString),
          names body.getUsedConstants, names c.type.getUsedConstants, toJson (normalizedType c),
          toJson (simps.isLemma (.decl n) || simps.isLemma (.decl n true true) ||
            simps.isDeclToUnfold n || simps.toUnfoldThms.contains n)]).compress
"""


def type_index_bytes():
    """Return the live canonical UTF-8 payload without touching the catalog."""
    modules = sorted(".".join(p.with_suffix("").parts)
                     for p in Path("Chemlib").rglob("*.lean"))
    require(modules, "run from the chemlib repository root")
    # Ordinary module imports hide theorem bodies behind axiomInfo.
    # Request full information for Chemlib only, leaving Mathlib dependencies public.
    source = "module\n" + "".join(f"import all {m}\n" for m in [*modules, "Chemlib"]) + TYPE_INDEX
    keys = "name module kind classes hyps concl_head concl_consts all_consts type global_simp".split()
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "types.jsonl"
        result = subprocess.run(["lean", "--stdin"], input=source, text=True,
                                env=dict(lean_env(), TYPE_ROWS=str(path)),
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        require(result.returncode == 0, result.stdout[:3000] or "type probe failed")
        with path.open(encoding="utf-8") as rows:
            decls = [dict(zip(keys, json.loads(row), strict=True)) for row in rows]
    require(decls, "empty type index")
    for decl in decls:
        for key in ("classes", "hyps", "concl_consts", "all_consts"):
            decl[key] = sorted(set(decl[key]))
    decls.sort(key=lambda d: d["name"])
    return json.dumps(dict(schema_version=1, declaration_count=len(decls), declarations=decls),
                      ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()


def deterministic_gzip(data):
    """Normalize the RFC 1952 header. Deflate bytes still depend on the zlib version."""
    compressed = bytearray(gzip.compress(data, compresslevel=6, mtime=0))
    compressed[9] = 0xff
    return bytes(compressed)


def export_type_index(out_path):
    target = Path(out_path)
    data = type_index_bytes()
    compressed = deterministic_gzip(data)
    count = json.loads(data)["declaration_count"]
    target.write_bytes(compressed if target.suffix == ".gz" else data)
    print(f"{count} declarations, {len(data)} JSON bytes, {len(compressed)} gzip bytes")


if __name__ == "__main__":
    import argparse
    import time

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--type-index", action="store_true", required=True,
                        help="generate catalog/type_index.json.gz after building Chemlib")
    parser.parse_args()
    start = time.monotonic()
    export_type_index("catalog/type_index.json.gz")
    print(f"Elapsed: {time.monotonic() - start:.3f}s")
