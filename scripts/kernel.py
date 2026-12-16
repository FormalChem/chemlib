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


def premises(old, new, names, fqn, env):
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
        left = inspect(folder, "ChemPaperLib.Foundations.Premises", old, names)
        right = inspect(folder, "Chemlib.Foundations.Premises", new,
                        [fqn[n]["new_fqn"] for n in names])
    require(len(left) == len(right) == len(set(names)) == 12, "incomplete Premises probe")
    require(sum(bool(row[2]) for row in left) == 6, "expected six theorem bodies")
    for before, after in zip(left, right):
        normalized = [re.sub(r"\bChemPaperLib(?=\.)", "Chemlib", s) for s in before]
        require(normalized == after, f"Premises mismatch: {before[0]}")
    print("Premises pp.all: 12/12 types, 6/6 theorem values, 6/6 structures without values")
