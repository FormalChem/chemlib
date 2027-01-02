#!/usr/bin/env python3
"""Exercise CI failure paths without editing the working tree."""
from contextlib import chdir, redirect_stderr, redirect_stdout
import copy
import hashlib
from io import StringIO
import json
import os
from pathlib import Path
import subprocess
import tempfile
from unittest.mock import patch

import yaml

import architecture_metrics as architecture
import audit
import api_compat
import build_blueprint as blueprint
import check_repo as repo
import docs_build
import kernel
import profile_heartbeats as perf


def rejects(message, fn, *args, **kwargs):
    try:
        fn(*args, **kwargs)
    except (ValueError, RuntimeError) as exc:
        if message not in str(exc):
            raise
        return
    raise AssertionError(f"accepted bad input, expected {message}")


def api_compat_checks():
    """Compare real kernel types that collided in the constant-set representation."""
    prefix = "Chemlib.Foundations.Units.Quantity."
    left = prefix + "dimensionless_add_neg"
    right = prefix + "dimensionless_neg_add"
    simp = prefix + "cast_value"
    sample = {row["name"]: row for row in api_compat.read_index()
              if row["name"] in {left, right, simp}}
    assert all(sample[left][k] == sample[right][k]
               for k in ("module", "kind", "hyps", "concl_head", "concl_consts"))
    assert sample[left]["type"] != sample[right]["type"]
    assert api_compat.global_simp_declarations(sample.values()) == [simp]

    def compare(decls, code):
        stdout, stderr = StringIO(), StringIO()
        with patch.object(api_compat, "read_index", return_value=decls), \
                redirect_stdout(stdout), redirect_stderr(stderr):
            result = api_compat.main(["--mode", "semver-minor"])
        assert result == code, (result, stdout.getvalue(), stderr.getvalue())
        return json.loads(stdout.getvalue()) if stdout.getvalue() else stderr.getvalue()

    with tempfile.TemporaryDirectory() as folder, \
            patch.object(api_compat, "BASELINE", Path(folder) / "api_baseline.json.gz"):
        decls = [sample[left], sample[simp]]
        assert "missing API baseline" in compare(decls, 1)
        baseline = {"version": "v0.38.0", "declarations": api_compat.rows(decls)}
        api_compat.write_baseline(baseline)
        assert "global_simp_declarations" in compare(decls, 1)
        api_compat.write_baseline({**baseline, "global_simp_declarations": [simp]})
        assert compare(decls, 0)["changed"] == []
        assert compare([sample[simp]], 1)["removed"] == [left]
        swapped = {**sample[left], "type": sample[right]["type"]}
        assert compare([swapped, sample[simp]], 1)["changed"] == [left]
        without_simp = {**sample[simp], "global_simp": False}
        report = compare([sample[left], without_simp], 1)
        assert report["simp_removed"] == [simp] and report["removed"] == report["changed"] == []


def block(row):
    return "```yaml\n" + yaml.safe_dump(row, sort_keys=False, allow_unicode=True) + "```\n"


def architecture_checks():
    # Compile independent examples so only elaborated bodies can contribute value edges.
    env = kernel.lean_env()
    base = "Chemlib.Alpha.A"
    with tempfile.TemporaryDirectory() as folder:
        env["LEAN_PATH"] = folder + os.pathsep + env["LEAN_PATH"]

        def compile_module(module, text):
            path = Path(folder, *module.split(".")).with_suffix(".lean")
            path.parent.mkdir(parents=True, exist_ok=True)
            src = "module\n" + text.replace("import ", "public import ", 1) + "\n"
            path.write_text(src)
            subprocess.run(["lean", "-j1", "--root", folder, "-o", path.with_suffix(".olean"),
                            path], env=env, check=True)
            return src

        common = compile_module(base, """import Lean
@[expose] public section
namespace A
class C (α : Type) where
  val : α → Nat
def read {α : Type} [C α] (a : α) := C.val a
theorem law {α : Type} [C α] (a : α) : read a = C.val a := rfl
end A""")

        def run(body, *others):
            src = {base: common, "Chemlib.Beta.B": compile_module("Chemlib.Beta.B",
                   "import Chemlib.Alpha.A\n@[expose] public section\n" + body)}
            for domain, extra in others:
                mod = f"Chemlib.{domain}.D"
                src[mod] = compile_module(mod, "import Chemlib.Beta.B\npublic section\n" + extra)
            graph = architecture.probe(src, env, folder)
            decls = graph[2]
            roles = {d.name: {"class": "A.C", "carrier": d.carrier, "reason": "fixture",
                              "role": "wrapper" if d.carrier == "B.W" else "data"}
                     for d in decls.values() if d.instance and d.head == "A.C"}
            report = architecture.measure(src, graph, roles, ["A.C"])
            assert not report["problems"]["missingProofs"]
            return decls, report, report["classes"]["A.C"]

        decls, report, row = run("""open A
#check A.law
theorem sig {α : Type} [A.C α] (a : α) (_ : A.read a = A.C.val a) : True := True.intro""")
        assert "A.read" in decls["sig"].types and not row["consumerModules"]
        assert report["totals"]["definitionReuse"] == 0

        decls, _, row = run("""namespace B
theorem law : True := True.intro
theorem test (law : True) : True := law
end B""")
        assert "A.law" not in decls["B.test"].values and not row["consumerModules"]

        _, report, row = run("""example {α : Type} [A.C α] (a : α) : A.read a = A.C.val a := A.law a
theorem ok {α : Type} [A.C α] (_a : α) : True := by
  fail_if_success exact A.law _a
  trivial -- A.law""")
        assert not row["consumerModules"] and report["totals"]["theorems"] == 2

        _, report, _ = run("instance B.i : A.C Nat := ⟨id⟩", ("Gamma", """
def explicitUse := @A.read Nat B.i 0
def inferredUse := A.C.val (0 : Nat)"""))
        assert report["edges"]["instanceUse"] == [("explicitUse", "B.i"), ("inferredUse", "B.i")]
        assert report["totals"]["inferredInstances"] is None and not report["edges"]["theoremReuse"]

        use = ".useLaw (a : B.D) : A.read a = A.C.val a := A.law a"
        _, report, row = run("""namespace B
structure E where
structure P : Type where
  h : True
structure D where
  x : Nat
structure W extends D where
instance : A.C E := ⟨fun _ => 0⟩
instance : A.C P := ⟨fun _ => 0⟩
instance : A.C D := ⟨D.x⟩
instance : A.C W := ⟨fun w => A.C.val w.toD⟩
end B""", ("Gamma", "theorem Gamma" + use), ("Delta", "theorem Delta" + use))
        assert len(row["instances"]) == 4 and len(report["problems"]["emptyCarriers"]) == 2
        assert len(row["consumerModules"]) == 2 and row["distinctData"] == ["B.D"]
        assert not row["admitted"]

        _, report, row = run("""namespace B
theorem a_nonempty : Nonempty Nat := ⟨0⟩
theorem b_nonempty : Nonempty Nat := ⟨1⟩
theorem c_nonempty : Nonempty Nat := ⟨2⟩
theorem d_nonempty : Nonempty Nat := ⟨3⟩
theorem oneLine {α : Type} [A.C α] (a : α) : A.read a = A.C.val a := rfl
theorem threeLines {α : Type} [A.C α] (a : α) : A.read a = A.C.val a := by
  have h := oneLine a

  /- skip
     me -/
  exact h
end B""")
        assert not row["consumerModules"] and report["totals"]["nonempty"] == 4
        sample = [v for n, v in report["proofLines"].items()
                  if n.startswith("B.") and not n.endswith("_nonempty")]
        assert architecture.distribution(sample) == dict(
            proofsMeasured=2, medianProofLines=2, shortProofs=1, shortShare=0.5)

    stub, reverse, transitive = "Chemlib.Beta.Copy", "Chemlib.Foundations.X", "Chemlib.Composition.Y"
    sources = {stub: "module\npublic import Chemlib.Alpha.A\n/- theorem fake -/",
               reverse: "import Chemlib.Kinetics.X\ndef x := 1",
               transitive: "import Dependency\ndef y := 2"}
    imports = {m: set(audit.direct_imports(s)) for m, s in sources.items()}
    leak = "Mathlib.MeasureTheory.Measure.MeasureSpaceDef"
    imports["Dependency"] = {leak}
    _, problems = architecture.structural_checks(sources, imports)
    assert problems["forwardingStubs"] == [stub]
    assert problems["reverseImports"] == [[reverse, "Chemlib.Kinetics.X"]]
    assert problems["MeasureTheory"] == [[transitive, leak]]

    stale = kernel.deterministic_gzip(b"old")
    assert stale[3:8] == bytes(5) and stale[9] == 255
    with (patch.object(kernel, "type_index_bytes", return_value=b"live"),
          patch.object(Path, "read_bytes", return_value=stale),
          patch.object(Path, "write_bytes", side_effect=AssertionError)):
        rejects("stale artifact", repo.check_type_index)
    with patch.object(audit, "git", return_value=b"elsewhere.GZ\0"):
        with patch.object(Path, "read_bytes", return_value=kernel.deterministic_gzip(b"ghp" + b"_abc")):
            rejects("token: elsewhere.GZ", repo.hygiene)
        with patch.object(Path, "read_bytes", return_value=stale[:-2]):
            rejects("cannot read public file", repo.hygiene)


def architecture_gate_checks():
    # Each fixture is isolated and must be rejected by the v0.33 hard gate.
    rejects("G2 ModelAssumptions", architecture.check_gates,
            {"Chemlib.Test.Model": "module\nstructure ModelAssumptions where\n  x : Nat\n"})
    for path in ("ChemlibTest/Fault.lean", "Examples/Fault.lean", "Chemlib/Docs/README.md"):
        rejects("G2 ModelAssumptions", architecture.check_gates,
                {path: "A ModelAssumptions token\n"})
    for problem in ("staleAdjudications", "unclassified"):
        rejects("G10 preserved architecture checks", architecture.check_gates,
                {}, {"problems": {problem: ["fixture"]}})
    rejects("G4 forbidden *Core", architecture.check_gates,
            {"Chemlib.Test.BadCore": "module\ndef x := 1\n"})
    rejects("G5 forbidden *Quantity", architecture.check_gates,
            {"Chemlib.Test.BadQuantity": "module\ndef x := 1\n"})
    rejects("G6 forbidden *Instances", architecture.check_gates,
            {"Chemlib.Test.BadInstances": "module\ndef x := 1\n"})
    rejects("G7 non-whitelisted", architecture.check_gates,
            {"Chemlib.Test.DimensionalBad": "module\ndef x := 1\n"})
    rejects("G8 namespace reopen", architecture.check_gates,
            {"Chemlib.Test.Reopen": "module\nnamespace X\nend X\nnamespace X\nend X\n"})
    rejects("G11 Physical Scope heading count != 1", architecture.check_gates,
            {"Chemlib.Test.Scope": "module\n"})
    rejects("G11 Physical Scope heading count != 1", architecture.check_gates,
            {"Chemlib.Test.Scope": "module\n## Physical Scope\n## Physical Scope\n"})


def source_checks():
    files = [Path("Chemlib/A.lean"), Path("Chemlib/B.lean")]
    text = "module\n\npublic import Chemlib.A\npublic import Chemlib.B\n"
    repo.lint_coverage(files, text)
    for bad in [text.splitlines()[0], text * 2, text + "import Chemlib.C\n",
                text + "import FormalChem.C\n"]:
        rejects("LintAll mismatch", repo.lint_coverage, files, bad)
    repo.source_policy(files[0], '/- /- sorry -/ -/ import Mathlib.Init\n#check "axiom"')
    repo.source_policy(files[0], 'def sorryAx_aux := "Lean.trustCompiler" -- «sorryAx»')
    for bad in ["sorry", "admit", "axiom", "unsafe", "implemented_by", "native_decide",
                "sorryAx", "«sorryAx»", "Lean.trustCompiler", "Lean.ofReduceBool",
                "Lean . trustCompiler", "Lean.\ntrustCompiler", "decide +native", "decide +revert +native",
                "_root_.«Lean».«trustCompiler»", "Lean.«ofReduceBool»", "«admit»",
                "import /- comment -/ all Mathlib.Init", "import Mathlib", "@[simp, csimp]",
                '@[extern "x"]', "attribute [local csimp] foo", 's!"{by sorry}"',
                "attribute [-instance] Submodule.innerProductSpace",
                "attribute [ - /- comment -/ simp ] Chemlib.A.f",
                "attribute [simp, -instance] Chemlib.A.f",
                "import FormalChem.Example"]:
        rejects("forbidden", repo.source_policy, files[0], bad)
    with patch.object(audit, "git", return_value=b"Chemlib/A.lean\0"):
        with patch.object(Path, "read_bytes", side_effect=FileNotFoundError()):
            rejects("cannot read public file Chemlib/A.lean", repo.hygiene)
        with patch.object(Path, "read_bytes", return_value=b"\xff"):
            rejects("invalid UTF-8 in Chemlib/A.lean", repo.hygiene)
        scientific = ["standing " + "wa" + "ve", "ba" + "tch adsorption", "Clau" + "de Shannon",
                      "wa" + "ve-packet", "wa" + "ve equation", "wa" + "ve number",
                      "ba" + "tch experiment", "ba" + "tch-mode"]
        with patch.object(Path, "read_bytes", return_value="; ".join(scientific).encode()):
            repo.hygiene()
        for term in ("wa" + "ve", "ba" + "tch", "clau" + "de", "g" + "pt", "gem" + "ini",
                     "plan " + "b+", "tier" + "-0", "sub" + "agent", "orches" + "trator",
                     "/Us" + "ers/", "/m" + "nt/", "." + "t3"):
            with patch.object(Path, "read_bytes", return_value=f"-- {term}".encode()):
                rejects("internal reference", repo.hygiene)
        for marker in ("sta" + "ge2_catalog_fix", "K" + "T3", "CA" + "T-SURF-001"):
            with patch.object(Path, "read_bytes", return_value=f"-- {marker}".encode()):
                rejects(marker, repo.hygiene)

    api_paths = b"docs/API_MAP.md\0docs/zh-CN/API_MAP.md\0"
    with patch.object(audit, "git", return_value=api_paths):
        with patch.object(Path, "read_bytes", return_value=b"wa" + b"ve equation and ba" + b"tch adsorption"):
            repo.hygiene()
        with patch.object(Path, "read_bytes", return_value=b"clau" + b"de"):
            rejects("internal reference", repo.hygiene)

    with patch.object(repo, "check_lakefile"), patch.object(
            repo.tomllib, "loads", return_value={"quality": {
                "require_zero_bare_mathlib_import": True, "hard_max_file_lines": 1}}):
        rejects("exceeds hard_max_file_lines", repo.sources)


def canonical_id_checks():
    """The catalog must reject absent, duplicate, and path-inconsistent IDs."""
    with tempfile.TemporaryDirectory() as folder:
        root = Path(folder)
        (root / "Chemlib/Foundations").mkdir(parents=True)
        entries = []
        for index in range(126):
            path = f"Chemlib/Foundations/Module{index}.lean"
            (root / path).write_text("module\n")
            module = f"Chemlib.Foundations.Module{index}"
            entries.append({
                "id": f"ENTRY-{index}",
                "title": f"Fixture {index}",
                "domain": "Foundations",
                "kind": "core_library",
                "path": path,
                "canonical_id": f"Foundations.Module{index}",
                "status": "proved",
                "axioms": "standard_only",
                "verified_declarations": [{
                    "module": module,
                    "declarations": [f"{module}.theorem"],
                }],
            })
        data = {
            "schema_version": 1,
            "project": "chemlib",
            "core_library": "Chemlib",
            "toolchain": "leanprover/lean4:v4.37.1",
            "domains": ["Foundations"],
            "entries": entries,
        }
        (root / "lean-toolchain").write_text(data["toolchain"] + "\n")
        catalog = root / "formalization.yaml"

        def check(mutator):
            fixture = copy.deepcopy(data)
            mutator(fixture["entries"])
            catalog.write_text(yaml.safe_dump(fixture, sort_keys=False))
            with chdir(root):
                rejects("canonical_id", repo.catalog)

        check(lambda rows: rows[0].pop("canonical_id"))
        check(lambda rows: rows[1].update(canonical_id=rows[0]["canonical_id"]))
        check(lambda rows: rows[0].update(canonical_id="Foundations.Wrong"))


def docs_build_parity_checks():
    with tempfile.TemporaryDirectory() as folder:
        root = Path(folder)
        docs = root / "docs/build"
        docs.mkdir(parents=True)
        (root / "lean-toolchain").write_text("leanprover/lean4:v4.37.1\n")
        (docs / "lean-toolchain").write_text("leanprover/lean4:v4.37.1\n")
        (docs / "lakefile.toml").write_text(
            'name = "doc-gen4"\n\n[[require]]\nname = "doc-gen4"\nrev = "v4.37.1"\n')
        manifest = json.dumps({"packages": [{"name": "mathlib", "rev": "mathlib-rev"}]})
        (root / "lake-manifest.json").write_text(manifest)
        (docs / "lake-manifest.json").write_text(manifest)
        with patch.object(repo, "ROOT", root):
            repo.check_docs_build_parity()
            (docs / "lean-toolchain").write_text("leanprover/lean4:v4.37.0\n")
            rejects("docs/build/lean-toolchain differs", repo.check_docs_build_parity)
    rejects("formalization.yaml lean_version differs",
            repo.check_formalization_toolchain, "lean_version: 4.36.0\n",
            "leanprover/lean4:v4.37.1\n")


def strict_changed_lean_checks():
    with tempfile.TemporaryDirectory() as folder:
        root = Path(folder)
        (root / "ChemlibTest").mkdir()
        (root / "ChemlibTest/Changed.lean").write_text("module\n")
        (root / "Chemlib/Changed.lean").parent.mkdir()
        (root / "Chemlib/Changed.lean").write_text("module\n")
        calls = []

        def check_output(args, **kwargs):
            if args[:3] == ["git", "rev-parse", "--verify"]:
                return b"parent\n"
            assert args[:4] == ["git", "diff", "--name-only", "-z"]
            assert args[-4:] == [base_ref, "HEAD", "--", "*.lean"]
            return "ChemlibTest/Changed.lean\0ChemlibTest/Deleted.lean\0Chemlib/Changed.lean\0"

        def run(args, **kwargs):
            calls.append(args)

        with patch.object(repo, "ROOT", root), patch.object(repo.subprocess, "check_output",
                                                            side_effect=check_output), \
                patch.object(repo.subprocess, "run", side_effect=run):
            base_ref = "HEAD^"
            repo.strict_changed_lean_check()
            default_calls = calls.copy()
            calls.clear()
            base_ref = "origin/main"
            repo.strict_changed_lean_check(base_ref)
        assert calls == default_calls == [
            ["lake", "build", "ChemlibTest"],
            ["lake", "env", "lean", "-DwarningAsError=true", "ChemlibTest/Changed.lean"],
            ["lake", "env", "lean", "-DwarningAsError=true", "Chemlib/Changed.lean"],
        ]

    with patch.object(repo.subprocess, "check_output",
                      side_effect=subprocess.CalledProcessError(128, ["git", "rev-parse"])), \
            patch.object(repo.subprocess, "run", side_effect=AssertionError("unexpected run")):
        repo.strict_changed_lean_check()


def blueprint_checks():
    formal = blueprint.yaml.safe_load((repo.ROOT / "formalization.yaml").read_text())
    semantic = blueprint.yaml.safe_load((repo.ROOT / "catalog/semantic_metadata.yaml").read_text())
    ai = json.loads((repo.ROOT / "catalog/ai_index.json").read_text())
    premises = json.loads((repo.ROOT / "catalog/premise_metadata.json").read_text())
    ai["entries"][0].pop("verdict")
    with patch.object(blueprint.yaml, "safe_load", side_effect=[formal, semantic]), \
            patch.object(blueprint.json, "loads",
                         side_effect=[ai, premises]):
        rejects("missing audit verdict for proved entry", blueprint.load_data)


def lakefile_checks():
    data = repo.tomllib.loads((repo.ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    repo.validate_lakefile(data)
    repo.validate_lakefile(dict(data, version="9.9.9"))

    def bad(mutator, message):
        candidate = copy.deepcopy(data)
        mutator(candidate)
        rejects(message, repo.validate_lakefile, candidate)

    bad(lambda d: d.update(name="other"), "invalid lakefile name")
    bad(lambda d: d.pop("version"), "invalid lakefile version")
    bad(lambda d: d.update(lintDriver="other"), "invalid lintDriver")
    bad(lambda d: d.update(lintDriverArgs=["Chemlib.Other"]), "invalid lintDriverArgs")
    bad(lambda d: d["leanOptions"].update(autoImplicit=True), "invalid leanOptions")
    bad(lambda d: d["leanOptions"].update(relaxedAutoImplicit=True), "invalid leanOptions")
    bad(lambda d: d.update(require=[r for r in d["require"] if r.get("name") != "mathlib"]),
        "missing mathlib require")
    bad(lambda d: d.pop("lean_lib"), "missing lean_lib")
    lib_index = next(i for i, lib in enumerate(data["lean_lib"]) if lib.get("name") == "Chemlib")
    bad(lambda d: d["lean_lib"][lib_index].update(roots=["Chemlib.Other"]), "invalid Chemlib roots")
    bad(lambda d: d["lean_lib"][lib_index].update(globs=["Chemlib.*", "Other"]),
        "invalid Chemlib globs")
    opts = data["lean_lib"][lib_index]["leanOptions"]
    for key, value in (("weak.linter.mathlibStandardSet", False),
                       ("weak.linter.unusedVariables.analyzeTactics", False),
                       ("weak.linter.style.longFile", 2000),
                       ("weak.linter.style.longFileDefValue", 2000),
                       ("weak.linter.style.longFile", 1500.0)):
        bad(lambda d, k=key, v=value: d["lean_lib"][lib_index]["leanOptions"].update({k: v}),
            "invalid Chemlib linter options")
    def flatten(value, prefix=""):
        if not isinstance(value, dict):
            return {prefix: value}
        flat = {}
        for key, item in value.items():
            flat.update(flatten(item, f"{prefix}.{key}" if prefix else key))
        return flat

    assert set(flatten(opts)) == {
        "weak.linter.mathlibStandardSet", "weak.linter.unusedVariables.analyzeTactics",
        "weak.linter.style.longFile", "weak.linter.style.longFileDefValue"}
    exes = data.get("lean_exe")
    assert isinstance(exes, list) and any(
        exe.get("name") == "chemlib-cache" for exe in exes if isinstance(exe, dict))
    exe_index = next(i for i, exe in enumerate(exes) if exe.get("name") == "chemlib-cache")
    bad(lambda d: d.pop("lean_exe"), "missing chemlib-cache lean_exe")
    bad(lambda d: d["lean_exe"][exe_index].update(name="other"), "missing chemlib-cache lean_exe")
    bad(lambda d: d["lean_exe"][exe_index].update(srcDir="tools/Other"),
        "invalid chemlib-cache lean_exe")
    bad(lambda d: d["lean_exe"][exe_index].update(root="Other"),
        "invalid chemlib-cache lean_exe")


def barrel_checks():
    with tempfile.TemporaryDirectory() as folder:
        domain = Path(folder) / "Chemistry"
        (domain / "Suite").mkdir(parents=True)
        (domain / "A.lean").write_text("")
        (domain / "B.lean").write_text("")
        (domain / "Suite" / "Main.lean").write_text("")
        (domain / "Suite" / "Helper.lean").write_text("")
        expected = ["Chemlib.Chemistry.A", "Chemlib.Chemistry.B",
                    "Chemlib.Chemistry.Suite.Main"]
        assert repo.barrel_modules(domain) == expected
        all_file = domain / "All.lean"
        header = "module\n" + "".join(f"public import {m}\n" for m in expected)
        all_file.write_text(header)
        assert repo.check_barrel(domain) == 3
        for bad in ("".join(f"import {m}\n" for m in expected[:-1]),
                    "".join(f"import {m}\n" for m in reversed(expected)),
                    "".join(f"import {m}\n" for m in expected) + "import Chemlib.Chemistry.Suite.Helper\n",
                    "".join(f"import {m}\n" for m in expected) + "import Mathlib.Init\n"):
            all_file.write_text(bad)
            rejects("barrel import mismatch", repo.check_barrel, domain)
        all_file.write_text(header + "\ndef extra := 1\n")
        rejects("barrel must contain only imports", repo.check_barrel, domain)
        all_file.unlink()
        rejects("missing barrel module", repo.check_barrel, domain)

    repo.check_barrels()


def audit_checks():
    review = dict(record_id="SA-A-v1", verdict="verified_with_caveats", caveats=["scope"])
    meta = dict(record_id=review["record_id"], caveats_en=["scope"])
    rejects("caveats_en mismatch", repo.active_caveats, "A", dict(meta, caveats_en=[]), review)
    rejects("record_id mismatch", repo.active_caveats, "A", dict(meta, record_id="SA-A-v2"), review)

    baseline = dict(record_id=audit.BASELINE_ID, audit_kind="baseline",
                    baseline_commit=audit.COMPACT_BASELINE, archived_tag=audit.ARCHIVED_TAG,
                    archived_ledger_sha256="0" * 64, carried_records_count=1)
    carried = dict(record_id="SA-A-v2", audit_kind="catalog_entry", entry_id="A",
                   module="Chemlib/A.lean",
                   watched_files=["Chemlib/A.lean", "lake-manifest.json", "lean-toolchain"],
                   audited_commit="a" * 40, scope="original", derived_status="fresh",
                   supersedes=None, baseline_commit=audit.COMPACT_BASELINE,
                   auditors={"openai": "verified_faithful", "google": "verified_faithful"},
                   verdict="verified_faithful", audited_declarations_count=0,
                   audited_declarations=[])
    successor = {k: v for k, v in carried.items() if k not in {"baseline_commit", "supersedes"}}
    successor.update(record_id="SA-A-v3", supersedes="SA-A-v2", audited_commit="b" * 40,
                     caveats=[], provenance={"author_kind": "human", "independent_of_author": True,
                                             "review_commit": "b" * 40})
    text = block(baseline) + block(carried) + block(successor)
    rows = audit.records(text)
    if rows["A"]["record_id"] != "SA-A-v3":
        raise AssertionError("selected obsolete record")
    assert audit.records(block(baseline) + block(carried))["A"]["record_id"] == "SA-A-v2"

    rejects("invalid baseline record", audit.records, block(carried))
    for field, value, message in (
            ("baseline_commit", "0" * 40, "baseline commit mismatch"),
            ("archived_tag", "v0.0.0", "archived tag mismatch"),
            ("archived_ledger_sha256", "bad", "invalid archived ledger digest"),
            ("carried_records_count", 0, "invalid carried record count"),
            ("carried_records_count", True, "invalid carried record count")):
        rejects(message, audit.records, block(dict(baseline, **{field: value})) + block(carried))
    rejects("invalid baseline record", audit.records,
            block(dict(baseline, extra="x")) + block(carried))
    rejects("invalid baseline record", audit.records,
            block(dict(baseline, audit_kind="catalog_entry")) + block(carried))

    rejects("invalid supersedes", audit.records,
            block(baseline) + block(carried) + block(dict(successor, supersedes="SA-B-v2")))
    rejects("invalid supersedes", audit.records,
            block(baseline) + block({k: v for k, v in carried.items() if k != "supersedes"}))
    rejects("version gap", audit.records,
            block(baseline) + block(carried) + block(dict(successor, record_id="SA-A-v4")))
    rejects("record_id does not match entry_id", audit.records,
            block(baseline) + block(carried)
            + block(dict(successor, record_id="SA-B-v3", entry_id="A")))
    rejects("duplicate record", audit.records,
            block(baseline) + block(carried) + block(carried))
    infra = dict(carried, record_id="SA-INFRA-Premises-v2", entry_id=None,
                 audit_kind="infrastructure_module")
    rejects("reserved record_id", audit.records,
            block(baseline) + block(infra)
            + block(dict(infra, record_id="SA-INFRA-Premises-v3", entry_id="INFRA-Premises")))
    rejects("record_id does not match entry_id", audit.records,
            block(baseline) + block(dict(carried, entry_id=None,
                                         audit_kind="infrastructure_module")))
    rejects("missing baseline record", audit.records,
            block(baseline) + block(successor))
    new_entry = dict(successor, record_id="SA-B-v1", entry_id="B", supersedes=None)
    assert audit.records(block(baseline) + block(carried) + block(new_entry))["B"]["record_id"] \
        == "SA-B-v1"
    bad_new = dict(new_entry)
    bad_new.pop("provenance")
    rejects("expected exactly one author source", audit.records,
            block(baseline) + block(carried) + block(bad_new))
    rejects("invalid baseline_commit", audit.records,
            block(baseline) + block(dict(carried, baseline_commit="0" * 40)))
    rejects("invalid supersedes", audit.records,
            block(baseline) + block(dict(carried, supersedes="SA-A-v1")))
    rejects("baseline coverage mismatch", audit.cross_check_baseline, {},
            graph={"Chemlib/A.lean": set()})
    bad_kind = dict(successor, audit_kind="unknown")
    later = dict(successor, record_id="SA-A-v4", supersedes="SA-A-v3", audited_commit="c" * 40,
                 provenance={"author_kind": "human", "independent_of_author": True,
                             "review_commit": "c" * 40})
    rejects("invalid audit_kind", audit.records,
            block(baseline) + block(carried) + block(bad_kind) + block(later))
    history = audit.record_history(block(baseline) + block(carried)
                                   + block(successor) + block(later))
    with patch.object(audit, "is_ancestor", return_value=False):
        rejects("audit predates baseline", audit.validate_history, history)
    with patch.object(audit, "is_ancestor",
                      lambda repo, older, newer: not (older == "b" * 40 and newer == "HEAD")):
        rejects("audit commit outside HEAD history", audit.validate_history, history)

    # Post-baseline records must carry full strict provenance and caveats.
    for change, message in (
            ({"caveats": None}, "invalid caveats"),
            ({"provenance": None}, "expected exactly one author source"),
            ({"provenance": {"author_kind": "human", "independent_of_author": True,
                             "review_commit": "b" * 40}, "caveats": ["scope"]},
             "caveats disagree with verdict"),
            ({"provenance": {"author_kind": "human", "independent_of_author": False,
                             "review_commit": "b" * 40}}, "invalid provenance"),
            ({"provenance": {"author_kind": "human", "independent_of_author": True,
                             "review_commit": "a" * 40}}, "invalid provenance"),
            ({"provenance": {"independent_of_author": True, "review_commit": "b" * 40}},
             "expected exactly one author source")):
        bad = dict(successor)
        bad.update(change)
        if change.get("caveats", "keep") is None:
            bad.pop("caveats")
        if change.get("provenance", "keep") is None:
            bad.pop("provenance")
        rejects(message, audit.records, block(baseline) + block(carried) + block(bad))

    header = """module
  public import Chemlib.A
/- nested /- comment -/
import Chemlib.Fake
-/
private import /- comment -/ Chemlib.B
meta import Chemlib.C -- import Chemlib.Fake
  import /- comment -/ Chemlib.D
"""
    if set(audit.internal_imports(header)) != {f"Chemlib/{name}.lean" for name in "ABCD"}:
        raise AssertionError("incorrect internal imports")
    a, b, c = ("Chemlib/" + name + ".lean" for name in "ABC")
    graph = {a: {b}, b: {c}, c: set()}
    required = audit.required_files(a, graph)
    assert required == {a, b, c, "lake-manifest.json", "lean-toolchain"}
    assert "lakefile.toml" not in required
    audit.check_watch_set(a, required, graph)
    for missing in (c, "lake-manifest.json", "lean-toolchain"):
        rejects(missing, audit.check_watch_set, a, required - {missing}, graph)
    assert list(audit.internal_imports("import Chemlib.A Chemlib.B\n")) == [
        "Chemlib/A.lean", "Chemlib/B.lean"]
    assert list(audit.internal_imports("import Chemlib.A\n\nnamespace Chemlib.B\n")) == [
        "Chemlib/A.lean"]


def author_checks():
    row = dict(audit_kind="catalog_entry", record_id="SA-A-v1",
               auditors={"OpenAI-1": "", "Google_2": ""})
    rejects("exactly one", audit.check_authors, row, True)
    audit.check_authors(row, False)
    audit.check_authors(dict(row, audit_kind="migration"), True)
    for good in (dict(author_kind="human"), dict(generating_model_family="kimi"),
                 dict(generating_model_families=["deepseek", "qwen", "llama", "grok"])):
        audit.check_authors(dict(row, provenance=good), True)
    for bad, error in [
        ({}, "exactly one"), (dict(author_kind="bot"), "author kind"),
        (dict(author_kind="human", generating_model_family="kimi"), "exactly one"),
        (dict(generating_model_families=["kimi"], generating_model_family="kimi"), "exactly one"),
        (dict(generating_model_family="codex"), "non-independent"),
        (dict(generating_model_family="gem" + "ini"), "non-independent"),
        (dict(generating_model_family="unknown"), "unknown auditor"),
        (dict(generating_model_families=[]), "author families"),
        (dict(generating_model_families=["kimi", "Kimi-2"]), "duplicate author"),
        (dict(generating_model_families="kimi"), "author families"),
        (dict(generating_model_family=["kimi"]), "unknown auditor"),
    ]:
        rejects(error, audit.check_authors, dict(row, provenance=bad), True)

    rev = "a" * 40
    review = dict(record_id="SA-A-v1", audited_commit=rev, verdict="verified_faithful",
                  caveats=[], provenance={"author_kind": "human", "independent_of_author": True,
                                          "review_commit": rev})
    audit.check_review(review)
    for change, message in (
            ({"caveats": ["scope"]}, "caveats disagree with verdict"),
            ({"verdict": "verified_with_caveats"}, "caveats disagree with verdict"),
            ({"provenance": {"author_kind": "human", "independent_of_author": False,
                             "review_commit": rev}}, "invalid provenance"),
            ({"provenance": {"author_kind": "human", "independent_of_author": True,
                             "review_commit": "b" * 40}}, "invalid provenance"),
            ({"audited_commit": "short"}, "invalid provenance")):
        rejects(message, audit.check_review, dict(review, **change))
    bad = dict(review)
    bad.pop("caveats")
    rejects("invalid caveats", audit.check_review, bad)
    bad = dict(review)
    bad.pop("provenance")
    rejects("invalid provenance", audit.check_review, bad)


def baseline_checks():
    old = dict(record_id="SA-A-v2", audit_kind="catalog_entry", entry_id="A",
               module="Chemlib/A.lean",
               watched_files=["Chemlib/A.lean", "lakefile.toml", "lean-toolchain"],
               audited_commit="a" * 40, scope="original", derived_status="fresh",
               supersedes="SA-A-v1",
               auditors={"openai": "verified_faithful", "google": "verified_faithful"},
               verdict="verified_faithful", audited_declarations_count=0,
               audited_declarations=[])
    archived = block(old).encode()
    baseline = dict(record_id=audit.BASELINE_ID, audit_kind="baseline",
                    baseline_commit=audit.COMPACT_BASELINE, archived_tag=audit.ARCHIVED_TAG,
                    archived_ledger_sha256=audit.sha(archived), carried_records_count=1)
    carried = {k: v for k, v in old.items() if k not in {"watched_files", "supersedes"}}
    carried.update(record_id="SA-A-v2", watched_files=["Chemlib/A.lean", "lake-manifest.json",
                                                       "lean-toolchain"],
                   supersedes=None, baseline_commit=audit.COMPACT_BASELINE)
    text = block(baseline) + block(carried)

    def read_blob(repo, rev, path):
        assert (rev, path) == (audit.COMPACT_BASELINE, audit.REGISTRY)
        return archived

    with (patch.object(audit, "blob", read_blob),
          patch.object(audit, "is_ancestor", return_value=True)):
        audit.validate_baseline(baseline, text)
        for field, value, message in (
                ("baseline_commit", "0" * 40, "baseline commit mismatch"),
                ("archived_tag", "v0.0.0", "archived tag mismatch"),
                ("archived_ledger_sha256", "0" * 64, "archived ledger digest mismatch"),
                ("carried_records_count", 2, "carried record count mismatch")):
            rejects(message, audit.validate_baseline, dict(baseline, **{field: value}), text)
        with patch.object(audit, "is_ancestor", return_value=False):
            rejects("baseline outside HEAD history", audit.validate_baseline, baseline, text)

        graph = {"Chemlib/A.lean": set()}
        audit.cross_check_baseline({"A": {2: carried}}, graph)
        successor = {k: v for k, v in carried.items()
                     if k not in {"baseline_commit", "supersedes"}}
        successor.update(record_id="SA-A-v3", supersedes="SA-A-v2", audited_commit="b" * 40,
                         caveats=[], provenance={"author_kind": "human",
                                                 "independent_of_author": True,
                                                 "review_commit": "b" * 40})
        history = {"A": {2: carried, 3: successor}}
        audit.cross_check_baseline(history, graph)
        rejects("baseline record mismatch: A: verdict", audit.cross_check_baseline,
                {"A": {2: dict(carried, verdict="verified_with_caveats"), 3: successor}}, graph)
        rejects("baseline record mismatch: A: audited_commit", audit.cross_check_baseline,
                {"A": {2: dict(carried, audited_commit="b" * 40), 3: successor}}, graph)
        infra = dict(record_id="SA-INFRA-Premises-v1", audit_kind="infrastructure_module",
                     entry_id=None, module=audit.INFRA,
                     watched_files=sorted(audit.required_files(
                         audit.INFRA, {"Chemlib/A.lean": set(), audit.INFRA: set()})),
                     audited_commit="a" * 40, scope="original", derived_status="fresh",
                     supersedes=None, baseline_commit=audit.COMPACT_BASELINE,
                     auditors={"openai": "verified_faithful", "google": "verified_faithful"},
                     verdict="verified_faithful", audited_declarations_count=0,
                     audited_declarations=[])
        full_graph = {"Chemlib/A.lean": set(), audit.INFRA: set()}
        entries = {"A": dict(path="Chemlib/A.lean", verified_declarations=[])}

        def read_any(repo, rev, path):
            return archived if path == audit.REGISTRY else b"x"

        with (patch.object(audit, "blob", read_any),
              patch.object(audit, "is_ancestor", return_value=True),
              patch.object(Path, "read_bytes", lambda p: b"x")):
            audit.cross_check_baseline(history, full_graph)
            audit.check_current({"A": successor, "SA-INFRA-Premises": infra}, entries,
                                graph=full_graph, infra_names=set())
        for change, message in (
                ({"verdict": "verified_with_caveats"}, "baseline record mismatch: A: verdict"),
                ({"audited_commit": "b" * 40}, "baseline record mismatch: A: audited_commit"),
                ({"auditors": {"openai": "verified_faithful", "google": "verified_with_caveats"}},
                 "baseline record mismatch: A: auditors"),
                ({"provenance": {"author_kind": "human"}},
                 "baseline record mismatch: A: fields"),
                ({"watched_files": ["Chemlib/A.lean", "lean-toolchain"]},
                 "stale watched files: A"),
                ({"watched_files": ["Chemlib/A.lean", "lakefile.toml", "lake-manifest.json",
                                    "lean-toolchain"]}, "stale watched files: A"),
                ({"supersedes": "SA-A-v1"}, "invalid supersedes: A"),
                ({"baseline_commit": "0" * 40}, "invalid baseline_commit: A")):
            rejects(message, audit.cross_check_baseline,
                    {"A": {2: dict(carried, **change)}}, graph)
        rejects("baseline coverage mismatch", audit.cross_check_baseline, {}, graph)

    # A pre-v2 archived record must not gain fabricated caveats/provenance.
    old_caveat = dict(old, verdict="verified_with_caveats", caveats=["scope"])
    archived_caveat = block(old_caveat).encode()
    baseline_caveat = dict(baseline, archived_ledger_sha256=audit.sha(archived_caveat))
    carried_caveat = dict(carried, verdict="verified_with_caveats", caveats=["scope"])
    text_caveat = block(baseline_caveat) + block(carried_caveat)

    def read_caveat(repo, rev, path):
        return archived_caveat

    with (patch.object(audit, "blob", read_caveat),
          patch.object(audit, "is_ancestor", return_value=True)):
        audit.validate_baseline(baseline_caveat, text_caveat)
        audit.cross_check_baseline({"A": {2: carried_caveat}}, {"Chemlib/A.lean": set()})
        rejects("baseline record mismatch: A: caveats", audit.cross_check_baseline,
                {"A": {2: {k: v for k, v in carried_caveat.items() if k != "caveats"}}},
                {"Chemlib/A.lean": set()})
        rejects("baseline record mismatch: A: fields", audit.cross_check_baseline,
                {"A": {2: dict(carried_caveat, provenance={"author_kind": "human"})}},
                {"Chemlib/A.lean": set()})


def zh_checks():
    with tempfile.TemporaryDirectory() as folder, chdir(folder):
        Path("docs/zh-CN").mkdir(parents=True)
        path = Path(audit.ZH_REGISTRY)
        rejects("missing bilingual mirror", audit.check_zh)
        path.write_text("参见 [`../SEMANTIC_AUDIT.md`](../SEMANTIC_AUDIT.md)\n")
        audit.check_zh()
        path.write_text("```yaml\nrecord_id: x\n```\n../SEMANTIC_AUDIT.md\n")
        rejects("0 YAML blocks", audit.check_zh)
        path.write_text("no link\n")
        rejects("must link to ../SEMANTIC_AUDIT.md", audit.check_zh)


def current_checks():
    carried_rev, post_rev, head = "a" * 40, "b" * 40, "HEAD"
    baseline = audit.COMPACT_BASELINE
    rank = {carried_rev: -1, baseline: 0, post_rev: 1, head: 2, "c" * 40: 3}
    module, dep = "Chemlib/A.lean", "Chemlib/B.lean"
    graph = {module: {dep}, dep: set(), audit.INFRA: set()}
    name = "Chemlib.A.a"
    verdict = "verified_faithful"
    config = {"lake-manifest.json": b"{}", "lean-toolchain": b"t"}

    def make_row(key, infra=False, *, carried=True, **extra):
        target = audit.INFRA if infra else module
        decls = [] if infra else [name]
        files = sorted(audit.required_files(target, graph))
        row = dict(record_id=key + "-v1", audit_kind="infrastructure_module" if infra else "catalog_entry",
                   entry_id=None if infra else key, module=target, watched_files=files,
                   audited_commit=carried_rev, scope="original", derived_status="fresh",
                   supersedes=None, auditors={"openai": verdict, "google": verdict},
                   verdict=verdict, audited_declarations=decls,
                   audited_declarations_count=len(decls))
        if carried:
            row["baseline_commit"] = baseline
        else:
            row.update(record_id=key + "-v2", supersedes=key + "-v1", audited_commit=post_rev,
                       caveats=[], provenance={"author_kind": "human", "independent_of_author": True,
                                               "review_commit": post_rev})
        row.update(extra)
        return row

    files_at = {
        baseline: {module: b"proof", dep: b"dep", audit.INFRA: b"premises", **config},
        post_rev: {module: b"proof", dep: b"dep", audit.INFRA: b"premises", **config},
        head: {module: b"proof", dep: b"dep", audit.INFRA: b"premises", **config},
    }

    def verify(rows, *, versions=None, working=None, ancestors=None, history=None,
               existing_at=None, extra_decls=()):
        versions = versions or files_at
        working = working if working is not None else versions[head]
        decls = [name, *extra_decls]
        entries = {"A": dict(path=module, verified_declarations=[dict(declarations=decls)])}
        existing_at = existing_at or set()

        def read_blob(repo, rev, path):
            return versions[rev][path]

        def is_ancestor(repo, older, newer):
            if older not in rank or newer not in rank:
                return False
            return rank[older] <= rank[newer]

        with (patch.object(audit, "import_graph", return_value=graph),
              patch.object(audit, "is_ancestor", is_ancestor),
              patch.object(audit, "blob", read_blob),
              patch.object(audit, "path_exists_at", lambda repo, rev, p: (rev, p) in existing_at),
              patch.object(Path, "read_bytes", lambda p: working[str(p)])):
            audit.check_current(rows, entries, graph=graph, infra_names=set(), history=history)

    rows = {"SA-INFRA-Premises": make_row("SA-INFRA-Premises", True), "A": make_row("A")}
    verify(rows)
    verify({"SA-INFRA-Premises": make_row("SA-INFRA-Premises", True, carried=False),
            "A": make_row("A", carried=False)})
    live = audit.live_infrastructure_declarations()
    full = make_row("SA-INFRA-Premises", True, carried=False,
                    audited_declarations=sorted(live), audited_declarations_count=len(live))
    verify({"SA-INFRA-Premises": full, "A": make_row("A", carried=False)})
    shrunk = dict(full, audited_declarations=sorted(live - {next(iter(live))}),
                  audited_declarations_count=len(live) - 1)
    rejects("verdict or declaration mismatch: SA-INFRA-Premises",
            verify, {"SA-INFRA-Premises": shrunk, "A": make_row("A", carried=False)})

    # Watched-file staleness against HEAD and working tree.
    for path in (module, dep, "lake-manifest.json", "lean-toolchain"):
        changed_head = {**files_at, head: dict(files_at[head], **{path: b"changed"})}
        rejects("stale audit", verify, rows, versions=changed_head)
    rejects("stale audit", verify, rows,
            working={**files_at[head], module: b"uncommitted"})
    rejects("stale audit", verify,
            {"SA-INFRA-Premises": make_row("SA-INFRA-Premises", True, carried=False),
             "A": make_row("A", carried=False)},
            versions={**files_at, post_rev: {**files_at[post_rev], dep: b"changed"}})

    # Strict post-baseline provenance and baseline ancestry.
    bad = make_row("A", carried=False)
    bad.pop("provenance")
    rejects("expected exactly one author source", verify,
            {"SA-INFRA-Premises": make_row("SA-INFRA-Premises", True), "A": bad})
    bad = make_row("A", carried=False, caveats=["scope"])
    rejects("caveats disagree with verdict", verify,
            {"SA-INFRA-Premises": make_row("SA-INFRA-Premises", True), "A": bad})
    bad = make_row("A", carried=False, audited_commit=carried_rev,
                   provenance={"author_kind": "human", "independent_of_author": True,
                               "review_commit": carried_rev})
    rejects("audit predates baseline", verify,
            {"SA-INFRA-Premises": make_row("SA-INFRA-Premises", True), "A": bad})
    bad = make_row("A", carried=False, audited_commit="c" * 40,
                   provenance={"author_kind": "human", "independent_of_author": True,
                               "review_commit": "c" * 40})
    rejects("outside HEAD history", verify,
            {"SA-INFRA-Premises": make_row("SA-INFRA-Premises", True), "A": bad})

    # Watch-set exactness and path policy.
    bad = make_row("A")
    bad["watched_files"] = sorted(set(bad["watched_files"]) | {"Chemlib/Extra.lean"})
    rejects("stale watched files: A", verify,
            {"SA-INFRA-Premises": make_row("SA-INFRA-Premises", True), "A": bad})
    bad = make_row("A")
    bad["watched_files"] = [p for p in bad["watched_files"] if p != dep]
    rejects("stale watched files: A", verify,
            {"SA-INFRA-Premises": make_row("SA-INFRA-Premises", True), "A": bad})
    bad = make_row("A", carried=False)
    bad["watched_files"] = [p for p in bad["watched_files"] if p != dep]
    rejects("incomplete watch set", verify,
            {"SA-INFRA-Premises": make_row("SA-INFRA-Premises", True), "A": bad})
    bad = make_row("A", carried=False)
    bad["watched_files"] = sorted(set(bad["watched_files"]) | {"Chemlib/Extra.lean"})
    rejects("stale watched files: A", verify,
            {"SA-INFRA-Premises": make_row("SA-INFRA-Premises", True), "A": bad})
    bad = make_row("A")
    bad["watched_files"] = sorted(set(bad["watched_files"]) | {"lakefile.toml"})
    rejects("invalid watched path", verify,
            {"SA-INFRA-Premises": make_row("SA-INFRA-Premises", True), "A": bad})

    # Auditor families and joint verdict.
    for other in ("gpt_6_3_astra", "openai_2", "codex_1", "unknown_3"):
        bad = make_row("A", auditors={"gpt_6_2_astra": verdict, other: verdict})
        message = "unknown auditor" if other == "unknown_3" else "distinct auditor families"
        rejects(message, verify,
                {"SA-INFRA-Premises": make_row("SA-INFRA-Premises", True), "A": bad})
    bad = make_row("A", auditors={"gpt_6_2_astra": verdict, "gpt_6_3_astra": verdict})
    rejects("distinct auditor families", verify,
            {"SA-INFRA-Premises": make_row("SA-INFRA-Premises", True), "A": bad})
    bad = make_row("A", auditors={"openai": "verified_with_caveats", "google": verdict})
    rejects("invalid joint verdict", verify,
            {"SA-INFRA-Premises": make_row("SA-INFRA-Premises", True), "A": bad})

    # Retired entry lifecycle: valid retirement into a re-audited target, plus rejection paths.
    carried_r = dict(record_id="SA-R-v1", audit_kind="catalog_entry", entry_id="R",
                     module="Chemlib/Retired.lean",
                     watched_files=["Chemlib/Retired.lean", "lake-manifest.json", "lean-toolchain"],
                     audited_commit=carried_rev, scope="original", derived_status="fresh",
                     supersedes=None, baseline_commit=audit.COMPACT_BASELINE,
                     auditors={"openai": verdict, "google": verdict},
                     verdict=verdict, audited_declarations_count=1,
                     audited_declarations=["Chemlib.Retired.r"])
    retired = dict(
        record_id="SA-R-v2", audit_kind="retired_entry", entry_id="R",
        retired_into="A", module="Chemlib/Retired.lean", watched_files=[],
        audited_commit=post_rev, scope="retired into A", derived_status="fresh",
        supersedes="SA-R-v1",
        auditors={"claude_opus": "retired", "deepseek_flash": "retired"},
        verdict="retired", caveats=[],
        provenance={"generating_model_family": "openai", "independent_of_author": True,
                    "review_commit": post_rev},
        audited_declarations=[], audited_declarations_count=0,
    )
    target_a = make_row("A", carried=False, audited_declarations=[name, "Chemlib.A.r"],
                        audited_declarations_count=2)
    hist_re = {"R": {1: carried_r, 2: retired}, "A": {2: target_a}}
    active_re = {"SA-INFRA-Premises": make_row("SA-INFRA-Premises", True),
                 "A": target_a, "R": retired}
    verify(active_re, history=hist_re, extra_decls=("Chemlib.A.r",))
    explicit = dict(retired, declaration_map={"Chemlib.Retired.r": {
        "target_entry": "A", "target_fqn": "Chemlib.A.r"}}, removed_declarations=[])
    verify({**active_re, "R": explicit}, history=hist_re, extra_decls=("Chemlib.A.r",))
    rejects("incomplete retirement partition", verify,
            {**active_re, "R": dict(explicit, declaration_map={})},
            history=hist_re, extra_decls=("Chemlib.A.r",))
    rejects("missing retired history", verify, active_re, extra_decls=("Chemlib.A.r",))
    rejects("retired_into target not re-audited", verify,
            {"SA-INFRA-Premises": make_row("SA-INFRA-Premises", True),
             "A": make_row("A", carried=True, audited_declarations=[name, "Chemlib.A.r"],
                           audited_declarations_count=2), "R": retired},
            history=hist_re, extra_decls=("Chemlib.A.r",))
    rejects("invalid retired_into", verify, {**active_re, "R": dict(retired, retired_into="MISSING")},
            history=hist_re, extra_decls=("Chemlib.A.r",))
    rejects("invalid joint verdict", verify,
            {**active_re, "R": dict(retired, auditors={"claude_opus": "retired",
                                                       "deepseek_flash": "verified_faithful"})},
            history=hist_re, extra_decls=("Chemlib.A.r",))
    rejects("invalid watch set", verify,
            {**active_re, "R": dict(retired, watched_files=["Chemlib/Retired.lean"])},
            history=hist_re, extra_decls=("Chemlib.A.r",))
    rejects("verdict or declaration mismatch", verify,
            {**active_re, "R": dict(retired, audited_declarations=["Chemlib.Retired.r"],
                                    audited_declarations_count=1)},
            history=hist_re, extra_decls=("Chemlib.A.r",))
    rejects("caveats disagree with verdict", verify,
            {**active_re, "R": dict(retired, caveats=["leftover"])},
            history=hist_re, extra_decls=("Chemlib.A.r",))
    # Module mismatch against predecessor record (attempting to name a fake nonexistent path).
    rejects("retired module mismatch", verify,
            {**active_re, "R": dict(retired, module="Chemlib/DummyNonexistent.lean")},
            history=hist_re, extra_decls=("Chemlib.A.r",))
    # Historical module still exists in working tree, HEAD, or retirement commit.
    still_in_tree = dict(carried_r, module="Chemlib/Foundations/Premises.lean")
    rejects("retired module still exists", verify,
            {**active_re, "R": dict(retired, module="Chemlib/Foundations/Premises.lean")},
            history={**hist_re, "R": {1: still_in_tree, 2: dict(retired, module="Chemlib/Foundations/Premises.lean")}},
            extra_decls=("Chemlib.A.r",))
    rejects("retired module still exists", verify, active_re,
            history=hist_re, existing_at={(head, "Chemlib/Retired.lean")},
            extra_decls=("Chemlib.A.r",))
    rejects("retired module still exists", verify, active_re,
            history=hist_re, existing_at={(post_rev, "Chemlib/Retired.lean")},
            extra_decls=("Chemlib.A.r",))
    # Dropped declaration not preserved in target.
    rejects("retired declaration not preserved", verify,
            {"SA-INFRA-Premises": make_row("SA-INFRA-Premises", True),
             "A": make_row("A", carried=False), "R": retired},
            history=hist_re)
    # Target audit predates retirement commit.
    later_rev = "d" * 40
    rank[later_rev] = 2
    rank[head] = 3
    rank["c" * 40] = 4
    later_retired = dict(retired, audited_commit=later_rev,
                         provenance={"generating_model_family": "openai",
                                     "independent_of_author": True,
                                     "review_commit": later_rev})
    rejects("retired_into target audit predates retirement", verify,
            {**active_re, "R": later_retired},
            history={**hist_re, "R": {1: carried_r, 2: later_retired}},
            extra_decls=("Chemlib.A.r",))
    baseline_r = dict(record_id=audit.BASELINE_ID, audit_kind="baseline",
                      baseline_commit=audit.COMPACT_BASELINE, archived_tag=audit.ARCHIVED_TAG,
                      archived_ledger_sha256="0" * 64, carried_records_count=1)
    assert audit.records(block(baseline_r) + block(carried_r) + block(retired))["R"]["verdict"] == "retired"
    rejects("invalid retired_entry position", audit.records,
            block(baseline_r) + block(dict(retired, record_id="SA-R-v1", supersedes=None)))
    unretired = dict(carried_r, record_id="SA-R-v3", supersedes="SA-R-v2", audited_commit=post_rev,
                     caveats=[], provenance={"author_kind": "human", "independent_of_author": True,
                                             "review_commit": post_rev})
    unretired.pop("baseline_commit")
    rejects("invalid retired_entry position", audit.records,
            block(baseline_r) + block(carried_r) + block(retired) + block(unretired))


def migration_checks():
    key = "SA-INFRA-Premises"
    verdict = "verified_faithful"
    configs = {"toolchain": "lean-toolchain", "lakefile": "lakefile.toml",
               "manifest": "lake-manifest.json"}

    def snapshot(version):
        tag = f"v{version}"
        packages = [{"name": "mathlib", "rev": "a" * 39 + str(version), "inputRev": tag},
                    {"name": "other", "rev": "fixed"}]
        return {"lean-toolchain": f"leanprover/lean4:{tag}\n".encode(),
                "lakefile.toml": (b'version = "0.20.0"\n'
                                  b'lintDriver = "batteries/runLinter"\n'
                                  b'[leanOptions]\nautoImplicit = false\n'
                                  b'[[require]]\nname = "mathlib"\n'
                                  + f'rev = "{tag}"\n'.encode()),
                "lake-manifest.json": json.dumps({"packages": packages}).encode(),
                audit.INFRA: b"-- unchanged\n"}

    def save(files, parent=None, extra_parent=None):
        for name, data in files.items():
            path = Path(name)
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        audit.git(".", "add", "-A")
        tree = audit.git(".", "write-tree").decode().strip()
        parents = []
        if parent:
            parents += ["-p", parent]
        if extra_parent:
            parents += ["-p", extra_parent]
        rev = audit.git(".", "-c", "user.name=CI", "-c", "user.email=ci@example.org",
                        "commit-tree", tree, *parents, "-m", "fixture").decode().strip()
        audit.git(".", "update-ref", "HEAD", rev)
        audit.blob.cache_clear()
        return rev

    def digest(data):
        return None if data is None else hashlib.sha256(data).hexdigest()

    def fixture(after, before, source, version=1):
        rev = save(after, source)
        row = dict(record_id=f"SA-MIGRATION-TOOLCHAIN-v{version}", audit_kind="migration",
                   migration_type="toolchain", source_commit=source, migration_commit=rev,
                   changed_files={})
        for side, direction, files in (("before", "from", before), ("after", "to", after)):
            for label, path in configs.items():
                row[f"{label}_{side}_sha256"] = digest(files[path])
            row[f"toolchain_{side}"] = files["lean-toolchain"].decode().strip()
            package = json.loads(files["lake-manifest.json"])["packages"][0]
            row[f"mathlib_{direction}_commit"] = package["rev"]
            row[f"mathlib_{direction}_input_rev"] = package["inputRev"]
        for path in (before.keys() | after.keys()) - audit.CHANGED_CONFIG:
            if before.get(path) != after.get(path):
                row["changed_files"][path] = dict(before_sha256=digest(before.get(path)),
                                                  after_sha256=digest(after.get(path)))
        return row

    def baseline_record():
        return dict(record_id=audit.BASELINE_ID, audit_kind="baseline",
                    baseline_commit=audit.COMPACT_BASELINE, archived_tag=audit.ARCHIVED_TAG,
                    archived_ledger_sha256="0" * 64, carried_records_count=1)

    def entry(anchor, *, carried=True, **extra):
        row = dict(record_id=key + "-v1", entry_id=None, supersedes=None,
                   audit_kind="infrastructure_module", module=audit.INFRA,
                   watched_files=sorted(audit.CONFIG_FILES | {audit.INFRA}),
                   audited_commit=anchor, scope="original", derived_status="fresh",
                   verdict=verdict, audited_declarations=[],
                   audited_declarations_count=0,
                   auditors={"openai": verdict, "google": verdict})
        if carried:
            row["baseline_commit"] = audit.COMPACT_BASELINE
        else:
            row.pop("supersedes")
            row.update(record_id=key + "-v2", supersedes=key + "-v1",
                       caveats=[], provenance={"author_kind": "human",
                                               "independent_of_author": True,
                                               "review_commit": anchor})
        row.update(extra)
        return row

    def replay(migration, anchor, *, carried=True, expect_error=None):
        with patch.object(audit, "COMPACT_BASELINE", first):
            text = block(baseline_record()) + block(entry(anchor, carried=carried))
            blocks = []
            rows = audit.records(text + block(migration), migration_blocks=blocks)
            migrations = audit.validate_toolchain_migrations(blocks, first)
            audit.check_current(rows, {}, migrations=migrations,
                                graph={audit.INFRA: set()}, infra_names=set())

    with tempfile.TemporaryDirectory() as folder, chdir(folder):
        audit.git(".", "init", "-q")
        before, after = snapshot(1), snapshot(2)
        first = save(before)
        good = fixture(after, before, first)
        replay(good, first)
        for label in configs:
            field = f"{label}_after_sha256"
            rejects(field, replay, dict(good, **{field: "0" * 64}), first)
        for field in ("entry_id", "supersedes"):
            rejects("invalid migration", replay, dict(good, **{field: None}), first)
        rejects("invalid migration", replay, dict(good, baseline_commit="0" * 40), first)
        rejects("migration version gap", replay, dict(good, record_id="SA-MIGRATION-TOOLCHAIN-v2"),
                first)
        for path, old, new, error in (
            ("lake-manifest.json", b"fixed", b"other", "unauthorized manifest"),
            ("lake-manifest.json", b'"rev": "fixed"', b'"rev": "x", "rev": "fixed"',
             "duplicate manifest"),
            ("lakefile.toml", b"false", b"true", "unauthorized lakefile"),
        ):
            bad = fixture(after | {path: after[path].replace(old, new)}, before, first)
            rejects(error, replay, bad, first)
        rejects("empty migration", replay, fixture(before, before, first), first)

        # Watched .lean changes require a newer post-migration audit record.
        changed = after | {"README.md": b"notes", audit.INFRA: b"-- changed\n"}
        migration = fixture(changed, before, first)
        for path in migration["changed_files"]:
            incomplete = migration["changed_files"].copy()
            del incomplete[path]
            rejects("incomplete changed_files", replay,
                    dict(migration, changed_files=incomplete), first)
        stale = f"stale audit: {key} at {audit.INFRA}"
        rejects(stale, replay, migration, first)
        successor = entry(migration["migration_commit"], carried=False)
        with patch.object(audit, "COMPACT_BASELINE", first):
            text = (block(baseline_record()) + block(entry(first))
                    + block(successor) + block(migration))
            blocks = []
            rows = audit.records(text, migration_blocks=blocks)
            migrations = audit.validate_toolchain_migrations(blocks, first)
            audit.check_current(rows, {}, migrations=migrations,
                                graph={audit.INFRA: set()}, infra_names=set())
        # Restoring the original bytes later cannot renew the old audit.
        save(after, migration["migration_commit"])
        rejects(stale, replay, migration, first)
        audit.blob.cache_clear()

        # Single-parent ancestry and out-of-order migration rejection.
        sibling = save(after, first)
        merge = save(after, first, extra_parent=sibling)
        merge_row = fixture(after, before, first)
        merge_row.update(migration_commit=merge, source_commit=first)
        rejects("expected single migration parent", replay, merge_row, first)

        save(after, first)
        second_before = after
        second_after = snapshot(3)
        m2 = fixture(second_after, second_before, first, version=2)
        with patch.object(audit, "COMPACT_BASELINE", first):
            text = block(baseline_record()) + block(entry(first))
            blocks = []
            audit.records(text + block(good) + block(m2), migration_blocks=blocks)
            rejects("out-of-order migration", audit.validate_toolchain_migrations, blocks, first)

        # Migration outside HEAD history.
        audit.git(".", "update-ref", "HEAD", first)
        rejects("migration outside HEAD history", audit.validate_toolchain_migrations, [good],
                first)


def witness_checks():
    section = "/-\n## Physical Scope\n" + "- **Point**\n" * 5 + "-/\n"
    row = dict(file="Example.lean", fqn="Example.PhysicalScope", witness_fqn="Example.good",
               witness_display="good", witness_line=8)
    with patch.object(Path, "read_text", return_value=section):
        assert docs_build.witness(row) == ("good", 8)
        rejects("missing public witness", docs_build.witness, dict(row, witness_line=None))
    with patch.object(Path, "read_text", return_value=section.replace("- **Point**", "", 1)):
        rejects("five-point", docs_build.witness, row)
    # Elaborate types without assuming any witness or introducing axioms.
    forms = [
        ("Nonempty M", True), ("∀ x : ℝ, 0 < x → Nonempty M", True),
        ("∃ x : ℝ, True ∧ Nonempty M", True), ("let x := 0; Nonempty M", True),
        ("M → True", False), ("Nonempty (Option M)", False), ("Option M", False),
        ("Nonempty M → Nonempty M", False), ("False → Nonempty M", False),
        ("∀ h : False, Nonempty M", False), ("∀ x : ℝ, x < 0 → Nonempty M", False),
        ("∀ x : ℝ, 1 < x → Nonempty M", False), ("True → Nonempty M", False),
        ("∀ x y : ℝ, x < y → Nonempty M", False), ("True ∨ Nonempty M", False),
    ]
    source = "import Chemlib.Foundations.Premises\n" + kernel.WITNESS + "\nstructure M where\n  x : Nat\n"
    for i, (form, _) in enumerate(forms):
        source += f"def fixture{i} := ({form})\n"
    source += """
run_cmd do
  let env ← getEnv
  for i in [0:FIXTURES] do
    let some info := env.find? (s!"fixture{i}").toName | throwError "missing fixture"
    let heads ← liftTermElabM <| witnessHeads info.value?.get!
    IO.println s!"result {i} {heads.contains `M}"
""".replace("FIXTURES", str(len(forms)))
    result = subprocess.run(["lean", "--stdin"], input=source, text=True, env=kernel.lean_env(),
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    actual = [s for s in result.stdout.splitlines() if s.startswith("result ")]
    assert result.returncode == 0 and actual == [
        f"result {i} {str(ok).lower()}" for i, (_, ok) in enumerate(forms)], result.stdout


def performance_checks():
    traces = ("[Elab.command] [1200.000000] namespace Example\n"
              "[Elab.command] [217265.000000] theorem example\n"
              "  [Meta.synthInstance] [999999.000000] nested trace\n")
    timing = "cumulative profiling times:\n\telaboration 2.5ms\n"
    assert perf.parse_profile(traces, timing) == (217.265, 0.0025)
    rejects("missing Lean", perf.parse_profile, "", timing)
    rejects("invalid Elab.command", perf.parse_profile, traces.replace("217265", "?"), timing)
    diff = b"Chemlib.lean\0Chemlib/Foundations/All.lean\0Chemlib/Meta/Attributes.lean\0"
    with patch.object(perf.subprocess, "check_output", return_value=diff), \
            patch.object(perf, "measure", return_value=(1, 1, 0.1)) as measure, patch("builtins.print"):
        assert perf.main(["--git-diff", "main"]) == 0
        measure.assert_called_once_with(Path("Chemlib/Meta/Attributes.lean"))
    limits = perf.budgets(Path("catalog/perf_budgets.json"))
    wall, peak = limits["max_wall_seconds"], limits["max_decl_heartbeats"]
    args = ["--files", perf.SAMPLE[0], "--fail-on-regression"]
    with patch.object(perf, "measure") as measure, patch("builtins.print"):
        for seconds, count, code in [(wall, peak, 0), (wall + 1, 1, 1), (1, peak + 1, 1)]:
            measure.return_value = seconds, count, 0.1
            assert perf.main(args) == code
        assert perf.main(args[:-1]) == 0


def kernel_checks():
    env = kernel.lean_env()
    with tempfile.TemporaryDirectory() as folder:
        env["LEAN_PATH"] = folder + os.pathsep + env["LEAN_PATH"]

        def compile_module(module, source):
            path = Path(folder) / (module.replace(".", "/") + ".lean")
            path.parent.mkdir(exist_ok=True)
            path.write_text(source)
            subprocess.run(["lean", "--root", folder, "-o", path.with_suffix(".olean"), path],
                           check=True, env=env)

        mod = "Chemlib.Probe"
        compile_module(mod, """namespace Chemlib.Probe
axiom extra : False
theorem bad : False := extra
theorem good : True := True.intro
end Chemlib.Probe
""")
        kernel.verify([(mod, mod + ".good")], env)
        rejects("forbidden axiom Chemlib.Probe.extra", kernel.verify_all_chemlib, {mod}, env)
        rejects("forbidden axiom Chemlib.Probe.extra", kernel.verify, [(mod, mod + ".bad")], env)
        rejects("unknown declaration", kernel.verify, [(mod, mod + ".missing")], env)
        rejects("wrong defining module", kernel.verify, [(mod, "True.intro")], env)
        compile_module("Chemlib.Unused", "axiom unused : True\ntheorem ok : True := trivial\n")
        rejects("forbidden axiom unused", kernel.verify_all_chemlib, {"Chemlib.Unused"}, env)
        # Keep the axiom outside Chemlib so only collectAxioms can detect it.
        compile_module("External", "axiom externalValue : Nat\n")
        for kind in ("def", "opaque"):
            module = "Chemlib.Probe" + kind.title()
            compile_module(module, f"import External\nnoncomputable {kind} bad : Nat := externalValue\n")
            rejects("bad depends on forbidden axiom externalValue", kernel.verify_all_chemlib,
                    {module}, env)


if __name__ == "__main__":
    os.chdir(repo.ROOT)
    api_compat_checks()
    architecture_checks()
    architecture_gate_checks()
    source_checks()
    canonical_id_checks()
    docs_build_parity_checks()
    strict_changed_lean_checks()
    blueprint_checks()
    lakefile_checks()
    barrel_checks()
    audit_checks()
    author_checks()
    baseline_checks()
    zh_checks()
    current_checks()
    migration_checks()
    witness_checks()
    performance_checks()
    kernel_checks()
    print("CI fault injection passed")
