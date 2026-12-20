#!/usr/bin/env python3
"""Exercise CI failure paths without editing the working tree."""
from contextlib import chdir
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
from unittest.mock import patch

import yaml

import audit
import check_repo as repo
import docs_build
import kernel


def rejects(message, fn, *args):
    try:
        fn(*args)
    except ValueError as exc:
        if message not in str(exc):
            raise
        return
    raise AssertionError(f"accepted bad input, expected {message}")


def source_checks():
    files = [Path("Chemlib/A.lean"), Path("Chemlib/B.lean")]
    text = "import Chemlib.A\nimport Chemlib.B\n"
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


    with patch.object(repo.tomllib, "loads", return_value={"quality": {
            "require_zero_bare_mathlib_import": True, "hard_max_file_lines": 1}}):
        rejects("exceeds hard_max_file_lines", repo.sources)


def audit_checks():
    review = dict(record_id="SA-A-v1", verdict="verified_with_caveats", caveats=["scope"])
    meta = dict(record_id=review["record_id"], caveats_en=["scope"])
    rejects("caveats_en mismatch", repo.active_caveats, "A", dict(meta, caveats_en=[]), review)
    rejects("record_id mismatch", repo.active_caveats, "A", dict(meta, record_id="SA-A-v2"), review)

    text = """```yaml
record_id: SA-A-v2
entry_id: A
supersedes: SA-A-v1
```
```yaml
record_id: SA-A-v1
entry_id: A
supersedes: null
```
"""
    records = audit.records(text)
    if records["A"]["record_id"] != "SA-A-v2":
        raise AssertionError("selected obsolete record")
    rejects("invalid supersedes", audit.records, text.replace("supersedes: SA-A-v1", "supersedes: SA-B-v1"))
    rejects("invalid supersedes", audit.records, text.replace("supersedes: null", ""))
    rejects("version gap", audit.records, text.replace("SA-A-v2", "SA-A-v3"))
    rejects("record_id does not match entry_id", audit.records, text +
            "```yaml\nrecord_id: SA-B-v1\nentry_id: A\nsupersedes: null\n```\n")
    rejects("duplicate record", audit.records, text * 2)
    infra = text.replace("SA-A", "SA-INFRA-Premises")
    rejects("reserved record_id", audit.records, infra.replace("entry_id: A", "entry_id: INFRA-Premises"))
    rejects("record_id does not match entry_id", audit.records, text.replace("entry_id: A", "entry_id: null"))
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
    paths = {a, b, c, "lake-manifest.json", "lean-toolchain", "lakefile.toml"}
    audit.check_watch_set(a, paths, graph)
    for missing in (c, "lakefile.toml"):
        rejects(missing, audit.check_watch_set, a, paths - {missing}, graph)
    config_checks()
    active_checks()
    migration_checks()
    manifest = b'{"name": "FormalChem", "packages": [{"rev": "original"}]}'
    expected = audit.replay("lake-manifest.json", manifest, {}, {})
    if expected != manifest.replace(b"FormalChem", b"chemlib"):
        raise AssertionError("manifest transformation changed package metadata")
    before = b"ChemPaperLib/Example.lean (ChemPaperLib module)"
    after = audit.replay("README.md", before, {}, {})
    if after != b"Chemlib/Example.lean (ChemPaperLib module)":
        raise AssertionError("unbounded documentation rewrite")


LAKEFILE = b"""version = "0.5.0"
lintDriver = "driver"
allowNonModules = true
[leanOptions]
autoImplicit = false
[[require]]
rev = "v1"
[[lean_lib]]
leanOptions = { weak.linter.style.longFile = 1500 }
"""
UPDATED_LAKEFILE = LAKEFILE.replace(b"0.5.0", b"0.7.0")


def config_checks():
    path = "lakefile.toml"
    assert audit.config_equiv(path, LAKEFILE, UPDATED_LAKEFILE)
    for old, new in (
        (b"autoImplicit = false", b"autoImplicit = true"),
        (b'rev = "v1"', b'rev = "v2"'),
        (b'"driver"', b'"other"'),
        (b"allowNonModules = true", b"allowNonModules = 1"),
        (b"1500", b"1500.0"),
        (b'version = "0.5.0"', b''),
        (b'"0.5.0"', b'7'),
        (b'"0.5.0"', b'{ major = 7 }'),
        (b'"0.5.0"', b'"\xff"'),
        (b'"0.5.0"', b'"'),
        (b'lintDriver = "driver"', b''),
    ):
        changed = LAKEFILE.replace(old, new)
        assert not audit.config_equiv(path, LAKEFILE, changed), (old, new)
        assert not audit.config_equiv(path, changed, LAKEFILE), (old, new)
    for other in ("lean-toolchain", "Chemlib/A.lean"):
        assert not audit.config_equiv(other, LAKEFILE, UPDATED_LAKEFILE)


def active_checks():
    key, first = "SA-INFRA-Premises", "a" * 40
    verdict = "verified_faithful"
    votes = {"gpt_6_2_astra": verdict, "claude_opus_5_5": verdict}
    module, dep, indirect = audit.INFRA, "Chemlib/B.lean", "Chemlib/C.lean"
    graph = {module: {dep}, dep: {indirect}, indirect: set()}
    paths = audit.required_files(module, graph)
    row = dict(record_id=key + "-v1", entry_id=None, audit_kind="infrastructure_module",
               module=module, audited_commit=first, verdict=verdict, auditors=votes,
               audited_declarations=[], audited_declarations_count=0, scope="original",
               derived_status="fresh", origin_repo="FormalChem/FormalChem",
               origin_record_id=key + "-v2", origin_commit=audit.ORIGIN,
               watched_files=sorted(paths - {"lakefile.toml"}), supersedes=None)
    origin = dict(row, record_id=row["origin_record_id"], module=module.replace("Chemlib", "ChemPaperLib"))
    expected = {key: (origin, set(row["watched_files"]), set())}
    successor = dict(row, record_id=key + "-v2", supersedes=row["record_id"], audited_commit="b" * 40,
                     watched_files=sorted(paths))

    def read_history(original):
        text = "".join(f"```yaml\n{yaml.safe_dump(r)}```\n" for r in (successor, original))
        return audit.records(text, expected=expected, first=first)

    read_history(row)
    for field in ("scope", "derived_status"):
        rejects("origin mismatch", read_history, dict(row, **{field: "changed"}))
    with patch.object(audit, "import_graph", return_value=graph):
        for missing in ("lakefile.toml", indirect):
            bad = dict(row, watched_files=sorted(paths - {missing}))
            rejects(missing, audit.check_current, {key: bad}, {}, expected, first)
        for other in ("gpt_6_3_astra", "openai_2", "codex_1", "unknown_3"):
            bad = dict(successor, auditors={"gpt_6_2_astra": verdict, other: verdict})
            message = "unknown auditor" if other == "unknown_3" else "distinct auditor families"
            rejects(message, audit.check_current, {key: bad}, {}, expected, first)
        bad_first = dict(row, watched_files=sorted(paths),
                         auditors={"gpt_6_2_astra": verdict, "gpt_6_3_astra": verdict})
        rejects("distinct auditor families", audit.check_current, {key: bad_first}, {}, expected, first)

    def check_config(head, local):
        def read_blob(repo, rev, path):
            if path != "lakefile.toml":
                return b""
            return {successor["audited_commit"]: LAKEFILE, "HEAD": head}[rev]

        def read_local(path):
            return local if path == Path("lakefile.toml") else b""

        with (patch.object(audit, "import_graph", return_value=graph),
              patch.object(audit, "git", return_value=b""),
              patch.object(audit, "blob", read_blob),
              patch.object(Path, "read_bytes", read_local)):
            audit.check_current({key: successor}, {}, expected, first)

    check_config(UPDATED_LAKEFILE, UPDATED_LAKEFILE)
    rejects("stale audit", check_config, UPDATED_LAKEFILE, LAKEFILE)
    for changed in (UPDATED_LAKEFILE.replace(b"false", b"true"),
                    UPDATED_LAKEFILE.replace(b"true", b"1")):
        rejects("stale audit", check_config, changed, changed)

    assert list(audit.internal_imports("import Chemlib.A Chemlib.B\n")) == [
        "Chemlib/A.lean", "Chemlib/B.lean"]
    assert list(audit.internal_imports("import Chemlib.A\n\nnamespace Chemlib.B\n")) == [
        "Chemlib/A.lean"]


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
                "lakefile.toml": LAKEFILE.replace(b'rev = "v1"', f'name = "mathlib"\nrev = "{tag}"'.encode()),
                "lake-manifest.json": json.dumps({"packages": packages}).encode(),
                audit.INFRA: b"-- unchanged\n"}

    def save(files, parent=None):
        for name, data in files.items():
            path = Path(name)
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        audit.git(".", "add", "-A")
        tree = audit.git(".", "write-tree").decode().strip()
        parents = ["-p", parent] if parent else []
        rev = audit.git(".", "-c", "user.name=CI", "-c", "user.email=ci@example.org",
                        "commit-tree", tree, *parents, "-m", "fixture").decode().strip()
        audit.git(".", "update-ref", "HEAD", rev)
        audit.blob.cache_clear()
        return rev

    def digest(data):
        return None if data is None else hashlib.sha256(data).hexdigest()

    def fixture(after):
        rev = save(after, first)
        row = dict(record_id="SA-MIGRATION-TOOLCHAIN-v1", audit_kind="migration",
                   migration_type="toolchain", source_commit=first, migration_commit=rev,
                   changed_files={})
        for side, direction, files in (("before", "from", before), ("after", "to", after)):
            for label, path in configs.items():
                row[f"{label}_{side}_sha256"] = digest(files[path])
            row[f"toolchain_{side}"] = files["lean-toolchain"].decode().strip()
            package = json.loads(files["lake-manifest.json"])["packages"][0]
            row[f"mathlib_{direction}_commit"] = package["rev"]
            row[f"mathlib_{direction}_input_rev"] = package["inputRev"]
        for path in (before.keys() | after.keys()) - audit.CURRENT_CONFIG:
            if before.get(path) != after.get(path):
                row["changed_files"][path] = dict(before_sha256=digest(before.get(path)),
                                                  after_sha256=digest(after.get(path)))
        return row

    def replay(migration, anchor):
        entry = dict(record_id=key + "-v1", entry_id=None, supersedes=None,
                     audit_kind="infrastructure_module", module=audit.INFRA,
                     watched_files=sorted(audit.CURRENT_CONFIG | {audit.INFRA}),
                     audited_commit=anchor, verdict=verdict, audited_declarations=[],
                     audited_declarations_count=0, auditors={"openai": verdict, "google": verdict})
        text = "".join(f"```yaml\n{yaml.safe_dump(r)}```\n" for r in (entry, migration))
        blocks = []
        rows = audit.records(text, migration_blocks=blocks)
        migrations = audit.validate_toolchain_migrations(blocks, first)
        audit.check_current(rows, {}, {key: (None, None, set())}, first, migrations)

    with tempfile.TemporaryDirectory() as folder, chdir(folder):
        audit.git(".", "init", "-q")
        before, after = snapshot(1), snapshot(2)
        first = save(before)
        good = fixture(after)
        replay(good, first)
        for label in configs:
            field = f"{label}_after_sha256"
            rejects(field, replay, dict(good, **{field: "0" * 64}), first)
        for field in ("entry_id", "supersedes"):
            rejects("invalid migration", replay, dict(good, **{field: None}), first)
        rejects("migration version gap", replay, dict(good, record_id="SA-MIGRATION-TOOLCHAIN-v2"), first)
        for path, old, new, error in (
            ("lake-manifest.json", b"fixed", b"other", "unauthorized manifest"),
            ("lake-manifest.json", b'"rev": "fixed"', b'"rev": "x", "rev": "fixed"', "duplicate manifest"),
            ("lakefile.toml", b"false", b"true", "unauthorized lakefile"),
        ):
            bad = fixture(after | {path: after[path].replace(old, new)})
            rejects(error, replay, bad, first)
        rejects("empty migration", replay, fixture(before), first)

        changed = after | {"README.md": b"notes", audit.INFRA: b"-- changed\n"}
        migration = fixture(changed)
        for path in migration["changed_files"]:
            incomplete = migration["changed_files"].copy()
            del incomplete[path]
            rejects("incomplete changed_files", replay, dict(migration, changed_files=incomplete), first)
        stale = f"stale audit: {key} at {audit.INFRA}"
        rejects(stale, replay, migration, first)
        replay(migration, migration["migration_commit"])
        # Restoring the original bytes later cannot renew the old audit.
        save(after, migration["migration_commit"])
        rejects(stale, replay, migration, first)
        audit.blob.cache_clear()


def witness_checks():
    section = "/-\n## ModelAssumptions\n" + "- **Point**\n" * 5 + "-/\n"
    row = dict(file="Example.lean", name="ModelAssumptions", fqn="Example.ModelAssumptions")
    fallback = "theorem alternate : Nonempty ModelAssumptions := by trivial\n"
    with patch.object(Path, "read_text", return_value=section + fallback):
        docs_build.witness(row)
        with patch.dict(docs_build.PREFERRED_WITNESSES, {row["fqn"]: "strong"}):
            rejects("strong", docs_build.witness, row)
    for result in ("ModelAssumptions → True", "Nonempty (Option ModelAssumptions)",
                   "Nonempty ModelAssumptions → Nonempty ModelAssumptions",
                   "False → Nonempty ModelAssumptions",
                   "∀ h : False, Nonempty ModelAssumptions",
                   "∀ h : Nonempty ModelAssumptions, Nonempty ModelAssumptions"):
        decl = f"theorem strong : {result} := by trivial\n"
        with patch.object(Path, "read_text", return_value=section + decl):
            rejects("missing public witness", docs_build.witness, row)
        with patch.object(Path, "read_text", return_value=section + decl + fallback), \
                patch.dict(docs_build.PREFERRED_WITNESSES, {row["fqn"]: "strong"}):
            rejects("strong", docs_build.witness, row)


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
            rejects("bad depends on forbidden axiom externalValue", kernel.verify_all_chemlib, {module}, env)


if __name__ == "__main__":
    os.chdir(repo.ROOT)
    source_checks()
    audit_checks()
    witness_checks()
    kernel_checks()
    print("CI fault injection passed")
