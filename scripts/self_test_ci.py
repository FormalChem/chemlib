#!/usr/bin/env python3
"""Exercise CI failure paths without editing the working tree."""
import os
from pathlib import Path
import subprocess
import tempfile

import audit
import check_repo as repo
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
    for bad in ["sorry", "admit", "axiom", "unsafe", "implemented_by", "native_decide",
                "import /- comment -/ all Mathlib.Init", "import Mathlib", "@[simp, csimp]",
                '@[extern "x"]', "attribute [local csimp] foo", 's!"{by sorry}"',
                "import FormalChem.Example"]:
        rejects("forbidden", repo.source_policy, files[0], bad)


def audit_checks():
    records = audit.records("""```yaml
record_id: SA-A-v2
entry_id: A
supersedes: SA-A-v1
```
```yaml
record_id: SA-A-v1
entry_id: A
```
""")
    if records["A"]["record_id"] != "SA-A-v2":
        raise AssertionError("selected obsolete record")
    manifest = b'{"name": "FormalChem", "packages": [{"rev": "original"}]}'
    expected = audit.replay("lake-manifest.json", manifest, {}, {})
    if expected != manifest.replace(b"FormalChem", b"chemlib"):
        raise AssertionError("manifest transformation changed package metadata")
    before = b"ChemPaperLib/Example.lean (ChemPaperLib module)"
    after = audit.replay("README.md", before, {}, {})
    if after != b"Chemlib/Example.lean (ChemPaperLib module)":
        raise AssertionError("unbounded documentation rewrite")


def kernel_checks():
    env = kernel.lean_env()
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "Chemlib/Probe.lean"
        path.parent.mkdir()
        path.write_text("""namespace Chemlib.Probe
axiom extra : False
theorem bad : False := extra
theorem good : True := True.intro
end Chemlib.Probe
""")
        subprocess.run(["lean", "--root", folder, "-o", path.with_suffix(".olean"), path],
                       check=True, env=env)
        env["LEAN_PATH"] = folder + os.pathsep + env["LEAN_PATH"]
        mod = "Chemlib.Probe"
        kernel.verify([(mod, mod + ".good")], env)
        rejects("forbidden axiom Chemlib.Probe.extra", kernel.verify, [(mod, mod + ".bad")], env)
        rejects("unknown declaration", kernel.verify, [(mod, mod + ".missing")], env)
        rejects("wrong defining module", kernel.verify, [(mod, "True.intro")], env)


if __name__ == "__main__":
    os.chdir(repo.ROOT)
    source_checks()
    audit_checks()
    kernel_checks()
    print("CI fault injection passed")
