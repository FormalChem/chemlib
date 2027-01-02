#!/usr/bin/env python3
"""Check Chemlib sources, registered theorems and semantic audit anchors."""
import argparse
import gzip
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib
import zlib

import yaml

import audit
import kernel
from audit import lean_tokens
from kernel import artifacts, lean_env, require, verify, verify_all_chemlib

ROOT = Path(__file__).resolve().parents[1]
LINT = Path("scripts/Chemlib/LintAll.lean")
IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z0-9_'!?]*(?:\.[A-Za-z_][A-Za-z0-9_'!?]*)*")


def canonical_id_from_path(path):
    """Return the stable catalog identifier derived from a Chemlib source path."""
    value = str(path).removeprefix("Chemlib/")
    if value.endswith(".lean"):
        value = value[:-len(".lean")]
    return value.replace("/", ".")


def attribute_list(tokens, start):
    """Read attribute heads, skipping their arguments and nested delimiters."""
    heads = []
    depth = 0
    at_head = True
    for i in range(start, len(tokens)):
        token = tokens[i]
        if depth == 0:
            if token == "]":
                return heads, i + 1
            if token == ",":
                at_head = True
                continue
            if at_head and token not in {"local", "scoped"}:
                local = i > start and tokens[i - 1] in {"local", "scoped"}
                head = token.strip("«»")
                if token == "-" and i + 1 < len(tokens):
                    head += tokens[i + 1].strip("«»")
                heads.append((head, local))
                at_head = False
        if token in {"(", "[", "@[", "{", "⟨"}:
            depth += 1
        elif token in {")", "]", "}", "⟩"}:
            depth -= 1
    return heads, len(tokens)


PRIVATE_NAME = re.compile(r"^(?:DECISIONS\.md|OPEN_QUESTIONS\.md|\.env|.*\.(?:pem|key)|.*git-credentials.*)$")
REDACTIONS = {
    "private-key": rb"-----BEGIN " rb"(?:[A-Z0-9]+ )*PRIVATE KEY-----",
    "token": rb"(?:gh[pousr]" rb"_[A-Za-z0-9]+|github" rb"_pat_[A-Za-z0-9_]+|sk" rb"-[A-Za-z0-9_-]{16,})",
    "local-path": rb"/(?:home|Users|mnt)/[A-Za-z0-9._-]+/",
    "thread-link": rb"(?:t3" rb"-thread://|mcp:" rb"launch:)",
}


def source_policy(path, source):
    bypass_patterns = [
        r"set_option\s+warningAsError\s+false",
        r"set_option\s+linter\.[\w.]+\s+false(?!\s+in)",
        r"set_option\s+linter\.style\.(?:longFile|longLine)\s+false",
        r"set_option\s+linter\.style\.longFileDefValue\s+(?:8(?:0[1-9]|[1-9]\d)|9\d{2}|[1-9]\d{3,})",
        r"set_option\s+linter\.(?:unusedVariables|deprecated|unnecessarySimpa)\s+false",
    ]
    for pattern in bypass_patterns:
        match = re.search(pattern, source)
        if match:
            line = source.count("\n", 0, match.start()) + 1
            raise ValueError(f"{path}:{line}: forbidden linter bypass")
    lexed = [(word, pos) for word, pos in lean_tokens(source) if not word.startswith("--")]
    words = [w for w, _ in lexed]
    forbidden = {"sorry", "admit", "axiom", "unsafe", "implemented_by", "native_decide",
                 "sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"}
    qualified = ""
    for i, (word, pos) in enumerate(lexed):
        if word == ".":
            continue
        name = word.strip("«»")
        # Keep individual keyword checks even inside a dotted name.
        if i >= 2 and words[i-1] == ".":
            qualified += "." + name
        else:
            qualified = name
        target = name if name in forbidden else qualified.removeprefix("_root_.")
        error = target if target in forbidden else None
        if name == "decide":
            j = i + 1
            while j + 1 < len(words) and words[j] in {"+", "-"}:
                if words[j] == "+" and words[j+1].strip("«»") == "native":
                    error = "decide +native"
                    break
                j += 2
        if word == "import" and i + 1 < len(words):
            root = words[i+1].strip("«»")
            if root == "all":
                error = "import all"
            elif root == "Mathlib" and words[i+2:i+3] != ["."]:
                error = "bare import Mathlib"
            elif root in {"FormalChem", "Papers", "Conjectures", "ComparatorChallenges", "GAC"}:
                error = "platform import"
        if word == "@[" or (word == "attribute" and words[i+1:i+2] == ["["]):
            heads, _ = attribute_list(words, i + (1 if word == "@[" else 2))
            error = next((n for n, _ in heads if n in {"csimp", "extern"}), None)
            if word == "attribute" and "Chemlib" in Path(path).parts:
                error = next((n for n, _ in heads if n in {"-instance", "-simp"}), error)
        if error:
            line = source.count("\n", 0, pos) + 1
            raise ValueError(f"{path}:{line}: forbidden {error}")
    require("ChemPaperLib" not in source, f"obsolete root in {path}")


def module_names(files):
    return {p.with_suffix("").as_posix().replace("/", ".") for p in files}


def public_imports(modules):
    return "module\n\n" + "".join(f"public import {name}\n" for name in modules)


def lint_coverage(files, text):
    modules = module_names(files)
    actual = [line for line in text.splitlines() if line.strip()]
    expected = public_imports(sorted(modules)).splitlines()
    expected = [line for line in expected if line]
    require(actual == expected, f"LintAll mismatch: {sorted(set(expected) ^ set(actual))} "
                                "(also check duplicates and order)")
    return len(modules)


def domain_dirs():
    root = Path("Chemlib")
    return sorted(p for p in root.iterdir() if p.is_dir() and any(p.rglob("*.lean")))


def barrel_modules(domain_dir):
    domain = domain_dir.name
    modules = set()
    for path in domain_dir.glob("*.lean"):
        if path.name != "All.lean":
            modules.add(f"Chemlib.{domain}.{path.stem}")
    for sub in sorted(p for p in domain_dir.iterdir() if p.is_dir()):
        if not any(sub.rglob("*.lean")):
            continue
        if (sub / "Main.lean").exists():
            modules.add(f"Chemlib.{domain}.{sub.name}.Main")
        else:
            for path in sub.rglob("*.lean"):
                rel = path.relative_to(sub).with_suffix("")
                modules.add(f"Chemlib.{domain}.{sub.name}." + ".".join(rel.parts))
    return sorted(modules)


def import_tokens(modules):
    source = public_imports(modules)
    return [word for word, _ in audit.lean_tokens(source)]


def require_import_only(path, text, expected):
    require([word for word, _ in audit.lean_tokens(text)] == import_tokens(expected),
            f"barrel must contain only imports: {path}")


def check_barrel(domain_dir):
    all_path = domain_dir / "All.lean"
    require(all_path.is_file(), f"missing barrel module: {all_path}")
    text = all_path.read_text(encoding="utf-8")
    actual = list(audit.direct_imports(text))
    expected = barrel_modules(domain_dir)
    require(actual == expected, f"barrel import mismatch: {all_path}: "
            f"{sorted(set(expected) ^ set(actual)) or 'wrong order'}")
    require_import_only(all_path, text, expected)
    return len(expected)


def check_barrels():
    dirs = domain_dirs()
    require(len(dirs) == 22, f"expected 22 domain barrels, found {len(dirs)}")
    for domain_dir in dirs:
        check_barrel(domain_dir)
    root = Path("Chemlib.lean")
    text = root.read_text(encoding="utf-8")
    actual = list(audit.direct_imports(text))
    expected = sorted({f"Chemlib.{d.name}.All" for d in dirs})
    require(actual == expected, f"root facade import mismatch: {root}: "
            f"{sorted(set(expected) ^ set(actual)) or 'wrong order'}")
    require_import_only(root, text, expected)
    print(f"Barrels: {len(dirs)} domain barrels + Chemlib.lean")


def validate_lakefile(data):
    require(isinstance(data, dict) and data.get("name") == "chemlib", "invalid lakefile name")
    require(isinstance(data.get("version"), str) and data["version"], "invalid lakefile version")
    require(data.get("lintDriver") == "batteries/runLinter", "invalid lintDriver")
    require(data.get("lintDriverArgs") == ["Chemlib.LintAll"], "invalid lintDriverArgs")
    options = data.get("leanOptions")
    require(isinstance(options, dict) and options.get("autoImplicit") is False
            and options.get("relaxedAutoImplicit") is False, "invalid leanOptions")
    requires = data.get("require")
    require(isinstance(requires, list) and any(
        isinstance(item, dict) and item.get("name") == "mathlib" for item in requires),
        "missing mathlib require")
    libs = data.get("lean_lib")
    require(isinstance(libs, list), "missing lean_lib")
    matches = [lib for lib in libs if isinstance(lib, dict) and lib.get("name") == "Chemlib"]
    require(len(matches) == 1, "expected one Chemlib lean_lib")
    lib = matches[0]
    require(lib.get("roots") == ["Chemlib"], "invalid Chemlib roots")
    require(lib.get("globs") == ["Chemlib.*"], "invalid Chemlib globs")
    expected = {
        "weak.linter.mathlibStandardSet": True,
        "weak.linter.unusedVariables.analyzeTactics": True,
        "weak.linter.style.longFile": 800,
        "weak.linter.style.longFileDefValue": 800,
    }
    opts = lib.get("leanOptions")
    require(isinstance(opts, dict), "invalid Chemlib linter options")

    def flatten(value, prefix=""):
        if not isinstance(value, dict):
            return {prefix: value}
        flat = {}
        for key, item in value.items():
            flat.update(flatten(item, f"{prefix}.{key}" if prefix else key))
        return flat

    flat = flatten(opts)
    require(set(flat) == set(expected)
            and all(type(flat[k]) is type(v) and flat[k] == v for k, v in expected.items()),
            "invalid Chemlib linter options")
    exes = data.get("lean_exe")
    require(isinstance(exes, list), "missing chemlib-cache lean_exe")
    matches = [exe for exe in exes
               if isinstance(exe, dict) and exe.get("name") == "chemlib-cache"]
    require(len(matches) == 1, "missing chemlib-cache lean_exe")
    exe = matches[0]
    require(exe.get("srcDir") == "tools/ChemlibCache" and exe.get("root") == "CacheMain",
            "invalid chemlib-cache lean_exe")
    test_exes = [e for e in exes if isinstance(e, dict) and e.get("name") in {"chemlib_test", "chemlib-test"}]
    require(test_exes, "missing chemlib test executable")
    require(data.get("testDriver") in {"chemlib_test", "chemlib-test"}, "invalid testDriver")


def check_lakefile():
    validate_lakefile(tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8")))


def sources():
    check_lakefile()
    quality = tomllib.loads((ROOT / "formalchem.toml").read_text())["quality"]
    require(quality["require_zero_bare_mathlib_import"] is True, "bare Mathlib imports must be disabled")
    limit = quality["hard_max_file_lines"]
    require(type(limit) is int and limit > 0, "invalid hard_max_file_lines")
    files = sorted(Path("Chemlib").rglob("*.lean"))
    count = lint_coverage(files, LINT.read_text())
    print(f"LintAll: {count}/{len(files)} modules")
    require(len(files) >= 136, "incomplete core module set")
    root = Path("Chemlib.lean")
    check_barrels()
    for path in [root, *files]:
        require(not path.is_symlink() and path.resolve().is_relative_to(ROOT), f"unsafe path {path}")
        source = path.read_text()
        if path != root:
            require(len(source.splitlines()) <= limit, f"{path} exceeds hard_max_file_lines ({limit})")
        source_policy(path, source)
    modules = module_names(files)
    require("Chemlib.Foundations.Premises" in modules, "missing Premises module")
    modules.add("Chemlib")
    return modules


STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def nonempty(value):
    return isinstance(value, str) and bool(value.strip())


def identifier(value):
    return isinstance(value, str) and IDENTIFIER.fullmatch(value) is not None


DEPTHS = ("L0_mathematical_foundation", "L1_constitutive",
          "L2_reduced_derivation", "L3_first_principles")


def check_semantic_metadata(entries):
    path = ROOT / "catalog/semantic_metadata.yaml"
    require(path.is_file(), f"missing {path}")
    data = audit.load(path.read_bytes())
    require(isinstance(data, dict) and type(data.get("schema_version")) is int
            and data["schema_version"] == 1, "expected semantic metadata schema 1")
    metadata = data.get("entries")
    require(isinstance(metadata, dict) and metadata.keys() == entries.keys(),
            "semantic metadata must cover exactly the proved entries")
    for key, item in metadata.items():
        require(isinstance(item, dict) and item.get("derivation_depth") in DEPTHS,
                f"invalid derivation_depth: {key}")
        require(nonempty(item.get("record_id")), f"missing record_id: {key}")
        primary = item.get("primary_theorem")
        require(nonempty(primary) and any(primary in group["declarations"]
                for group in entries[key]["verified_declarations"]), f"invalid primary_theorem: {key}")
        require(nonempty(item.get("reference")), f"missing reference: {key}")
        caveats = item.get("caveats_en")
        require(isinstance(caveats, list) and all(nonempty(c) for c in caveats),
                f"invalid caveats_en: {key}")
    return metadata


def active_caveats(key, meta, review):
    require(review.get("verdict") in audit.VERDICTS, f"invalid active verdict: {key}")
    require(meta["record_id"] == review["record_id"], f"record_id mismatch: {key}")
    caveats = review.get("caveats", []) if review["verdict"] == "verified_with_caveats" else []
    require(bool(caveats) == (review["verdict"] == "verified_with_caveats"),
            f"caveats disagree with verdict: {key}")
    require(meta["caveats_en"] == caveats, f"caveats_en mismatch: {key}")
    return caveats


def catalog():
    data = audit.load(Path("formalization.yaml").read_bytes())
    require(data["schema_version"] == 1 and data["core_library"] == "Chemlib"
            and data["toolchain"] == Path("lean-toolchain").read_text().strip(), "invalid catalog")
    entries, groups, paths = {}, [], set()
    catalog_ids = {e.get("id") for e in data["entries"] if isinstance(e, dict)}
    canonical_ids = set()
    for e in data["entries"]:
        key, path = e["id"], Path(e["path"])
        require(key and key not in entries and path not in paths and e["title"].strip(),
                f"duplicate or incomplete entry: {key}")
        canonical = e.get("canonical_id")
        expected_canonical = canonical_id_from_path(e["path"])
        require(isinstance(canonical, str) and canonical and canonical == expected_canonical,
                f"invalid canonical_id: {key}")
        require(canonical not in canonical_ids and canonical not in catalog_ids,
                f"duplicate or colliding canonical_id: {canonical}")
        canonical_ids.add(canonical)
        require(e["kind"] == "core_library" and e["status"] == "proved"
                and e["axioms"] == "standard_only", f"invalid entry: {key}")
        require(e["domain"] in data["domains"] and path.parts[:2] == ("Chemlib", e["domain"])
                and path.exists() and ".." not in path.parts, f"invalid path: {key}")
        entries[key] = e
        paths.add(path)
        require(e["verified_declarations"], f"empty entry: {key}")
        for group in e["verified_declarations"]:
            mod = group["module"]
            file = Path(mod.replace(".", "/") + ".lean")
            require(IDENTIFIER.fullmatch(mod) and file.is_file()
                    and (file == path or file.is_relative_to(path)), f"invalid module: {mod}")
            require(group["declarations"], f"empty declaration list: {key}")
            for n in group["declarations"]:
                require(IDENTIFIER.fullmatch(n) and n.startswith("Chemlib."), f"invalid name: {n}")
                groups.append((mod, n))
    require(len(entries) >= 126 and len({n for _, n in groups}) == len(groups),
            "incomplete catalog or duplicate theorem")
    print(f"Catalog: {len(entries)} proved entries, {len(groups)} registered theorems")
    return entries, groups


# Preserve scientific terminology and the original suite's contributor credits.
INTERNAL = re.compile(
    r"/(?:mnt|home|Users)/|\.(?:t3|formalchem-meta)\b|plan\s+b\+|"
    r"\b(?:mile[s]tone|m[89]|wa[v]e|pil[l]ar|ba[t]ch|tier[-]0|sub[a]gent|"
    r"orches[t]rator|clau[d]e|g[p]t|gem[i]ni)\b", re.I)
SCIENCE = re.compile(r"\bwa[v]e[ -](?:vector|functions?|packets?|equations?|numbers?)\b|"
                     r"\b(?:standing|rotating)[ -]wa[v]e\b|\bclau[d]e(?: E\.)? Shannon\b|"
                     r"\bba[t]ch[ -](?:adsorption|experiments?|mode)\b|"
                     r"\bba[t]ch (?:balances|kinetics|reactor|interconverts|uses|with)\b|"
                     r"(?<=closed )ba[t]ch\b|(?<=constant-volume )ba[t]ch\b|"
                     r"(?<=its )ba[t]ch\b", re.I)
CREDITS = re.compile(r"`Gem[i]ni, Clau[d]e, G[P]T, Keqin Hu`")
LEAN_MARKER = re.compile(r"\b(?:stage\d+[a-z0-9_]*|KT\d+|CAT-[A-Z]+-\d+)\b")


def public_bytes(path):
    try:
        data = path.read_bytes()
        if path.suffix.lower() == ".gz":
            require(data.startswith(b"\x1f\x8b"), f"invalid gzip: {path}")
            data = gzip.decompress(data)
        return data
    except (OSError, EOFError, zlib.error) as exc:
        raise ValueError(f"cannot read public file {path}: {exc}") from exc


def check_type_index():
    path = Path("catalog/type_index.json.gz")
    require(public_bytes(path) == kernel.type_index_bytes(), f"stale artifact: {path}")
    print("Type index: matches live kernel declarations")


def hygiene():
    names = audit.git(".", "ls-files", "-z", "--cached", "--others", "--exclude-standard")
    for raw in names.split(b"\0"):
        if not raw:
            continue
        path = Path(os.fsdecode(raw))
        require(not PRIVATE_NAME.fullmatch(path.name) and not path.is_symlink(),
                f"invalid public file: {path}")
        data = public_bytes(path)
        for rule, pattern in REDACTIONS.items():
            require(not re.search(pattern, data), f"{rule}: {path}")
        try:
            text = data.decode("utf-8")
        except UnicodeDecodeError as exc:
            raise ValueError(f"invalid UTF-8 in {path} at byte {exc.start}") from exc
        if path.suffix == ".lean":
            marker = LEAN_MARKER.search(text)
            if marker:
                line = text.count("\n", 0, marker.start()) + 1
                raise ValueError(f"internal reference: {path}:{line}: {marker[0]}")
        if path.suffix == ".lean" or path in {
                Path("formalization.yaml"), Path("catalog/semantic_metadata.yaml"),
                Path("catalog/ai_index.json"), Path("docs/API_MAP.md"), Path("docs/zh-CN/API_MAP.md")}:
            text = SCIENCE.sub("", text)
        if path.parent == Path("docs/audit_archive"):
            continue
        if path.parent == Path("Chemlib/Electrochemistry/TafelIdentifiability") and path.suffix == ".md":
            text = CREDITS.sub("", text)
        if path in {Path("docs/SEMANTIC_AUDIT.md"), Path("docs/zh-CN/SEMANTIC_AUDIT.md")}:
            text = re.sub(r"\b(?:clau[d]e|g[p]t|gem[i]ni)\b", "", text, flags=re.I)
        match = INTERNAL.search(text)
        if match:
            raise ValueError(f"internal reference: {path}:{text.count(chr(10), 0, match.start())+1}")
    print("Public hygiene: no internal references")


def check_formalization_toolchain(formalization_text, toolchain_text):
    data = audit.load(formalization_text.encode("utf-8"))
    toolchain = toolchain_text.strip()
    expected = toolchain.removeprefix("leanprover/lean4:v")
    require(re.fullmatch(r"\d+\.\d+\.\d+", expected or "") is not None,
            "invalid root Lean toolchain")
    require(data.get("lean_version") == expected,
            "formalization.yaml lean_version differs from lean-toolchain")


def check_version_parity():
    lake = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    version = lake.get("version")
    require(isinstance(version, str) and re.fullmatch(r"\d+\.\d+\.\d+", version), "invalid version")
    check_formalization_toolchain((ROOT / "formalization.yaml").read_text(encoding="utf-8"),
                                  (ROOT / "lean-toolchain").read_text(encoding="utf-8"))
    for rel in ("CITATION.cff", "README.md", "README.zh-CN.md", "CHANGELOG.md"):
        text = (ROOT / rel).read_text(encoding="utf-8")
        if rel == "CITATION.cff":
            match = re.search(r"^version:\s*[\"]?([0-9.]+)", text, re.M)
        elif rel == "CHANGELOG.md":
            match = re.search(r"^## \[([0-9.]+)\]", text, re.M)
        else:
            match = re.search(r"v([0-9]+\.[0-9]+\.[0-9]+)", text)
        require(match and match.group(1) == version, f"version parity mismatch: {rel}")


def check_docs_build_parity():
    """Keep the isolated doc-gen4 project aligned with the root toolchain."""
    root_toolchain = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    docs_root = ROOT / "docs/build"
    docs_toolchain = (docs_root / "lean-toolchain").read_text(encoding="utf-8").strip()
    require(docs_toolchain == root_toolchain,
            "docs/build/lean-toolchain differs from root lean-toolchain")
    match = re.fullmatch(r"leanprover/lean4:(v[0-9][\w.+-]*)", root_toolchain)
    require(match is not None, f"invalid root Lean toolchain: {root_toolchain!r}")
    docs_lake = tomllib.loads((docs_root / "lakefile.toml").read_text(encoding="utf-8"))
    docgen = [item for item in docs_lake.get("require", [])
              if isinstance(item, dict) and item.get("name") == "doc-gen4"]
    require(len(docgen) == 1 and docgen[0].get("rev") == match[1],
            "docs/build/lakefile.toml doc-gen4 revision differs from Lean toolchain tag")

    def package_revision(path, name):
        data = json.loads(path.read_text(encoding="utf-8"))
        packages = data.get("packages")
        matches = [item for item in packages or []
                   if isinstance(item, dict) and item.get("name") == name]
        require(len(matches) == 1 and isinstance(matches[0].get("rev"), str),
                f"missing unique {name} package in {path.relative_to(ROOT)}")
        return matches[0]["rev"]

    root_rev = package_revision(ROOT / "lake-manifest.json", "mathlib")
    docs_rev = package_revision(docs_root / "lake-manifest.json", "mathlib")
    require(docs_rev == root_rev,
            "docs/build/lake-manifest.json mathlib revision differs from root lake-manifest.json")
    print("Docs/build parity: toolchain, doc-gen4, and mathlib match")


def strict_changed_lean_check(base_ref=None):
    # CI supplies the event base so earlier commits in a multi-commit push are checked too.
    if not base_ref:
        base_ref = "HEAD^"
        try:
            subprocess.check_output(["git", "rev-parse", "--verify", base_ref],
                                    cwd=ROOT, stderr=subprocess.DEVNULL)
        except subprocess.CalledProcessError:
            return
    changed = subprocess.check_output(
        ["git", "diff", "--name-only", "-z", "--diff-filter=ACMR", "--end-of-options",
         base_ref, "HEAD", "--", "*.lean"], cwd=ROOT, text=True).split("\0")
    existing = [rel for rel in changed if (ROOT / rel).is_file()]
    if any(rel.startswith("ChemlibTest/") for rel in existing):
        subprocess.run(["lake", "build", "ChemlibTest"], cwd=ROOT, check=True)
    for rel in existing:
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", rel], cwd=ROOT, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base-ref", help="compare changed Lean files against this Git ref")
    parser.add_argument("--allow-missing-audit", action="store_true")
    parser.add_argument("--pre-audit", action="store_true",
                        help="local pre-audit validation only: skip Phase II")
    parser.add_argument("--write-artifacts", action="store_true")
    parser.add_argument("--skip-axioms", action="store_true")
    parser.add_argument("--verify-only", action="store_true")
    parser.add_argument("--skip-build", action="store_true",
                        help="skip Lean build and kernel verification")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--check-statement", action="store_true")
    parser.add_argument("names", nargs="*")
    args = parser.parse_args()
    require(not args.write_artifacts or not (args.skip_axioms or args.verify_only),
            "artifact generation requires full verification")
    os.chdir(ROOT)
    check_version_parity()
    check_docs_build_parity()
    mode = "statement" if args.check_statement else "standard_only"
    require(mode == "standard_only" or args.names, "expected a module and declarations")
    if args.names:
        require(args.verify_only and len(args.names) >= 2 and all(
            IDENTIFIER.fullmatch(n) and n.startswith("Chemlib.") for n in args.names),
            "expected Chemlib module and declarations")
        module, *names = args.names
        groups = [(module, n) for n in names]
        targets = ["+" + module]
    else:
        entries, groups = catalog()
        targets = ["Chemlib"]
    if not args.verify_only:
        metadata = check_semantic_metadata(entries)
        modules = sources()
        hygiene()
    env = None
    if not args.skip_build and (not args.skip_axioms or args.verify_only):
        subprocess.run(["lake", "build", *targets], check=True)
        strict_changed_lean_check(args.base_ref)
        env = lean_env()
        if not args.verify_only:
            verify_all_chemlib(modules, env)
            check_type_index()
            artifacts(env, write=args.write_artifacts)
            if args.write_artifacts:
                hygiene()
        verify(groups, env, mode)
    if not args.verify_only:
        audit.check(entries, args.allow_missing_audit, env, pre_audit=args.pre_audit)
        if not args.pre_audit and not args.allow_missing_audit:
            reviews = audit.records(audit.load_ledger_text(ROOT))
            for key, meta in metadata.items():
                active_caveats(key, meta, reviews[key])


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, TypeError, yaml.YAMLError, subprocess.CalledProcessError) as exc:
        sys.exit(f"check failed: {exc}")
