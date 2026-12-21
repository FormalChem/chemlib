#!/usr/bin/env python3
"""Check Chemlib sources, registered theorems and semantic audit anchors."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib

import yaml

import audit
from audit import lean_tokens
from kernel import artifacts, lean_env, require, verify, verify_all_chemlib

ROOT = Path(__file__).resolve().parents[1]
REGISTRY = Path("Chemlib/Megatheorems/registry.yaml")
LINT = Path("scripts/Chemlib/LintAll.lean")
IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z0-9_'!?]*(?:\.[A-Za-z_][A-Za-z0-9_'!?]*)*")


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
                heads.append((token.strip("«»"), local))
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
        if error:
            line = source.count("\n", 0, pos) + 1
            raise ValueError(f"{path}:{line}: forbidden {error}")
    require("ChemPaperLib" not in source, f"obsolete root in {path}")


def module_names(files):
    return {p.with_suffix("").as_posix().replace("/", ".") for p in files}


def lint_coverage(files, text):
    modules = module_names(files)
    actual = [line for line in text.splitlines() if line.strip()]
    expected = sorted("import " + m for m in modules)
    require(actual == expected, f"LintAll mismatch: {sorted(set(expected) ^ set(actual))} "
                                "(also check duplicates and order)")
    return len(actual)


def sources():
    quality = tomllib.loads((ROOT / "formalchem.toml").read_text())["quality"]
    require(quality["require_zero_bare_mathlib_import"] is True, "bare Mathlib imports must be disabled")
    limit = quality["hard_max_file_lines"]
    require(type(limit) is int and limit > 0, "invalid hard_max_file_lines")
    files = sorted(Path("Chemlib").rglob("*.lean"))
    count = lint_coverage(files, LINT.read_text())
    print(f"LintAll: {count}/{len(files)} modules")
    require(len(files) >= 136, "incomplete core module set")
    root = Path("Chemlib.lean")
    require(not list(lean_tokens(root.read_text())), "root facade must be empty")
    for path in [root, *files]:
        require(not path.is_symlink() and path.resolve().is_relative_to(ROOT), f"unsafe path {path}")
        source = path.read_text()
        if path != root:
            require(len(source.splitlines()) <= limit, f"{path} exceeds hard_max_file_lines ({limit})")
        source_policy(path, source)
    modules = module_names(files)
    require("Chemlib.Foundations.Premises" in modules, "missing Premises module")
    return modules


STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def nonempty(value):
    return isinstance(value, str) and bool(value.strip())


def identifier(value):
    return isinstance(value, str) and IDENTIFIER.fullmatch(value) is not None


def registry_entries(path):
    data = audit.load(path.read_bytes())
    require(data["schema_version"] == 1, "expected registry schema 1")
    standard = data.get("allowed_standard_axioms")
    require(isinstance(standard, list) and all(identifier(s) for s in standard)
            and len(standard) == len(STANDARD) and set(standard) == STANDARD,
            "incorrect standard axiom set")
    entries = data.get("megatheorems")
    require(isinstance(entries, list), "expected megatheorems list")
    seen = set()
    active = {}
    for entry in entries:
        require(isinstance(entry, dict), "invalid megatheorem entry")
        name, module = entry.get("axiom_name"), entry.get("module")
        require(identifier(name) and name.startswith("Chemlib.Megatheorems.") and name not in seen,
                "invalid or duplicate megatheorem axiom name")
        require(identifier(module) and module.startswith("Chemlib.Megatheorems."),
                "invalid megatheorem module")
        require(all(nonempty(entry.get(k)) for k in ("reference", "justification", "review_record")),
                "missing megatheorem audit details")
        status = entry.get("discharge_status")
        require(status in ("open", "in_progress", "discharged"), "invalid discharge_status")
        seen.add(name)
        if status != "discharged":
            active[name] = module
    return active


def registry(path):
    require(audit.load(path.read_bytes()) == {
        "schema_version": 1,
        "allowed_standard_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "megatheorems": []}, f"expected standard_only registry: {path}")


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
    for e in data["entries"]:
        key, path = e["id"], Path(e["path"])
        require(key and key not in entries and path not in paths and e["title"].strip(),
                f"duplicate or incomplete entry: {key}")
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
                     r"\bstanding[ -]wa[v]e\b|\bclau[d]e(?: E\.)? Shannon\b|"
                     r"\bba[t]ch[ -](?:adsorption|experiments?|mode)\b|"
                     r"\bba[t]ch (?:kinetics|reactor|interconverts|uses|with)\b|"
                     r"(?<=closed )ba[t]ch\b|(?<=constant-volume )ba[t]ch\b|"
                     r"(?<=its )ba[t]ch\b", re.I)
CREDITS = re.compile(r"`Gem[i]ni, Clau[d]e, G[P]T, Keqin Hu`")
LEAN_MARKER = re.compile(r"\b(?:stage\d+[a-z0-9_]*|KT\d+|CAT-[A-Z]+-\d+)\b")


def hygiene():
    names = audit.git(".", "ls-files", "-z", "--cached", "--others", "--exclude-standard")
    for raw in names.split(b"\0"):
        if not raw:
            continue
        path = Path(os.fsdecode(raw))
        require(not PRIVATE_NAME.fullmatch(path.name) and not path.is_symlink(),
                f"invalid public file: {path}")
        try:
            data = path.read_bytes()
        except OSError as exc:
            raise ValueError(f"cannot read public file {path}: {exc}") from exc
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
                Path("formalization.yaml"), Path("catalog/semantic_metadata.yaml"), Path("catalog/ai_index.json")}:
            text = SCIENCE.sub("", text)
        if path.parent == Path("Chemlib/Electrochemistry/TafelIdentifiability") and path.suffix == ".md":
            text = CREDITS.sub("", text)
        if path in {Path("docs/SEMANTIC_AUDIT.md"), Path("docs/zh-CN/SEMANTIC_AUDIT.md")}:
            text = re.sub(r"\b(?:clau[d]e|g[p]t|gem[i]ni)\b", "", text, flags=re.I)
        match = INTERNAL.search(text)
        if match:
            raise ValueError(f"internal reference: {path}:{text.count(chr(10), 0, match.start())+1}")
    print("Public hygiene: no internal references")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--allow-missing-audit", action="store_true")
    parser.add_argument("--pre-audit", action="store_true",
                        help="local pre-audit validation only: skip Phase II")
    parser.add_argument("--with-origin", action="store_true")
    parser.add_argument("--write-artifacts", action="store_true")
    parser.add_argument("--skip-axioms", action="store_true")
    parser.add_argument("--verify-only", action="store_true")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--profile", choices=["standard_only", "megatheorems"], default="standard_only")
    modes.add_argument("--check-statement", action="store_true")
    parser.add_argument("--registry", type=Path, default=REGISTRY)
    parser.add_argument("names", nargs="*")
    args = parser.parse_args()
    require(not (args.with_origin or args.write_artifacts) or not (args.skip_axioms or args.verify_only),
            "origin replay and artifact generation require full verification")
    os.chdir(ROOT)
    mode = "statement" if args.check_statement else args.profile
    require(args.verify_only or (mode == "standard_only" and args.registry == REGISTRY),
            "custom modes are only available through verify_axioms.sh")
    require(mode == "standard_only" or args.names, "expected a module and declarations")
    active = registry_entries(args.registry) if args.verify_only else {}
    if not args.verify_only:
        registry(REGISTRY)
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
    if not args.skip_axioms or args.verify_only:
        subprocess.run(["lake", "build", *targets], check=True)
        env = lean_env()
        if not args.verify_only:
            verify_all_chemlib(modules, env)
            artifacts(env, groups, args.write_artifacts)
            if args.write_artifacts:
                hygiene()
        verify(groups, env, mode, active)
    if not args.verify_only:
        audit.check(entries, args.allow_missing_audit, env, pre_audit=args.pre_audit, with_origin=args.with_origin)
        if not args.pre_audit and not args.allow_missing_audit:
            reviews = audit.records(Path(audit.REGISTRY).read_text(encoding="utf-8"))
            for key, meta in metadata.items():
                active_caveats(key, meta, reviews[key])


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, TypeError, yaml.YAMLError, subprocess.CalledProcessError) as exc:
        sys.exit(f"check failed: {exc}")
