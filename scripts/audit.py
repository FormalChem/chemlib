"""Check the immutable migration against Git blobs and replay active audit records."""
from collections import Counter
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

import yaml

from kernel import premises, require

BASE = "2bba3ddb9f57c41160c17241b1bb4ba2137c9399"
ORIGIN = "a6f0e4470e54b9083764becb2a1c4a9040cddfb7"
REGISTRY = "docs/SEMANTIC_AUDIT.md"
INFRA = "Chemlib/Foundations/Premises.lean"
CONFIG = {"lake-manifest.json", "lean-toolchain"}
MAPS = ("catalog/v05_module_map.json", "catalog/v05_fqn_map.json")
VERDICTS = {"verified_faithful", "verified_with_caveats"}


class UniqueLoader(getattr(yaml, "CSafeLoader", yaml.SafeLoader)):
    def construct_mapping(self, node, deep=False):
        mapping = super().construct_mapping(node, deep)
        require(len(mapping) == len(node.value), "duplicate YAML key")
        return mapping


def load(data):
    return yaml.load(data, Loader=UniqueLoader)


def git(repo, *args):
    return subprocess.check_output(["git", "-C", repo, *args])


@lru_cache(None)
def blob(repo, rev, path):
    return git(repo, "cat-file", "blob", f"{rev}:{path}")


def records(text):
    """Select a single head per entry, independently of block order."""
    latest, seen = {}, set()
    for block in re.findall(r"^```ya?ml[ \t]*\n(.*?)^```[ \t]*$", text, re.M | re.S):
        row = load(block)
        rid = row["record_id"]
        version = re.fullmatch(r"(SA-.+)-v([1-9]\d*)", rid)
        require(version and rid not in seen, f"invalid or duplicate record {rid}")
        seen.add(rid)
        key = row["entry_id"] or version[1]
        previous = latest.get(key)
        index = int(version[2])
        require(not previous or index != previous[0], f"ambiguous version {rid}")
        if not previous or index > previous[0]:
            latest[key] = (index, row)
    return {k: row for k, (_, row) in latest.items()}


def read_maps(repo):
    table, fqns = (json.loads(Path(p).read_bytes()) for p in MAPS)
    require(table["schema_version"] == 2 and table["generated_from_commit"] == BASE
            and table["compat_tag"] == "v0.4.0"
            and table["compat_commit"] == "5909cfa1a940b5944c52801f36e5186652f9ab70"
            and table["repos"] == {"chemlib": "https://github.com/FormalChem/chemlib",
                                    "formalchem": "https://github.com/FormalChem/FormalChem"},
            "invalid migration metadata")
    paths = git(repo, "ls-tree", "-r", "--name-only", BASE, "ChemPaperLib").decode().splitlines()
    modules = table["modules"]
    require(set(modules) == {p for p in paths if p.count("/") > 1 and p.endswith(".lean")}
            and Counter(t["repo"] for t in modules.values()) == {"chemlib": 136, "formalchem": 385},
            "incomplete module map")
    require(set(table["non_lean_files"]) == {p for p in paths if not p.endswith(".lean")}
            and set(table["directories"]) == {"ChemPaperLib/Electrochemistry/TafelIdentifiability"},
            "incomplete suite map")
    by_name, target = {}, {p: p for p in CONFIG}
    for path, row in (modules | table["directories"] | table["non_lean_files"]).items():
        root = {"chemlib": "Chemlib", "formalchem": "FormalChem"}[row["repo"]]
        dest = root + path[len("ChemPaperLib"):]
        require(dest == row["new_path"], f"bad destination: {path}")
        if path in modules:
            old = path[:-5].replace("/", ".")
            require(row["old_module"] == old and row["new_module"] == dest[:-5].replace("/", "."),
                    f"bad module: {path}")
            by_name[old] = row
        else:
            require(root == "Chemlib", f"bad suite owner: {path}")
        if root == "Chemlib":
            target[path] = dest

    # Load core modules first in LintAll order, then the platform in sorted order.
    # Lean attributes some generated equation lemmas to their first importer.
    require(Counter(r["target_repo"] for r in fqns.values()) == {"chemlib": 9578, "formalchem": 30904}
            and {r["old_module"] for r in fqns.values()} == set(by_name),
            "incomplete FQN map")
    for name, row in fqns.items():
        owner = by_name[row["old_module"]]
        root = owner["new_module"].split(".")[0]
        require(name.startswith("ChemPaperLib.") and row["new_fqn"] == root + name[len("ChemPaperLib"):]
                and row["target_repo"] == owner["repo"] and row["new_module"] == owner["new_module"],
                f"bad FQN mapping: {name}")
    return target, by_name, fqns


def replay(path, data, modules, fqns):
    if path == "lake-manifest.json":
        expected = b'"name": "FormalChem"'
        require(json.loads(data)["name"] == "FormalChem" and data.count(expected) == 1,
                "unexpected source manifest")
        return data.replace(expected, b'"name": "chemlib"')
    if path == "lean-toolchain":
        return data

    # Core imports are closed. Relative identifiers stay in the same root.
    def rewrite(match):
        word = match[0]
        if word in modules:
            require(modules[word]["repo"] == "chemlib", f"platform dependency: {word}")
            return modules[word]["new_module"]
        prefix = word
        while "." in prefix:
            if prefix in fqns:
                row = fqns[prefix]
                require(row["target_repo"] == "chemlib", f"platform dependency: {prefix}")
                return row["new_fqn"] + word[len(prefix):]
            prefix = prefix.rsplit(".", 1)[0]
        # Namespace/open/end, paths, and the registry's example names.
        return "Chemlib" + word[len("ChemPaperLib"):]

    return re.sub(r"\bChemPaperLib(?:(?:\.[\w'!?]+)+|(?=/))", rewrite, data.decode()).encode()


def declarations(row):
    names = row["audited_declarations"]
    require(len(set(names)) == len(names) == row["audited_declarations_count"], row["record_id"])
    return set(names)


def catalog_names(entries):
    return {key: {n for g in e["verified_declarations"] for n in g["declarations"]}
            for key, e in entries.items()}


def check_snapshot(repo, read, entries, env):
    """Phase I reads only the original audited blobs and the migration snapshot."""
    target, modules, fqns = read_maps(repo)
    old = records(blob(repo, BASE, REGISTRY).decode())
    inventory = catalog_names(entries)
    selected = {key: old[key] for key in [*entries, "SA-INFRA-Premises"]}
    require(len(entries) == 126 and Counter(r["verdict"] for r in selected.values()) ==
            {"verified_faithful": 70, "verified_with_caveats": 57}, "invalid origin coverage")
    expected = {}
    nonprefix = Counter()
    for key, row in selected.items():
        require(row["audited_commit"] == ORIGIN, f"unexpected origin for {key}")
        mapped = {fqns[n]["new_fqn"] for n in declarations(row)}
        if key in entries:
            for group in entries[key]["verified_declarations"]:
                mod = group["module"]
                for name in group["declarations"]:
                    old_name = "ChemPaperLib" + name[len("Chemlib"):]
                    require(fqns[old_name]["new_module"] == mod, f"wrong owner for {name}")
                    if not name.startswith(mod + "."):
                        nonprefix[mod] += 1
            require(mapped == inventory[key] and target[row["module"]] == entries[key]["path"],
                    f"catalog migration mismatch: {key}")
        expected[key] = (row, {target[p] for p in row["watched_files"]}, mapped)
    require(sum(nonprefix.values()) == 43 and len(nonprefix) == 8, "non-prefix FQN mismatch")
    watched = set().union(*(v[1] for v in expected.values()))
    for path, dest in target.items():
        if path.endswith("/TafelIdentifiability"):
            continue
        original = blob(repo, ORIGIN, path)
        require(original == blob(repo, BASE, path), f"source changed after audit: {path}")
        require(replay(path, original, modules, fqns) == read(dest), f"stale migration: {dest}")
    require(len(watched) == 140, "incomplete origin watch set")
    print("Phase I: 136 Lean modules, 5 suite files, toolchain and C-1 manifest match")
    if env is not None:
        before = selected["SA-INFRA-Premises"]
        premises(blob(repo, BASE, before["module"]), read(INFRA),
                 before["audited_declarations"], fqns, env)
    return expected


def check_current(rows, entries, expected, first):
    """Phase II compares both HEAD and local edits with each active audit anchor."""
    names = catalog_names(entries)
    names["SA-INFRA-Premises"] = expected["SA-INFRA-Premises"][2]
    require(set(rows) == set(names), "incomplete audit coverage")
    for key, row in rows.items():
        rev = row["audited_commit"]
        require(re.fullmatch("[a-f0-9]{40}", rev), f"invalid commit: {key}")
        require(row["verdict"] in VERDICTS and declarations(row) == names[key],
                f"verdict or declaration mismatch: {key}")
        votes = list(row["auditors"].values())
        require(len(votes) == 2 and set(votes) <= VERDICTS and row["verdict"] == (
            "verified_with_caveats" if "verified_with_caveats" in votes else "verified_faithful"),
                f"invalid joint verdict: {key}")
        infra = key == "SA-INFRA-Premises"
        module = INFRA if infra else entries[key]["path"]
        kind = "infrastructure_module" if infra else "catalog_entry"
        require(row["module"] == module and row["audit_kind"] == kind, f"wrong target: {key}")
        paths = set(row["watched_files"])
        require(paths and len(paths) == len(row["watched_files"]), f"invalid watch set: {key}")
        if rev == first:
            origin, watched, mapped = expected[key]
            require(row["origin_repo"] == "FormalChem/FormalChem"
                    and row["origin_record_id"] == origin["record_id"]
                    and row["origin_commit"] == ORIGIN and row["verdict"] == origin["verdict"]
                    and sorted(votes) == sorted(origin["auditors"].values())
                    and names[key] == mapped and paths == watched, f"origin mismatch: {key}")
        else:
            git(".", "merge-base", "--is-ancestor", first, rev)
            git(".", "merge-base", "--is-ancestor", rev, "HEAD")
            required = {module} if module.endswith(".lean") else {
                p.as_posix() for p in Path(module).rglob("*") if p.is_file()}
            require(required and required <= paths, f"incomplete watch set: {key}")
        for path in paths:
            require(path in CONFIG or (path.startswith("Chemlib/") and ".." not in Path(path).parts),
                    f"invalid watched path: {path}")
            require(blob(".", rev, path) == blob(".", "HEAD", path) == Path(path).read_bytes(),
                    f"stale audit: {key} at {path}")
    print(f"Phase II: {len(entries)} catalog entries + Premises, 0 stale")


def check(entries, allow_missing, env):
    repo = os.getenv("FORMALCHEM_ORIGIN", ".lake/origin" if Path(".lake/origin").exists()
                     else "../FormalChem")
    require(Path(repo).is_dir(), "set FORMALCHEM_ORIGIN to a full FormalChem/FormalChem checkout")
    git(repo, "merge-base", "--is-ancestor", ORIGIN, BASE)
    path = Path(REGISTRY)
    if not path.exists():
        require(allow_missing, f"missing {REGISTRY}")
        check_snapshot(repo, lambda p: Path(p).read_bytes(), entries, env)
        print("Pre-audit snapshot only. Phase II not run.")
        return
    text = path.read_text()
    zh_path = Path("docs/zh-CN/SEMANTIC_AUDIT.md")
    require(zh_path.is_file(), f"missing bilingual mirror {zh_path}")
    en_blocks = re.findall(r"^```ya?ml[ \t]*\n(.*?)^```[ \t]*$", text, re.M | re.S)
    zh_blocks = re.findall(r"^```ya?ml[ \t]*\n(.*?)^```[ \t]*$", zh_path.read_text(), re.M | re.S)
    require(en_blocks == zh_blocks, "bilingual SEMANTIC_AUDIT.md YAML blocks diverge")
    rows = records(text)
    roots = git(".", "rev-list", "--max-parents=0", "HEAD").decode().splitlines()
    require(len(roots) == 1, "expected one migration root commit")
    first = roots[0]
    git(".", "merge-base", "--is-ancestor", first, "HEAD")
    for name in MAPS:
        data = blob(".", first, name)
        require(data == Path(name).read_bytes() == blob(".", "HEAD", name)
                and hashlib.sha256(data).hexdigest() in text, f"unbound map: {name}")
    catalog = load(blob(".", first, "formalization.yaml"))
    original = {e["id"]: e for e in catalog["entries"]}
    expected = check_snapshot(repo, lambda p: blob(".", first, p), original, env)
    check_current(rows, entries, expected, first)
