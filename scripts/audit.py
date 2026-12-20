"""Check the immutable migration against Git blobs and replay active audit records."""
from collections import Counter
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tomllib

import yaml

from kernel import premises, require

V2_ANCHOR = "4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90"
BASE = "2bba3ddb9f57c41160c17241b1bb4ba2137c9399"
ORIGIN = "a6f0e4470e54b9083764becb2a1c4a9040cddfb7"
REGISTRY = "docs/SEMANTIC_AUDIT.md"
INFRA = "Chemlib/Foundations/Premises.lean"
ORIGIN_CONFIG = {"lake-manifest.json", "lean-toolchain"}
CURRENT_CONFIG = ORIGIN_CONFIG | {"lakefile.toml"}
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


def is_ancestor(repo, older, newer):
    result = subprocess.run(["git", "-C", repo, "merge-base", "--is-ancestor", older, newer],
                            stderr=subprocess.PIPE)
    if result.returncode in (0, 1):
        return result.returncode == 0
    raise subprocess.CalledProcessError(result.returncode, result.args, stderr=result.stderr)


def migration_version(row):
    rid = row["record_id"]
    match = re.fullmatch(r"SA-MIGRATION-TOOLCHAIN-v([1-9]\d*)", rid)
    require(match and row.get("audit_kind") == "migration"
            and row.get("migration_type") == "toolchain"
            and "entry_id" not in row and "supersedes" not in row, f"invalid migration: {rid}")
    return int(match[1])


def check_review(row, legacy_commits=None):
    rev = row.get("audited_commit")
    if "caveats" not in row and "provenance" not in row and rev != V2_ANCHOR:
        if legacy_commits is None or rev in legacy_commits:
            return
    rid = row["record_id"]
    caveats = row.get("caveats")
    require(isinstance(caveats, list) and all(isinstance(c, str) and c.strip() for c in caveats),
            f"invalid caveats: {rid}")
    require(row.get("verdict") in VERDICTS and
            bool(caveats) == (row["verdict"] == "verified_with_caveats"),
            f"caveats disagree with verdict: {rid}")
    provenance = row.get("provenance")
    require(isinstance(provenance, dict) and provenance.get("independent_of_author") is True
            and isinstance(rev, str) and re.fullmatch("[a-f0-9]{40}", rev)
            and provenance.get("review_commit") == rev, f"invalid provenance: {rid}")


def record_history(text, *, legacy_origin=False, migration_blocks=None, legacy_commits=None):
    """Index all versions before validating predecessors, regardless of block order."""
    history, seen = {}, set()
    for block in re.findall(r"^```ya?ml[ \t]*\n(.*?)^```[ \t]*$", text, re.M | re.S):
        row = load(block)
        rid = row["record_id"]
        version = re.fullmatch(r"(SA-.+)-v([1-9]\d*)", rid)
        require(version and rid not in seen, f"invalid or duplicate record {rid}")
        seen.add(rid)
        if rid.startswith("SA-MIGRATION-"):
            migration_version(row)
            if migration_blocks is not None:
                migration_blocks.append(row)
            continue
        require("entry_id" in row, f"missing entry_id: {rid}")
        if not legacy_origin:
            check_review(row, legacy_commits)
        entry = row["entry_id"]
        if entry is None:
            key = prefix = "SA-INFRA-Premises"
        else:
            require(isinstance(entry, str) and entry and entry != "SA-INFRA-Premises",
                    f"invalid entry_id: {rid}")
            key, prefix = entry, f"SA-{entry}"
            require(prefix != "SA-INFRA-Premises", f"reserved record_id: {rid}")
        require(version[1] == prefix, f"record_id does not match entry_id: {rid}")
        versions = history.setdefault(key, {})
        index = int(version[2])
        require(index not in versions, f"duplicate version {rid}")
        versions[index] = row
    for key, versions in history.items():
        require(max(versions) == len(versions), f"version gap: {key}")
        previous = None
        for index in range(1, len(versions) + 1):
            row = versions[index]
            # Only the pinned upstream registry predates explicit null predecessors.
            require(("supersedes" in row or (legacy_origin and index == 1))
                    and row.get("supersedes") == previous, f"invalid supersedes: {row['record_id']}")
            previous = row["record_id"]
    return history


def records(text, *, legacy_origin=False, expected=None, first=None, migration_blocks=None,
            legacy_commits=None):
    history = record_history(text, legacy_origin=legacy_origin, migration_blocks=migration_blocks,
                             legacy_commits=legacy_commits)
    if expected is not None:
        for key in expected:
            require(key in history, f"missing origin record: {key}")
            check_origin(key, history[key][1], expected, first)
    return {key: versions[len(versions)] for key, versions in history.items()}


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
    by_name, target = {}, {p: p for p in ORIGIN_CONFIG}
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
    old = records(blob(repo, BASE, REGISTRY).decode(), legacy_origin=True)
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


def check_origin(key, row, expected, first):
    """A superseded migration record still has to match its original evidence."""
    origin, watched, mapped = expected[key]
    require(row["audited_commit"] == first and row["origin_repo"] == "FormalChem/FormalChem"
            and row["origin_record_id"] == origin["record_id"]
            and row["origin_commit"] == ORIGIN and row["verdict"] == origin["verdict"]
            and row["scope"] == origin["scope"] and row["derived_status"] == "fresh"
            and row["auditors"] == origin["auditors"] and declarations(row) == mapped
            and row["module"] == origin["module"].replace("ChemPaperLib/", "Chemlib/", 1)
            and row["audit_kind"] == origin["audit_kind"]
            and len(row["watched_files"]) == len(watched) and set(row["watched_files"]) == watched,
            f"origin mismatch: {key}")


# Consume comments and literals before considering policy-sensitive identifiers.
LEX = re.compile(
    r'--[^\n]*|/-|r(?P<hashes>\#*)"|"(?:(?:\\.)|[^"\\])*(?:"|\Z)|'
    r'(?P<interpolated>[smf]!\s*")|«[^»]*»|'
    r"""'(?:\\.|[^'\\\n])'|\w[\w'!?]*|@\[|\S""",
    re.S,
)
COMMENT = re.compile(r"/-|-/")
INTERPOLATION = re.compile(r'\\.|["{]', re.S)


def lean_tokens(source):
    pos = 0
    # A zero depth denotes literal text. Positive depths delimit embedded Lean terms.
    interpolation_depth = []
    while pos < len(source):
        if interpolation_depth and interpolation_depth[-1] == 0:
            boundary = INTERPOLATION.search(source, pos)
            if not boundary:
                return
            pos = boundary.end()
            if boundary[0] == '"':
                interpolation_depth.pop()
            elif boundary[0] == "{":
                interpolation_depth[-1] = 1
            continue
        match = LEX.search(source, pos)
        if not match:
            return
        pos = match.end()
        token = match[0]
        if token == "/-":
            depth = 1
            for delimiter in COMMENT.finditer(source, pos):
                depth += 1 if delimiter[0] == "/-" else -1
                if not depth:
                    pos = delimiter.end()
                    break
            else:
                return
        elif match["hashes"] is not None:
            end = '"' + match["hashes"]
            close = source.find(end, pos)
            pos = len(source) if close == -1 else close + len(end)
        elif match["interpolated"] is not None:
            interpolation_depth.append(0)
        elif interpolation_depth and token in {"{", "}"}:
            interpolation_depth[-1] += 1 if token == "{" else -1
        else:
            yield token, match.start()


def internal_imports(source):
    """Read the Lean header up to the first non-import command."""
    tokens = ((word, source.count("\n", 0, pos))
              for word, pos in lean_tokens(source) if not word.startswith("--"))
    item = next(tokens, None)
    keywords = {"module", "prelude", "public", "private", "meta", "import"}
    while item is not None and item[0] in keywords:
        word, line = item
        if word != "import":
            item = next(tokens, None)
            continue
        import_line = line
        item = next(tokens, None)
        if item is not None and item[0] == "all":
            item = next(tokens, None)
        first_mod = True
        while (item is not None and item[0] not in keywords
               and (first_mod or item[1] == import_line)
               and re.fullmatch(r"«[^»]*»|\w[\w'!?]*", item[0])):
            first_mod = False
            parts = [item[0].strip("«»")]
            item = next(tokens, None)
            while item is not None and item[0] == ".":
                nxt = next(tokens, None)
                if nxt is None:
                    item = None
                    break
                parts.append(nxt[0].strip("«»"))
                item = next(tokens, None)
            if parts[0] == "Chemlib" and len(parts) > 1:
                yield "/".join(parts) + ".lean"


def import_graph():
    return {path.as_posix(): set(internal_imports(path.read_text()))
            for path in Path("Chemlib").rglob("*.lean")}


def required_files(module, graph):
    """Include suite documentation and all reachable internal imports."""
    pending = [module] if module.endswith(".lean") else [
        p.as_posix() for p in Path(module).rglob("*") if p.is_file()]
    require(pending, f"empty audit target: {module}")
    watched = set()
    while pending:
        path = pending.pop()
        if path in watched:
            continue
        watched.add(path)
        if path.endswith(".lean"):
            require(path in graph, f"missing internal module: {path}")
            pending.extend(graph[path])
    return watched | CURRENT_CONFIG


def check_watch_set(module, paths, graph):
    missing = required_files(module, graph) - paths
    require(not missing, f"incomplete watch set: {module}: {sorted(missing)}")


AUDITOR_PREFIX = re.compile(
    r"(?:(?P<openai>g[p]t|openai|codex)|(?P<google>gem[i]ni|google)|"
    r"clau[d]e|deepseek|kimi|qwen|llama|grok)(?=$|[._ -]|\d)")


def auditor_family(key):
    match = AUDITOR_PREFIX.match(key.lower()) if isinstance(key, str) else None
    require(match, f"unknown auditor family: {key}")
    return match.lastgroup or match[0]


def toml_exact_eq(left, right):
    if type(left) is not type(right):
        return False
    if isinstance(left, dict):
        return left.keys() == right.keys() and all(
            toml_exact_eq(left[k], right[k]) for k in left
        )
    if isinstance(left, list):
        return len(left) == len(right) and all(
            toml_exact_eq(a, b) for a, b in zip(left, right)
        )
    return left == right


def config_equiv(path, left_bytes, right_bytes):
    if left_bytes == right_bytes:
        return True
    if path != "lakefile.toml":
        return False
    try:
        left = tomllib.loads(left_bytes.decode("utf-8"))
        right = tomllib.loads(right_bytes.decode("utf-8"))
    except (UnicodeDecodeError, tomllib.TOMLDecodeError):
        return False
    if not (isinstance(left.get("version"), str) and isinstance(right.get("version"), str)):
        return False
    left.pop("version")
    right.pop("version")
    return toml_exact_eq(left, right)


def unique_entries(pairs):
    result = dict(pairs)
    require(len(result) == len(pairs), "duplicate manifest key")
    return result


def mathlib_entry(config, field):
    items = config.get(field)
    require(isinstance(items, list) and all(isinstance(item, dict) for item in items),
            f"invalid {field}")
    matches = [item for item in items if item.get("name") == "mathlib"]
    require(len(matches) == 1, f"expected one mathlib in {field}")
    return matches[0]


def migration_config(repo, rev, row, side, direction):
    def read(label, path):
        data = blob(repo, rev, path)
        field = f"{label}_{side}_sha256"
        require(row.get(field) == hashlib.sha256(data).hexdigest(), f"invalid {field}")
        return data

    toolchain = read("toolchain", "lean-toolchain").decode().strip()
    require(toolchain and row.get(f"toolchain_{side}") == toolchain, f"invalid toolchain_{side}")
    tag = row.get(f"mathlib_{direction}_input_rev")
    commit = row.get(f"mathlib_{direction}_commit")
    require(isinstance(tag, str) and tag and isinstance(commit, str)
            and re.fullmatch("[0-9a-f]{40}", commit), f"invalid mathlib pin: {side}")

    lake = tomllib.loads(read("lakefile", "lakefile.toml").decode())
    require(isinstance(lake.pop("version", None), str), "invalid lakefile version")
    dependency = mathlib_entry(lake, "require")
    require(dependency.pop("rev", None) == tag, f"invalid lakefile rev: {side}")

    manifest = json.loads(read("manifest", "lake-manifest.json"), object_pairs_hook=unique_entries)
    package = mathlib_entry(manifest, "packages")
    require(package.pop("inputRev", None) == tag and package.pop("rev", None) == commit,
            f"invalid manifest pin: {side}")
    return lake, manifest, (toolchain, tag, commit)


def check_changed_files(repo, source, migration, changed):
    paths = git(repo, "diff", "--no-renames", "--name-only", "-z", source, migration, "--")
    expected = {os.fsdecode(p) for p in paths.split(b"\0") if p} - CURRENT_CONFIG
    require(isinstance(changed, dict) and set(changed) == expected, "incomplete changed_files")
    for path in expected:
        hashes = {}
        for side, rev in (("before", source), ("after", migration)):
            entry = git(repo, "ls-tree", "-z", rev, "--", f":(literal){path}")
            digest = None
            if entry and not entry.startswith(b"040000 tree "):
                digest = hashlib.sha256(blob(repo, rev, path)).hexdigest()
            hashes[f"{side}_sha256"] = digest
        require(changed[path] == hashes, f"invalid changed_files hashes: {path}")


def validate_toolchain_migrations(migrations, first, repo="."):
    ordered = sorted(migrations, key=migration_version)
    previous = first
    for index, row in enumerate(ordered, 1):
        require(migration_version(row) == index, "migration version gap")
        source, migration = row.get("source_commit"), row.get("migration_commit")
        require(all(isinstance(rev, str) and re.fullmatch("[0-9a-f]{40}", rev)
                    for rev in (source, migration)), "invalid migration commits")
        parents = git(repo, "rev-parse", migration + "^{commit}", migration + "^@").decode().splitlines()
        require(parents == [migration, source], "expected single migration parent")
        require(is_ancestor(repo, previous, source), "out-of-order migration")
        before = migration_config(repo, source, row, "before", "from")
        after = migration_config(repo, migration, row, "after", "to")
        require(before[2] != after[2], "empty migration")
        require(toml_exact_eq(before[0], after[0]), "unauthorized lakefile change")
        # Future transitive package additions or removals require an explicit allowlist
        # extension in the upgrade PR with independent code review.
        require(toml_exact_eq(before[1], after[1]), "unauthorized manifest change")
        check_changed_files(repo, source, migration, row.get("changed_files"))
        previous = migration
    if ordered:
        require(is_ancestor(repo, previous, "HEAD"), "migration outside HEAD history")
    return ordered


def check_current(rows, entries, expected, first, migrations=()):
    """Phase II compares both HEAD and local edits with each active audit anchor."""
    names = catalog_names(entries)
    names["SA-INFRA-Premises"] = expected["SA-INFRA-Premises"][2]
    require(set(rows) == set(names), "incomplete audit coverage")
    graph = import_graph()
    for key, row in rows.items():
        rev = row["audited_commit"]
        require(re.fullmatch("[a-f0-9]{40}", rev), f"invalid commit: {key}")
        require(row["verdict"] in VERDICTS and declarations(row) == names[key],
                f"verdict or declaration mismatch: {key}")
        check_review(row)
        auditors = row["auditors"]
        require(isinstance(auditors, dict) and len(auditors) == 2, f"expected two auditors: {key}")
        require(len({auditor_family(name) for name in auditors}) == 2,
                f"expected distinct auditor families: {key}")
        votes = auditors.values()
        require(set(votes) <= VERDICTS and row["verdict"] == (
            "verified_with_caveats" if "verified_with_caveats" in votes else "verified_faithful"),
                f"invalid joint verdict: {key}")
        infra = key == "SA-INFRA-Premises"
        module = INFRA if infra else entries[key]["path"]
        kind = "infrastructure_module" if infra else "catalog_entry"
        require(row["module"] == module and row["audit_kind"] == kind, f"wrong target: {key}")
        paths = set(row["watched_files"])
        require(paths and len(paths) == len(row["watched_files"]), f"invalid watch set: {key}")
        check_watch_set(module, paths, graph)
        if rev != first:
            git(".", "merge-base", "--is-ancestor", first, rev)
            git(".", "merge-base", "--is-ancestor", rev, "HEAD")
        crossed = [m for m in migrations if is_ancestor(".", rev, m["source_commit"])]
        for path in paths:
            require(path in CURRENT_CONFIG or (path.startswith("Chemlib/") and ".." not in Path(path).parts),
                    f"invalid watched path: {path}")
            stale = f"stale audit: {key} at {path}"
            cursor = rev
            if path in CURRENT_CONFIG:
                for migration in crossed:
                    require(config_equiv(path, blob(".", cursor, path),
                                         blob(".", migration["source_commit"], path)), stale)
                    cursor = migration["migration_commit"]
            else:
                require(all(path not in m["changed_files"] for m in crossed), stale)
            head_bytes = blob(".", "HEAD", path)
            require(head_bytes == Path(path).read_bytes(), stale)
            require(config_equiv(path, blob(".", cursor, path), head_bytes), stale)
    print(f"Phase II: {len(entries)} catalog entries + Premises, 0 stale")


def check(entries, allow_missing, env, *, pre_audit=False):
    repo = os.getenv("FORMALCHEM_ORIGIN", ".lake/origin" if Path(".lake/origin").exists()
                     else "../FormalChem")
    require(Path(repo).is_dir(), "set FORMALCHEM_ORIGIN to a full FormalChem/FormalChem checkout")
    git(repo, "merge-base", "--is-ancestor", ORIGIN, BASE)
    path = Path(REGISTRY)
    text = path.read_text() if path.exists() else None
    require(text is not None or allow_missing, f"missing {REGISTRY}")
    roots = git(".", "rev-list", "--max-parents=0", "HEAD").decode().splitlines()
    require(len(roots) == 1, "expected one migration root commit")
    first = roots[0]
    git(".", "merge-base", "--is-ancestor", first, "HEAD")
    for name in MAPS:
        data = blob(".", first, name)
        require(data == Path(name).read_bytes() == blob(".", "HEAD", name)
                and (text is None or hashlib.sha256(data).hexdigest() in text), f"unbound map: {name}")
    catalog = load(blob(".", first, "formalization.yaml"))
    original = {e["id"]: e for e in catalog["entries"]}
    expected = check_snapshot(repo, lambda p: blob(".", first, p), original, env)
    if pre_audit or text is None:
        print("Pre-audit snapshot only. Phase II not run.")
        return
    zh_path = Path("docs/zh-CN/SEMANTIC_AUDIT.md")
    require(zh_path.is_file(), f"missing bilingual mirror {zh_path}")
    en_blocks = re.findall(r"^```ya?ml[ \t]*\n(.*?)^```[ \t]*$", text, re.M | re.S)
    zh_blocks = re.findall(r"^```ya?ml[ \t]*\n(.*?)^```[ \t]*$", zh_path.read_text(), re.M | re.S)
    require(en_blocks == zh_blocks, "bilingual SEMANTIC_AUDIT.md YAML blocks diverge")
    migration_blocks = []
    # Only commits strictly preceding the transition may omit both review fields.
    legacy_commits = set(git(".", "rev-list", V2_ANCHOR + "^").decode().splitlines())
    rows = records(text, expected=expected, first=first, migration_blocks=migration_blocks,
                   legacy_commits=legacy_commits)
    migrations = validate_toolchain_migrations(migration_blocks, first)
    check_current(rows, entries, expected, first, migrations)
