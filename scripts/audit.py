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

FIRST = "696e092a6e8635726713ac25f0e589c747c655e6"
SNAPSHOT = Path("catalog/v05_origin_snapshot.json")
V05_ORIGIN_SNAPSHOT_SHA256 = "13113d5822b2abd38ca58eaadfe8a1e1d8d593df72f2f573f48174bbcfe09bb8"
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


BASELINE_ID = "SA-MIGRATION-FINGERPRINT-BASELINE-v1"
SPLIT_ID = "SA-MIGRATION-REFACTOR-v1"
FP = "catalog/interface_fingerprints.json"
META = "Chemlib/Meta/"
ATTR = META + "Attributes.lean"
WATCH_MAP = {ATTR: [META + "SimpSets.lean", META + "DimEq.lean", ATTR]}
LINT = "scripts/Chemlib/LintAll.lean"


def migration_version(row):
    rid = row["record_id"]
    special = {BASELINE_ID: "fingerprint_baseline", SPLIT_ID: "module_split"}
    if rid in special:
        require(row.get("audit_kind") == "migration" and row.get("migration_type") == special[rid]
                and "entry_id" not in row and "supersedes" not in row, f"invalid migration: {rid}")
        return 1
    match = re.fullmatch(r"SA-MIGRATION-TOOLCHAIN-v([1-9]\d*)", rid)
    require(match and row.get("audit_kind") == "migration"
            and row.get("migration_type") == "toolchain"
            and "entry_id" not in row and "supersedes" not in row, f"invalid migration: {rid}")
    return int(match[1])


def check_authors(row, required):
    if row.get("audit_kind") not in {"catalog_entry", "infrastructure_module"}:
        return
    provenance = row.get("provenance", {})
    require(isinstance(provenance, dict), "invalid provenance")
    fields = {"author_kind", "generating_model_family", "generating_model_families"} & provenance.keys()
    if not fields and not required:
        return
    require(len(fields) == 1, f"expected exactly one author source: {row['record_id']}")
    field = fields.pop()
    value = provenance[field]
    if field == "author_kind":
        require(value == "human", "invalid author kind")
        authors = set()
    else:
        values = [value] if field == "generating_model_family" else value
        require(isinstance(values, list) and values, "invalid author families")
        authors = {auditor_family(v) for v in values}
        require(len(authors) == len(values), "duplicate author family")
    votes = row.get("auditors")
    require(isinstance(votes, dict) and len(votes) == 2, "expected two auditors")
    reviewers = {auditor_family(k) for k in votes}
    require(len(reviewers) == 2 and reviewers.isdisjoint(authors), "non-independent auditor families")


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
            check_authors(row, BASELINE_ID in seen)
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
    paths = (git(repo, "ls-tree", "-r", "--name-only", BASE, "ChemPaperLib").decode().splitlines()
             if repo is not None else [*table["modules"], *table["non_lean_files"]])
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


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read_snapshot():
    require(SNAPSHOT.is_file(), "missing origin snapshot")
    data = SNAPSHOT.read_bytes()
    require(sha(data) == V05_ORIGIN_SNAPSHOT_SHA256, "origin snapshot digest mismatch")
    return json.loads(data, object_pairs_hook=unique_entries)


def check_snapshot(repo, read, entries, env, snapshot):
    """Reconstruct Phase I evidence. Only explicit origin replay reads upstream."""
    target, modules, fqns = read_maps(repo)
    if repo is not None:
        git(repo, "merge-base", "--is-ancestor", ORIGIN, BASE)
        registry = blob(repo, BASE, REGISTRY)
        old = records(registry.decode(), legacy_origin=True)
    else:
        old = snapshot["origin_records"]
    fields = ("record_id", "audit_kind", "audited_commit", "verdict", "scope", "auditors",
              "audited_declarations", "audited_declarations_count", "module", "watched_files")
    inventory = catalog_names(entries)
    selected = {key: {f: old[key][f] for f in fields} for key in [*entries, "SA-INFRA-Premises"]}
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
    hashes = {}
    for path, dest in target.items():
        if path.endswith("/TafelIdentifiability"):
            continue
        hashes[dest] = sha(read(dest))
        if repo is not None:
            original = blob(repo, ORIGIN, path)
            require(original == blob(repo, BASE, path), f"source changed after audit: {path}")
            require(replay(path, original, modules, fqns) == read(dest), f"stale migration: {dest}")
    require(len(watched) == 140 and len(hashes) == 143, "incomplete origin watch set")
    before = selected["SA-INFRA-Premises"]
    pp = snapshot.get("premises_old_pp_all")
    if env is not None:
        pp = premises(blob(repo, BASE, before["module"]) if repo is not None else None,
                      read(INFRA), before["audited_declarations"], fqns, env, snapshot=pp)
    evidence = dict(schema_version=1, origin_commit=ORIGIN, base_commit=BASE,
                    migration_root_commit=FIRST, toolchain=read("lean-toolchain").decode().strip(),
                    pp_format="pp.all;width=1000000", maps_sha256={p: sha(read(p)) for p in MAPS},
                    origin_registry_sha256=sha(registry) if repo is not None else snapshot["origin_registry_sha256"],
                    watched_union_count=len(watched), nonprefix_fqn_count=sum(nonprefix.values()),
                    nonprefix_module_count=len(nonprefix), origin_records=selected,
                    migrated_files_sha256=hashes, premises_old_pp_all=pp)
    require(evidence["toolchain"] == "leanprover/lean4:v4.36.0", "wrong origin toolchain")
    require(evidence == snapshot, "origin snapshot evidence mismatch")
    mode = "origin replay" if repo is not None else "pinned snapshot"
    print(f"Phase I ({mode}): 127 records, 143 files, 140 watched")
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


def lean_tokens(source, *, literals=False):
    pos = 0
    # A zero depth denotes literal text. Positive depths delimit embedded Lean terms.
    interpolation_depth = []
    while pos < len(source):
        if interpolation_depth and interpolation_depth[-1] == 0:
            boundary = INTERPOLATION.search(source, pos)
            if not boundary:
                return
            if literals:
                yield source[pos:boundary.end()], pos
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
        if token.startswith("--"):
            continue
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
            if literals:
                yield source[match.start():pos], match.start()
        elif match["interpolated"] is not None:
            if literals:
                yield token, match.start()
            interpolation_depth.append(0)
        elif interpolation_depth and token in {"{", "}"}:
            if literals:
                yield token, match.start()
            interpolation_depth[-1] += 1 if token == "{" else -1
        else:
            yield token, match.start()


def direct_imports(source):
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
            yield ".".join(parts)


def internal_imports(source):
    for name in direct_imports(source):
        if name.startswith("Chemlib."):
            yield name.replace(".", "/") + ".lean"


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


def check_changed_files(repo, source, migration, changed, *, include_config=False):
    paths = git(repo, "diff", "--no-renames", "--name-only", "-z", source, migration, "--")
    expected = {os.fsdecode(p) for p in paths.split(b"\0") if p}
    if not include_config:
        expected -= CURRENT_CONFIG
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


def interface_at(repo, rev, digest=None):
    data = blob(repo, rev, FP)
    if digest is not None:
        require(sha(data) == digest, "fingerprint digest mismatch")
    doc = json.loads(data, object_pairs_hook=unique_entries)
    require(doc["format"] == "chemlib_interface_v1" and doc["schema_version"] == 1
            and doc["toolchain"] == blob(repo, rev, "lean-toolchain").decode().strip(),
            "invalid interface format or toolchain")
    return doc


def validate_baseline(row, repo="."):
    rev = row["migration_commit"]
    require("source_commit" not in row and re.fullmatch("[a-f0-9]{40}", rev) and is_ancestor(repo, rev, "HEAD"),
            "invalid fingerprint baseline")
    require(isinstance(row.get("fingerprints_sha256"), str), "missing fingerprint digest")
    interface_at(repo, rev, row["fingerprints_sha256"])


def split_tokens(data):
    return [w for w, _ in lean_tokens(data.decode(), literals=True)]


def check_import_change(before, after):
    old = ["import", "Chemlib", ".", "Meta", ".", "Attributes"]
    words = split_tokens(before)
    offsets = [i for i, w in enumerate(words) if w == "import" and words[i:i+6] == old]
    require(len(offsets) == 1 and "Chemlib.Meta.Attributes" in direct_imports(before.decode()),
            "missing Attributes import")
    words[offsets[0]+5] = "SimpSets"
    require(words == split_tokens(after), "non-import change in caller")


def validate_refactor_migration(row, baseline, repo="."):
    source, rev = row["source_commit"], row["migration_commit"]
    require(source == baseline and re.fullmatch("[a-f0-9]{40}", rev)
            and git(repo, "rev-parse", rev + "^{commit}", rev + "^@").decode().splitlines() == [rev, source]
            and is_ancestor(repo, rev, "HEAD"), "invalid split ancestry")
    changed = row["changed_files"]
    check_changed_files(repo, source, rev, changed, include_config=True)
    require(row["watch_map"] == WATCH_MAP, "invalid split watch_map")
    required = {LINT, FP, *WATCH_MAP[ATTR]}
    require(required <= changed.keys() and not CURRENT_CONFIG.intersection(changed),
            "invalid split files or config")
    for path in WATCH_MAP[ATTR][:2]:
        require(changed[path]["before_sha256"] is None and changed[path]["after_sha256"],
                "expected new split module")
    before = blob(repo, source, LINT).splitlines(keepends=True)
    additions = [b"import Chemlib.Meta.DimEq\n", b"import Chemlib.Meta.SimpSets\n"]
    require(blob(repo, rev, LINT) == b"".join(sorted(before + additions)), "invalid LintAll split")
    callers = changed.keys() - required
    for path in callers:
        require(path.startswith("Chemlib/") and path.endswith(".lean") and not path.startswith(META)
                and path != "Chemlib/Foundations/Units.lean", f"unexpected split file: {path}")
        check_import_change(blob(repo, source, path), blob(repo, rev, path))
    require(all(isinstance(row.get(f"fingerprints_{side}_sha256"), str)
                for side in ("before", "after")), "missing split digest")
    left, right = (interface_at(repo, commit, row[f"fingerprints_{side}_sha256"])
                   for commit, side in ((source, "before"), (rev, "after")))
    require(left["theorems"] == right["theorems"], "split theorem drift")
    a, b = left["modules"], right["modules"]
    require(set(b) == set(a) | set(WATCH_MAP[ATTR][:2]), "split module inventory drift")
    for path in set(a) | callers:
        if path.startswith(META):
            continue
        expected = dict(a[path])
        if path in callers:
            expected["direct_imports"] = sorted("Chemlib.Meta.SimpSets" if x == "Chemlib.Meta.Attributes"
                                                else x for x in expected["direct_imports"])
        require(expected == b[path], f"split module drift: {path}")


def validate_migrations(blocks, first, text):
    tools = [r for r in blocks if r["migration_type"] == "toolchain"]
    require(tools == validate_toolchain_migrations(tools, first), "unordered toolchain migrations")
    baseline = None
    previous = first
    for row in blocks:
        kind = row["migration_type"]
        if kind == "fingerprint_baseline":
            validate_baseline(row)
            baseline = row["migration_commit"]
            # A new review inserted before the cutoff must not inherit legacy status.
            frozen = re.findall(r"^```ya?ml[ \t]*\n(.*?)^```[ \t]*$",
                                blob(".", baseline, REGISTRY).decode(), re.M | re.S)
            current = re.findall(r"^```ya?ml[ \t]*\n(.*?)^```[ \t]*$", text, re.M | re.S)
            require(current[:len(frozen)] == frozen and len(current) > len(frozen)
                    and load(current[len(frozen)])["record_id"] == BASELINE_ID, "altered baseline ledger")
        elif kind == "module_split":
            validate_refactor_migration(row, baseline)
        else:
            baseline = None
        require(is_ancestor(".", previous, row.get("source_commit", row["migration_commit"])),
                "out-of-order migration")
        previous = row["migration_commit"]
    return blocks


def same_interface(row, paths, left, right):
    require(left["toolchain"] == right["toolchain"], "stale audit: toolchain")
    for name in row["audited_declarations"]:
        a, b = (doc["theorems"].get(name) for doc in (left, right))
        require(a and a == b and a.keys() == {"type_sha256", "chemlib_deps"},
                f"stale audit: {name}")
    fields = {"public_theorems", "non_theorem_decls_sha256", "direct_imports", "attribute_and_meta_sha256"}
    for path in paths:
        if path.endswith(".lean"):
            a, b = (doc["modules"].get(path) for doc in (left, right))
            require(a and a == b and a.keys() == fields, f"stale audit: {path}")


def check_current(rows, entries, expected, first, migrations=(), *, live_verified=False):
    """Phase II compares both HEAD and local edits with each active audit anchor."""
    names = catalog_names(entries)
    names["SA-INFRA-Premises"] = expected["SA-INFRA-Premises"][2]
    require(set(rows) == set(names), "incomplete audit coverage")
    graph = import_graph()
    ancestor = lru_cache(None)(lambda a, b: is_ancestor(".", a, b))
    interface = lru_cache(None)(interface_at)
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
        if rev != first:
            git(".", "merge-base", "--is-ancestor", first, rev)
            git(".", "merge-base", "--is-ancestor", rev, "HEAD")
        for path in paths:
            require(path in CURRENT_CONFIG or (path.startswith("Chemlib/") and ".." not in Path(path).parts),
                    f"invalid watched path: {path}")
        cursor = rev
        for migration in migrations:
            kind = migration["migration_type"]
            target = migration["migration_commit"]
            source = target if kind == "fingerprint_baseline" else migration["source_commit"]
            if not ancestor(cursor, source):
                require(ancestor(target, cursor), f"unrelated migration: {key}")
                continue
            for path in paths:
                stale = f"stale audit: {key} at {path}"
                require(config_equiv(path, blob(".", cursor, path), blob(".", source, path)), stale)
                if kind == "toolchain" and path not in CURRENT_CONFIG:
                    require(path not in migration["changed_files"], stale)
            if kind == "module_split" and paths.intersection(migration["changed_files"]):
                require(not infra and not module.startswith(META), f"stale audit: {key} after split")
                for old, new in migration["watch_map"].items():
                    if old in paths:
                        paths.update(new)
            cursor = target
        check_watch_set(module, paths, graph)
        changed = False
        for path in paths:
            head = blob(".", "HEAD", path)
            stale = f"stale audit: {key} at {path}"
            require(head == Path(path).read_bytes(), stale)
            if not config_equiv(path, blob(".", cursor, path), head):
                require(not infra and path.endswith(".lean") and live_verified, stale)
                changed = True
        if changed:
            require(blob(".", "HEAD", FP) == Path(FP).read_bytes(), "uncommitted fingerprints")
            same_interface(row, paths, interface(".", cursor), interface(".", "HEAD"))
    print(f"Phase II: {len(entries)} catalog entries + Premises, 0 stale")


def check(entries, allow_missing, env, *, pre_audit=False, with_origin=False):
    repo = None
    if with_origin:
        repo = os.getenv("FORMALCHEM_ORIGIN", ".lake/origin" if Path(".lake/origin").exists()
                         else "../FormalChem")
        require(Path(repo).is_dir(), "set FORMALCHEM_ORIGIN to a full FormalChem/FormalChem checkout")
        require(env is not None, "origin replay requires live Lean")
    path = Path(REGISTRY)
    text = path.read_text() if path.exists() else None
    require(text is not None or allow_missing, f"missing {REGISTRY}")
    roots = git(".", "rev-list", "--max-parents=0", "HEAD").decode().splitlines()
    require(roots == [FIRST], "expected one migration root commit")
    first = roots[0]
    git(".", "merge-base", "--is-ancestor", first, "HEAD")
    for name in MAPS:
        data = blob(".", first, name)
        require(data == Path(name).read_bytes() == blob(".", "HEAD", name)
                and (text is None or hashlib.sha256(data).hexdigest() in text), f"unbound map: {name}")
    catalog = load(blob(".", first, "formalization.yaml"))
    original = {e["id"]: e for e in catalog["entries"]}
    expected = check_snapshot(repo, lambda p: blob(".", first, p), original, env, read_snapshot())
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
    migrations = validate_migrations(migration_blocks, first, text)
    check_current(rows, entries, expected, first, migrations, live_verified=env is not None)
