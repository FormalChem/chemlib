"""Validate the compacted semantic audit baseline and forward audit records."""
from collections import Counter
from functools import lru_cache
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tomllib

import yaml

from kernel import require

COMPACT_BASELINE = "52b808304b6b91afc595dc761e84673a64ac48ac"
ARCHIVED_TAG = "v0.19.0"
BASELINE_ID = "SA-BASELINE-COMPACT-v1"
REGISTRY = "docs/SEMANTIC_AUDIT.md"
ZH_REGISTRY = "docs/zh-CN/SEMANTIC_AUDIT.md"
INFRA = "Chemlib/Foundations/Premises.lean"
CONFIG_FILES = {"lake-manifest.json", "lean-toolchain"}
CHANGED_CONFIG = CONFIG_FILES | {"lakefile.toml"}
VERDICTS = {"verified_faithful", "verified_with_caveats"}
BASELINE_FIELDS = {"record_id", "audit_kind", "baseline_commit", "archived_tag",
                   "archived_ledger_sha256", "carried_records_count"}
BLOCKS = re.compile(r"^```ya?ml[ \t]*\n(.*?)^```[ \t]*$", re.M | re.S)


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


def path_exists_at(repo, rev, path):
    return bool(git(repo, "ls-tree", "-z", rev, "--", f":(literal){path}"))


def is_ancestor(repo, older, newer):
    result = subprocess.run(["git", "-C", repo, "merge-base", "--is-ancestor", older, newer],
                            stderr=subprocess.PIPE)
    if result.returncode in (0, 1):
        return result.returncode == 0
    raise subprocess.CalledProcessError(result.returncode, result.args, stderr=result.stderr)


def yaml_blocks(text):
    return BLOCKS.findall(text)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def migration_version(row):
    rid = row["record_id"]
    match = re.fullmatch(r"SA-MIGRATION-TOOLCHAIN-v([1-9]\d*)", rid)
    require(match and row.get("audit_kind") == "migration"
            and row.get("migration_type") == "toolchain"
            and "entry_id" not in row and "supersedes" not in row
            and "baseline_commit" not in row, f"invalid migration: {rid}")
    return int(match[1])


def check_authors(row, required=True):
    if row.get("audit_kind") not in {"catalog_entry", "infrastructure_module", "retired_entry"}:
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


def check_review(row):
    rid = row["record_id"]
    caveats = row.get("caveats")
    require(isinstance(caveats, list) and all(isinstance(c, str) and c.strip() for c in caveats),
            f"invalid caveats: {rid}")
    if row.get("audit_kind") == "retired_entry":
        require(row.get("verdict") == "retired" and not caveats,
                f"caveats disagree with verdict: {rid}")
        target = row.get("retired_into")
        require(isinstance(target, str) and bool(target.strip()) and target != row.get("entry_id"),
                f"invalid retired_into: {rid}")
    else:
        require(row.get("verdict") in VERDICTS and
                bool(caveats) == (row["verdict"] == "verified_with_caveats"),
                f"caveats disagree with verdict: {rid}")
    provenance = row.get("provenance")
    rev = row.get("audited_commit")
    require(isinstance(provenance, dict) and provenance.get("independent_of_author") is True
            and isinstance(rev, str) and re.fullmatch("[a-f0-9]{40}", rev)
            and provenance.get("review_commit") == rev, f"invalid provenance: {rid}")


def record_history(text, *, migration_blocks=None):
    """Validate the baseline anchor, carried records, and post-baseline chains."""
    blocks = yaml_blocks(text)
    require(blocks, "missing baseline record")
    rows = [load(block) for block in blocks]
    baseline = rows[0]
    require(isinstance(baseline, dict) and set(baseline) == BASELINE_FIELDS
            and baseline.get("record_id") == BASELINE_ID
            and baseline.get("audit_kind") == "baseline", "invalid baseline record")
    require(baseline.get("baseline_commit") == COMPACT_BASELINE, "baseline commit mismatch")
    require(baseline.get("archived_tag") == ARCHIVED_TAG, "archived tag mismatch")
    require(isinstance(baseline.get("archived_ledger_sha256"), str)
            and re.fullmatch("[0-9a-f]{64}", baseline["archived_ledger_sha256"]),
            "invalid archived ledger digest")
    require(type(baseline.get("carried_records_count")) is int
            and baseline["carried_records_count"] > 0, "invalid carried record count")
    history, seen = {}, set()
    for row in rows[1:]:
        require(isinstance(row, dict) and isinstance(row.get("record_id"), str),
                "invalid audit record")
        rid = row["record_id"]
        if rid.startswith("SA-MIGRATION-"):
            migration_version(row)
            if migration_blocks is not None:
                migration_blocks.append(row)
            continue
        version = re.fullmatch(r"(SA-.+)-v([1-9]\d*)", rid)
        require(version and rid not in seen, f"invalid or duplicate record {rid}")
        seen.add(rid)
        require("entry_id" in row, f"missing entry_id: {rid}")
        entry = row["entry_id"]
        carried = "baseline_commit" in row
        if entry is None:
            key = prefix = "SA-INFRA-Premises"
            allowed_kinds = {"infrastructure_module"}
        else:
            require(isinstance(entry, str) and entry and entry != "SA-INFRA-Premises",
                    f"invalid entry_id: {rid}")
            key, prefix = entry, f"SA-{entry}"
            require(prefix != "SA-INFRA-Premises", f"reserved record_id: {rid}")
            allowed_kinds = {"catalog_entry"} if carried else {"catalog_entry", "retired_entry"}
        require(row.get("audit_kind") in allowed_kinds, f"invalid audit_kind: {rid}")
        if carried:
            require(row["baseline_commit"] == COMPACT_BASELINE,
                    f"invalid baseline_commit: {rid}")
            require("supersedes" in row and row["supersedes"] is None,
                    f"invalid supersedes: {rid}")
        else:
            check_authors(row, True)
            check_review(row)
        require(version[1] == prefix, f"record_id does not match entry_id: {rid}")
        versions = history.setdefault(key, {})
        index = int(version[2])
        require(index not in versions, f"duplicate version {rid}")
        versions[index] = row
    for key, versions in history.items():
        indices = sorted(versions)
        require(indices == list(range(indices[0], indices[0] + len(indices))),
                f"version gap: {key}")
        if "baseline_commit" not in versions[indices[0]]:
            require(indices[0] == 1, f"missing baseline record: {key}")
        previous = None
        for index in indices:
            row = versions[index]
            require("supersedes" in row and row.get("supersedes") == previous,
                    f"invalid supersedes: {row['record_id']}")
            if index != indices[0]:
                require("baseline_commit" not in row,
                        f"invalid baseline_commit: {row['record_id']}")
            if row.get("audit_kind") == "retired_entry":
                require(index != indices[0] and index == indices[-1],
                        f"invalid retired_entry position: {row['record_id']}")
            previous = row["record_id"]
    return history


def records(text, *, migration_blocks=None):
    history = record_history(text, migration_blocks=migration_blocks)
    return {key: versions[max(versions)] for key, versions in history.items()}


MATHLIB_INHERITED_PACKAGES = frozenset({
    "plausible", "LeanSearchClient", "importGraph", "proofwidgets",
    "aesop", "Qq", "batteries", "Cli",
})


def load_ledger_text(root=Path(".")):
    """Load the active semantic ledger and verified archive shards."""
    path = Path(root) / REGISTRY
    text = path.read_text(encoding="utf-8")
    begin = "<!-- generated:archive:begin -->"
    end = "<!-- generated:archive:end -->"
    if begin not in text:
        return text
    require(text.count(begin) == 1 and text.count(end) == 1, "invalid archive markers")
    before, rest = text.split(begin, 1)
    manifest, after = rest.split(end, 1)
    rows = []
    for line in manifest.splitlines():
        if not line.startswith("|") or "Shard" in line or line.replace("|", "").replace("-", "").strip() == "":
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) != 3:
            continue
        rel, count, digest = cells
        if not re.fullmatch(r"[0-9a-f]{64}", digest):
            raise ValueError(f"invalid archive shard digest: {rel}")
        shard = Path(root) / "docs/audit_archive" / rel
        require(shard.is_file() and shard.resolve().is_relative_to((Path(root) / "docs/audit_archive").resolve()),
                f"missing archive shard: {rel}")
        data = shard.read_bytes()
        require(hashlib.sha256(data).hexdigest() == digest, f"archive shard SHA-256 mismatch: {rel}")
        rows.append((rel, data.decode("utf-8")))
    archive_dir = Path(root) / "docs/audit_archive"
    listed = {rel for rel, _ in rows}
    actual = {p.name for p in archive_dir.glob("*.md")} if archive_dir.exists() else set()
    require(actual == listed, f"unlisted archive shards: {sorted(actual - listed)}")
    blocks = yaml_blocks(before)
    require(blocks, "missing baseline record")
    baseline = "```yaml\n" + blocks[0] + "\n```\n"
    active = "\n".join("```yaml\n" + block + "\n```" for block in blocks[1:])
    shards = "\n".join(data for _, data in sorted(rows))
    return baseline + shards + ("\n" + active if active else "")

def archived_active_records(repo="."):
    data = blob(repo, COMPACT_BASELINE, REGISTRY)
    active = {}
    for block in yaml_blocks(data.decode("utf-8")):
        row = load(block)
        rid = row.get("record_id", "")
        if rid.startswith("SA-MIGRATION-"):
            continue
        entry = row.get("entry_id")
        key = "SA-INFRA-Premises" if entry is None else entry
        version = re.fullmatch(r"(SA-.+)-v([1-9]\d*)", rid)
        require(version is not None, f"invalid archived record: {rid}")
        index = int(version[2])
        if key not in active or index > active[key][0]:
            active[key] = (index, row)
    return {key: row for key, (_, row) in active.items()}


def validate_baseline(row, text, repo="."):
    require(isinstance(row, dict) and set(row) == BASELINE_FIELDS
            and row.get("record_id") == BASELINE_ID
            and row.get("audit_kind") == "baseline", "invalid baseline record")
    require(row.get("baseline_commit") == COMPACT_BASELINE, "baseline commit mismatch")
    require(row.get("archived_tag") == ARCHIVED_TAG, "archived tag mismatch")
    require(isinstance(row.get("archived_ledger_sha256"), str)
            and re.fullmatch("[0-9a-f]{64}", row["archived_ledger_sha256"]),
            "invalid archived ledger digest")
    require(type(row.get("carried_records_count")) is int
            and row["carried_records_count"] > 0, "invalid carried record count")
    require(is_ancestor(repo, COMPACT_BASELINE, "HEAD"), "baseline outside HEAD history")
    archived = blob(repo, COMPACT_BASELINE, REGISTRY)
    require(sha(archived) == row["archived_ledger_sha256"], "archived ledger digest mismatch")
    carried = sum(1 for block in yaml_blocks(text)[1:]
                  if (parsed := load(block)) and parsed.get("baseline_commit") == COMPACT_BASELINE)
    require(carried == row["carried_records_count"], "carried record count mismatch")


def baseline_import_graph(repo="."):
    names = git(repo, "ls-tree", "-r", "--name-only", COMPACT_BASELINE,
                "--", "Chemlib").decode().splitlines()
    return {path: set(internal_imports(blob(repo, COMPACT_BASELINE, path).decode("utf-8")))
            for path in names if path.endswith(".lean")}


def baseline_required_files(module, graph, repo="."):
    if module.endswith(".lean"):
        pending = [module]
    else:
        prefix = module.rstrip("/") + "/"
        names = git(repo, "ls-tree", "-r", "--name-only", COMPACT_BASELINE,
                    "--", module).decode().splitlines()
        pending = [name for name in names if name.startswith(prefix)]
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
    return watched | CONFIG_FILES


def cross_check_baseline(history, graph=None, repo="."):
    graph = graph or baseline_import_graph(repo)
    archived = archived_active_records(repo)
    carried = {}
    for key, versions in history.items():
        roots = [row for row in versions.values() if "baseline_commit" in row]
        require(len(roots) <= 1, f"duplicate baseline record: {key}")
        if roots:
            carried[key] = roots[0]
    require(set(carried) == set(archived), "baseline coverage mismatch")
    for key, row in carried.items():
        old = archived[key]
        skip = {"watched_files", "supersedes"}
        for field in set(old) - skip:
            require(field in row and row[field] == old[field],
                    f"baseline record mismatch: {key}: {field}")
        require(set(row) - skip - {"baseline_commit"} == set(old) - skip,
                f"baseline record mismatch: {key}: fields")
        require(row.get("baseline_commit") == COMPACT_BASELINE, f"invalid baseline_commit: {key}")
        require("supersedes" in row and row["supersedes"] is None, f"invalid supersedes: {key}")
        expected = baseline_required_files(row["module"], graph, repo)
        watched = row.get("watched_files")
        require(isinstance(watched, list) and set(watched) == expected
                and len(watched) == len(expected), f"stale watched files: {key}")


def validate_history(history, repo="."):
    for key, versions in history.items():
        for row in versions.values():
            if "baseline_commit" in row:
                continue
            rev = row["audited_commit"]
            require(isinstance(rev, str) and re.fullmatch("[a-f0-9]{40}", rev),
                    f"invalid commit: {key}")
            require(is_ancestor(repo, COMPACT_BASELINE, rev), f"audit predates baseline: {key}")
            require(is_ancestor(repo, rev, "HEAD"), f"audit commit outside HEAD history: {key}")


def declarations(row):
    names = row["audited_declarations"]
    require(len(set(names)) == len(names) == row["audited_declarations_count"], row["record_id"])
    return set(names)


def catalog_names(entries):
    return {key: {n for g in e["verified_declarations"] for n in g["declarations"]}
            for key, e in entries.items()}


def live_infrastructure_declarations(path=Path("catalog/type_index.json.gz")):
    """Return public, non-compiler-generated declarations owned by Premises."""
    require(path.is_file(), f"missing live type index: {path}")
    rows = json.loads(gzip.open(path, "rt", encoding="utf-8").read())["declarations"]
    module = "Chemlib.Foundations.Premises"
    structures = {row["name"] for row in rows
                  if row.get("module") == module and row.get("kind") == "structure"}
    accessors = {row["name"] for row in rows
                 if row.get("module") == module and row.get("kind") == "abbrev"}
    generated = (".mk.", ".mk", ".rec", ".recOn", ".casesOn", ".ctorIdx",
                 ".noConfusion", ".noConfusionType")
    names = set(structures)
    for row in rows:
        if row.get("module") != module or row.get("kind") != "theorem":
            continue
        name = row["name"]
        if any(name.endswith(suffix) or suffix in name for suffix in generated):
            continue
        leaf = name.rsplit(".", 1)[-1]
        parent = name.rsplit(".", 1)[0]
        if leaf.endswith("_pos") and f"{parent}.{leaf[:-4]}" in accessors:
            continue
        names.add(name)
    return names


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
    return watched | CONFIG_FILES


def check_watch_set(module, paths, graph):
    missing = required_files(module, graph) - paths
    require(not missing, f"incomplete watch set: {module}: {sorted(missing)}")


AUDITOR_PREFIX = re.compile(
    r"(?:(?P<openai>g[p]t|openai|codex)|(?P<google>gem[i]ni|google)|"
    r"clau[d]e|deepseek|kimi|qwen|llama|grok|minimax)(?=$|[._ -]|\d)")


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
    for inherited in manifest.get("packages", []):
        if inherited.get("inherited") is True and inherited.get("name") in MATHLIB_INHERITED_PACKAGES:
            rev = inherited.pop("rev", None)
            input_rev = inherited.pop("inputRev", None)
            require(isinstance(rev, str) and re.fullmatch(r"[0-9a-f]{40}", rev),
                    f"invalid inherited package rev: {inherited.get('name')}")
            require(input_rev is None or isinstance(input_rev, str),
                    f"invalid inherited package inputRev: {inherited.get('name')}")
    return lake, manifest, (toolchain, tag, commit)


def check_changed_files(repo, source, migration, changed, *, include_config=False):
    paths = git(repo, "diff", "--no-renames", "--name-only", "-z", source, migration, "--")
    expected = {os.fsdecode(p) for p in paths.split(b"\0") if p}
    if not include_config:
        expected -= CHANGED_CONFIG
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


def validate_toolchain_migrations(migrations, first=COMPACT_BASELINE, repo="."):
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


def check_retirement(row, prev, history, active, entries, ancestor):
    """Validate every disposition, including splits across independently audited targets."""
    key, anchor, rev = row["entry_id"], row["retired_into"], row["audited_commit"]
    old = declarations(prev)
    if "declaration_map" in row or "removed_declarations" in row:
        mapping = row.get("declaration_map", {})
        removed = row.get("removed_declarations", [])
        require(isinstance(mapping, dict) and isinstance(removed, list),
                f"invalid retirement dispositions: {key}")
        removed_names = set()
        for item in removed:
            require(isinstance(item, dict) and set(item) == {"fqn", "reason"}
                    and isinstance(item["fqn"], str) and item["fqn"] not in removed_names
                    and isinstance(item["reason"], str) and item["reason"].strip(),
                    f"invalid removed declaration: {key}")
            removed_names.add(item["fqn"])
        require(removed_names.isdisjoint(mapping) and removed_names | mapping.keys() == old,
                f"incomplete retirement partition: {key}")
    else:
        # Historical records used the module namespace at the time of consolidation.
        # A later path move must neither change that namespace nor drop a mapped result.
        versions = history.get(anchor, {})
        original = next((versions[i] for i in sorted(versions)
                         if "baseline_commit" not in versions[i]
                         and ancestor(rev, versions[i]["audited_commit"])), None)
        require(original is not None, f"no retirement-time audit: {key}")
        before = prev["module"].removesuffix(".lean").rstrip("/").replace("/", ".") + "."
        after = original["module"].removesuffix(".lean").rstrip("/").replace("/", ".") + "."
        mapping = {}
        for name in old:
            require(name.startswith(before), f"invalid retired declaration prefix: {key}: {name}")
            mapped = after + name[len(before):]
            require(mapped in declarations(original),
                    f"retired declaration not preserved: {key}: {name} -> {mapped}")
            mapping[name] = dict(target_entry=anchor, target_fqn=mapped)
    for name, dest in mapping.items():
        require(isinstance(dest, dict) and set(dest) == {"target_entry", "target_fqn"}
                and all(isinstance(v, str) and v.strip() for v in dest.values()),
                f"invalid declaration mapping: {key}: {name}")
        target, mapped = dest["target_entry"], dest["target_fqn"]
        require(target in entries and target in active, f"unknown retirement target: {target}")
        require("baseline_commit" not in active[target],
                f"retired_into target not re-audited: {key} -> {target}")
        require(ancestor(rev, active[target]["audited_commit"]),
                f"retired_into target audit predates retirement: {key} -> {target}")
        require(mapped in declarations(active[target]),
                f"retired declaration not preserved: {key}: {name} -> {mapped}")


def check_current(rows, entries, *, migrations=(), graph=None, infra_names=None, history=None):
    """Compare HEAD and local files with each active audit cursor and migration."""
    graph = graph or import_graph()
    names = catalog_names(entries)
    carried_infra_names = (set(infra_names) if infra_names is not None
                           else declarations(rows["SA-INFRA-Premises"]))
    index_path = Path("catalog/type_index.json.gz")
    expected_infra_names = (live_infrastructure_declarations(index_path)
                            if index_path.is_file() else set(carried_infra_names))
    require(carried_infra_names <= expected_infra_names,
            "SA-INFRA-Premises declarations shrank or are no longer public")
    names["SA-INFRA-Premises"] = expected_infra_names
    retired_rows = {k: r for k, r in rows.items() if r.get("audit_kind") == "retired_entry"}
    active_rows = {k: r for k, r in rows.items() if r.get("audit_kind") != "retired_entry"}
    require(set(active_rows) == set(names), "incomplete audit coverage")
    ancestor = lru_cache(None)(lambda a, b: is_ancestor(".", a, b))
    for key, row in retired_rows.items():
        require(key not in entries and key != "SA-INFRA-Premises",
                f"retired entry still active: {key}")
        require(history is not None and key in history and len(history[key]) >= 2,
                f"missing retired history: {key}")
        prev = history[key][sorted(history[key])[-2]]
        target = row.get("retired_into")
        require(isinstance(target, str) and target in entries, f"invalid retired_into: {key}")
        require("baseline_commit" not in active_rows[target],
                f"retired_into target not re-audited: {key} -> {target}")
        rev = row["audited_commit"]
        check_authors(row, True)
        check_review(row)
        require(ancestor(COMPACT_BASELINE, rev), f"audit predates baseline: {key}")
        require(ancestor(rev, "HEAD"), f"audit commit outside HEAD history: {key}")
        require(ancestor(rev, active_rows[target]["audited_commit"]),
                f"retired_into target audit predates retirement: {key} -> {target}")
        auditors = row["auditors"]
        require(isinstance(auditors, dict) and len(auditors) == 2, f"expected two auditors: {key}")
        require(len({auditor_family(name) for name in auditors}) == 2,
                f"expected distinct auditor families: {key}")
        require(set(auditors.values()) == {"retired"}, f"invalid joint verdict: {key}")
        require(declarations(row) == set(), f"verdict or declaration mismatch: {key}")
        require(row.get("watched_files") == [], f"invalid watch set: {key}")
        module = row.get("module")
        require(module == prev.get("module"), f"retired module mismatch: {key}")
        require(isinstance(module, str) and module.startswith("Chemlib/")
                and ".." not in Path(module).parts
                and not Path(module).exists()
                and not path_exists_at(".", "HEAD", module)
                and not path_exists_at(".", rev, module),
                f"retired module still exists or invalid: {key}")
        check_retirement(row, prev, history, active_rows, entries, ancestor)
    for key, row in active_rows.items():
        rev = row["audited_commit"]
        require(isinstance(rev, str) and re.fullmatch("[a-f0-9]{40}", rev), f"invalid commit: {key}")
        declared = declarations(row)
        if key == "SA-INFRA-Premises":
            require(declared in (expected_infra_names, carried_infra_names),
                    f"verdict or declaration mismatch: {key}")
        else:
            require(row["verdict"] in VERDICTS and declared == names[key],
                    f"verdict or declaration mismatch: {key}")
        require(row["verdict"] in VERDICTS, f"invalid verdict: {key}")
        carried = "baseline_commit" in row
        if carried:
            require(row["baseline_commit"] == COMPACT_BASELINE, f"invalid baseline_commit: {key}")
            cursor = COMPACT_BASELINE
        else:
            check_authors(row, True)
            check_review(row)
            require(ancestor(COMPACT_BASELINE, rev), f"audit predates baseline: {key}")
            cursor = rev
        require(ancestor(rev, "HEAD"), f"audit commit outside HEAD history: {key}")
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
        for path in paths:
            require(path in CONFIG_FILES or (path.startswith("Chemlib/") and ".." not in Path(path).parts),
                    f"invalid watched path: {path}")
        for migration in migrations:
            target = migration["migration_commit"]
            source = migration["source_commit"]
            if not ancestor(cursor, source):
                require(ancestor(target, cursor), f"unrelated migration: {key}")
                continue
            for path in paths:
                stale = f"stale audit: {key} at {path}"
                require(blob(".", cursor, path) == blob(".", source, path), stale)
                if path.endswith(".lean"):
                    require(path not in migration["changed_files"], stale)
            cursor = target
        required = required_files(module, graph)
        if carried:
            require(paths == required, f"stale watched files: {key}")
        else:
            require(not (required - paths),
                    f"incomplete watch set: {module}: {sorted(required - paths)}")
            require(paths == required, f"stale watched files: {key}")
        for path in paths:
            head = blob(".", "HEAD", path)
            stale = f"stale audit: {key} at {path}"
            require(head == Path(path).read_bytes(), stale)
            require(blob(".", cursor, path) == head, stale)
    suffix = f", {len(retired_rows)} retired" if retired_rows else ""
    print(f"Phase II: {len(entries)} catalog entries + Premises{suffix}, 0 stale")


def check_zh():
    zh_path = Path(ZH_REGISTRY)
    require(zh_path.is_file(), f"missing bilingual mirror {zh_path}")
    zh = zh_path.read_text(encoding="utf-8")
    require(not yaml_blocks(zh), "zh-CN SEMANTIC_AUDIT.md must contain 0 YAML blocks")
    require("../SEMANTIC_AUDIT.md" in zh, "zh-CN SEMANTIC_AUDIT.md must link to ../SEMANTIC_AUDIT.md")


def check(entries, allow_missing, env=None, *, pre_audit=False):
    path = Path(REGISTRY)
    text = load_ledger_text(Path(".")) if path.exists() else None
    require(text is not None or allow_missing, f"missing {REGISTRY}")
    if pre_audit or text is None:
        print("Pre-audit snapshot only. Phase II not run.")
        return
    require(is_ancestor(".", COMPACT_BASELINE, "HEAD"), "baseline outside HEAD history")
    migration_blocks = []
    history = record_history(text, migration_blocks=migration_blocks)
    rows = {key: versions[max(versions)] for key, versions in history.items()}
    blocks = [load(block) for block in yaml_blocks(text)]
    validate_baseline(blocks[0], text)
    validate_history(history)
    graph = import_graph()
    cross_check_baseline(history)
    migrations = validate_toolchain_migrations(migration_blocks, COMPACT_BASELINE)
    check_zh()
    infra_carried = next((row for row in blocks[1:] if isinstance(row, dict)
                          and row.get("entry_id") is None and "baseline_commit" in row), None)
    require(infra_carried is not None, "missing baseline infrastructure record")
    check_current(rows, entries, migrations=migrations, graph=graph,
                  infra_names=declarations(infra_carried), history=history)
