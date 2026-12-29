#!/usr/bin/env python3
"""Create a catalog module, refresh lint imports, or list audit dependencies."""
import argparse
import os
from pathlib import Path
import re
from textwrap import indent

import yaml

import audit
import check_repo as repo
from kernel import require

DEPTHS = {depth.split("_", 1)[0]: depth for depth in repo.DEPTHS}


HEADER = """/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
"""


def sync_lintall():
    modules = repo.module_names(Path("Chemlib").rglob("*.lean"))
    data = repo.public_imports(sorted(modules)).encode()
    require(not repo.LINT.is_symlink() and repo.LINT.resolve().is_relative_to(repo.ROOT),
            f"invalid lint target: {repo.LINT}")
    if not repo.LINT.exists() or repo.LINT.read_bytes() != data:
        repo.LINT.parent.mkdir(parents=True, exist_ok=True)
        repo.LINT.write_bytes(data)


def _rewrite_imports(path, imports, fallback):
    require(not path.is_symlink() and path.resolve().is_relative_to(repo.ROOT),
            f"invalid target: {path}")
    data = HEADER + imports
    if path.exists():
        text = path.read_text(encoding="utf-8")
        marker = "\n/-!"
        index = text.find(marker)
        if text.startswith(HEADER) and index != -1:
            data += text[index:]
        else:
            data += fallback
    else:
        data += fallback
    if not path.exists() or path.read_text(encoding="utf-8") != data:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(data, encoding="utf-8")


def sync_barrels():
    dirs = repo.domain_dirs()
    for domain_dir in dirs:
        imports = repo.public_imports(repo.barrel_modules(domain_dir))
        fallback = f"\n/-!\n# {domain_dir.name} barrel module\n\n{domain_dir.name} domain modules.\n-/\n"
        _rewrite_imports(domain_dir / "All.lean", imports, fallback)
    imports = repo.public_imports(sorted(
        {f"Chemlib.{d.name}.All" for d in dirs} | set()))
    fallback = ("\n/-!\n# Chemlib root facade\n\n"
                "Re-exports every domain barrel and the cross-domain dimensional-law layer.\n-/\n")
    _rewrite_imports(Path("Chemlib.lean"), imports, fallback)


def refresh_lint():
    sync_barrels()
    sync_lintall()


def append_yaml(path, value, prefix=""):
    text = path.read_text(encoding="utf-8")
    addition = yaml.safe_dump(value, sort_keys=False, allow_unicode=True, width=100)
    return text + ("" if text.endswith("\n") else "\n") + indent(addition, prefix)


def scaffold(args):
    require(re.fullmatch(r"Chemlib\.[A-Za-z][A-Za-z0-9_]*\.[A-Za-z][A-Za-z0-9_]*", args.module),
            "expected Chemlib.<Domain>.<Name>")
    _, domain, _ = args.module.split(".")
    key = args.id
    require(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_-]*", key) and key != "INFRA-Premises"
            and not key.startswith("MIGRATION-"), "invalid catalog ID")
    require(args.title.strip() and args.reference.strip(), "empty title or reference")
    path = Path(*args.module.split(".")).with_suffix(".lean")
    catalog = Path("formalization.yaml")
    metadata = Path("catalog/semantic_metadata.yaml")
    for target in (path, catalog, metadata, repo.LINT):
        require(not target.is_symlink() and target.resolve().is_relative_to(repo.ROOT),
                f"invalid target: {target}")
    data = audit.load(catalog.read_bytes())
    meta = audit.load(metadata.read_bytes())
    require(domain in data["domains"], f"unknown domain: {domain}")
    require(not path.exists(), f"module already exists: {path}")
    require(key not in meta["entries"] and all(e["id"] != key for e in data["entries"]),
            f"duplicate ID: {key}")
    require(all(not path.is_relative_to(e["path"]) for e in data["entries"]),
            f"path already covered by catalog: {path}")

    theorem = args.module + ".identity_example"
    source = HEADER + f"""module

@[expose] public section

namespace {args.module}

/-! ## Physical Scope

- **Premise structure**: State the bundled mathematical premises used by this module.
- **Physical idealizations**: State the constitutive or modeling assumptions.
- **Validity regime**: State the domain and parameter restrictions.
- **Failure modes**: State when the assumptions or conclusions cease to apply.
- **Regime-independent results**: State conclusions independent of the physical regime.
-/

-- Replace this example and update both catalog entries before review.
theorem identity_example (n : Nat) : id n = n := rfl

end {args.module}
"""
    entry = dict(id=key, title=args.title, domain=domain, kind="core_library",
                 path=path.as_posix(), canonical_id=repo.canonical_id_from_path(path),
                 status="proved", axioms="standard_only",
                 verified_declarations=[dict(module=args.module, declarations=[theorem])])
    item = dict(record_id=f"SA-{key}-v1", derivation_depth=DEPTHS[args.depth],
                primary_theorem=theorem, reference=args.reference, rationale="", caveats_en=[])
    new_catalog = append_yaml(catalog, [entry])
    new_metadata = append_yaml(metadata, {key: item}, "  ")
    require(audit.load(new_catalog)["entries"] == data["entries"] + [entry]
            and audit.load(new_metadata)["entries"] == {**meta["entries"], key: item},
            "unexpected catalog layout")

    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("x", encoding="utf-8") as file:
        file.write(source)
    catalog.write_text(new_catalog, encoding="utf-8")
    metadata.write_text(new_metadata, encoding="utf-8")
    refresh_lint()
    print(f"Created {path}. Replace identity_example, update both catalogs and fill in the rationale.")
    print("Run python3 -B scripts/check_repo.py --pre-audit")
    print("Maintainers must arrange an independent dual-blind audit, record its results in")
    print("docs/SEMANTIC_AUDIT.md (the sole audit YAML ledger), update docs/zh-CN/SEMANTIC_AUDIT.md")
    print("via scripts/docs_build.py coverage summary, and synchronize record_id and caveats_en")
    print("before running python3 -B scripts/check_repo.py")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--refresh-lint", "--sync-lintall", dest="refresh_lint",
                       action="store_true")
    modes.add_argument("--watched-files", type=Path)
    modes.add_argument("--scaffold", action="store_true")
    fields = ("module", "id", "title", "depth", "reference")
    for field in fields:
        parser.add_argument("--" + field, choices=DEPTHS if field == "depth" else None)
    args = parser.parse_args()
    os.chdir(repo.ROOT)
    for field in fields:
        if args.scaffold != (getattr(args, field) is not None):
            parser.error(f"--{field} and --scaffold must be used together")
    try:
        if args.refresh_lint:
            refresh_lint()
        elif args.watched_files:
            path = args.watched_files.resolve().relative_to(repo.ROOT)
            require(path.is_relative_to("Chemlib"), "expected a Chemlib path")
            print(*sorted(audit.required_files(path.as_posix(), audit.import_graph())), sep="\n")
        else:
            scaffold(args)
    except (ValueError, OSError, KeyError, yaml.YAMLError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
