#!/usr/bin/env python3
"""Verify and optionally install Chemlib release artifacts."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import tarfile
from tempfile import TemporaryDirectory
from urllib.request import urlopen


def archive_name(tag, toolchain):
    match = re.fullmatch(r"leanprover/lean4:v(\d+\.\d+\.\d+)", toolchain)
    if not match or not re.fullmatch(r"v[0-9][\w.+-]*", tag):
        raise ValueError("invalid toolchain or tag")
    version = match[1].replace(".", "_")
    return f"chemlib-{tag}-lean{version}-olean.tar.gz"


def digest(path):
    value = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            value.update(chunk)
    return value.hexdigest()


def allowed(name):
    module = r"Chemlib(?:/[\w'-]+)*"
    return bool(re.fullmatch(r"lib/lean/" + module + r"\.(?:[oi]lean(?:\.hash)?|trace)", name)
                or re.fullmatch("ir/" + module + r"\.c(?:\.hash)?", name))


def check_paths(data, repo, name):
    prefixes = ["/" + part + "/" for part in ("Users", "home", "mnt", "tmp", "root")]
    prefixes.extend(str(path) + "/" for path in (repo.absolute(), repo.resolve()))
    if any(prefix.encode() in data for prefix in prefixes):
        raise ValueError(f"local path in {name}")


def scan(archive, repo, stage):
    seen = set()
    with tarfile.open(archive, "r:gz") as tar:
        for member in tar:
            name = member.name
            if not member.isfile() or not allowed(name) or name in seen:
                raise ValueError(f"invalid or duplicate member: {name!r}")
            seen.add(name)
            with tar.extractfile(member) as stream:
                data = stream.read()
            if name.endswith((".trace", ".c")):
                check_paths(data, repo, name)
            if stage:
                target = stage / name
                target.parent.mkdir(parents=True, exist_ok=True)
                with target.open("xb") as output:
                    output.write(data)
    return seen


def install(repo, stage, names):
    root = repo.resolve()
    for name in names:
        target = root / ".lake/build" / name
        if target.resolve() != target or target.is_symlink():
            raise ValueError(f"unsafe destination: {name}")
        if target.exists() and not target.is_file():
            raise ValueError(f"invalid destination: {name}")
    for name in sorted(names):
        target = root / ".lake/build" / name
        target.parent.mkdir(parents=True, exist_ok=True)
        with TemporaryDirectory(dir=target.parent) as tmp:
            pending = Path(tmp) / "artifact"
            shutil.copyfile(stage / name, pending)
            os.replace(pending, target)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tag")
    parser.add_argument("--repo", type=Path, default=Path("."))
    parser.add_argument("--from-dir", type=Path)
    parser.add_argument("--repo-slug", default="FormalChem/chemlib")
    parser.add_argument("--verify-only", action="store_true")
    args = parser.parse_args()
    repo = args.repo
    tag = args.tag
    if tag is None:
        config = (repo / "lakefile.toml").read_text()
        match = re.search(r'^version\s*=\s*"([^"]+)"', config, re.M)
        if not match:
            parser.error("missing package version")
        tag = "v" + match[1]
    toolchain = (repo / "lean-toolchain").read_text().strip()
    name = archive_name(tag, toolchain)
    base = f"https://github.com/{args.repo_slug}/releases/download/{tag}"
    with TemporaryDirectory() as tmp:
        def fetch(filename):
            target = Path(tmp) / filename
            if args.from_dir:
                shutil.copyfile(args.from_dir / filename, target)
            else:
                with urlopen(f"{base}/{filename}") as src, target.open("wb") as dst:
                    shutil.copyfileobj(src, dst)
            return target

        manifest = json.loads(fetch("cache-manifest.json").read_text())
        if (manifest["tag"], manifest["toolchain"], manifest["archive_name"]) != (tag, toolchain, name):
            raise ValueError("cache metadata mismatch")
        expected = manifest["archive_sha256"]
        if fetch("SHA256SUMS").read_text().splitlines() != [f"{expected}  {name}"]:
            raise ValueError("checksum metadata mismatch")
        archive = fetch(name)
        if digest(archive) != expected:
            raise ValueError("archive SHA-256 mismatch")
        stage = None if args.verify_only else Path(tmp) / "files"
        names = scan(archive, repo, stage)
        if not names or len(names) != manifest["file_count"]:
            raise ValueError("invalid artifact count")
        print(f"Verified {name} ({len(names)} files)")
        if stage:
            install(repo, stage, names)
            print(f"Installed {len(names)} files")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, TypeError, EOFError, tarfile.TarError) as exc:
        raise SystemExit(f"Cache error: {exc}") from exc
