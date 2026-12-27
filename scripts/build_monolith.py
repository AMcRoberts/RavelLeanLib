#!/usr/bin/env python3
"""Package a Lean 4 release entrypoint and its exact transitive local closure into a tarball."""

import argparse
import re
import tarfile
from pathlib import Path

IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.']+)")


def module_to_path(repo_root: Path, mod: str) -> Path | None:
    rel = Path(*mod.split(".")).with_suffix(".lean")
    candidates = [
        repo_root / rel,
        repo_root / "Foundations" / "OAI_YM" / "OpenAI-YM-20261028" / rel,
    ]
    for c in candidates:
        if c.is_file():
            return c
    return None


def parse_imports(path: Path) -> list[str]:
    imports = []
    for line in path.read_text(encoding="utf-8").splitlines():
        m = IMPORT_RE.match(line)
        if m:
            imports.append(m.group(1))
    return imports


def collect_closure(repo_root: Path, root_file: Path) -> tuple[list[str], list[Path]]:
    visited: set[Path] = set()
    external_imports: list[str] = []
    seen_ext: set[str] = set()
    order: list[Path] = []

    def dfs(p: Path):
        p = p.resolve()
        if p in visited:
            return
        visited.add(p)
        for mod in parse_imports(p):
            target = module_to_path(repo_root, mod)
            if target is not None:
                dfs(target)
            elif mod not in seen_ext:
                seen_ext.add(mod)
                external_imports.append(mod)
        order.append(p)

    dfs(root_file)
    return external_imports, order


def package_release(repo_root: Path, root_file: Path, out_tar: Path):
    ext_imports, order = collect_closure(repo_root, root_file)
    out_tar.parent.mkdir(parents=True, exist_ok=True)
    meta_files = [
        repo_root / "lakefile.toml",
        repo_root / "lean-toolchain",
        repo_root / "lake-manifest.json",
    ]
    with tarfile.open(out_tar, "w:gz") as tf:
        for mf in meta_files:
            if mf.is_file():
                tf.add(mf, arcname=str(mf.relative_to(repo_root)))
        for p in order:
            tf.add(p, arcname=str(p.relative_to(repo_root)))
    print(f"Packaged {out_tar} ({len(order)} Lean modules, ext imports: {len(ext_imports)})")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", default=".")
    ap.add_argument("--root", required=True)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    repo_root = Path(args.repo).resolve()
    root_file = (repo_root / args.root).resolve()
    out_tar = (repo_root / args.out).resolve()
    package_release(repo_root, root_file, out_tar)


if __name__ == "__main__":
    main()
