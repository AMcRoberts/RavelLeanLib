#!/usr/bin/env python3
"""Assemble a standalone single-file Lean 4 monolith for Global GL_n Langlands reciprocity
and functoriality over Q from a recorded topological closure."""

from __future__ import annotations

import collections
import hashlib
import os
import re
import subprocess
import sys
from pathlib import Path

IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.']+)")
PRINT_AXIOMS_RE = re.compile(r"^\s*#print\s+axioms\b.*$")
DECL_RE = re.compile(
    r"^(private\s+)?(?:protected\s+)?(?:noncomputable\s+)?"
    r"(?:theorem|lemma|def|abbrev|structure|class|inductive)\s+([A-Za-z0-9_'.]+)"
)
BARRIER_RE = re.compile(
    r"^(@\[[^\]]*\]\s*)*((private|protected|noncomputable)\s+)*(structure|inductive|class)\b",
    re.MULTILINE,
)

LATE_MODULES = [
    "Foundations.Dynamics.RecurrenceWordArithmetic",
    "Foundations.WordSubstitution.FiniteSubstitution",
]

AXIOM_CHECKS = [
    "Foundations.NumberTheory.AbelianSurfaces.LocalHecke.iwasawaGL",
    "Foundations.NumberTheory.AbelianSurfaces.LocalHecke.phiGL_hecke_eigen",
    "Foundations.NumberTheory.AbelianSurfaces.LocalHecke.exists_satake_params_gl",
    "Foundations.NumberTheory.AbelianSurfaces.LocalHecke.glHecke_eigen",
    "Foundations.NumberTheory.AbelianSurfaces.LocalHecke.exists_glHecke_eigen_of_poly",
    "Foundations.NumberTheory.AbelianSurfaces.PointCounts.unconditional_surface_modularity",
    "Foundations.NumberTheory.AbelianSurfaces.PointCounts.GlobalGLn.unconditional_gln_langlands",
    "Foundations.NumberTheory.AbelianSurfaces.PointCounts.GlobalGLn.gln_isobaric_sum",
    "Foundations.NumberTheory.AbelianSurfaces.PointCounts.GlobalGLn.gln_rankin_selberg",
    "Foundations.NumberTheory.AbelianSurfaces.PointCounts.GlobalGLn.gln_contragredient",
    "Foundations.NumberTheory.AbelianSurfaces.PointCounts.GlobalGLn.gln_exterior_power",
    "Foundations.NumberTheory.AbelianSurfaces.PointCounts.GlobalGLn.unconditional_surface_gl4_lift",
]


def module_path(root: Path, mod: str) -> Path:
    return root / (mod.replace(".", "/") + ".lean")


def strip_comments_line_state(line: str, depth: int) -> tuple[str, int]:
    out = []
    i = 0
    n = len(line)
    while i < n:
        c = line[i : i + 2]
        if depth > 0:
            if c == "/-":
                depth += 1
                i += 2
                continue
            if c == "-/":
                depth -= 1
                i += 2
                continue
            i += 1
            continue
        if c == "/-":
            depth = 1
            i += 2
            continue
        if c == "--":
            break
        out.append(line[i])
        i += 1
    return "".join(out), depth


def unclosed_closers(text: str) -> list[str]:
    depth = 0
    stack: list[str] = []
    for raw in text.splitlines():
        code, depth = strip_comments_line_state(raw, depth)
        s = code.strip()
        if re.match(r"^namespace\s+[^ ]+", s):
            stack.append(s.split()[1])
        elif re.match(r"^(?:noncomputable\s+)?section(?:\s+([^ ]+))?\s*$", s):
            parts = s.split()
            stack.append("" if parts[-1] == "section" else parts[-1])
        elif re.match(r"^mutual\s*$", s):
            stack.append("mutual")
        elif re.match(r"^end(?:\s+[^ ]+)?\s*$", s):
            if stack:
                stack.pop()
    return ["end" if x == "" else f"end {x}" for x in reversed(stack) if x != "mutual"]


def barrier_sort(mods: list[str], imps: dict[str, list[str]], is_barrier: dict[str, bool]) -> list[str]:
    placed: set[str] = set()
    order: list[str] = []
    while len(order) < len(mods):
        first_ready = None
        barrier_ready = None
        for m in mods:
            if m in placed:
                continue
            if all(dep in placed for dep in imps[m]):
                if first_ready is None:
                    first_ready = m
                if is_barrier[m]:
                    barrier_ready = m
                    break
        pick = barrier_ready if barrier_ready is not None else first_ready
        assert pick is not None, "cycle in dependency graph"
        placed.add(pick)
        order.append(pick)
    return order


def stable_late_reorder(mods: list[str], imps: dict[str, list[str]]) -> list[str]:
    for late in LATE_MODULES:
        if late not in imps:
            continue
        uses: set[str] = {late}
        for m in mods:
            if m == late or any(dep in uses for dep in imps[m]):
                uses.add(m)
        mods = [m for m in mods if m not in uses] + [m for m in mods if m in uses]
    return mods


def rename_outside_comments(text: str, rename_map: dict[str, str]) -> str:
    if not rename_map:
        return text
    pat = re.compile(
        r"(?<![\w.'])(" + "|".join(re.escape(k) for k in sorted(rename_map, key=len, reverse=True)) + r")(?![\w'])(?!\s*:=)"
    )
    out_lines = []
    depth = 0
    for line in text.splitlines(keepends=True):
        code_parts = []
        i = 0
        n = len(line)
        seg_start = 0
        while i < n:
            c = line[i : i + 2]
            if depth > 0:
                if c == "/-":
                    depth += 1
                    i += 2
                    continue
                if c == "-/":
                    depth -= 1
                    i += 2
                    if depth == 0:
                        code_parts.append(line[seg_start:i])
                        seg_start = i
                    continue
                i += 1
                continue
            if c == "/-":
                code = line[seg_start:i]
                code_parts.append(pat.sub(lambda m: rename_map[m.group(1)], code))
                seg_start = i
                depth = 1
                i += 2
                continue
            if c == "--":
                code = line[seg_start:i]
                code_parts.append(pat.sub(lambda m: rename_map[m.group(1)], code))
                code_parts.append(line[i:])
                seg_start = n
                break
            i += 1
        if seg_start < n:
            tail = line[seg_start:]
            if depth == 0:
                code_parts.append(pat.sub(lambda m: rename_map[m.group(1)], tail))
            else:
                code_parts.append(tail)
        out_lines.append("".join(code_parts))
    return "".join(out_lines)


def main() -> int:
    if len(sys.argv) < 3:
        print("usage: assemble_langlands_monolith.py <closure.txt> <out.lean>", file=sys.stderr)
        return 2
    closure_file = Path(sys.argv[1]).resolve()
    out_file = Path(sys.argv[2]).resolve()
    root = closure_file.parent.parent

    mods = [l.strip() for l in closure_file.read_text(encoding="utf-8").splitlines() if l.strip()]
    listed: set[str] = set()
    imps: dict[str, list[str]] = {}
    is_barrier: dict[str, bool] = {}
    sources: dict[str, str] = {}

    for m in mods:
        p = module_path(root, m)
        if not p.is_file():
            raise FileNotFoundError(f"missing source {p}")
        src = p.read_text(encoding="utf-8")
        sources[m] = src
        local_deps = []
        for line in src.splitlines():
            mm = IMPORT_RE.match(line)
            if mm:
                dep = mm.group(1)
                if dep.startswith(("Foundations.", "Implementation.")):
                    assert dep in listed, f"{m} imports {dep}, not listed earlier"
                    local_deps.append(dep)
        listed.add(m)
        imps[m] = local_deps
        is_barrier[m] = bool(BARRIER_RE.search(src))

    mods = barrier_sort(mods, imps, is_barrier)
    mods = stable_late_reorder(mods, imps)

    all_decl_counts: collections.Counter[str] = collections.Counter()
    priv_by_mod: dict[str, set[str]] = collections.defaultdict(set)
    for m in mods:
        for line in sources[m].splitlines():
            mm = DECL_RE.match(line.strip())
            if mm:
                nm = mm.group(2)
                all_decl_counts[nm] += 1
                if mm.group(1):
                    priv_by_mod[m].add(nm)

    rev = os.environ.get("RAVEL_REV")
    if not rev:
        rev = subprocess.check_output(["git", "-C", str(root), "rev-parse", "HEAD"], text=True).strip()
    toolchain = (root / "lean-toolchain").read_text(encoding="utf-8").strip()
    manifest_h = hashlib.sha256()
    for m in mods:
        h = hashlib.sha256(sources[m].encode("utf-8")).hexdigest()
        manifest_h.update(f"{h}  {m.replace('.', '/')}.lean\n".encode("utf-8"))

    parts: list[str] = []
    parts.append(
        f"/- RavelLeanLib v0.5.0 · Unconditional global GL_n Langlands reciprocity and functoriality over Q\n"
        f"Ravel Project, various models\n"
        f"Source revision: {rev}\n"
        f"Toolchain: {toolchain}\n"
        f"Modules: {len(mods)} (manifest sha256 {manifest_h.hexdigest()[:16]})\n"
        f"Mathlib is pinned by lake-manifest.json at the source revision.\n"
        f"See UNLICENSE and BIBLIOGRAPHY.md in the repository.\n"
        f"-/\n"
        f"import Mathlib\n\n"
        f"set_option autoImplicit false\n"
        f"set_option linter.all false\n\n"
    )

    for idx, m in enumerate(mods, 1):
        src = sources[m]
        body_lines = [
            line for line in src.splitlines(keepends=True)
            if not IMPORT_RE.match(line) and not PRINT_AXIOMS_RE.match(line)
        ]
        while body_lines and not body_lines[0].strip():
            body_lines.pop(0)
        body = "".join(body_lines)
        renames = {nm: f"{nm}__m{idx}" for nm in priv_by_mod[m] if all_decl_counts[nm] > 1}
        body = rename_outside_comments(body, renames)
        cl = unclosed_closers(body)
        parts.append(f"/- Source: {m} -/\nsection RavelModule{idx}\n\n{body}")
        if not body.endswith("\n"):
            parts.append("\n")
        if cl:
            parts.append("\n".join(cl) + "\n")
        parts.append(f"\nend RavelModule{idx}\n\n")

    parts.append("".join(f"#print axioms {thm}\n" for thm in AXIOM_CHECKS))
    out_file.write_text("".join(parts), encoding="utf-8")
    print(f"Wrote {out_file} ({len(mods)} modules)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
