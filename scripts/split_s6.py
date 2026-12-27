#!/usr/bin/env python3
"""Mechanically split Foundations/harfe/S6.lean into dependency-ordered modules."""

from __future__ import annotations

import argparse
import re
from collections import defaultdict, deque
from pathlib import Path


KIND_RE = re.compile(
    r"^(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*"
    r"(?P<kind>theorem|lemma|def|abbrev|structure|class|inductive|coinductive|opaque|instance|example|axiom)\b"
)

PREAMBLE = """import Mathlib

set_option maxSynthPendingDepth 3

open Set Function Filter Manifold Topology

open scoped BigOperators CategoryTheory Complex.UnitDisc ComplexConjugate ContDiff ContinuousMap
  Convolution ENNReal EuclideanSpace Fin.NatCast InnerProductSpace Interval Matrix MatrixGroups
  Modular NNReal Pointwise RealInnerProductSpace TensorProduct UniformConvergence Uniformity
  UpperHalfPlane

universe u v

noncomputable section


namespace Foundations.harfe

namespace Mathoverflow1973

local infixr:80 " ≫ₚ " => Path.trans

local notation:100 f " ∣[" k "] " a:100 => SlashAction.map k a f

"""


def parse(path: Path):
    lines = path.read_text().splitlines(keepends=True)
    # The first declaration starts after the local preamble. Every declaration
    # in this vendored file starts at column zero; annotations are attached to
    # the following declaration by DECL_RE.
    records = []
    in_block_comment = False
    for i, line in enumerate(lines):
        # This is enough for the source's comments (including the attribution
        # block); declaration bodies are indented and therefore ignored.
        probe = line
        while True:
            if in_block_comment:
                end = probe.find("-/")
                if end < 0:
                    probe = ""
                    break
                in_block_comment = False
                probe = probe[end + 2:]
            else:
                begin = probe.find("/-")
                if begin < 0:
                    break
                close = probe.find("-/", begin + 2)
                if close >= 0:
                    probe = probe[:begin] + probe[close + 2:]
                else:
                    in_block_comment = True
                    probe = probe[:begin]
        if in_block_comment and not probe:
            continue
        m = KIND_RE.match(probe)
        if not m:
            continue
        rest = probe[m.end():].strip()
        if rest:
            name = re.match(r"[^\s(:{]+", rest)
            name = name.group(0) if name else "_root_"
        else:
            # A handful of declarations put a long name on the next line.
            name = "_root_"
            for nxt in lines[i + 1:]:
                nxt = nxt.strip()
                if nxt and not nxt.startswith("--"):
                    name = re.match(r"[^\s(:{]+", nxt).group(0)
                    break
        records.append((i, name))
    # The look-back above is intentionally conservative; annotations are dealt
    # with by moving each chunk start backwards over contiguous annotation lines.
    starts = []
    for i, name in records:
        j = i
        while j > 0 and (lines[j - 1].startswith("@[") or
                         lines[j - 1].startswith("attribute ")):
            j -= 1
        starts.append((j, i, name))
    starts.sort()
    # Deduplicate starts caused by an annotation look-back.
    unique = []
    seen = set()
    for item in starts:
        if item[0] not in seen:
            unique.append(item)
            seen.add(item[0])
    chunks = []
    for n, (start, decl, name) in enumerate(unique):
        end = unique[n + 1][0] if n + 1 < len(unique) else next(
            (i for i, line in enumerate(lines) if line.startswith("#print axioms")), len(lines)
        )
        group = name.split(".")[0] if "." in name else "Misc"
        chunks.append((start, end, group, "".join(lines[start:end])))
    return lines, chunks


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--source", type=Path, default=Path("Foundations/harfe/S6.lean"))
    ap.add_argument("--out", type=Path, default=Path("Foundations/harfe/S6"))
    ap.add_argument("--dry-run", action="store_true")
    args = ap.parse_args()
    lines, chunks = parse(args.source)
    if len(chunks) < 20000:
        raise SystemExit(f"unexpectedly few declarations: {len(chunks)}")

    # The source intentionally interleaves its namespaces. Consequently, a
    # group-level graph is cyclic even though the declaration stream is in
    # elaboration order. Source-ordered pieces preserve that order exactly;
    # each piece imports its immediate predecessor. This is also robust to
    # unqualified references and local attributes that a textual name graph
    # cannot resolve reliably.
    pieces = []
    current = []
    first_line = None
    for item in chunks:
        if first_line is None:
            first_line = item[0]
        if current and item[1] - first_line > 22000:
            pieces.append(current)
            current = []
            first_line = item[0]
        current.append(item)
    if current:
        pieces.append(current)
    order = [f"Part{i:02d}" for i in range(1, len(pieces) + 1)]
    text_by_module = {m: "".join(x[3] for x in xs) for m, xs in zip(order, pieces)}
    deps = {m: ({order[i - 1]} if i else set()) for i, m in enumerate(order)}

    if args.dry_run:
        for i, m in enumerate(order, 1):
            print(f"{i:2} {m:35} {len(text_by_module[m].splitlines()):6} lines {len(pieces[i-1]):5} decls deps={','.join(sorted(deps[m]))}")
        return

    args.out.mkdir(parents=True, exist_ok=True)
    # Keep the attribution verbatim in the root aggregator and first module.
    attribution = "".join(lines[:58])
    for old in args.out.glob("*.lean"):
        old.unlink()
    for m in order:
        imports = "\n".join(f"import Foundations.harfe.S6.{d}" for d in sorted(deps[m]))
        header = PREAMBLE.replace("import Mathlib\n", "import Mathlib\n" + (imports + "\n" if imports else ""), 1)
        content = header + text_by_module[m] + "\nend Mathoverflow1973\nend Foundations.harfe\n"
        if m == order[0]:
            content = attribution + "\n" + content
        (args.out / f"{m}.lean").write_text(content)
    root = attribution + "\n" + "\n".join(f"import Foundations.harfe.S6.{m}" for m in order) + "\n"
    args.source.write_text(root)
    print("generated", len(order), "modules")
    for m in order:
        print(f"{m}\t{len(text_by_module[m].splitlines())}")


if __name__ == "__main__":
    main()
