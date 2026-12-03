# RavelLeanLib

Lean 4 formalization (Lean `v4.33.0`, Mathlib `v4.33.0`) of the Parry-substitution / Minervino–Thuswaldner
tiling chain, and a proof of the Pisot substitution conjecture (see below).
This repository contains the import closure of two worked-example entry points, and the import closure of
that proof.  The worked examples are:

* `Implementation/Substitutions/WorkedExamples.lean`
* `Implementation/Substitutions/WorkedExamples_Cached.lean` (stored neighbor witnesses, always re-checked)

Build: `lake exe cache get && lake build`.
Run an example file: `lake env lean Implementation/Substitutions/WorkedExamples_Cached.lean`.

## The Pisot substitution conjecture

`Foundations/Substitutions/Dynamics/PisotResolution.lean` holds three theorems about irreducible Pisot
substitutions on any finite alphabet. The incidence determinant may be any nonzero integer, and there is
no Parry or two-letter assumption.

* `PisotSpec.Resolution.pisot_conjecture`: no irreducible Pisot substitution has a real trap.
* `PisotSpec.Resolution.neverHalts`: the search for a trap certificate never halts.
* `PisotSpec.Resolution.irreduciblePisot_tiling_spectrum`: at the natural tile lengths the translation
  flow on the tiling space has an invariant probability measure, and for every such measure the
  eigenfunctions span a dense subspace of `L²`.

These modules are separate from the worked examples. To build them and nothing else:

    scripts/pisot_monolith.sh

The script reads the import headers, starting at `PisotResolution`, and lists every project module it
needs, dependencies first. It compares the list with `scripts/pisot_closure.txt`, copies those files into
`.lake/pisot-monolith/bundle` (a Lake package of its own, with the same toolchain and Mathlib pins), builds
it from scratch, and checks that exactly those modules were compiled. It then restates the three theorems
in `scripts/PisotAudit.lean`, prints their axioms, and runs `leanchecker`. Files keep their own modules, so
private names mean what they mean in the repository.

* `--packages DIR` uses an existing cache of the pinned packages instead of `lake exe cache get`.
* `--kernel all` runs `leanchecker` on every module of the list; the default checks the last module only.
* `--no-build` stops after writing the bundle. `--update` rewrites the recorded list.

`scripts/test_pisot_monolith.sh` checks, without building, that an unused module is ignored, that a new
import or a missing module is noticed, and that the order does not vary.

### Follow-up theorems

    scripts/pisot_monolith.sh --followup

builds and checks these in the same way (file list: `scripts/pisot_followup_closure.txt`).

* `PisotSpec.LinearCarrier.linearCarrierPrinciple`: the Linear Carrier Principle, for every incidence matrix.
  It gives some nonzero integer vector of length zero. It says nothing about the holonomy of a given trap.
* `PisotSpec.ConjectureEquivalents`: statements equivalent to the conjecture, and their proofs.
* `Foundations.Substitutions.Model.PisotMassGap.pisot_gap`, for at least two letters: unmatched overlaps
  exist; the least eigenvalue of the native overlap Hamiltonian is positive; unmatched overlaps grow strictly
  slower than the tiling; and the native mass gap is positive exactly when the native velocity is not zero.
* `Foundations.Substitutions.Model.NativeMass.irreduciblePisot_massGap`: the native velocity is not zero, so
  the native mass gap is positive, for every irreducible Pisot substitution on at least two letters.
  `velocity_zero_iff` says that the velocity vanishes exactly when every edge between unmatched overlaps keeps
  the offset, and `OffsetMotion.not_still` that some edge changes it.
* `Foundations.Substitutions.Model.PisotAbsorption`: the other native forms, such as invertibility of `1 - P`
  and escape of all surviving mass.

These are gaps of a finite matrix. They are neither a lower bound for the frequencies of the tiling flow nor
a Yang–Mills mass gap.

The other modules in `Dynamics` and `Model` are earlier work of the same programme. They build, but the
theorems above do not use them.
