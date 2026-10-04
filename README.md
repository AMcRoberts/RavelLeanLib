# RavelLeanLib

Lean 4 formalization (Lean `v4.33.0`, Mathlib `v4.33.0`) of the Parry-substitution / Minervino–Thuswaldner
tiling chain.  This repository contains only the Lean modules in the import closure of the two
worked-example entry points, and nothing else:

* `Implementation/Substitutions/WorkedExamples.lean`
* `Implementation/Substitutions/WorkedExamples_Cached.lean` (stored neighbor witnesses, always re-checked)

Build: `lake exe cache get && lake build`.
Run an example file: `lake env lean Implementation/Substitutions/WorkedExamples_Cached.lean`.
