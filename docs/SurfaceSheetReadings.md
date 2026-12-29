# Individual sheet readings and unconditional modularity at the marked frame

The point-count history entry point is
[SurfaceHistory.lean](../Foundations/NumberTheory/AbelianSurfaces/PointCounts/SurfaceHistory.lean)
(`PointCounts.surface_history`), and unconditional global modularity is
closed in
[SurfaceUnconditionalModularity.lean](../Foundations/NumberTheory/AbelianSurfaces/PointCounts/SurfaceUnconditionalModularity.lean)
(`PointCounts.unconditional_surface_modularity`). All active modules live under
`Foundations/NumberTheory/AbelianSurfaces/` (`LocalHecke/`, `PointCounts/`, and
`ATG/`) with zero `research.*` imports, zero Galois or Faltings machinery,
zero `analyticSections`, and zero measure theory.

## Exact extension

Let $K$ be the compact open observer level, $Z$ the finite adelic centre,
and $A_K$ the finite average over the right sheets of a double coset.
Let $m$ be the arithmetic mean read by the all-prime table. For a function
$r$ on the right cosets modulo $KZ$, put $s(b)=\mathrm{scale}(b)r([b])$.
[ATG.section_of_table](../Foundations/NumberTheory/AbelianSurfaces/ATG/Joint.lean)
extends the profile at the marked frame:

$$G(b)=m(b)+s(b)-A_Ks(b).$$

* $A_KG=m$ on every cell. When $A_Ks=m$ in a cell, all its original
  readings are preserved individually. See `sheet_mean` and `keep_values`
  in [SurfaceRefinement.lean](../Foundations/NumberTheory/AbelianSurfaces/PointCounts/SurfaceRefinement.lean).
* For $k\in K$, $G(kb)-G(b)=s(kb)-s(b)$. The signed difference survives
  even if the mean is zero. See `sheet_contrast`.
* Summing over every indexed endpoint of any transported finite history
  gives exactly the original total by `sheet_totals`.

[SurfaceSigned.lean](../Foundations/NumberTheory/AbelianSurfaces/PointCounts/SurfaceSigned.lean)
uses the indicator of projective right sheets represented by rational
dilations as a separating test. For a nontrivial rational shear $k$ in the
level with parameter $a$, take $b=\mathrm{diag}(2a,2a,1,1)$. The reading at
$kb$ minus that at $b$ is exactly $-\mathrm{scale}(b)$. Equality of their
indicator values would require $1/2$ to be integral. This choice proves
separation.

## Comparison with the December manuscript

The [local reference edition](https://github.com/Rogerhu12/math-preprints/tree/3499dfb5e19eae8af91900e5fe8e4328da9d177f/abelian-surfaces)
uses the labels below. The table distinguishes the exact calculations
in the project from the earlier manuscript framing.

| Manuscript step | Lean calculation and scope |
| --- | --- |
| Full marked modules before augmentation, `dqc:diagram` | `slot_bijection` indexes every right sheet. `full_population` and `signed_survival` retain the arithmetic thread and the diagonal indicator on the same growing windows. |
| Separation of the output row, `prop:scalar-two-taylor-return`, equation (3) | `signed_minor` gives a nonzero two-by-two determinant on the mean and detailed sections. Their difference kills every mixed history total and survives a sheet difference. |
| Common level for all selected tests | [recover_all](../Foundations/NumberTheory/AbelianSurfaces/PointCounts/SurfaceRefinement.lean) uses $K_n=K\cap\bigcap_b b K b^{-1}$ with one representative per right sheet in the window. |
| Local unramified Hecke eigenspace and Satake matching | Closed in `LocalGSp4Hecke.lean` and `LocalGSp4Cosets.lean` via exact DVR Iwasawa decomposition (`iwasawa`), spherical function `phi_hecke_eigen`, exact `T₀`/`T₁`/`T₂` coset eigenvalues (`localHecke_zero_eigen`, `localHecke_one_eigen`, `localHecke_two_eigen`), and `exists_satake_params`. |
| Unconditional global modularity over `ℚ` | Closed in `PointCounts.unconditional_surface_modularity` via `globalProfile_finiteProfile` and `ATG.extendSection` at level `Places.integralLevel ℚ`. |

## Unconditional modularity via pure Finite Survival, ATG, and local DVR linear algebra

Modularity for every proper geometrically integral rational group scheme
`A : Surface.Variety` over `ℚ` is unconditionally closed with only standard
Lean axioms (`[propext, Classical.choice, Quot.sound]`):

* [LocalGSp4Hecke.lean](../Foundations/NumberTheory/AbelianSurfaces/LocalHecke/LocalGSp4Hecke.lean)
  establishes exact Iwasawa decomposition (`iwasawa`), unramified Borel
  character multiplicativity (`borelChar_mul`), spherical Hecke
  eigenfunctions (`phi_hecke_eigen`), and exact algebraic parameter
  solvability (`exists_satake_params`) over the residue quotient field
  `Ideal.Quotient.field`.
* [LocalGSp4Cosets.lean](../Foundations/NumberTheory/AbelianSurfaces/LocalHecke/LocalGSp4Cosets.lean)
  computes explicit coset representatives and proves exact simultaneous
  Hecke eigenvalues `localHecke_zero_eigen`, `localHecke_one_eigen`, and
  `localHecke_two_eigen` for `T₀`, `T₁`, and `T₂`.
* [SurfaceUnconditionalModularity.lean](../Foundations/NumberTheory/AbelianSurfaces/PointCounts/SurfaceUnconditionalModularity.lean)
  constructs the adelic-local bridge (`projAt`, `embedAt`, `heckeElement_eq_embedAt`,
  `sheetsEquivLocal`), proves `globalProfile_finiteProfile` at level
  `Places.integralLevel ℚ` for all good places simultaneously, and closes
  `PointCounts.unconditional_surface_modularity`: producing a pointed
  integral model `M`, smooth good-place set `bad`, `CompleteSurvival` with
  a unique surviving thread on `allDown M bad`, a nonzero weight-`(2, 2)`
  section `f : sections (Places.integralLevel ℚ)` (`f.val (point (origin x y)) 1 = 1`,
  `adelic K f ≠ 0`) with exact simultaneous Hecke eigenvalues `target M bad (v, j)`
  at all good places `v : Site bad` and `j : Fin 3`, exact full central character,
  a simple smooth constituent (`∃ J, realizes K f J`), and the exact local
  reciprocal spin polynomial point-count identities.
* [SurfaceReadingAudit.lean](../Foundations/NumberTheory/AbelianSurfaces/PointCounts/SurfaceReadingAudit.lean)
  audits all local Hecke, unconditional modularity, ATG, and survival declarations
  via `lake build Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceReadingAudit`,
  confirming zero transitive dependencies on Galois, Faltings, `MeasureTheory`,
  `analyticSections`, or legacy `FirstLevel`/`FiniteSurvivalModularity` declarations
  in `LocalHecke.*`, `globalProfile_finiteProfile`, `unconditional_surface_modularity`,
  and the strict ATG/survival core.
