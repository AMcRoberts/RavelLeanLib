# Abelian surfaces, Hecke sheets and marked frames

[Paper](HeckeProfiles.pdf) · [Surface arithmetic](AbelianSurfaces.md) · [Standalone surface proof](https://github.com/AMcRoberts/RavelLeanLib/releases/download/v0.4.0/SurfaceModularityMonolith.lean) · [GLₙ proof](https://github.com/AMcRoberts/RavelLeanLib/releases/download/v0.5.0/LanglandsMonolith.lean)

## From counts to a section

The [point-count history](../Foundations/NumberTheory/AbelianSurfaces/PointCounts/SurfaceHistory.lean) and the [marked section](../Foundations/NumberTheory/AbelianSurfaces/PointCounts/SurfaceUnconditionalModularity.lean#L707) share a model and a finite exceptional set. At each good place the two counts determine the quartic and three symplectic readings. The central operator has value $q^{-2}$. The trace and middle readings follow from the two evaluations at $1$ and $-1$.

1. [One-step descent](../Foundations/NumberTheory/AbelianSurfaces/PointCounts/SurfaceExactReadings.lean#L200) fixes the scaled integer readings modulo the current modulus even at primes dividing the scale.
2. [Finite survival](../Foundations/NumberTheory/AbelianSurfaces/PointCounts/SurfaceThread.lean#L41) retains these readings as further places enter the population.
3. [Marked extension](../Foundations/NumberTheory/AbelianSurfaces/ATG/OrbitAssembly.lean#L139) couples the real frame to the finite profile. The inverse finite action cancels the scalar ambiguity at the mark. Pages 14–17 derive the transport formula and the simple quotient.
4. [The GL₄ specialization](../Foundations/NumberTheory/AbelianSurfaces/PointCounts/GlobalGLnModularity.lean#L882) applies the general linear theorem to the quartic from the same model. Page 18 works through the two normalizations.

## Individual sheets and averages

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

The [earlier manuscript from Boyang Hu’s project](https://github.com/Rogerhu12/math-preprints/tree/3499dfb5e19eae8af91900e5fe8e4328da9d177f/abelian-surfaces)
uses the labels below. The table distinguishes the exact calculations
in the project from the earlier manuscript framing.

| Manuscript step | Lean calculation and scope |
| --- | --- |
| Full marked modules before augmentation, `dqc:diagram` | `slot_bijection` indexes every right sheet. `full_population` and `signed_survival` retain the arithmetic thread and the diagonal indicator on the same growing windows. |
| Separation of the output row, `prop:scalar-two-taylor-return`, equation (3) | `signed_minor` gives a nonzero two-by-two determinant on the mean and detailed sections. Their difference kills every mixed history total and survives a sheet difference. |
| Common level for all selected tests | [recover_all](../Foundations/NumberTheory/AbelianSurfaces/PointCounts/SurfaceRefinement.lean) uses $K_n=K\cap\bigcap_b b K b^{-1}$ with one representative per right sheet in the window. |
| Local unramified Hecke eigenspace and Satake matching | The local proof uses `iwasawa`, `phi_hecke_eigen` and `exists_satake_params`. The three coset sums are computed in `localHecke_zero_eigen`, `localHecke_one_eigen` and `localHecke_two_eigen`. |
| Marked section over ℚ | The theorem `PointCounts.unconditional_surface_modularity` returns a normalized algebraic section at the integral level, its central character and a simple quotient. |

## Where the analytic criterion enters

The [analytic rank theorem](../Foundations/NumberTheory/AbelianSurfaces/ATG/Rank.lean#L179) is a separate equivalence. Fix the first-level datum, the level subgroup and the allowed places. The reduced columns already satisfy the central equation. A common mark must raise the rank for every finite collection of transformation rows and both remaining Hecke families. Theorem 3 on page 31 of the paper states the criterion. Pages 27–30 derive its ingredients.

## Source files and audits

- [Hecke.lean](../Foundations/NumberTheory/AbelianSurfaces/LocalHecke/Hecke.lean) gives the local triangular decomposition, character and Satake parameter calculations.
- [Cosets.lean](../Foundations/NumberTheory/AbelianSurfaces/LocalHecke/Cosets.lean) constructs the representatives and computes the eigenvalues for GSp₄ and GLₙ.
- [SurfaceReadingAudit.lean](../Foundations/NumberTheory/AbelianSurfaces/PointCounts/SurfaceReadingAudit.lean) checks declaration dependencies. The [surface build](../scripts/build_surface_modularity.sh) and [GLₙ build](../scripts/build_langlands.sh) run the corresponding axiom audits.
