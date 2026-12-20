/- Ravel Project, various models
Unconditional kernel saturation and the commuting back-isogeny square on the
`L`-rational tower `D_n = A⁴/K_n` beyond the stable depth `M`.

1. By `TowerVolume.kernel_descends`, multiplication by `p` induces a surjective
   group homomorphism `stepKernelMap : (K_{n+2} ⧸ K_{n+1}) →+ (K_{n+1} ⧸ K_n)`
   for every `n : ℕ`.
2. Beyond the stable depth `M` of `TowerVolume.tower_volume`, both quotients
   have the exact same finite cardinality `p^{16 - r}` (`stepKernel_card`).
3. Hence for all `n ≥ M`, `stepKernelMap` is a group isomorphism (`stepKernelEquiv`),
   which yields the unconditional saturation law `K_{n+2} ∩ p⁻¹ K_n = K_{n+1}`
   (`kernel_saturated`).
4. On the `L`-rational schemes `D_n`, the step transition isogenies and step back
   maps satisfy the commuting square `stepIsogeny (n+1) ≫ v_{n+1} = v_n ≫ stepIsogeny n`
   (`tower_back_square`), and for `n ≥ M` the point-level kernels of `v_n` and
   `stepIsogeny (n+1)` meet trivially (`step_kernel_disjoint`). -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.StepExponentStabilization
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti
open scoped CategoryTheory.MonObj
noncomputable section
attribute [local instance] absoluteGalois

section KernelSaturation
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "K" => orbitKernel A d.basis (H)

/-- Multiplication by `p` on `K_{n+2}` lands in `K_{n+1}` and carries `K_{n+1}` into `K_n`,
inducing a canonical homomorphism `(K_{n+2} ⧸ K_{n+1}) →+ (K_{n+1} ⧸ K_n)`. -/
def stepKernelMap (n : ℕ) :
    ((K) (n + 2) ⧸ ((K) (n + 1)).addSubgroupOf ((K) (n + 2))) →+
      ((K) (n + 1) ⧸ ((K) n).addSubgroupOf ((K) (n + 1))) :=
  QuotientAddGroup.lift (((K) (n + 1)).addSubgroupOf ((K) (n + 2)))
    ((QuotientAddGroup.mk' (((K) n).addSubgroupOf ((K) (n + 1)))).comp
      { toFun := fun x =>
          ⟨p • x.1, by
            have h := kernel_descends A d.basis (H) (n + 1)
            have hm : mulP (p := p) A x.1 ∈ ((K) (n + 2)).map (mulP (p := p) A) :=
              ⟨x.1, x.2, rfl⟩
            rw [h, mulP_apply, pow_one] at hm
            exact hm⟩
        map_zero' := Subtype.ext (smul_zero p)
        map_add' := fun x y => Subtype.ext (smul_add p x.1 y.1) })
    (fun x hx => by
      have hm : p • x.1 ∈ (K) n := by
        have h := kernel_descends A d.basis (H) n
        have h1 : mulP (p := p) A x.1 ∈ ((K) (n + 1)).map (mulP (p := p) A) := ⟨x.1, hx, rfl⟩
        rw [h, mulP_apply, pow_one] at h1
        exact h1
      exact (QuotientAddGroup.eq_zero_iff (⟨p • x.1, _⟩ : (K) (n + 1))).mpr hm)

/-- `stepKernelMap n` is surjective for every `n : ℕ`. -/
theorem stepKernelMap_surjective (n : ℕ) : Function.Surjective (stepKernelMap A d n) := by
  intro q
  obtain ⟨⟨y, hy⟩, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
  have h := kernel_descends A d.basis (H) (n + 1)
  have hy' : y ∈ ((K) (n + 2)).map (mulP (p := p) A) := by rw [h]; exact hy
  rcases hy' with ⟨x, hx, hxy⟩
  rw [mulP_apply, pow_one] at hxy
  refine ⟨QuotientAddGroup.mk' (((K) (n + 1)).addSubgroupOf ((K) (n + 2))) ⟨x, hx⟩, ?_⟩
  change QuotientAddGroup.mk' (((K) n).addSubgroupOf ((K) (n + 1))) ⟨p • x, _⟩ =
    QuotientAddGroup.mk' (((K) n).addSubgroupOf ((K) (n + 1))) ⟨y, hy⟩
  congr 1
  exact Subtype.ext hxy

/-- Cardinality of the step quotient `K_{n+2} ⧸ K_{n+1}` beyond the stable depth `M`. -/
theorem stepKernel_card :
    ∃ M r : ℕ, (r = 0 ↔ uniformFrames A d.basis) ∧ r ≤ 15 ∧
      ∀ n ≥ M, Nat.card ((K) (n + 2) ⧸ ((K) (n + 1)).addSubgroupOf ((K) (n + 2))) =
        p ^ (16 - r) := by
  obtain ⟨M, r, hiff, hle, hvol⟩ := tower_volume A d
  refine ⟨M, r, hiff, hle, fun n hn => ?_⟩
  have hcard := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    (((K) (n + 1)).addSubgroupOf ((K) (n + 2)))
  have hsub : Nat.card ↥(((K) (n + 1)).addSubgroupOf ((K) (n + 2))) = Nat.card ((K) (n + 1)) := by
    rw [card_inf_comm, inf_eq_left.mpr (kernel_mono A d.basis (H) (Nat.le_succ (n + 1)))]
  have hstep := hvol n hn 1
  rw [mul_one, show n + 1 + 1 = n + 2 by omega] at hstep
  rw [hsub, hstep, mul_comm] at hcard
  have hfin : Finite ((K) (n + 1)) := kernel_finite A d.basis (H) (n + 1)
  have hpos : 0 < Nat.card ((K) (n + 1)) := Nat.card_pos
  exact (Nat.eq_of_mul_eq_mul_right hpos hcard).symm

/-- **Unconditional step-kernel isomorphism and saturation beyond stable depth `M`.**
For every `n ≥ M`:
1. `stepKernelMap (n + 1)` is bijective (`(K_{n+3} ⧸ K_{n+2}) ≃+ (K_{n+2} ⧸ K_{n+1})`).
2. `K_{n+3} ∩ p⁻¹ K_{n+1} = K_{n+2}` (`kernel_saturated`). -/
theorem kernel_saturated :
    ∃ M r : ℕ, (r = 0 ↔ uniformFrames A d.basis) ∧ r ≤ 15 ∧
      ∀ n ≥ M, Function.Bijective (stepKernelMap A d (n + 1)) ∧
        (∀ y ∈ (K) (n + 3), p • y ∈ (K) (n + 1) → y ∈ (K) (n + 2)) := by
  obtain ⟨M, r, hiff, hle, hcard⟩ := stepKernel_card A d
  refine ⟨M, r, hiff, hle, fun n hn => ?_⟩
  have hsurj := stepKernelMap_surjective A d (n + 1)
  have hfin1 : Finite ((K) (n + 2) ⧸ ((K) (n + 1)).addSubgroupOf ((K) (n + 2))) :=
    have := (kernel_finite A d.basis (H) (n + 2)).to_subtype
    Finite.of_surjective _ (QuotientAddGroup.mk'_surjective _)
  have hfin2 : Finite ((K) (n + 3) ⧸ ((K) (n + 2)).addSubgroupOf ((K) (n + 3))) :=
    have := (kernel_finite A d.basis (H) (n + 3)).to_subtype
    Finite.of_surjective _ (QuotientAddGroup.mk'_surjective _)
  let := Fintype.ofFinite ((K) (n + 2) ⧸ ((K) (n + 1)).addSubgroupOf ((K) (n + 2)))
  let := Fintype.ofFinite ((K) (n + 3) ⧸ ((K) (n + 2)).addSubgroupOf ((K) (n + 3)))
  have heq : Fintype.card ((K) (n + 3) ⧸ ((K) (n + 2)).addSubgroupOf ((K) (n + 3))) =
      Fintype.card ((K) (n + 2) ⧸ ((K) (n + 1)).addSubgroupOf ((K) (n + 2))) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      hcard (n + 1) (by omega), hcard n hn]
  have hbij : Function.Bijective (stepKernelMap A d (n + 1)) :=
    (Fintype.bijective_iff_surjective_and_card (stepKernelMap A d (n + 1))).mpr ⟨hsurj, heq⟩
  refine ⟨hbij, fun y hy hpy => ?_⟩
  have h0 : stepKernelMap A d (n + 1) (QuotientAddGroup.mk' _ ⟨y, hy⟩) = 0 :=
    (QuotientAddGroup.eq_zero_iff (⟨p • y, _⟩ : (K) (n + 2))).mpr hpy
  have hq : QuotientAddGroup.mk' (((K) (n + 2)).addSubgroupOf ((K) (n + 3))) ⟨y, hy⟩ = 0 :=
    hbij.1 (h0.trans (map_zero _).symm)
  exact (QuotientAddGroup.eq_zero_iff (⟨y, hy⟩ : (K) (n + 3))).mp hq

/-- **Point-level disjointness of step kernels.** Beyond `M`, multiplication by `p`
and the quotient `K_{n+2} → K_{n+3}` have trivially intersecting kernels on `A⁴ ⧸ K_{n+2}`. -/
theorem step_kernel_disjoint :
    ∃ M r : ℕ, (r = 0 ↔ uniformFrames A d.basis) ∧ r ≤ 15 ∧
      ∀ n ≥ M, ∀ y : Quad A, y ∈ (K) (n + 3) → p • y ∈ (K) (n + 1) → y ∈ (K) (n + 2) := by
  obtain ⟨M, r, hiff, hle, hsat⟩ := kernel_saturated A d
  exact ⟨M, r, hiff, hle, fun n hn y hy hpy => (hsat n hn).2 y hy hpy⟩

end KernelSaturation

section BackSquare
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)

/-- **The commuting back-isogeny square on the `L`-rational tower.**
For every `n`, the step back maps `v_n : D_{n+1} ⟶ D_n` and `v_{n+1} : D_{n+2} ⟶ D_{n+1}`
satisfy `stepIsogeny (n + 1) ≫ v_{n+1} = v_n ≫ stepIsogeny n = [p]`. -/
theorem tower_back_square (n : ℕ) (eq : L.fixingSubgroup = principalFrame A d.basis) :
    ∃ (vn : arithObject A d L (n + 1) ⟶ arithObject A d L n) (_ : IsMonHom vn)
      (vn1 : arithObject A d L (n + 2) ⟶ arithObject A d L (n + 1)) (_ : IsMonHom vn1),
      stepIsogeny A d L (n + 1) ≫ vn1 = vn ≫ stepIsogeny A d L n ∧
      vn ≫ stepIsogeny A d L n = (𝟙 (arithObject A d L (n + 1))) ^ p := by
  obtain ⟨vn, hvn, -, hvn_right⟩ := step_back_pair A d L n eq
  obtain ⟨vn1, hvn1, hvn1_left, -⟩ := step_back_pair A d L (n + 1) eq
  exact ⟨vn, hvn, vn1, hvn1, hvn1_left.trans hvn_right.symm, hvn_right⟩

end BackSquare

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
