import Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrimeSupport

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime.Support
open Betti NumberField Places ArithmeticDiagram Central Rat.HeightOneSpectrum
open scoped NumberField.AdeleRing Classical
noncomputable section
local notation "R" => 𝔸ᶠ[ℚ]

theorem principal_multiplier (k : GroupAt) (hk : k ∈ principalFour) :
    PrincipalUnit (multiplier R k) := by
  let u := multiplier R k
  have integral : u.val ∈ intSubring ℚ := hk.1.2.2.1
  have inv : u⁻¹.val ∈ intSubring ℚ := by
    unfold u
    rw [← map_inv]
    exact hk.1.2.2.2
  constructor
  · intro w
    have e : u.val w * u⁻¹.val w = 1 :=
      congrArg (fun x : R => x w) u.val_inv
    have le : Valued.v (u⁻¹.val w) ≤ 1 := inv w
    exact le_antisymm (integral w)
      (calc
        1 = Valued.v (u.val w * u⁻¹.val w) := by rw [e,map_one]
        _ ≤ Valued.v (u.val w) := by rw [map_mul]; exact mul_le_of_le_one_right zero_le le)
  intro w hw
  rw [four_value hw]
  exact (hk.2 w hw).2

variable {p : ℕ} {bad : Finset (Surface.Place ℚ)} (v : Surface.Away ℚ p bad)

theorem residue_one (odd : 2 < ThetaTest.prime v) (q : ℚˣ) (pos : 0 < (q.val : ℝ))
    (eq : component (ThetaTest.symbol v false) = rational q) :
    (4 : ℤ) ∣ (Surface.placesNorm ℚ p bad v : ℤ) - 1 := by
  let π := localUniformizer ℚ v.val
  have mem : (scalarMap q)⁻¹ * π ∈ units := (QuotientGroup.eq.mp eq.symm)
  obtain ⟨k,hk,e⟩ := mem
  let u := multiplier R k
  have hu : PrincipalUnit u := principal_multiplier _ hk
  have factor : localUniformizer ℚ v.val = scalarMap q * u := by
    unfold u
    rw [e,mul_inv_cancel_left]
  let N := Surface.placesNorm ℚ p bad v
  have sq : q.val^2 = (N : ℚ)^2 := by
    exact_mod_cast signed_norm v.val q u hu factor
  have qN : q.val = (N : ℚ) := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ sq with ok|neg
    · exact ok
    have positive : 0 < q.val := by exact_mod_cast pos
    exact (positive.not_ge (neg.trans_le (neg_nonpos.mpr (Nat.cast_nonneg N)))).elim
  have cap (w : RatPlace) (hw : w ∈ fourSupport) :
      Valued.v (algebraMap ℚ (w.adicCompletion ℚ) ((N : ℚ)-1)) ≤
        WithZero.exp (-(fourDepth w : ℤ)) := by
    have ne : w ≠ SpinSheets.loc v.val := fun same => ThetaTest.off_support v odd (same ▸ hw)
    have loc : (localUniformizer ℚ v.val).val w = 1 :=
      RestrictedProduct.mulSingle_eq_of_ne _ _ ne
    rw [factor] at loc
    change algebraMap ℚ (w.adicCompletion ℚ) q.val * u.val w = 1 at loc
    rw [qN,map_natCast] at loc
    rw [map_sub,map_one,map_natCast,← four_value hw]
    have diff : (N : w.adicCompletion ℚ) - 1 = (N : w.adicCompletion ℚ) * (1-u.val w) := by
      rw [mul_sub,mul_one,loc]
    have int : Valued.v (N : w.adicCompletion ℚ) ≤ 1 :=
      show (N : w.adicCompletion ℚ) ∈ w.adicCompletionIntegers ℚ from
        natCast_mem (w.adicCompletionIntegers ℚ) N
    rw [diff,map_mul,Valuation.map_sub_swap]
    exact (mul_le_of_le_one_left zero_le int).trans (hu.2 w hw)
  have val : algebraMap ℚ R ((N:ℚ)-1) ∈ intSubring ℚ := by
    rw [map_sub,map_natCast,map_one]
    exact (intSubring ℚ).sub_mem (natCast_mem (intSubring ℚ) _) (intSubring ℚ).one_mem
  obtain ⟨z,hz⟩ := rational_multiple_four val cap
  refine ⟨z,?_⟩
  change (N:ℤ)-1 = 4*z
  exact_mod_cast hz

#print axioms principal_multiplier
#print axioms residue_one
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime.Support
