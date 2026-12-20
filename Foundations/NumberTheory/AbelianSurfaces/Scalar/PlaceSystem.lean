/- Ravel Project, various models
Prime-indexed Tate and cyclotomic readings. A single absolute
Frobenius lift is used at every precision and coefficient prime. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SurfaceFrobenius
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CoefficientEmbedding
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SurfaceSpin

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open NumberField Matrix Betti
noncomputable section

variable (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]

/-- In geometric convention the cyclotomic character is the
inverse of the residue cardinality. This equality is integral. -/
theorem cyclotomic_value (v : Place F) (good : (p : 𝓞 F) ∉ v.val) :
    (cyclotomicCharacter Closure p (chosenFrob F v).toRingEquiv).val *
      (cardinal F v : ℤ_[p]) = 1 := by
  have enough (i : ℕ) : HasEnoughRootsOfUnity Closure (p^i) := by
    have : NeZero ((p^i : ℕ) : Closure) := by
      exact ⟨by exact_mod_cast (pow_ne_zero i (Fact.out : p.Prime).ne_zero)⟩
    exact IsSepClosed.hasEnoughRootsOfUnity Closure _
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Closure (p^n)
  have he := chosen_prime_power F v p n good z hz.pow_eq_one
  have hspec := cyclotomicCharacter.spec p (chosenFrob F v).toRingEquiv z hz.pow_eq_one
  change (chosenFrob F v) z = _ at hspec
  rw [hspec,← pow_mul] at he
  have hd := (hz.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq.mp
    (he.trans (pow_one z).symm)
  rw [← hz.eq_orderOf] at hd
  have e := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hd
  rw [Nat.cast_mul,ZMod.natCast_zmod_val,Nat.cast_one] at e
  rw [map_mul,map_natCast,map_one]
  exact e

def cohomologicalMultiplier (v : Place F) : ℚ_[p] :=
  algebraMap ℤ_[p] ℚ_[p] ((cyclotomicCharacter Closure p
    (chosenFrob F v).toRingEquiv)⁻¹).val

theorem multiplier_value (v : Place F) (good : (p : 𝓞 F) ∉ v.val) :
    cohomologicalMultiplier F p v = cardinal F v := by
  let u := cyclotomicCharacter Closure p (chosenFrob F v).toRingEquiv
  have h : u.val * (cardinal F v : ℤ_[p]) = 1 := cyclotomic_value F p v good
  have inv : (↑u⁻¹ : ℤ_[p]) = cardinal F v := by
    apply u.isUnit.mul_left_cancel
    rw [Units.mul_inv,h]
  change algebraMap ℤ_[p] ℚ_[p] (↑u⁻¹ : ℤ_[p]) = _
  rw [inv,map_natCast]

abbrev Away (F : Type) [Field F] (p : ℕ) (bad : Finset (Place F)) :=
  {v : Place F // (p : 𝓞 F) ∉ v.val ∧ v ∉ bad}

variable (bad : Finset (Place F))
def placesFrob (v : Away F p bad) : Galois := chosenFrob F v.val
def placesNorm (v : Away F p bad) : ℕ := cardinal F v.val

omit [Fact p.Prime] in
theorem positive (v : Away F p bad) : 0 < placesNorm F p bad v :=
  lt_trans Nat.zero_lt_one (cardinal_gt_one F v.val)

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
