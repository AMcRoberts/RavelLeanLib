import Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrimeSpinAction

/-! The character of the two multiplier components at level four. -/
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime.Support
open Betti NumberField Places ArithmeticDiagram Central Rat.HeightOneSpectrum
open Surface Filter Topology
open scoped Classical
noncomputable section

theorem norm_eq_generator (v : Surface.Place ℚ) :
    Surface.cardinal ℚ v = natGenerator (placeSpectrum ℚ v) := by
  let w := placeSpectrum ℚ v
  have span : w.asIdeal = Ideal.span {(natGenerator w : 𝓞 ℚ)} := by
    ext y
    obtain ⟨a,rfl⟩ := Rat.int_algebraMap_surjective (𝓞 ℚ) y
    rw [Ideal.mem_span_singleton]
    change (a : 𝓞 ℚ) ∈ w.asIdeal ↔ (natGenerator w : 𝓞 ℚ) ∣ (a : 𝓞 ℚ)
    rw [Central.member]
    have e := map_dvd_iff (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))
      (a := (natGenerator w : 𝓞 ℚ)) (b := (a : 𝓞 ℚ))
    simpa using e
  have h : Ideal.absNorm w.asIdeal = Surface.cardinal ℚ v := by
    rw [Ideal.absNorm_apply,Surface.cardinal]
    rfl
  rw [← h,span,Ideal.absNorm_span_natCast,NumberField.RingOfIntegers.rank,Module.finrank_self,pow_one]

def overPrime (r : Nat.Primes) : Surface.Place ℚ :=
  let w := primesEquiv.symm r
  ⟨w.asIdeal,w.isMaximal⟩

theorem overPrime_norm (r : Nat.Primes) : Surface.cardinal ℚ (overPrime r) = r.val := by
  rw [norm_eq_generator]
  exact congrArg Subtype.val (primesEquiv.apply_symm_apply r)

abbrev FourUnits := (ZMod (2^2))ˣ

def residue : baseSubgroup ℚ →* FourUnits :=
  (Units.map (PadicInt.toZModPow (p := 2) 2).toMonoidHom).comp
    (((cyclotomicCharacter Closure 2).comp (MulSemiringAction.toRingAut Galois Closure)).comp
      (baseSubgroup ℚ).subtype)

theorem two_signs : ∀ a : FourUnits, a = 1 ∨ a = -1 := by decide

def sign (E : Type) [Field E] : FourUnits →* E where
  toFun a := if a = 1 then 1 else -1
  map_one' := if_pos rfl
  map_mul' a b := by
    have diff : (-1 : FourUnits) ≠ 1 := by decide
    rcases two_signs a with rfl|rfl <;> rcases two_signs b with rfl|rfl <;>
      simp [diff]

def twist (E : Type) [Field E] : baseSubgroup ℚ →* E := (sign E).comp residue

theorem twist_continuous (E : Type) [Field E] [TopologicalSpace E] :
    Continuous (twist E) := by
  let H := ((cyclotomicCharacter Closure 2).comp (MulSemiringAction.toRingAut Galois Closure)).comp
    (baseSubgroup ℚ).subtype
  have hc : Continuous H :=
    (cyclotomicCharacter.continuous 2 ℚ Closure).comp continuous_subtype_val
  have cont : Continuous (fun g => (H g).val) := Units.continuous_val.comp hc
  rw [continuous_iff_continuousAt]
  intro g
  have near : ∀ᶠ y in 𝓝 g, residue y = residue g := by
    have small := cont.continuousAt (x := g) |>.eventually
      (Metric.ball_mem_nhds (H g).val (show 0 < (2:ℝ)^(-(2:ℤ)) from
        zpow_pos (by norm_num) _))
    filter_upwards [small] with y hy
    apply Units.ext
    change PadicInt.toZModPow 2 (H y).val = PadicInt.toZModPow 2 (H g).val
    rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker,PadicInt.ker_toZModPow,
      ← PadicInt.norm_le_pow_iff_mem_span_pow,← dist_eq_norm]
    exact le_of_lt (Metric.mem_ball.mp hy)
  exact continuousAt_const.congr (near.mono fun y h => congrArg (sign E) h.symm)

theorem residue_frob {v : Surface.Place ℚ} (away : (2 : 𝓞 ℚ) ∉ v.val) :
    (residue ⟨chosenFrob ℚ v,frob_over_base ℚ v⟩).val * (Surface.cardinal ℚ v : ZMod (2^2)) = 1 := by
  have eq := congrArg (PadicInt.toZModPow 2)
    (cyclotomic_value ℚ 2 v (by simpa using away))
  rw [map_mul,map_natCast,map_one] at eq
  exact eq

theorem twist_nontrivial (E : Type) [Field E] [CharZero E] : twist E ≠ 1 := by
  let r : Nat.Primes := ⟨3,by decide⟩
  let v := overPrime r
  let g : baseSubgroup ℚ := ⟨chosenFrob ℚ v,frob_over_base ℚ v⟩
  have away : (2 : 𝓞 ℚ) ∉ v.val := by
    intro h
    have d := (Central.member (placeSpectrum ℚ v) 2).mp (by norm_num; exact h)
    rw [← norm_eq_generator,overPrime_norm] at d
    exact (by decide : ¬ (3:ℤ) ∣ 2) d
  have ne : residue g ≠ 1 := by
    intro h
    have e : (residue g).val * (Surface.cardinal ℚ v : ZMod (2^2)) = 1 := residue_frob away
    rw [h,overPrime_norm] at e
    exact (by decide : ¬ (1:FourUnits).val * ((3:ℕ) : ZMod (2^2)) = 1) e
  intro one
  have h : (if residue g = 1 then (1:E) else -1) = 1 := DFunLike.congr_fun one g
  rw [if_neg ne] at h
  exact (by norm_num : (-1:E) ≠ 1) h

def twoPlace := overPrime ⟨2,Nat.prime_two⟩

theorem off_two (v : Surface.Place ℚ) (ne : v ≠ twoPlace) :
    2 < natGenerator (placeSpectrum ℚ v) ∧ (2 : 𝓞 ℚ) ∉ v.val := by
  let w := placeSpectrum ℚ v
  have notTwo : natGenerator w ≠ 2 := by
    intro h
    have same : w = primesEquiv.symm ⟨2,Nat.prime_two⟩ :=
      primesEquiv.injective ((show primesEquiv w = ⟨2,Nat.prime_two⟩ from Subtype.ext h).trans
        (primesEquiv.apply_symm_apply ⟨2,Nat.prime_two⟩).symm)
    exact ne (Subtype.ext (congrArg (fun a : RatPlace => a.asIdeal) same))
  refine ⟨lt_of_le_of_ne (prime_natGenerator w).two_le notTwo.symm,?_⟩
  intro hit
  have d := (Central.member w 2).mp (by norm_num; exact hit)
  exact notTwo ((Nat.prime_dvd_prime_iff_eq (prime_natGenerator w) Nat.prime_two).mp
    (Int.ofNat_dvd.mp d))

theorem sign_at_place (E : Type) [Field E] {p : ℕ} {bad : Finset (Surface.Place ℚ)}
    (v : Away ℚ p bad) (ne : v.val ≠ twoPlace) :
    twist E (goodElement ℚ bad v) = 1 ∨
      twist E (goodElement ℚ bad v) = -1 ∧ ChangesClass v := by
  let g := goodElement ℚ bad v
  change (if residue g = 1 then (1:E) else -1) = 1 ∨
    (if residue g = 1 then (1:E) else -1) = -1 ∧ _
  by_cases hit : residue g = 1
  · exact Or.inl (if_pos hit)
  obtain ⟨gt,away⟩ := off_two v.val ne
  refine Or.inr ⟨if_neg hit,gt,?_⟩
  intro dvd
  apply hit
  have eq : (residue g).val * (placesNorm ℚ p bad v : ZMod (2^2)) = 1 :=
    residue_frob away
  have val : ((placesNorm ℚ p bad v : ℤ) - 1 : ℤ) = 4 * dvd.choose := dvd.choose_spec
  have e := congrArg (fun x : ℤ => (x : ZMod (2^2))) val
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_one,Int.cast_mul,
    show ((4:ℤ) : ZMod (2^2)) = 0 by decide,zero_mul,sub_eq_zero] at e
  rw [e,mul_one] at eq
  exact Units.ext eq

#print axioms sign_at_place
#print axioms norm_eq_generator
#print axioms residue_frob
#print axioms twist_nontrivial
#print axioms twist_continuous
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime.Support
