import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelSpinSheets

/-! Separate a local scalar uniformizer over the rationals into a rational
scalar and a finite unit. The sign is fixed at the prime over two. -/
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti.Central
open Matrix NumberField IsDedekindDomain Places ArithmeticDiagram Rat.HeightOneSpectrum
open scoped NumberField.AdeleRing Classical WithZero
noncomputable section
local notation "R" => 𝔸ᶠ[ℚ]

theorem member (w : RatPlace) (n : ℤ) :
    (n : 𝓞 ℚ) ∈ w.asIdeal ↔ (natGenerator w : ℤ) ∣ n := by
  rw [← Ideal.mem_span_singleton,span_natGenerator]
  have e := Ideal.apply_mem_of_equiv_iff (I := w.asIdeal) (f := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))
    (x := (n : 𝓞 ℚ))
  rw [map_intCast,Int.cast_id] at e
  exact e.symm

theorem int_small (w : RatPlace) (n : ℤ) :
    Valued.v (n : w.adicCompletion ℚ) < 1 ↔ (natGenerator w : ℤ) ∣ n := by
  rw [← member,← w.valuation_lt_one_iff_mem (K := ℚ),← val_global]
  simp

theorem gen_val (w : RatPlace) :
    Valued.v (natGenerator w : w.adicCompletion ℚ) = WithZero.exp (-1:ℤ) := by
  let z : 𝓞 ℚ := natGenerator w
  have span : w.asIdeal = Ideal.span {z} := by
    ext x
    obtain ⟨n,rfl⟩ := Rat.int_algebraMap_surjective (𝓞 ℚ) x
    rw [Ideal.mem_span_singleton]
    change (n : 𝓞 ℚ) ∈ w.asIdeal ↔ z ∣ (n : 𝓞 ℚ)
    rw [member]
    have e := map_dvd_iff (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) (a := z) (b := (n : 𝓞 ℚ))
    simpa [z] using e
  have eq : Valued.v (natGenerator w : w.adicCompletion ℚ) = w.intValuation z := by
    rw [← w.valuation_of_algebraMap (K := ℚ),← val_global]
    simp [z]
  rw [eq]
  apply le_antisymm
  · have e := (w.intValuation_le_pow_iff_mem z 1).mpr (by
      rw [pow_one,span]; exact Ideal.subset_span (Set.mem_singleton z))
    simpa using e
  obtain ⟨π,hπ⟩ := w.intValuation_exists_uniformizer
  have mem : π ∈ Ideal.span {z} := by
    rw [← span,← w.intValuation_lt_one_iff_mem,hπ,← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.mpr (by decide)
  obtain ⟨u,eu⟩ := Ideal.mem_span_singleton.mp mem
  rw [← hπ,eu,map_mul]
  exact mul_le_of_le_one_right zero_le (w.intValuation_le_one u)

theorem gen_else (w u : RatPlace) (ne : u ≠ w) :
    Valued.v (natGenerator w : u.adicCompletion ℚ) = 1 := by
  have miss : (natGenerator w : 𝓞 ℚ) ∉ u.asIdeal := by
    intro hit
    have dvd := (member u (natGenerator w)).mp (by simpa using hit)
    have same := (Nat.prime_dvd_prime_iff_eq (prime_natGenerator u)
      (prime_natGenerator w)).mp (Int.ofNat_dvd.mp dvd)
    exact ne (primesEquiv.injective (Subtype.ext same))
  have h := (u.valuation_eq_one_iff_notMem (K := ℚ)).mpr miss
  rw [← val_global] at h
  simpa using h

def globalPrime (w : RatPlace) : ℚˣ :=
  Units.mk0 (natGenerator w) (by exact_mod_cast (prime_natGenerator w).ne_zero)

def scalarMap := Units.map (algebraMap ℚ R).toMonoidHom

def residueUnit (v : Surface.Place ℚ) : Rˣ :=
  localUniformizer ℚ v * (scalarMap (globalPrime (placeSpectrum ℚ v)))⁻¹

theorem unit_val (v : Surface.Place ℚ) (w : RatPlace) :
    Valued.v ((residueUnit v).val w) = 1 := by
  let u := placeSpectrum ℚ v
  have localEq : Valued.v ((localUniformizer ℚ v).val w) =
      Valued.v (natGenerator u : w.adicCompletion ℚ) := by
    by_cases h : w = u
    · subst w
      rw [gen_val]
      change Valued.v (SpinSheets.πv v) = _
      simpa only [pow_one, Nat.cast_one] using SpinSheets.val_pow v 1
    rw [gen_else u w h,show (localUniformizer ℚ v).val w = 1 from
      RestrictedProduct.mulSingle_eq_of_ne _ _ h,map_one]
  change Valued.v ((localUniformizer ℚ v).val w *
    algebraMap ℚ (w.adicCompletion ℚ) (↑(globalPrime u)⁻¹ : ℚ)) = 1
  rw [map_mul,localEq,Units.val_inv_eq_inv_val,map_inv₀, map_inv₀,show (globalPrime u).val = (natGenerator u:ℚ) from rfl,
    map_natCast (algebraMap ℚ (w.adicCompletion ℚ))]
  have nz : (natGenerator u : w.adicCompletion ℚ) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ (w.adicCompletion ℚ))]
    exact (map_ne_zero _).mpr (by exact_mod_cast (prime_natGenerator u).ne_zero)
  exact mul_inv_cancel₀ ((Valuation.ne_zero_iff _).mpr nz)

theorem support_two {w : RatPlace} (hw : w ∈ fourSupport) : natGenerator w = 2 := by
  have notInt : quarter w ∉ w.adicCompletionIntegers ℚ :=
    quarter_support_finite.mem_toFinset.mp hw
  rw [HeightOneSpectrum.mem_adicCompletionIntegers] at notInt
  have small : Valued.v ((2:ℤ) : w.adicCompletion ℚ) < 1 := by
    by_contra miss
    apply notInt
    change Valued.v (algebraMap ℚ (w.adicCompletion ℚ) (1/4)) ≤ 1
    rw [map_div₀,map_one,map_ofNat,map_div₀,map_one]
    have two : (1:ℤᵐ⁰) ≤ Valued.v (2 : w.adicCompletion ℚ) := by simpa using le_of_not_gt miss
    rw [show (4 : w.adicCompletion ℚ) = 2*2 by norm_num,map_mul,one_div]
    exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le two two)
  exact (Nat.prime_dvd_prime_iff_eq (prime_natGenerator w) Nat.prime_two).mp
    (Int.ofNat_dvd.mp ((int_small w 2).mp small))
theorem two_value {w : RatPlace} (hw : w ∈ fourSupport) :
    Valued.v (2 : w.adicCompletion ℚ) = WithZero.exp (-1:ℤ) := by
  simpa only [support_two hw,Nat.cast_ofNat] using gen_val w

theorem four_value {w : RatPlace} (hw : w ∈ fourSupport) :
    Valued.v (4 : w.adicCompletion ℚ) = WithZero.exp (-(fourDepth w : ℤ)) := by
  have four : Valued.v (4 : w.adicCompletion ℚ) = WithZero.exp (-2:ℤ) := by
    rw [show (4 : w.adicCompletion ℚ) = 2 * 2 by norm_num, map_mul,two_value hw,
      ← WithZero.exp_add]
    rfl
  have q : Valued.v (quarter w) = WithZero.exp (2:ℤ) := by
    change Valued.v (algebraMap ℚ (w.adicCompletion ℚ) (1/4)) = _
    rw [map_div₀,map_one,map_ofNat,map_div₀,map_one,four,one_div,WithZero.exp_neg,inv_inv]
  rw [four,fourDepth,q,WithZero.log_exp]
  rfl

theorem two_digit {w : RatPlace} (hw : w ∈ fourSupport) (x : w.adicCompletion ℚ)
    (hx : Valued.v x ≤ 1) :
    Valued.v x ≤ Valued.v (2 : w.adicCompletion ℚ) ∨
    Valued.v (x-1) ≤ Valued.v (2 : w.adicCompletion ℚ) := by
  have castSmall {n : ℤ} (div : (2:ℤ) ∣ n) : Valued.v (n : w.adicCompletion ℚ) < 1 := by
    rw [int_small,support_two hw]
    exact div
  have step (a : w.adicCompletion ℚ) (lt : Valued.v a < 1) :
      Valued.v a ≤ Valued.v (2 : w.adicCompletion ℚ) := by
    rw [two_value hw]
    by_cases z : Valued.v a = 0
    · rw [z]; exact zero_le
    rw [← WithZero.exp_zero,← WithZero.log_lt_iff_lt_exp z] at lt
    exact (WithZero.log_le_iff_le_exp z).mp (Int.le_sub_one_of_lt lt)
  have mem : x ∈ w.adicCompletionIntegers ℚ := hx
  obtain ⟨z,close⟩ := Places.approximate w ⟨x,mem⟩
  obtain ⟨n,rfl⟩ := Rat.int_algebraMap_surjective (𝓞 ℚ) z
  have near : Valued.v (x-(n : w.adicCompletion ℚ)) < 1 := by
    rw [Valuation.map_sub_swap]
    simpa using close
  rcases Int.emod_two_eq n with even | odd
  · left
    apply step
    have e := Valued.v.map_add_lt near (castSmall (Int.dvd_of_emod_eq_zero even))
    rwa [sub_add_cancel] at e
  right
  apply step
  have d : (2:ℤ) ∣ n - 1 := Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod,odd]; decide)
  have e := Valued.v.map_add_lt near (castSmall d)
  rwa [Int.cast_sub,Int.cast_one,sub_add_sub_cancel] at e

theorem local_sign {w : RatPlace} (hw : w ∈ fourSupport) (x : w.adicCompletion ℚ)
    (hx : Valued.v x = 1) :
    Valued.v (x-1) ≤ Valued.v (4 : w.adicCompletion ℚ) ∨
    Valued.v (-x-1) ≤ Valued.v (4 : w.adicCompletion ℚ) := by
  have : CharZero (w.adicCompletion ℚ) := charZero_of_injective_algebraMap (algebraMap ℚ (w.adicCompletion ℚ)).injective
  have even : Valued.v (x-1) ≤ Valued.v (2 : w.adicCompletion ℚ) := by
    refine (two_digit hw x hx.le).resolve_left ?_
    rw [hx,two_value hw,← WithZero.exp_zero]
    exact (WithZero.exp_lt_exp.mpr (by decide : (-1:ℤ) < 0)).not_ge
  let y := (1-x)/2
  have iy : Valued.v y ≤ 1 := by
    rw [show y = (1-x)/2 from rfl,map_div₀,Valuation.map_sub_swap]
    exact div_le_one_of_le₀ even zero_le
  have twice (a : w.adicCompletion ℚ) (ha : Valued.v a ≤ Valued.v (2 : w.adicCompletion ℚ)) :
      Valued.v (2*a) ≤ Valued.v (4 : w.adicCompletion ℚ) := by
    rw [show (4 : w.adicCompletion ℚ) = 2 * 2 by norm_num,map_mul,map_mul]
    exact mul_le_mul_of_nonneg_left ha zero_le
  rcases two_digit hw y iy with e | e
  · left
    rw [Valuation.map_sub_swap,show 1-x = 2*y by unfold y; ring]
    exact twice _ e
  right
  rw [show -x-1 = 2*(y-1) by unfold y; ring]
  exact twice _ e


def PrincipalUnit (a : Rˣ) : Prop :=
  (∀ w, Valued.v (a.val w) = 1) ∧
  ∀ w ∈ fourSupport, Valued.v (a.val w - 1) ≤ Valued.v (4 : w.adicCompletion ℚ)

theorem PrincipalUnit.integral {a : Rˣ} (ha : PrincipalUnit a) :
    a.val ∈ intSubring ℚ ∧ a⁻¹.val ∈ intSubring ℚ := by
  constructor
  · intro w
    exact (ha.1 w).le
  intro w
  have eq : a.val w * a⁻¹.val w = 1 :=
    congrArg (fun x : R => x w) a.val_inv
  have e := congrArg Valued.v eq
  rw [map_mul,ha.1,one_mul,map_one] at e
  exact e.le

theorem signed_prime (v : Surface.Place ℚ) :
    ∃ a : ℚˣ, ∃ u : Rˣ, PrincipalUnit u ∧ localUniformizer ℚ v = scalarMap a * u := by
  let a := globalPrime (placeSpectrum ℚ v)
  let u := residueUnit v
  have eq : localUniformizer ℚ v = scalarMap a * u := by
    unfold u residueUnit
    rw [mul_comm (scalarMap a),mul_assoc,inv_mul_cancel,mul_one]
  by_cases pos : PrincipalUnit u
  · exact ⟨a,u,pos,eq⟩
  have miss : ¬ ∀ w ∈ fourSupport, Valued.v (u.val w - 1) ≤ Valued.v (4 : w.adicCompletion ℚ) :=
    fun h => pos ⟨unit_val v,h⟩
  obtain ⟨w,hw,no⟩ := not_forall₂.mp miss
  have neg := (local_sign hw (u.val w) (unit_val v w)).resolve_left no
  refine ⟨-a,-u,⟨?_,?_⟩,?_⟩
  · intro x
    change Valued.v (-(u.val x)) = 1
    rw [Valuation.map_neg]
    exact unit_val v x
  · intro x hx
    have same : x = w := primesEquiv.injective
      (Subtype.ext ((support_two hx).trans (support_two hw).symm))
    subst x
    exact neg
  rw [eq]
  apply Units.ext
  change algebraMap ℚ R a.val * u.val = algebraMap ℚ R (-a.val) * (-u.val)
  rw [map_neg,neg_mul_neg]

theorem signed_norm (v : Surface.Place ℚ) (a : ℚˣ) (u : Rˣ)
    (hu : PrincipalUnit u) (eq : localUniformizer ℚ v = scalarMap a * u) :
    (a.val : ℂ) ^ 2 = (Surface.cardinal ℚ v : ℂ) ^ 2 := by
  have h := finiteIdeleNorm_localUniformizer ℚ v
  rw [eq,map_mul,finiteIdeleNorm_eq_one_of_int ℚ hu.integral.1 hu.integral.2,mul_one,
    scalarMap,finiteIdeleNorm_algebraMap] at h
  have raw : ((|(Algebra.norm ℚ) a.val| : ℚ) : ℝ) = (Surface.cardinal ℚ v : ℝ) := by
    have rev := congrArg Inv.inv h
    rw [Rat.cast_inv,inv_inv,inv_inv] at rev
    exact rev
  have normEq : (Algebra.norm ℚ) a.val = a.val :=
    congrArg (fun f : ℚ →* ℚ => f a.val) (Algebra.norm_self ℚ)
  have val : |(a.val : ℝ)| = (Surface.cardinal ℚ v : ℝ) := by
    rwa [normEq,Rat.cast_abs] at raw
  have sqr := congrArg (fun x : ℝ => x^2) val
  rw [sq_abs] at sqr
  exact_mod_cast (show a.val ^ 2 = (Surface.cardinal ℚ v : ℚ)^2 by exact_mod_cast sqr)

#print axioms signed_prime
#print axioms signed_norm
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti.Central
