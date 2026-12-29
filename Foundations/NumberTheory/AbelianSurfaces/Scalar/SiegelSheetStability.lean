import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelOpposite

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti.ThetaTest
open Matrix NumberField IsDedekindDomain Places ArithmeticDiagram SpinSheets
open scoped NumberField.AdeleRing Classical
noncomputable section
local notation "R" => 𝔸ᶠ[ℚ]
variable {p : ℕ} {bad : Finset (Surface.Place ℚ)} (v : Surface.Away ℚ p bad)
local notation "U₀" => loc v.val
local notation "P" => πv v.val
local notation "pi₀" => localUniformizer ℚ v.val

theorem shift_away (d : ℕ) (m : Bool) (w : RatPlace) (away : w ≠ U₀)
    {g h : FinitePart ℚ}
    (e : g * (symbol v m * opposite v d) = (symbol v m * opposite v d) * h) :
    mat w g = mat w h := by
  have unit : (pi₀).val w = 1 := RestrictedProduct.mulSingle_eq_of_ne _ _ away
  have eq := congrArg (mat w) e
  rw [mat_mul _ g,mat_mul _ _ h,total_mat,unit] at eq
  simpa using eq

private theorem weighted_integral {w : RatPlace} {a x y : Deck.Loc w}
    (nz : a ≠ 0) (unit : Valued.v a ≤ 1) {n r s : ℕ} (step : r ≤ n+s)
    (old : Valued.v x ≤ Valued.v (a^n)) (eq : x * a^s = a^r * y) :
    Valued.v y ≤ 1 := by
  have pos := (Valuation.ne_zero_iff Valued.v).mpr (pow_ne_zero r nz)
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne zero_le (Ne.symm pos))
  rw [mul_one,← map_mul,← eq,map_mul]
  refine (mul_le_mul_of_nonneg_right old zero_le).trans ?_
  rw [← map_mul,← pow_add,map_pow,map_pow]
  exact pow_le_pow_of_le_one zero_le unit step

theorem shift_integral (hp : 2 < prime v) (d : ℕ) (hd : 0 < depth v.val d)
    (m : Bool) {g h : FinitePart ℚ}
    (hg : g ∈ translationLevel (moves (tower v d)))
    (e : g * (symbol v m * opposite v d) = (symbol v m * opposite v d) * h)
    (i j : Index) : (standard R h).val i j ∈ intSubring ℚ := by
  have base := ((translationLevel_iff _ _).mp hg).1
  intro w
  change Valued.v (mat w h i j) ≤ 1
  by_cases atPrime : w = U₀
  · subst w
    have nz : P ≠ 0 := (Valuation.ne_zero_iff Valued.v).mp (by
      have e1 := val_pow v.val 1
      rw [pow_one] at e1
      rw [e1]
      exact WithZero.exp_ne_zero)
    have unit : Valued.v P ≤ 1 := by
      have e1 := val_pow v.val 1
      rw [pow_one] at e1
      rw [e1,← WithZero.exp_zero]
      exact WithZero.exp_le_exp.mpr (by norm_num)
    have eq := congrArg (mat U₀) e
    rw [mat_mul _ g,mat_mul _ _ h,total_mat] at eq
    have val := congrArg (fun M : Four (Deck.Loc U₀) => M i j) eq
    simp only [Matrix.mul_diagonal,Matrix.diagonal_mul] at val
    by_cases same : i = j
    · subst j
      have old : Valued.v (mat U₀ g i i) ≤ Valued.v (P^0) := by
        rw [pow_zero,map_one]
        exact cap_of_level base _ _ _
      exact weighted_integral nz unit (Nat.le_add_left _ 0) old val
    exact weighted_integral nz unit (spread hd m i j) (entry_depth_at v hp d hg i j same) val
  rw [← shift_away v d m w atPrime e]
  exact cap_of_level base _ _ _

theorem stable (hp : 2 < prime v) (d : ℕ) (hd : 0 < depth v.val d)
    (m : Bool) {g : FinitePart ℚ} (hg : g ∈ translationLevel (moves (tower v d))) :
    let t := symbol v m * opposite v d
    t⁻¹ * g * t ∈ principalFour := by
  intro t
  let h := t⁻¹ * g * t
  have e : g*t = t*h := by unfold h; rw [← mul_assoc t,mul_inv_cancel_left]
  have inv : g⁻¹*t = t*h⁻¹ := by
    apply mul_left_cancel (a := g)
    rw [mul_inv_cancel_left,← mul_assoc,e,mul_inv_cancel_right]
  have mu : multiplier R h = multiplier R g := by
    unfold h
    rw [map_mul,map_mul,map_inv,mul_comm _ (multiplier R g),mul_assoc,inv_mul_cancel,mul_one]
  have lev := ((translationLevel_iff _ _).mp hg).1
  refine ⟨⟨shift_integral v hp d hd m hg e, shift_integral v hp d hd m
    ((translationLevel (moves (tower v d))).inv_mem hg) inv,?_,?_⟩,?_⟩
  · change (multiplier R h).val ∈ _
    rw [mu]
    exact lev.1.2.2.1
  · change (multiplier R h⁻¹).val ∈ _
    rw [map_inv,mu,← map_inv]
    exact lev.1.2.2.2
  intro w hw
  have ne : w ≠ U₀ := fun eq => off_support v hp (eq ▸ hw)
  have same := shift_away v d m w ne e
  constructor
  · intro i j
    change Valued.v (mat w h i j - _) ≤ _
    rw [← same]
    exact (lev.2 w hw).1 i j
  change Valued.v ((multiplier R h).val w - 1) ≤ _
  rw [mu]
  exact (lev.2 w hw).2

#print axioms stable
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti.ThetaTest
