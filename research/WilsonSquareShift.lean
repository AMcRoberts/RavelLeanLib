import research.LocalWilsonLift

/-! Test the second spin step against the actual period of the theta
section. In a Wilson prefix avoiding the tested place the entire old
word factors as a commuting translation times a right stabilizer. -/
namespace Foundations.Logic.Survival.ExactWilson.Local.ReturnTest
open Foundations.NumberTheory.AbelianSurfaces.Scalar Betti MultiPrime SpinHistory
open MultiPrime.Support Betti.ThetaTest Betti.SpinSheets ArithmeticDiagram
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] MultiPrime.primeFact MultiPrime.finiteCosets MultiPrime.finer
open Matrix NumberField IsDedekindDomain Places
open scoped NumberField.AdeleRing
local notation "R" => 𝔸ᶠ[ℚ]
variable {p : ℕ} {bad : Finset (Surface.Place ℚ)} (v : Surface.Away ℚ p bad)
local notation "S" => symbol v false
local notation "Θ" => adelic principalFour thetaBase.val

theorem slide (x : R) :
    unip x * S = S * unip (x*(localUniformizer ℚ v.val).val) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    let π := localUniformizer ℚ v.val
    let d : Index → Rˣ := Sum.elim (fun _ => 1) (fun _ => π)
    change upper x * Matrix.diagonal (fun i => (d i).val) =
      Matrix.diagonal (fun i => (d i).val) * upper (x*π.val)
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
      simp [d,upper]
  change (1 : Rˣ) * multiplier R S = multiplier R S * 1
  rw [one_mul,mul_one]

set_option maxHeartbeats 40000 in
theorem two_shifts :
    ∃ u : principalFour, finiteMap ℚ (unip (offset v)) * (S*S) = S*S*u.val := by
  let a := shiftedUnit v false
  let b := (localUniformizer ℚ v.val).val
  have ia : a ∈ intSubring ℚ := by
    simp only [a,shiftedUnit,Bool.false_eq_true,if_false,mul_one]
    intro w
    exact (Central.unit_val v.val w).le
  refine ⟨⟨_,unip_four (a*b) ((intSubring ℚ).mul_mem ia (integral_u v.val))⟩,?_⟩
  change _ = S*S*unip (4*(a*b))
  rw [← mul_assoc,translated_entry,mul_assoc,slide,← mul_assoc (4:R) a b,mul_assoc S S]

set_option maxHeartbeats 45000 in
theorem no_square_shift (odd : 2 < prime v) (c : ℂ) :
    ¬ ∀ g : Global ℚ, Θ (g*(1,S*S)) = c * Θ g := by
  intro eig
  let delta := unip (offset v)
  let a := archMap ℚ delta
  let b := finiteMap ℚ delta
  let t : Global ℚ := (1,S*S)
  have nz : c ≠ 0 := by
    intro zero
    have h : Θ (t⁻¹*t) = c * Θ t⁻¹ := eig _
    rw [inv_mul_cancel,zero,zero_mul] at h
    exact siegelTheta4_I_ne_zero ((thetaSection_one le_rfl).symm.trans h)
  obtain ⟨u,hu⟩ := two_shifts v
  have eq : (a,b) * t = (a,1) * t * (1,u.val) := by
    apply Prod.ext
    · change a*1 = a*1*1
      rw [mul_one,mul_one]
    change b * (S*S) = 1 * (S*S) * _
    rw [one_mul]
    exact hu
  obtain ⟨left,right,_⟩ := adelic_laws principalFour thetaBase.val
  have val : Θ (a,b) = Θ 1 := by
    have h := left delta 1
    rw [mul_one] at h
    exact h
  have e1 : Θ ((a,b)*t) = c * Θ (a,b) := eig _
  have e2 : Θ ((a,1)*t) = c * Θ (a,1) := eig _
  have same : Θ (a,1) = Θ 1 := by
    apply mul_left_cancel₀ nz
    rw [← val,← e1,← e2,eq]
    exact (right ((a,1)*t) _ u.property).symm
  have gt : (2:ℝ) < (prime v : ℝ) := by exact_mod_cast odd
  have pos : 0 < (prime v : ℝ) := lt_trans (by norm_num : (0:ℝ) < 2) gt
  have lo : 0 < (offset v : ℝ) := by
    rw [offset,Rat.cast_div,Rat.cast_natCast]
    exact div_pos (by norm_num) pos
  have hi : (offset v : ℝ) < 2 := by
    rw [offset,Rat.cast_div,Rat.cast_natCast,div_lt_iff₀ pos]
    exact lt_of_eq_of_lt (by norm_num : ((4:ℚ) : ℝ) = 2*2)
      (mul_lt_mul_of_pos_left gt (by norm_num))
  exact theta_shift_ne lo hi ((theta_unip (offset v)).symm.trans
    (same.trans (thetaSection_one le_rfl)))

theorem mat_one (w : RatPlace) : mat w 1 = 1 := by
  rw [mat,map_one,Units.val_one,Matrix.map_one _ (map_zero _) (map_one _)]

theorem commute_at (x : GroupAt) (unit : mat (loc v.val) x = 1) : S*x = x*S := by
  apply ext_of_places (by rw [map_mul,map_mul,mul_comm])
  intro w
  rw [mat_mul,mat_mul]
  by_cases eq : w = loc v.val
  · rw [eq,unit,Matrix.mul_one,Matrix.one_mul]
  have same : (localUniformizer ℚ v.val).val w = 1 :=
    RestrictedProduct.mulSingle_eq_of_ne _ _ eq
  rw [symbol_mat,same]
  simp [Matrix.diagonal_one]

private theorem shift_cancel {G : Type} [Group G] (f : G → ℂ) (t w k : G)
    (fixed : ∀ g, f (g*k) = f g) (cross : t*(w*k⁻¹) = w*k⁻¹*t) (c : ℂ)
    (eig : ∀ g, f (g*t*w) = c * f (g*w)) : ∀ g, f (g*t) = c * f g := by
  let u := w*k⁻¹
  have fix (x : G) : f (x*w) = f (x*u) := by
    have h := fixed (x*u)
    rw [mul_assoc,show u*k = w from inv_mul_cancel_right w k] at h
    exact h
  intro g
  have h := eig (g*u⁻¹)
  change t*u = u*t at cross
  rw [fix,fix,mul_assoc _ t u,cross,← mul_assoc,inv_mul_cancel_right] at h
  exact h

private theorem local_commute (W : GroupAt) (k : principalFour)
    (hk : mat (loc v.val) W = mat (loc v.val) k.val) :
    let t : Global ℚ := (1,S*S)
    let x : Global ℚ := (1,W)
    let u : Global ℚ := (1,k.val)
    t*(x*u⁻¹) = x*u⁻¹*t := by
  intro t x u
  let V := W*k.val⁻¹
  have unit : mat (loc v.val) V = 1 := by
    unfold V
    rw [mat_mul,hk,← mat_mul,mul_inv_cancel,mat_one]
  have comm : (S*S)*V = V*(S*S) := by
    rw [mul_assoc,commute_at v V unit,← mul_assoc,commute_at v V unit,mul_assoc]
  refine Prod.ext ?_ comm
  change (1 : Arch ℚ)*(1*1⁻¹) = 1*1⁻¹*1
  simp

theorem no_square_on_word (odd : 2 < prime v) (W : GroupAt)
    (localUnit : ∃ k : principalFour, mat (loc v.val) W = mat (loc v.val) k.val) (c : ℂ) :
    ¬ ∀ g : Global ℚ, Θ (g*(1,S*S)*(1,W)) = c * Θ (g*(1,W)) := by
  obtain ⟨k,hk⟩ := localUnit
  intro eig
  exact no_square_shift v odd c
    (shift_cancel Θ (1,S*S) (1,W) (1,k.val)
      (fun g => (adelic_laws principalFour thetaBase.val).2.1 g _ k.property)
      (local_commute v W k hk) c eig)

#print axioms no_square_shift
#print axioms no_square_on_word
end
end Foundations.Logic.Survival.ExactWilson.Local.ReturnTest
