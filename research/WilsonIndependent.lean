import research.WilsonPopulationTransport

/-! Independent translations in a single observed population. A pair
of evaluations detects the first coefficient of a relation and vanishes
on every later power of the same spin element. -/
namespace Foundations.Logic.Survival.ExactWilson.Local.Collective
open Foundations.NumberTheory.AbelianSurfaces.Scalar Betti MultiPrime SpinHistory
open MultiPrime.Support Betti.ThetaTest Betti.SpinSheets ArithmeticDiagram SheetSelection
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] MultiPrime.primeFact MultiPrime.finiteCosets MultiPrime.finer
open ReturnTest NumberField Places
open scoped NumberField.AdeleRing
local notation "R" => 𝔸ᶠ[ℚ]
local notation "Θ" => adelic principalFour thetaBase.val
variable {p : ℕ} {bad : Finset (Surface.Place ℚ)} (v : Surface.Away ℚ p bad)
local notation "S" => symbol v false

theorem all_shifts (k : ℕ) :
    ∃ a : R, a ∈ intSubring ℚ ∧
      finiteMap ℚ (unip (offset v)) * S^(k+1) = S^(k+1) * unip (4*a) := by
  induction k with
  | zero =>
    refine ⟨shiftedUnit v false,?_,?_⟩
    · simp only [shiftedUnit,Bool.false_eq_true,if_false,mul_one]
      exact fun w => (Central.unit_val v.val w).le
    rw [pow_one]
    exact translated_entry v false
  | succ k ih =>
    obtain ⟨a,mem,eq⟩ := ih
    let b := (localUniformizer ℚ v.val).val
    refine ⟨a*b,(intSubring ℚ).mul_mem mem (integral_u v.val),?_⟩
    rw [pow_succ S (k+1),← mul_assoc,eq,mul_assoc,slide,← mul_assoc (4:R) a b,
      mul_assoc (S^(k+1)) S]

theorem separate_powers (odd : 2 < prime v) :
    ∃ a b : Global ℚ, Θ a ≠ Θ b ∧
      ∀ k : ℕ, 0 < k → Θ (a*(1,S^k)) = Θ (b*(1,S^k)) := by
  let delta := unip (offset v)
  let a := archMap ℚ delta
  let b := finiteMap ℚ delta
  obtain ⟨left,right,_⟩ := adelic_laws principalFour thetaBase.val
  have val : Θ (a,b) = Θ 1 := by
    have h := left delta 1
    rw [mul_one] at h
    exact h
  refine ⟨(a,b),(a,1),?_,?_⟩
  · intro eq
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
      (eq.symm.trans (val.trans (thetaSection_one le_rfl))))
  intro k pos
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  obtain ⟨u,mem,eq⟩ := all_shifts v l
  let t : Global ℚ := (1,S^(l+1))
  have e : (a,b)*t = (a,1)*t*(1,unip (4*u)) := by
    apply Prod.ext
    · change a*1 = a*1*1
      rw [mul_one,mul_one]
    change b*S^(l+1) = 1*S^(l+1)*_
    rw [one_mul]
    exact eq
  rw [e]
  exact right _ _ (unip_four u mem)

private theorem shifted_test {G : Type} [Group G] (F : G → ℂ) (s a b : G)
    (sep : F a ≠ F b) (same : ∀ k : ℕ, 0 < k → F (a*s^k) = F (b*s^k))
    {V : Type} [AddCommGroup V] [Module ℂ V] (E : V →ₗ[ℂ] (G → ℂ))
    (r : ℕ) (f : Fin r → V) (read : ∀ i g, E (f i) g = F (g*s^i.val)) :
    LinearIndependent ℂ f := by
  apply Fintype.linearIndependent_iff.mpr
  intro w sum i
  have eq (x : G) : ∑ j, w j * F (x*s^j.val) = 0 := by
    have h := congrFun (congrArg E sum) x
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,read,
      map_zero,Pi.zero_apply] at h
    exact h
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have vanish := (eq (a*(s^i.val)⁻¹)).trans (eq (b*(s^i.val)⁻¹)).symm
    apply sub_eq_zero.mpr at vanish
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i] at vanish
    · rw [inv_mul_cancel_right,inv_mul_cancel_right,← mul_sub] at vanish
      exact (mul_eq_zero.mp vanish).resolve_right (sub_ne_zero.mpr sep)
    · intro j _ ne
      rcases lt_or_gt_of_ne ne with lt|gt
      · rw [ih j lt,zero_mul,zero_mul,sub_self]
      have h : i.val < j.val := gt
      rw [show j.val = i.val + (j.val-i.val) from (Nat.add_sub_of_le h.le).symm,
        pow_add,← mul_assoc (a*_ ),← mul_assoc (b*_ ),inv_mul_cancel_right,inv_mul_cancel_right,
        same _ (Nat.sub_pos_of_lt h),sub_self]
    exact fun h => (h (Finset.mem_univ i)).elim

private theorem lifted_power {G H : Type} [Group G] [Group H] (a : H) (m : ℕ) :
    ((1 : G),a)^m = (1,a^m) := by
  induction m with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ m ih => rw [pow_succ,ih,pow_succ]; exact Prod.ext (one_mul _) rfl

private theorem transport {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
    (s u w : G) (F : G → ℂ) (E : V →ₗ[ℂ] (G → ℂ)) (r : ℕ) (f : Fin r → V)
    (cross : Commute s u) (fix : ∀ g, F (g*w) = F (g*u))
    (separate : ∃ a b, F a ≠ F b ∧ ∀ k : ℕ, 0 < k → F (a*s^k) = F (b*s^k))
    (read : ∀ i g, E (f i) g = F (g*s^i.val*w)) :
    LinearIndependent ℂ f := by
  let test := (rightRegular G u⁻¹).comp E
  obtain ⟨a,b,sep,above⟩ := separate
  refine shifted_test F s a b sep above test r f ?_
  intro i g
  change E (f i) (g*u⁻¹) = _
  rw [read,fix,mul_assoc _ _ u,(cross.pow_left i.val).eq,
    ← mul_assoc,inv_mul_cancel_right]

private theorem product_transport {G H : Type} [Group G] [Group H] {V : Type}
    [AddCommGroup V] [Module ℂ V]
    (s u w : H) (F : G × H → ℂ) (E : V →ₗ[ℂ] (G × H → ℂ)) (r : ℕ) (f : Fin r → V)
    (cross : s*u=u*s) (fix : ∀ g, F (g*(1,w)) = F (g*(1,u)))
    (separate : ∃ a b, F a ≠ F b ∧ ∀ k : ℕ, 0 < k → F (a*(1,s^k)) = F (b*(1,s^k)))
    (read : ∀ i g, E (f i) g = F (g*(1,s^i.val)*(1,w))) :
    LinearIndependent ℂ f := by
  refine transport (1,s) (1,u) (1,w) F E r f (Prod.ext rfl cross) fix ?_ ?_
  · obtain ⟨a,b,sep,above⟩ := separate
    refine ⟨a,b,sep,?_⟩
    intro m pos
    rw [lifted_power]
    exact above m pos
  intro i g
  rw [lifted_power]
  exact read i g

private theorem fixed_right (W : GroupAt) (k : principalFour) (g : Global ℚ) :
    Θ (g*(1,W)) = Θ (g*(1,W*k.val⁻¹)) := by
  have e : ((1 : Arch ℚ),W) = (1,W*k.val⁻¹)*(1,k.val) :=
    Prod.ext (one_mul _).symm (inv_mul_cancel_right W k.val).symm
  rw [e,← mul_assoc]
  exact (adelic_laws principalFour thetaBase.val).2.1 _ _ k.property

theorem independent (odd : 2 < prime v) (W : GroupAt)
    (unit : ∃ k : principalFour, mat (loc v.val) W = mat (loc v.val) k.val)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (E : V →ₗ[ℂ] (Global ℚ → ℂ)) (r : ℕ) (f : Fin r → V)
    (read : ∀ i g, E (f i) g = Θ (g*(1,S^i.val)*(1,W))) :
    LinearIndependent ℂ f := by
  obtain ⟨k,hk⟩ := unit
  let u := W*k.val⁻¹
  have localOne : mat (loc v.val) u = 1 := by
    unfold u
    rw [mat_mul,hk,← mat_mul,mul_inv_cancel,mat_one]
  exact product_transport S u W Θ E r f (commute_at v u localOne)
    (fixed_right W k) (separate_powers v odd) read

#print axioms all_shifts
#print axioms separate_powers
#print axioms independent
end
end Foundations.Logic.Survival.ExactWilson.Local.Collective
