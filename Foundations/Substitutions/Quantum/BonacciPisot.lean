import Foundations.Substitutions.Quantum.BonacciTower
import Foundations.Substitutions.Quantum.BonacciRoots
import Foundations.Substitutions.Dynamics.PisotResolution
import Foundations.CompanionCharpoly

/-! The bonacci substitution on at least two letters is an invertible Pisot substitution.

The location of the roots is the Brauer theorem of the generalized multinacci file. -/

namespace Foundations.Substitutions.Quantum

open PisotSpec Polynomial RavelGenerated

theorem bonacci_mat (d : ℕ) : (bonacci d).mat = Foundations.CompanionCharpoly.companion fun _ => 1 := by
  ext a b
  change (((if h : b.val < d then [0,⟨b.val+1,by omega⟩] else [0] : List (Fin (d+1))).count a : ℕ) : ℤ) =
    if a.val = 0 then 1 else if a.val = b.val + 1 then 1 else 0
  have ha := a.isLt
  by_cases h : b.val < d
  · rw [dif_pos h,List.count_cons,List.count_cons,List.count_nil]
    by_cases a0 : a.val = 0
    · have e : a = 0 := Fin.ext a0
      subst e
      have : ((⟨b.val+1,by omega⟩ : Fin (d+1)) == 0) = false := by
        rw [beq_eq_false_iff_ne]
        intro q
        exact Nat.succ_ne_zero _ (congrArg Fin.val q)
      simp [this]
    · have z : ((0 : Fin (d+1)) == a) = false := by
        rw [beq_eq_false_iff_ne]
        rintro rfl
        exact a0 rfl
      rw [z,if_neg a0]
      by_cases ab : a.val = b.val + 1
      · have e : (⟨b.val+1,by omega⟩ : Fin (d+1)) = a := Fin.ext ab.symm
        simp [e,ab]
      · have e : ((⟨b.val+1,by omega⟩ : Fin (d+1)) == a) = false := by
          rw [beq_eq_false_iff_ne]
          intro q
          exact ab (congrArg Fin.val q).symm
        simp [e,ab]
  · rw [dif_neg h,List.count_cons,List.count_nil]
    by_cases a0 : a.val = 0
    · have e : a = 0 := Fin.ext a0
      subst e
      simp
    · have z : ((0 : Fin (d+1)) == a) = false := by
        rw [beq_eq_false_iff_ne]
        rintro rfl
        exact a0 rfl
      have ab : a.val ≠ b.val + 1 := by omega
      simp [z,a0,ab]

theorem bonacci_charpoly (d : ℕ) : (bonacci d).mat.charpoly = X^(d+1) - ∑ j : Fin (d+1), X^j.val := by
  rw [bonacci_mat,Foundations.CompanionCharpoly.companion_charpoly]
  simp

theorem bonacci_det (d : ℕ) : (bonacci d).mat.det ≠ 0 := by
  rw [Matrix.det_eq_sign_charpoly_coeff,bonacci_charpoly]
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
  rw [Fin.sum_univ_succ]
  simp [coeff_X_pow]

/-- The dominant root. -/
theorem exists_root (d : ℕ) (hd : 1 ≤ d) : ∃ β : ℝ, 1 < β ∧ β^(d+1) = ∑ j ∈ Finset.range (d+1), β^j := by
  let f : ℝ → ℝ := fun x => x^(d+1) - ∑ j ∈ Finset.range (d+1), x^j
  have cont : ContinuousOn f (Set.Icc 1 2) := by
    apply Continuous.continuousOn
    fun_prop
  have f1 : f 1 < 0 := by
    simp only [f,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    push_cast
    have : (1:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have f2 : 0 < f 2 := by
    have := geom_sum_eq (show (2:ℝ) ≠ 1 by norm_num) (d+1)
    simp only [f]
    rw [this]
    norm_num
  obtain ⟨β,hβ,e⟩ := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 2) cont ⟨f1.le,f2.le⟩
  refine ⟨β,lt_of_le_of_ne hβ.1 ?_,by simp only [f] at e; linarith⟩
  rintro rfl
  exact f1.ne e

theorem tailSum (z : ℂ) (n : ℕ) : complexPowerTailSum z n + 1 = ∑ j ∈ Finset.range (n+1), z^j := by
  induction n with
  | zero => simp [complexPowerTailSum]
  | succ n ih => rw [Finset.sum_range_succ,← ih,complexPowerTailSum]; ring

theorem bonacci_pisot (d : ℕ) (hd : 1 ≤ d) : ∃ β : ℝ, IsPisotPoly (bonacci d).mat.charpoly β := by
  obtain ⟨β,one,eq⟩ := exists_root d hd
  have β0 : β ≠ 0 := by linarith
  have monic := Matrix.charpoly_monic (bonacci d).mat
  have P : (bonacci d).mat.charpoly.map (Int.castRingHom ℂ) = X^(d+1) - ∑ j ∈ Finset.range (d+1), X^j := by
    rw [bonacci_charpoly,Fin.sum_univ_eq_sum_range (fun j => (X : ℤ[X])^j)]
    simp [Polynomial.map_sum]
  have nz := (monic.map (Int.castRingHom ℂ)).ne_zero
  have ev (z : ℂ) : ((bonacci d).mat.charpoly.map (Int.castRingHom ℂ)).eval z =
      z^(d+1) - ∑ j ∈ Finset.range (d+1), z^j := by
    rw [P]
    simp [eval_finset_sum]
  have recip : GeneralizedMultinacciReciprocalRootRelation (d+1) 1 β := by
    unfold GeneralizedMultinacciReciprocalRootRelation
    have h : β⁻¹^(d+1) * β^(d+1) = 1 := by rw [← mul_pow,inv_mul_cancel₀ β0,one_pow]
    rw [eq,Finset.mul_sum] at h
    rw [← h,Finset.sum_range_succ',pow_zero,mul_one,add_comm,Nat.cast_one,one_mul,Nat.add_sub_cancel,
      ← Finset.sum_range_reflect]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    rw [show d+1 = (j+1) + (d-1-j+1) by omega,pow_add,mul_assoc,← mul_pow,inv_mul_cancel₀ β0,one_pow,mul_one]
  refine ⟨β,monic,one,?_,?_⟩
  · have root : ((bonacci d).mat.charpoly.map (Int.castRingHom ℂ)).IsRoot (β : ℂ) := by
      rw [IsRoot,ev,sub_eq_zero]
      exact_mod_cast eq
    have der : ((bonacci d).mat.charpoly.map (Int.castRingHom ℂ)).derivative.eval (β : ℂ) ≠ 0 := by
      rw [P]
      have val : (derivative (X^(d+1) - ∑ j ∈ Finset.range (d+1), X^j : ℂ[X])).eval (β : ℂ) =
          (((d+1 : ℕ) * β^d - ∑ j ∈ Finset.range (d+1), (j:ℝ) * β^(j-1) : ℝ) : ℂ) := by
        rw [derivative_sub,derivative_sum]
        simp [eval_finset_sum,derivative_X_pow]
      rw [val]
      have key : 0 < ((d+1 : ℕ) * β^d - ∑ j ∈ Finset.range (d+1), (j:ℝ) * β^(j-1) : ℝ) := by
        have m : β * ((d+1 : ℕ) * β^d - ∑ j ∈ Finset.range (d+1), (j:ℝ) * β^(j-1)) =
            ∑ j ∈ Finset.range (d+1), ((d+1 : ℕ) - (j:ℝ)) * β^j := by
          have t : β * ∑ j ∈ Finset.range (d+1), (j:ℝ) * β^(j-1) = ∑ j ∈ Finset.range (d+1), (j:ℝ) * β^j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            cases j with
            | zero => simp
            | succ j => rw [Nat.add_sub_cancel,pow_succ]; ring
          rw [mul_sub,t,show β * ((d+1 : ℕ) * β^d) = (d+1 : ℕ) * β^(d+1) by rw [pow_succ]; ring,eq,Finset.mul_sum,
            ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        have p : 0 < ∑ j ∈ Finset.range (d+1), ((d+1 : ℕ) - (j:ℝ)) * β^j := by
          refine Finset.sum_pos (fun j hj => ?_) ⟨0,by simp⟩
          have : (j:ℝ) < (d+1 : ℕ) := by exact_mod_cast Finset.mem_range.mp hj
          exact mul_pos (by linarith) (pow_pos (by linarith) _)
        rw [← m] at p
        exact (mul_pos_iff_of_pos_left (by linarith)).mp p
      exact_mod_cast key.ne'
    have pos := (rootMultiplicity_pos nz).mpr root
    by_contra ne
    exact der ((one_lt_rootMultiplicity_iff_isRoot nz).mp (by omega)).2
  · intro z hz ne
    refine generalized_multinacci_nonperron_root_lt_one (d+1) 1 β z (by omega) le_rfl one recip ?_ ne
    have r := (mem_roots nz).mp hz
    rw [IsRoot,ev] at r
    unfold generalizedMultinacciComplexPolyEval
    rw [Nat.add_sub_cancel,Nat.cast_one,one_mul,sub_sub,tailSum]
    exact r

theorem bonacci_invertiblePisot (d : ℕ) (hd : 1 ≤ d) : (bonacci d).InvertiblePisot :=
  ⟨bonacci_det d,bonacci_pisot d hd⟩

end Foundations.Substitutions.Quantum
