import Foundations.Substitutions.WilsonTick.RavelFiniteTraceGram

/-! # Exact finite spectral quadrature without invertibility assumptions -/
namespace Foundations.Substitutions.WilsonTick
noncomputable section

theorem cut_quadrature {a : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (ha : cutForm a 2 (m+1)) (hb : cutForm a 3 m) :
    ∃ d : ℕ, ∃ r w : Fin d → ℝ, (∀ p, 0 ≤ r p) ∧ (∀ p, 0 ≤ w p) ∧
      ∀ k : ℕ, k+2 ≤ 2*m → a (k+3) = ∑ p, w p * r p^(k+1) := by
  obtain ⟨v,hv⟩ := cut_gram ha
  obtain ⟨T,ht,hpos,w,_,hw⟩ := compress_shift v hv hb
  let S := (assemble (fun i : Fin m => v i.castSucc)).range
  let d := Module.finrank ℝ S
  let b := ht.eigenvectorBasis (show Module.finrank ℝ S = d from rfl)
  let r := ht.eigenvalues (show Module.finrank ℝ S = d from rfl)
  have e (p : Fin d) : T (b p) = r p • b p := ht.apply_eigenvectorBasis _ p
  have nn (p : Fin d) : 0 ≤ r p := by
    have t := hpos (b p)
    rw [e,real_inner_smul_left,real_inner_self_eq_norm_sq,b.orthonormal.1 p,one_pow,mul_one] at t
    exact t
  let z : Fin m := ⟨0,hm⟩
  let c (p : Fin d) := inner ℝ (w z) (b p)
  have coord (p : Fin d) (k : ℕ) (hk : k < m) :
      inner ℝ (w ⟨k,hk⟩) (b p) = r p ^ k * c p := by
    induction k with
    | zero => rw [pow_zero,one_mul]
    | succ k ih =>
      have h : k < m := by omega
      rw [← (hw ⟨k,h⟩ ⟨k+1,hk⟩).2 rfl,ht,e,real_inner_smul_right,ih h,pow_succ',mul_assoc]
  refine ⟨d,r,fun p => c p ^ 2,nn,fun _ => sq_nonneg _,fun k hk => ?_⟩
  let i : Fin m := ⟨k/2,by omega⟩
  let j : Fin m := ⟨k-k/2,by omega⟩
  have eq : i.val + j.val = k := by simp only [i,j]; omega
  have h := (hw i j).1
  rw [eq] at h
  rw [← h,← b.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ht,e,real_inner_smul_right,real_inner_comm (w j) (b p),
    coord p i.val i.isLt,coord p j.val j.isLt,← eq,pow_succ,pow_add]
  ring

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.cut_quadrature
