import Foundations.Substitutions.WilsonTick.RavelCloverNativePeriodHankel

/-! # Positive spectral resolution in the number of repeated Wilson insertions -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}

variable {d H k : ℕ}


theorem full_quadrature {a : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (ha : cutForm a 2 (m+1)) (hb : cutForm a 3 m) :
    ∃ d : ℕ, ∃ r w : Fin d → ℝ, (∀ p, 0 ≤ r p) ∧ (∀ p, 0 ≤ w p) ∧
      ∀ k : ℕ, k+1 ≤ 2*m → a (k+2) = ∑ p, w p * r p^k := by
  obtain ⟨v,hv⟩ := cut_gram ha
  obtain ⟨T,ht,hpos,w,hwv,hw⟩ := compress_shift v hv hb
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
  cases k with
  | zero =>
    have he : inner ℝ (w z) (w z) = a (0+2) := by
      change inner ℝ (w z).val (w z).val = _
      rw [hwv,hv]
      rfl
    rw [← he,← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [real_inner_comm (w z) (b p),pow_zero,mul_one]
    exact (pow_two (c p)).symm
  | succ k =>
    rw [show k+1+2=k+3 by omega]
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


theorem column_spectrum (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    {x : Site (ravelLattice g slope N p)} {y : Chain (ravelLattice g slope N p)}
    (hd : 1 ≤ d) (hx : Strip d c (fun _ : Fin 1 => x))
    (hy : Strip d H y.sites) {m : ℕ} (hm : 1 ≤ m) (fit : 2*m*c+H ≤ half N p) :
    ∃ D : ℕ, ∃ r w : Fin D → ℝ, (∀ i, 0 ≤ r i) ∧ (∀ i, 0 ≤ w i) ∧
      (∑ i, w i) = diag g slope N p y.sites ∧
      ∀ j : ℕ, j+1 ≤ 2*m → profile g slope N p c x y j = ∑ i, w i * r i ^ j := by
  obtain ⟨D,r,w,hr,hw,e⟩ := full_quadrature hm
    (walk_form hs hz hd hx hy fit 2 _ le_rfl (fun i => by omega))
    (walk_form hs hz hd hx hy fit 3 _ (by decide) (fun i => by omega))
  simp only [Nat.add_sub_cancel] at e
  refine ⟨D,r,w,hr,hw,?_,e⟩
  have z := e 0 (by omega)
  simp only [pow_zero,mul_one] at z
  exact z.symm

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.column_spectrum
