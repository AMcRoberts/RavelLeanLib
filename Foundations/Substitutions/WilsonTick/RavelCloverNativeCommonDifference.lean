import Foundations.Substitutions.WilsonTick.RavelCloverNativeCommonOperator

/-! # Propagation of finite differences without changing the Wilson insertions -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}

variable {d H k : ℕ}



theorem stencil (k : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (u : J → ℕ) (v : J → ℝ),
      (∀ t, u t ≤ k) ∧ (∑ t, |v t|) = 2^k ∧
      ∀ f : ℕ → ℝ, ∀ i, traceDiff f k i = ∑ t, v t * f (i + u t) := by
  induction k with
  | zero =>
    refine ⟨Fin 1,inferInstance,fun _ => 0,fun _ => 1,fun _ => le_rfl,by simp,?_⟩
    intro f i
    simp [traceDiff]
  | succ k ih =>
    obtain ⟨J,inst,u,v,sz,norm,act⟩ := ih
    refine ⟨J ⊕ J,inferInstance,Sum.elim u (fun t => 1+u t),
      Sum.elim v (fun t => -v t),?_,?_,?_⟩
    · rintro (t|t) <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> have := sz t <;> omega
    · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,abs_neg,norm,pow_succ]
      ring
    · intro f i
      rw [traceDiff.eq_2,act,act]
      simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,neg_mul,
        Finset.sum_neg_distrib,add_assoc,sub_eq_add_neg]

theorem diff_eval_at {X : Type} (f : ℕ → X → ℝ) (k i : ℕ) (u : X) :
    traceDiff f k i u = traceDiff (fun j => f j u) k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp only [traceDiff.eq_2,Pi.sub_apply,ih]

def travel (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (y : Sites g slope N p n) (j : ℕ) :=
  word g slope N p (advance y j)

def inserted (g : GaugeGroup) (slope : ℝ) (N p c : ℕ)
    (x : Site (ravelLattice g slope N p)) (y : Sites g slope N p n) (j : ℕ) :=
  word g slope N p (attach c (fun _ : Fin 1 => x) (advance y j))

theorem difference_center (hz : 0 < traceNormalization g slope N)
    (y : Sites g slope N p n) (k i : ℕ) (kp : 0 < k) :
    traceDiff (travel g slope N p y) k i = traceDiff (movingHalf g slope N p y) k i := by
  funext U
  rw [diff_eval_at,diff_eval_at]
  simp only [movingHalf,centeredHalf,moment_shift hz]
  exact (traceDiff_remove_constant (fun j => travel g slope N p y j U)
    (moment g slope N p y).re kp i).symm

theorem move_difference {x : Site (ravelLattice g slope N p)}
    {y : Sites g slope N p n} {i s : ℕ}
    (bound : PacketEstimate g slope N p c d H n s x)
    (fit : ∀ j ≤ k, Strip d H (advance y (i+j)))
    (apart : ∀ j ≤ k, Apart (2*d+1) (advance y (i+j))) :
    cost g slope N p (traceDiff (inserted g slope N p c x y) k i) ≤
      ((N:ℝ)+2)^9 * cost g slope N p (traceDiff (travel g slope N p y) k i) +
        ((2:ℝ)^k)^2 / ((N:ℝ)+2)^s := by
  obtain ⟨J,inst,u,v,sz,norm,act⟩ := stencil k
  let Y := fun a => (⟨n,advance y (i+u a)⟩ : Chain (ravelLattice g slope N p))
  have a : traceDiff (inserted g slope N p c x y) k i =
      packet g slope N p (fun t => push c x (Y t)) v := by
    funext U
    rw [diff_eval_at,act]
    rfl
  have b : traceDiff (travel g slope N p y) k i = packet g slope N p Y v := by
    funext U
    rw [diff_eval_at,act]
    rfl
  rw [a,b,← norm]
  exact bound J Y (fun _ => le_rfl) (fun a => fit _ (sz a)) (fun a => apart _ (sz a)) v

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
