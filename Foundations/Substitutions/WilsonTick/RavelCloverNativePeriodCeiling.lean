import Foundations.Substitutions.WilsonTick.RavelCloverNativePeriodSupport

/-! # A thermal upper bound on the fast part of the insertion spectrum -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}

variable {d H k : ℕ}



theorem pressure_tail {D K : ℕ} {r w : Fin D → ℝ} (hr : ∀ i, 0 ≤ r i) (hw : ∀ i, 0 ≤ w i)
    {U τ : ℝ} (up : 0 < U) (tp : 0 < τ)
    (bound : (∑ i, w i * r i^(K+1)) ≤ U^(K+1+b)) :
    τ^K * (∑ i ∈ Finset.univ.filter (fun i => τ*U < r i), w i*r i) ≤ U^(b+1) := by
  classical
  apply le_of_mul_le_mul_left _ (pow_pos up K)
  rw [← mul_assoc,← mul_pow,Finset.mul_sum,← pow_add,show K+(b+1)=K+1+b by omega]
  refine le_trans (b := ∑ i ∈ Finset.univ.filter (fun i => τ*U < r i), w i*r i^(K+1))
    (Finset.sum_le_sum fun i hi => ?_) ?_
  · have e := (Finset.mem_filter.mp hi).2
    have p := (mul_pos tp up).trans e
    rw [mul_comm U τ]
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_pos tp up).le e.le K)
      (mul_nonneg (hw i) p.le)
    rw [pow_succ]
    exact h.trans_eq (by ring)
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => mul_nonneg (hw i) (pow_nonneg (hr i) _))).trans bound

theorem unit_cost_pos (g : GaugeGroup) (hs : 0 < slope) {C : ℝ} (cp : 0 < C)
    {N p : ℕ} (sp : 0 < scale g slope N p) : 0 < unitCost g slope C N p :=
  div_pos (mul_pos cp (abs_pos.mpr sp.ne')) (mul_pos hs
    (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) N])))

theorem pressure_bound (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ C > 0, ∀ᶠ N in atTop, ∀ p c d H m, ∀ x : Site (ravelLattice g slope N p),
      ∀ y : Chain (ravelLattice g slope N p),
      1 ≤ d → Strip d c (fun _ : Fin 1 => x) →
      Strip d H y.sites → Apart (2*d+1) y.sites → 1 ≤ m → 2*m*c+H ≤ half N p →
      let U := unitCost g slope C N p ^ 2
      ∃ D : ℕ, ∃ r w : Fin D → ℝ, (∀ i, 0 ≤ r i) ∧ (∀ i, 0 ≤ w i) ∧
        (∑ i, w i) = diag g slope N p y.sites ∧
        (∀ j : ℕ, j+1 ≤ 2*m → profile g slope N p c x y j = ∑ i, w i * r i ^ j) ∧
        (∀ j : ℕ, 2^(j+1) < 2*m → periodic g slope N p c j x y.sites =
          ∑ i, w i * r i ^ (2^(j+1))) ∧
        ∀ τ : ℝ, 0 < τ → τ^(2*m-2) *
          (∑ i ∈ Finset.univ.filter (fun i => τ*U < r i), w i*r i) ≤ U^(y.count+1) := by
  obtain ⟨C,cp,bd⟩ := profile_ceiling hg hs
  obtain ⟨_,_,sc⟩ := scale_bounds hg hs
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  refine ⟨C,cp,?_⟩
  filter_upwards [bd,sc,env] with N cap sp e p c d H m x y hd hx hy ay hm fit U
  have hz := e.2.2.1
  have pos : 0 < U := sq_pos_of_pos (unit_cost_pos g hs cp (hz.trans_le (sp p).2.2.1))
  obtain ⟨D,r,w,hr,hw,mass,id⟩ := column_spectrum hs.le hz hd hx hy hm fit
  refine ⟨D,r,w,hr,hw,mass,id,fun j hj => (periodic_eq hz c j x y).trans (id _ hj),
    fun τ tp => ?_⟩
  apply pressure_tail hr hw pos tp
  rw [← id _ (by omega : 2*m-2+1+1 ≤ 2*m)]
  exact cap p c d H x y hd hx hy ay _ ((Nat.add_le_add_right
    (Nat.mul_le_mul_right c (by omega : 2*m-2+1 ≤ 2*m)) H).trans fit)

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.pressure_bound
