import Foundations.Substitutions.WilsonTick.RavelCloverNativeRecutTest

/-! # The periodic test on the original Wilson law -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}

variable {d H k : ℕ}


def twin (g : GaugeGroup) (slope : ℝ) (N p : ℕ)
    (U : Config g slope N p) (z : Site (ravelLattice g slope N p)) :=
  let X := fun x => scale g slope N p * (cloverEnergy x U - sliceMean (law g slope N p))
  X z * X (reflSite z)

def periodic (g : GaugeGroup) (slope : ℝ) (N p c k : ℕ)
    (x : Site (ravelLattice g slope N p)) (y : Sites g slope N p b) :=
  let l := ravelLattice g slope N p
  ∫ U, (∏ j ∈ Finset.range (2^k),
      (twin g slope N p U (turn c x + tsite l (j*(c+c))) *
       twin g slope N p U (x + tsite l c + tsite l (j*(c+c))))) *
    ∏ i, twin g slope N p U (y i + tsite l (2^(k+1)*c)) ∂law g slope N p

theorem twin_diag (hz : 0 < traceNormalization g slope N)
    (z : Sites g slope N p n) :
    diag g slope N p z = ∫ U, ∏ i, twin g slope N p U (z i) ∂law g slope N p := by
  rw [diag,field_integral hz,Complex.ofReal_re]
  apply integral_congr_ae
  filter_upwards with U
  unfold field join twin
  simp only [Fin.prod_univ_add,Fin.append_left,Fin.append_right,Finset.prod_mul_distrib]
  exact mul_mul_mul_comm _ _ _ _

theorem physical_column (hz : 0 < traceNormalization g slope N) {x : Sites g slope N p 1}
    {z : Sites g slope N p n} (y : Sites g slope N p b) (steps : Copies c (k+1) x z) :
    diag g slope N p (attach (2^(k+1)*c) z y) = periodic g slope N p c k (x 0) y := by
  rw [twin_diag hz]
  unfold periodic
  apply integral_congr_ae
  filter_upwards with U
  simp only [attach,Fin.prod_univ_add,Fin.append_left,Fin.append_right,advance]
  rw [steps.single_period (twin g slope N p U)]

theorem integral_growth (hz : 0 < traceNormalization g slope N)
    {A γ : ℝ} {x : Sites g slope N p 1} {y : Sites g slope N p b}
    (h : Burst g slope N p d H (k+1) c x y A γ) :
    A * γ^(2^(k+1)) < periodic g slope N p c k (x 0) y := by
  obtain ⟨_,_,_,steps,_,_,_,h⟩ := h
  exact h.trans_eq (physical_column hz y steps)

theorem signal (hz : 0 < traceNormalization g slope N) {A γ : ℝ}
    (h : ColumnWitness g slope N p b d H (k+1) A γ) :
    ∃ c ≤ H, ∃ u : Sites g slope N p 1, ∃ v : Sites g slope N p b,
      Strip d c u ∧ Strip d (H-c) v ∧ Apart (2*d+1) v ∧
      c = siteTime (u 0)+d+1 ∧ diag g slope N p v ≤ A ∧
      ‖moment g slope N p (attach c u v)‖ ≤ A ∧
      γ < pairing g slope N p (centeredHalf g slope N p (attach c u v))
        (centeredHalf g slope N p (attach c u v)) ∧
      ∀ j ≤ k, A * γ^(2^(j+1)) < periodic g slope N p c j (u 0) v := by
  obtain ⟨c,hc,u,v,hx,hy,ay,eq,bd,mean,large,all⟩ := h
  exact ⟨c,hc,u,v,hx,hy,ay,eq,bd,mean,large,fun j hj =>
    integral_growth hz (all (j+1) (by omega))⟩

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.signal
