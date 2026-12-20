import Foundations.Substitutions.WilsonTick.RavelCloverNativeRecutMixed

/-! # Simultaneous column certificates for every requested finite depth -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}

variable {d H k : ℕ}


def ColumnWitness (g : GaugeGroup) (slope : ℝ) (N p r d H k : ℕ) (A γ : ℝ) : Prop :=
  ∃ c ≤ H, ∃ u : Sites g slope N p 1, ∃ v : Sites g slope N p r,
    Strip d c u ∧ Strip d (H-c) v ∧ Apart (2*d+1) v ∧
    c = siteTime (u 0)+d+1 ∧ diag g slope N p v ≤ A ∧
    ‖moment g slope N p (attach c u v)‖ ≤ A ∧
    γ < pairing g slope N p (centeredHalf g slope N p (attach c u v))
      (centeredHalf g slope N p (attach c u v)) ∧
    ∀ j ≤ k, Burst g slope N p d H j c u v A γ

theorem certify (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    {x : Sites g slope N p (1+n)} (hx : Strip d H x) (ax : Apart (2*d+1) x)
    (hd : 1 ≤ d) (fit : 2^k*H ≤ half N p)
    {A γ : ℝ} (ap : 0 < A) (gp : 0 < γ)
    (tail : ∀ y : Sites g slope N p n, Strip d H y → Apart (2*d+1) y → diag g slope N p y ≤ A)
    (one : ∀ z : Sites g slope N p 1, siteTime (z 0) = d → diag g slope N p z ≤ A)
    (big : A^2+γ+A*γ < diag g slope N p x) :
    ColumnWitness g slope N p n d H k A γ := by
  obtain ⟨c,hc,u,v,hu,hv,av,eq,id⟩ := cut_first hz hx ax
  have pay := tail v (strip_mono hv (Nat.sub_le _ _)) av
  have volume : H ≤ half N p := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^k)).trans fit
  have hl : half N p ≤ (ravelLattice g slope N p).val := by
    rw [show (ravelLattice g slope N p).val = _ from ravel_lattice_even slope N p]
    unfold half
    omega
  have near := first_mean_bound hs hz hd hu hv eq hc volume pay one
  have room := hu.attach hv hc (volume.trans hl)
  have f := strip_fit hd (strip_mono room volume)
  refine ⟨c,hc,u,v,hu,hv,av,eq,pay,near,residual_excess hz f near ?_,fun j hj => ?_⟩
  · rw [id]
    linarith [mul_pos ap gp]
  · have sub : 2^j*H ≤ half N p :=
      (Nat.mul_le_mul_right H (Nat.pow_le_pow_right (by decide : 0 < 2) hj)).trans fit
    apply column_amplify hs hz hd hu hv av hc sub ap gp pay
    rw [id]
    linarith [sq_nonneg A]

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
