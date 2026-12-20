import Foundations.Substitutions.WilsonTick.RavelCloverNativeRecutSpacing

/-! # Amplification with a tail paid by the axial two-point function -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}

variable {d H k : ℕ}

theorem singleton_cost (hg : g.IsSimple) (hs : 0 < slope) :
    ∀ᶠ N in atTop, ∀ p, ∀ v : Sites g slope N p 1,
      diag g slope N p v = read g slope N p (2*siteTime (v 0)+1) := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  filter_upwards [moment_one hg hs] with N e p v
  have id : moment g slope N p (join v v) =
      (pair g slope N p (reflSite (v 0)) (v 0) : ℂ) := e p (join v v)
  rw [diag,id,Complex.ofReal_re]
  unfold pair read raw
  dsimp only
  rw [clover_comm]
  exact congrArg (scale g slope N p ^ 2 * ·) (placed_diagonal (β := W.beta N p) W.haar (v 0))

def ceiling (s : ℝ) := 1 + (traceCap s : ℝ)

theorem ceiling_one (s : ℝ) : 1 ≤ ceiling s :=
  le_add_of_nonneg_right (traceCap s).property

theorem physical_recut (hg : g.IsSimple) (hs : 0 < slope) {s : ℝ}
    (sp : 0 < s) (sm : s < 1) :
    ∀ᶠ N in atTop, ∀ p n H k, ∀ x : Sites g slope N p (n+1),
      let d := oddScale s N
      Strip d H x → Apart (2*d+1) x → 2^k*H ≤ half N p →
      ∀ γ : ℝ, 0 < γ → ceiling s * γ < diag g slope N p x →
      ∃ a : ℕ, a = 2^k*n + 1 ∧ ∃ z : Sites g slope N p a,
        Strip d (2^k*H) z ∧ Apart d z ∧ ceiling s * γ^(2^k) < diag g slope N p z := by
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  filter_upwards [env,singleton_cost hg hs,cutoff (g := g) hg hs s sp,
    oddScale_eventually sp (p := 0) (by simpa using sm)]
    with N h cost cut wide p n H k x d hx ax room γ gp large
  obtain ⟨c,hc,u,v,hu,au,hv,av,vt,eq⟩ := cut_last h.2.2.1 hx ax
  have low : diag g slope N p v ≤ ceiling s := by
    rw [cost,vt]
    have fit : s < (p:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) p]
    exact ((le_abs_self _).trans (cut p fit)).trans (le_add_of_nonneg_left one_pos.le)
  exact amplify hs.le h.2.2.1 wide.1 hu au hv av hc room
    (zero_lt_one.trans_le (ceiling_one s)) gp low (large.trans_eq eq.symm)

theorem uniform_power (hg : g.IsSimple) (hs : 0 < slope) {s : ℝ}
    (sp : 0 < s) (sm : s < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N in atTop, ∀ p n H k, ∀ x : Sites g slope N p (n+1),
      let d := oddScale s N
      Strip d H x → Apart (2*d+1) x → 2^k*H ≤ half N p →
      diag g slope N p x ^ (2^k) ≤
        ceiling s ^ (2^k-1:ℕ) * sourceCap C N (2^k*n+1) := by
  obtain ⟨C,hc,cap⟩ := costs_capped hg hs
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  refine ⟨C,hc,?_⟩
  filter_upwards [cap,env,singleton_cost hg hs,cutoff (g := g) hg hs s sp,
    oddScale_eventually sp (p := 0) (by simpa using sm)]
    with N bound h cost cut wide p n H k x d hx ax room
  obtain ⟨c,hc',u,v,hu,au,hv,av,vt,eq⟩ := cut_last h.2.2.1 hx ax
  have low : diag g slope N p v ≤ ceiling s := by
    rw [cost,vt]
    exact ((le_abs_self _).trans (cut p (by linarith [Nat.cast_nonneg (α := ℝ) p]))).trans
      (le_add_of_nonneg_left one_pos.le)
  have fit := (Nat.mul_le_mul_left (2^k) hc').trans room
  have le : H-c ≤ 2^k*H-2^k*c := by
    rw [← Nat.mul_sub]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have tail := strip_mono hv (le.trans (Nat.sub_le_sub_right room _))
  obtain ⟨j,je,z,sz,_,power⟩ := repeated hs.le h.2.2.1 wide.1 hu au k fit tail
  have hl : half N p ≤ (ravelLattice g slope N p).val := by
    rw [show (ravelLattice g slope N p).val = _ from ravel_lattice_even slope N p]
    unfold half
    omega
  have f := strip_fit wide.1 (sz.attach tail fit hl)
  have nn := diag_nn hs.le h.2.2.1 (strip_fit wide.1 (strip_mono tail (Nat.sub_le _ _)))
  rw [← eq]
  refine power.trans (mul_le_mul (pow_le_pow_left₀ nn low _) ?_
    (diag_nn hs.le h.2.2.1 f) (pow_nonneg (nn.trans low) _))
  rw [diag_eq h.2.2.1 f,source_cost,← je]
  exact bound p _ _ 0

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.uniform_power
