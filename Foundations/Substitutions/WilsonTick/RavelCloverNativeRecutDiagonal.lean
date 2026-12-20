import Foundations.Substitutions.WilsonTick.RavelCloverNativeRecutHistory

/-! # The history diagonal and its two adjacent link cuts -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {T : Family g slope} {i n : ℕ}

theorem link_max (hs : 0 ≤ slope) {N p n b : ℕ}
    (hz : 0 < traceNormalization g slope N) {x : Sites g slope N p n} {y : Sites g slope N p b}
    (fx : Fits g slope N p x) (fy : Fits g slope N p y) :
    ‖moment g slope N p (join x y)‖ ≤ max (diag g slope N p x) (diag g slope N p y) := by
  have nx := diag_nn hs hz fx
  have ny := diag_nn hs hz fy
  apply le_of_sq_le_sq _ (nx.trans (le_max_left _ _))
  rw [joined_moment hz fx fy,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  refine le_trans (b := diag g slope N p x * diag g slope N p y) ?_ ?_
  · rw [diag_eq hz fx,diag_eq hz fy]
    exact (optimal_cost hs N p (word_cont _ _ _ _ _)).1.2 _ (word_cont _ _ _ _ _)
  · rw [sq]
    exact mul_le_mul (le_max_left _ _) (le_max_right _ _) ny (nx.trans (le_max_left _ _))

theorem choose_cut (hs : 0 ≤ slope) {N p n H k : ℕ}
    (hz : 0 < traceNormalization g slope N) {s : ℝ}
    (fit : 2^k*(H*(N+2)) ≤ half N p) (hd : 1 ≤ oddScale s N)
    {x : Sites g slope N p n} (w : Window g slope N p n H s x)
    (w' : Window g slope N p n H s (advance x 1)) :
    ∃ y : Sites g slope N p n, Window g slope N p n H s y ∧
      ‖moment g slope N p (join (advance x 1) x)‖ ≤ diag g slope N p y := by
  have le := (Nat.le_mul_of_pos_left (H*(N+2)) (by positivity : 0 < 2^k)).trans fit
  have h := link_max hs hz (strip_fit hd (strip_mono w'.1 le))
    (strip_fit hd (strip_mono w.1 le))
  rcases le_total (diag g slope N p (advance x 1)) (diag g slope N p x) with z|z
  · exact ⟨x,w,h.trans (max_le z le_rfl)⟩
  · exact ⟨advance x 1,w',h.trans (max_le le_rfl z)⟩

theorem physical_power (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) (sep : Function.Injective (T i).time)
    (size : (T i).arity = n + 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ A : ℝ, 1 ≤ A ∧ ∀ k : ℕ,
      ∀ᶠ a in nested, ‖readWord T (m a.2) (o a.1) i i‖^(2^k) ≤
        A^(2^k-1:ℕ) * sourceCap C (m a.2) (2^k*n+1) := by
  obtain ⟨s,sp,sm,H,win⟩ := windows L (T i) sep
  obtain ⟨C,hc,power⟩ := uniform_power hg hs sp sm
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  have far := L.meshMono.tendsto_atTop.comp nested_mesh
  refine ⟨C,hc,ceiling s,ceiling_one s,fun k => ?_⟩
  filter_upwards [win k,far.eventually env,far.eventually power] with a w h bound
  obtain ⟨fit,hd,x,y⟩ := w
  obtain ⟨z,wz,le⟩ := choose_cut hs.le h.2.2.1 fit hd x y
  refine (pow_le_pow_left₀ (norm_nonneg _) le _).trans ?_
  clear le
  revert wz
  revert z
  rw [size]
  intro z wz
  exact bound _ n _ k z wz.1 wz.2 fit

theorem escape_cascade (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G)
    {row base : ℕ → Law} {ν P : Law} (v : Built T m o row base ν P)
    (sep : Function.Injective (T i).time) (size : (T i).arity = n+1)
    (lost : slack ν (i+1) = 0) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∃ H : ℕ, ∀ k : ℕ, ∀ γ : ℝ, 0 < γ →
      ∀ᶠ a in nested, ∃ r : ℕ, r = 2^k*n+1 ∧ ∃ z : Sites g slope (m a.2) (o a.1) r,
        Strip (oddScale s (m a.2)) (2^k*(H*(m a.2+2))) z ∧
        Apart (oddScale s (m a.2)) z ∧
        ceiling s * γ^(2^k) < diag g slope (m a.2) (o a.1) z := by
  obtain ⟨s,sp,sm,H,win⟩ := windows L (T i) sep
  have gone := ((v.alternative i).resolve_left (not_lt.mpr lost.le)).2
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  have far := L.meshMono.tendsto_atTop.comp nested_mesh
  refine ⟨s,sp,sm,H,fun k γ gp => ?_⟩
  filter_upwards [win k,far.eventually env,far.eventually (physical_recut hg hs sp sm),
    gone.eventually_gt_atTop (ceiling s*γ)] with a w h grow big
  obtain ⟨fit,hd,x,y⟩ := w
  obtain ⟨z,wz,le⟩ := choose_cut hs.le h.2.2.1 fit hd x y
  have large := big.trans_le ((Complex.re_le_norm _).trans le)
  clear le
  revert wz large
  revert z
  rw [size]
  intro z wz large
  exact grow _ n _ k z wz.1 wz.2 fit γ gp large

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
