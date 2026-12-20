import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVLocal

/-! # A common positive averaging rule before and after the Wilson limits -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


namespace UV
variable {N p A B : ℕ} {s t : ℝ}


variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
open CloverSplit (nested nested_limit nested_mesh)

open scoped InnerProductSpace
variable {ρ : Measure ℝ}

variable {X : ℝ → ℝ} {d : ℝ}

theorem price_pos (t : ℝ) (hd : 0 < d) : 0 < price t d :=
  mul_pos (Real.exp_pos _) (pow_pos (sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd))) _)

def localRead (X : ℝ → ℝ) (t d : ℝ) :=
  difference (inserted X) d 8 t / price t d

theorem local_read_bounds (x : Integrable (sheet X) future) (ht : 0 ≤ t) (hd : 0 < d)
    {a b : ℝ} (window : ∀ u ∈ Ioo t (t+8*d), a ≤ X u ∧ X u ≤ b) :
    a ≤ localRead X t d ∧ localRead X t d ≤ b := by
  obtain ⟨m,e⟩ := placed_mass ht hd.le
  obtain ⟨i,f⟩ := placed_integral x ht hd.le
  have pt (u : ℝ) :
      placedKernel d t u * a ≤ placedKernel d t u * X u ∧
      placedKernel d t u * X u ≤ placedKernel d t u * b := by
    by_cases h : u ∈ Ioo t (t+8*d)
    · obtain ⟨l,r⟩ := window u h
      have nn := placedKernel_nonnegative hd.le t u
      exact ⟨mul_le_mul_of_nonneg_left l nn,mul_le_mul_of_nonneg_left r nn⟩
    simp only [mem_Ioo,not_and_or,not_lt] at h
    rw [placedKernel_zero hd.le h]
    simp
  have bound (c : ℝ) : Integrable (fun u => placedKernel d t u * c) future := m.mul_const c
  have a' := integral_mono (bound a) i (fun u => (pt u).1)
  have b' := integral_mono i (bound b) (fun u => (pt u).2)
  rw [integral_mul_const,e,f] at a' b'
  exact ⟨(le_div_iff₀' (price_pos t hd)).mpr a',(div_le_iff₀' (price_pos t hd)).mpr b'⟩

theorem Wilson_window (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G) :
    ∀ᶠ a in nested, ∀ r : ℝ, PeakBand g slope (m a.2) (o a.1) r →
      ∀ t d : ℝ, 0 < d → 3*r/4 ≤ t → t+8*d ≤ r →
      1/2 < zoomWeight r * localRead (finiteRead g slope m o a) t d := by
  obtain ⟨_,intg,_⟩ := sheet_convergence hg hs L
  have ord := (L.meshMono.tendsto_atTop.comp nested_mesh).eventually (lattice_order (g := g) hs)
  filter_upwards [intg,ord] with a i order r peak t d hd lo hi
  obtain ⟨rp,fit,wide,high,_⟩ := peak
  have tp : 0 < t := by linarith
  have small : traceRadius ≤ 1/2 := by
    rw [traceRadius,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  have tv : 2 ≤ t*((m a.2:ℝ)+2) := by
    linarith only [wide,mul_le_mul_of_nonneg_right lo (by positivity : 0 ≤ (m a.2:ℝ)+2)]
  have z := order (o a.1) t tv
  have big : r ≤ upperRadius := by unfold upperRadius; linarith
  apply high.trans_le
  apply mul_le_mul_of_nonneg_left _ (zoomWeight_pos rp (fit.trans_lt radius_lt)).le
  have e (u) (h : u ∈ Ioo t (t+8*d)) :
      sample g slope m o a r ≤ finiteRead g slope m o a u ∧
      finiteRead g slope m o a u ≤ sample g slope m o a t := by
    have ur := h.2.le.trans hi
    have mem : u ∈ Ioc (0:ℝ) (((o a.1:ℝ)+1)/2) :=
      ⟨tp.trans h.1,by linarith [Nat.cast_nonneg (α := ℝ) (o a.1)]⟩
    rw [finiteRead,grid,inside,indicator_of_mem mem]
    exact ⟨(z u r h.1.le ur big).2,(z t u le_rfl h.1.le (ur.trans big)).2⟩
  exact (local_read_bounds i tp.le hd e).1

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Wilson_window
