import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVSpan

/-! # Comparison of all placed Wilson windows to one time-zero source -/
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

variable {d : ℝ}

theorem physical_norm (h : Integrable inverseMass ρ) (R : CloverSplit.Represents G ρ)
    (hn : ρ (Iio 0) = 0) (ht : 0 ≤ t) (hd : 0 ≤ d) :
    difference (inserted G) d 8 t =
      ‖cancel hn hd (damp hn (div_nonneg ht (by norm_num : (0:ℝ) ≤ 2)) (source h)) 4‖^2 := by
  rw [cancellation_norm h hn ht hd 4]
  suffices ∀ j : ℕ, ∀ u : ℝ, 0 ≤ u →
      difference (inserted G) d j u = difference (sourceRead ρ) d j u from this 8 t ht
  intro j
  induction j with
  | zero => exact fun _ up => (source_inserted h R up).2
  | succ j ih =>
    intro u up
    simp only [difference,ih u up,ih _ (add_nonneg up hd)]

theorem grid_critical (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G) :
    ∀ᶠ a in nested, Integrable (critical (finiteRead g slope m o a)) timeLaw := by
  filter_upwards [(critical_convergence hg hs L).2.1] with a h
  apply h.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have small : traceRadius ≤ 1/2 := by
    rw [traceRadius,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  have mem : t ∈ Ioc (0:ℝ) (((o a.1:ℝ)+1)/2) :=
    ⟨ht.1,by linarith [ht.2,Nat.cast_nonneg (α := ℝ) (o a.1)]⟩
  rw [critical,critical,finiteRead,grid,inside,indicator_of_mem mem]
  rfl

theorem peak_transfer (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) :
    ∃ h : Integrable inverseMass ρ, ∃ hn : ρ (Iio 0) = 0,
    ∀ᶠ a in nested, ∀ r : ℝ, PeakBand g slope (m a.2) (o a.1) r →
      ∀ t d : ℝ, ∀ ht : 0 < t, ∀ hd : 0 < d, 3*r/4 ≤ t → t+8*d ≤ r →
      let V := cancel hn hd.le (damp hn (half_pos ht).le (source h)) 4
      price t d / 2 < zoomWeight r * (‖V‖^2 +
        Real.exp (-t)*d^7 * localError (finiteRead g slope m o a) G t d / t^7) := by
  have h := critical_energy hg hs L R
  have hn : ρ (Iio 0) = 0 := by obtain ⟨_,p,_⟩ := R; exact p
  refine ⟨h,hn,?_⟩
  obtain ⟨y,ix,_⟩ := sheet_convergence hg hs L
  have iy := (critical_convergence hg hs L).1
  filter_upwards [ix,grid_critical hg hs L,Wilson_window hg hs L]
    with a x i high r band t d ht hd lo hi
  intro V
  have u := high r band t d hd lo hi
  rw [localRead,← mul_div_assoc,lt_div_iff₀ (price_pos t hd),one_div,inv_mul_eq_div] at u
  have q := local_cost x y i iy ht hd (hi.trans band.2.1)
  rw [physical_norm h R hn ht.le hd.le] at q
  have k := (le_div_iff₀' (pow_pos ht 7)).mpr q
  apply u.trans_le
  apply mul_le_mul_of_nonneg_left _ (zoomWeight_pos band.1 (band.2.1.trans_lt radius_lt)).le
  rw [add_comm,← sub_le_iff_le_add]
  exact (le_abs_self _).trans k

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.peak_transfer
