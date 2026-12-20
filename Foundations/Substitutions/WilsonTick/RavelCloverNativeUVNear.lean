import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVReflect

/-! # Uniform propagation across the mesh threshold and the resolved range -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {ρ : Measure ℝ}

open CloverSplit (nested nested_limit nested_mesh)

variable {N p : ℕ} {s t : ℝ}


theorem backward (hs : 0 < slope) (hn : 1 ≤ N)
    (sm : s ∈ Ioc (0:ℝ) traceRadius) (tm : t ∈ Ioc (0:ℝ) traceRadius)
    (ts : t ≤ s) (st : s ≤ 2*t) :
    score g slope N p s ≤ 256 * score g slope N p t := by
  have le : max 1 (oddScale t N) ≤ max 1 (oddScale s N) :=
    max_le_max le_rfl (Nat.floor_le_floor (by gcongr))
  have h := read_order (g := g) hs.le N p (le_max_left _ _) le (bound_address hn sm)
  have wp := zoomWeight_pos tm.1 (tm.2.trans_lt radius_lt)
  unfold score
  rw [← mul_assoc (256:ℝ)]
  exact mul_le_mul (scale_transfer tm.1 ts sm.2 st) h.2 h.1 (by positivity)

theorem forward_square (hs : 0 < slope) (hn : 1 ≤ N) (reg : Regular g slope N p)
    (sm : s ∈ Ioc (0:ℝ) traceRadius) (tm : t ∈ Ioc (0:ℝ) traceRadius)
    (st : s ≤ t) (nearby : t ≤ 5/4*s) (wide : 8 ≤ s*((N:ℝ)+2)) :
    score g slope N p s ^ 2 ≤ 256^2 * score g slope N p t := by
  let X := fun u => scale g slope N p ^ 2 * unscaled g slope N p u
  have nn (u) (hu : u ∈ Ioc (0:ℝ) traceRadius) : 0 ≤ X u :=
    nonneg_of_mul_nonneg_right (reg.2.1 u hu).1 (zoomWeight_pos hu.1 (hu.2.trans_lt radius_lt))
  have m : s/4 ∈ Ioc (0:ℝ) traceRadius := ⟨by linarith [sm.1],by linarith [sm.1,sm.2]⟩
  have a := scale_transfer (half_pos sm.1) (half_lt_self sm.1).le sm.2 (by linarith)
  have b := scale_transfer m.1 (by linarith [sm.1] : s/4 ≤ s/2)
    ((half_lt_self sm.1).le.trans sm.2) (by linarith)
  have first : zoomWeight s * X (s/4) ≤ 256^2 := by
    have e : zoomWeight s ≤ 256^2 * zoomWeight (s/4) := by linarith only [a,b]
    refine (mul_le_mul_of_nonneg_right e (nn _ m)).trans ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_right (by norm_num) (reg.2.1 _ m).2
  have last : zoomWeight s * X t ≤ score g slope N p t :=
    mul_le_mul_of_nonneg_right (zoomWeight_mono sm.1 st tm.2) (nn _ tm)
  have w := zoomWeight_pos sm.1 (sm.2.trans_lt radius_lt)
  change (zoomWeight s * X s)^2 ≤ _
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (reflect_window (g := g) (p := p) hs hn tm st nearby wide)
    (sq_nonneg (zoomWeight s))).trans ?_
  exact le_trans (by ring : zoomWeight s ^ 2 * (X (s/4) * X t) =
    (zoomWeight s * X (s/4)) * (zoomWeight s * X t)).le
    (mul_le_mul first last (mul_nonneg w.le (nn _ tm)) (by norm_num))

theorem first_ticks (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ C > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ p s t, s ∈ Ioc (0:ℝ) traceRadius →
      t ∈ Ioc (0:ℝ) traceRadius → s ≤ t → t * ((N:ℝ)+2) ≤ 10 →
      score g slope N p s ≤ C * score g slope N p t := by
  obtain ⟨l,lp,u,up,cap⟩ := tick_profile hg hs 5
  refine ⟨u/l,by positivity,?_⟩
  filter_upwards [cap] with N h p s t sm tm st small
  let D := (N:ℝ)+2
  have dp : 0 < D := by unfold D; positivity
  have logp := Real.log_pos (by unfold D; linarith [Nat.cast_nonneg (α := ℝ) N] : 1 < D)
  have both (x) (xp : 0 < x) (xt : x ≤ t) :
      l ≤ Real.log D ^2 * unscaled g slope N p x ∧ Real.log D ^2 * unscaled g slope N p x ≤ u := by
    let j := max 1 (oddScale x N) - 1
    have lo : (oddScale x N:ℝ) ≤ x*D/2 := Nat.floor_le (by positivity)
    change t*D ≤ 10 at small
    have fit : oddScale x N ≤ 5 := by
      exact_mod_cast (by linarith [mul_le_mul_of_nonneg_right xt dp.le] : (oddScale x N:ℝ) ≤ 5)
    have e := h p j (by unfold j; omega)
    rw [show 2*j+3 = addressAt N x by unfold j addressAt; omega] at e
    exact e
  have a := (both s sm.1 st).2
  have b := (both t tm.1 le_rfl).1
  have tn := (pos_of_mul_pos_right (lp.trans_le b) (sq_nonneg _)).le
  have rawle : unscaled g slope N p s ≤ u/l * unscaled g slope N p t := by
    apply le_of_mul_le_mul_left _ (pow_pos logp 2)
    rw [mul_left_comm]
    exact a.trans ((div_mul_cancel₀ u lp.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left b (by positivity)))
  have wp := zoomWeight_pos sm.1 (sm.2.trans_lt radius_lt)
  unfold score
  rw [mul_left_comm (u/l) (zoomWeight t),mul_left_comm (u/l) (scale g slope N p ^ 2)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left rawle (sq_nonneg _)) wp.le).trans
    (mul_le_mul_of_nonneg_right (zoomWeight_mono sm.1 st tm.2) (by positivity))

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
