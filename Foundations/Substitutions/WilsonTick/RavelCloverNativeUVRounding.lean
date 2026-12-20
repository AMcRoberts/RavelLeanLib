import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVSecant

/-! # Uniform physical displacement bound for normalized clover readings -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


namespace UV
variable {N p A B : ℕ} {s t : ℝ}


def driftPrice (N : ℕ) (s t : ℝ) :=
  2048 * ((t-s)*((N:ℝ)+2)/2+1) / (s*((N:ℝ)+2))

theorem shift_cost (hs : 0 < slope) (reg : Regular g slope N p)
    (sm : s ∈ Ioc (0:ℝ) traceRadius) (st : s ≤ t) (fit : t ≤ traceRadius)
    (wide : 8 ≤ s*((N:ℝ)+2)) :
    zoomWeight s * (atTime g slope N p s - atTime g slope N p t) ∈
      Icc 0 (driftPrice N s t) := by
  let D := (N:ℝ)+2
  let i := oddScale (s/2) N
  let j := oddScale s N
  let k := oddScale t N
  let X := oddRead g slope N p
  have sp := sm.1
  have tp := sp.trans_le st
  have wp := zoomWeight_pos sp (sm.2.trans_lt radius_lt)
  have dp : 0 < D := by unfold D; positivity
  have lo : 1 ≤ i := by
    apply Nat.le_floor
    push_cast
    linarith only [wide]
  have ij : i ≤ j := Nat.floor_le_floor (by gcongr; linarith)
  have jk : j ≤ k := Nat.floor_le_floor (by gcongr)
  have fi : 2*k+1 ≤ (p+1)*(N+2) :=
    (address_fit tp fit).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos p))
  have a := oddScale_bounds (half_pos sp).le N
  have b := oddScale_bounds sp.le N
  have c := oddScale_bounds tp.le N
  push_cast at a b c
  have left : s*D ≤ 8*((j:ℝ)-i) := by
    unfold D j i
    linarith only [a.2,b.1,wide]
  have right : (k:ℝ)-j ≤ (t-s)*D/2+1 := by
    unfold D k j
    linarith only [b.1,c.2]
  have hi : zoomWeight s * X i ≤ 256 := by
    have e := scale_transfer (half_pos sp) (half_lt_self sp).le sm.2 (by linarith)
    have nn : 0 ≤ X i := (read_order hs.le N p lo le_rfl (by omega)).1
    have q := (reg.2.1 (s/2) ⟨half_pos sp,(half_lt_self sp).le.trans sm.2⟩).2
    unfold score unscaled addressAt at q
    rw [max_eq_right lo] at q
    apply (mul_le_mul_of_nonneg_right e nn).trans
    rw [mul_assoc]
    exact mul_le_of_le_one_right (by norm_num) q
  have h := read_order (g := g) hs.le N p (lo.trans ij) jk fi
  have nn : 0 ≤ X j := h.1.trans h.2
  have diff : 0 ≤ X j-X k := sub_nonneg.mpr h.2
  change zoomWeight s * (X j-X k) ∈ Icc 0 _
  refine ⟨mul_nonneg wp.le diff, (le_div_iff₀ (mul_pos sp dp)).mpr ?_⟩
  have kj : 0 ≤ (k:ℝ)-j := sub_nonneg.mpr (by exact_mod_cast jk)
  have sec : ((j:ℝ)-i)*(X j-X k) ≤ ((k:ℝ)-j)*X i :=
    (cut_secant hs lo ij jk fi).trans (mul_le_mul_of_nonneg_left (sub_le_self _ nn) kj)
  have l := mul_le_mul_of_nonneg_left left (mul_nonneg wp.le diff)
  have r := mul_le_mul_of_nonneg_left sec wp.le
  have u := mul_le_mul_of_nonneg_left hi kj
  change zoomWeight s * (X j-X k) * (s*D) ≤ 2048*((t-s)*D/2+1)
  linarith only [l,r,u,right]

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
