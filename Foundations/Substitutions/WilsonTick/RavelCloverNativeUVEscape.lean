import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVTransport

/-! # Where a normalized clover peak must go on an ordered Wilson refinement -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {ρ : Measure ℝ}

open CloverSplit (nested nested_limit nested_mesh)

def Intermediate (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) :=
  ∀ δ > (0:ℝ), ∀ J : ℕ, ∀ b < (1:ℝ),
    ∀ᶠ a in nested, let N := m a.2; let p := o a.1
      ∃ r ∈ Ioo (0:ℝ) δ, BandAt g slope m o a r ∧
        (J:ℝ) < r*((N:ℝ)+2) ∧ b < signal g slope N p r

theorem intermediate (hs : 0 < slope) (hm : StrictMono m)
    (loss : escaping g slope m o) (thin : Thin g slope m o) :
    Intermediate g slope m o := by
  intro δ dp J b bp
  obtain ⟨_,_,peak⟩ := loss δ dp
  have ord := (hm.tendsto_atTop.comp nested_mesh).eventually (lattice_order (g := g) hs)
  filter_upwards [peak (max b (1/2)) (max_lt bp (by norm_num)),ord,
    thin (J+4) (by omega) (1/2) (by norm_num)] with a h order exclude
  intro N p
  obtain ⟨r,⟨rp,fit⟩,small,k,z⟩ := h.1
  change max b (1/2) < zoomWeight r * atTime g slope N p r at z
  obtain ⟨exceeds,high⟩ := max_lt_iff.mp z
  have start : 2 ≤ r*((N:ℝ)+2) := by
    have j := (Nat.le_floor_iff (by positivity : 0 ≤ r*((N:ℝ)+2)/2)).mp
      (show 1 ≤ ⌊r*((N:ℝ)+2)/2⌋₊ from k)
    push_cast at j
    linarith
  have many : ((J+4:ℕ):ℝ) < r*((N:ℝ)+2) := by
    by_contra! no
    exact high.not_ge (exclude r start no).le
  push_cast at many
  have wide : 7/2 ≤ r*((N:ℝ)+2) := by linarith [Nat.cast_nonneg (α := ℝ) J]
  refine ⟨r,⟨rp,small⟩,⟨rp,fit,wide,high,?_⟩,by linarith,exceeds⟩
  intro t ht
  have tp : 0 < t := lt_of_lt_of_le (by positivity) ht.1
  have small : 3*t ≤ upperRadius := by unfold upperRadius; linarith [ht.2]
  have ticks : 2 ≤ t*((N:ℝ)+2) := by
    linarith only [wide,mul_le_mul_of_nonneg_right ht.1
      (by positivity : 0 ≤ (N:ℝ)+2)]
  have price := interval_charge (G := atTime g slope N p) tp
    (by linarith [ht.2] : 5/3*t ≤ r) (by linarith [ht.1])
    (fun u v l le h => order p t ticks u v l le (h.trans small))
  have w := scale_transfer tp (by linarith [ht.2]) fit (by linarith [ht.1])
  have a : 0 < atTime g slope N p r :=
    pos_of_mul_pos_right (lt_trans (by norm_num) high) (by unfold zoomWeight; positivity)
  have low : 1/512 < zoomWeight t * atTime g slope N p r := by
    linarith only [high,mul_le_mul_of_nonneg_right w a.le]
  unfold floorValue
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left price.1
    (by unfold zoomWeight; positivity : 0 ≤ zoomWeight t))
  linarith only [mul_lt_mul_of_pos_left low gain_pos]


theorem sources (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) :
    (∃ s ∈ Ioc (0:ℝ) traceRadius, zoomWeight s * energyRead ρ s = 1) ∨
    (∃ b > (0:ℝ), ∀ J : ℕ, 0 < J → ∃ c > (0:ℝ), ∃ᶠ a in nested,
      b ≤ relative g slope (m a.2) (o a.1) ∧
      ∀ r : ℝ, 2 ≤ r*((m a.2:ℝ)+2) → r*((m a.2:ℝ)+2) ≤ J →
        c ≤ signal g slope (m a.2) (o a.1) r) ∨
    (Vanishes g slope m o ∧ Intermediate g slope m o) := by
  by_cases gap : escaping g slope m o
  · right
    by_cases lost : Vanishes g slope m o
    · exact .inr ⟨lost,intermediate hs L.meshMono gap
        ((vanishes_iff hg hs L.meshMono).mp lost)⟩
    exact .inl (retained_together hg hs L.meshMono lost)
  exact .inl ((maximum hg hs L R).mpr gap)

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.sources
