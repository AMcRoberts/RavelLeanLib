import Foundations.Substitutions.WilsonTick.RavelCloverNativeSquare
import Foundations.Substitutions.WilsonTick.RavelCloverNativeFamily

/-! # Lower bounds on the original Wilson family extended by one scalar observable -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Set Topology YangMills
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

/-- The price is evaluated at the three actual insertion addresses. -/
def crossing (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (r : ℝ) :=
  let j := oddAddress N r
  let k := oddAddress N (2*r)
  let X := axial g slope 1 N p
  zoomWeight r * (X j - 2*X k + X (j+2*(k-j)))

theorem retained (hg : g.IsSimple) (hs : 0 < slope) :
    ∀ᶠ N in atTop, ∀ p t, 0 < t → 2*t ≤ traceRadius → t ≤ 1/8 → 1 ≤ oddScale t N →
      (1/2 < zoomWeight traceRadius * axial g slope 1 N p (oddAddress N t)) ∨
      ∃ r : ℝ, 0 < r ∧ r < t ∧ 1 ≤ oddScale r N ∧ 29/32 < crossing g slope N p r := by
  filter_upwards [scale_exact hg hs,charge hg hs,axial_eq hg hs] with N ex pay iden p t ht tr sm lo
  obtain ⟨r,h0,h1,hj,peak⟩ := (ex p).2 (15/16) (by norm_num)
  by_cases small : r < t
  · right
    have b := (pay p r h0 (by linarith) (small.le.trans sm) hj).2.2
    refine ⟨r,h0,small,hj,?_⟩
    have eq : crossing g slope N p r = square g slope N p r := by
      simp only [crossing,square,iden,one_pow,one_mul]
    rw [eq]
    linarith
  left
  have le : oddScale t N ≤ oddScale r N := Nat.floor_le_floor (by
    have := le_of_not_gt small
    gcongr)
  have fit : oddAddress N r ≤ (p+1)*(N+2) :=
    (address_fit h0 h1).trans (le_mul_of_one_le_left (by omega) (by omega))
  have a := read_order (g := g) hs.le N p lo le fit
  have e : signal g slope N p r ≤ zoomWeight traceRadius * read g slope N p (oddAddress N t) :=
    mul_le_mul (zoomWeight_mono h0 h1 le_rfl) a.2 a.1
      (zoomWeight_pos radius_pos radius_lt).le
  rw [iden,one_pow,one_mul]
  exact lt_of_lt_of_le (by norm_num : (1:ℝ)/2 < 15/16) (peak.le.trans e)

def SmallCrossing (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (t : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < t ∧ 1 ≤ oddScale r N ∧ 29/32 < crossing g slope N p r

/-- The volume schedule can be imposed before looking for a witness.
If the fixed-time read vanishes in the ordered limit, the crossing is
forced on every shorter interval in the same limit. -/
theorem ordered_retention (hg : g.IsSimple) (hs : 0 < slope)
    {m : ℕ → ℕ} (hm : StrictMono m) (o : ℕ → ℕ) (t : ℝ)
    (ht : 0 < t) (tr : 2*t ≤ traceRadius) (sm : t ≤ 1/8) :
    (∃ᶠ i in atTop, ∃ᶠ j in atTop, 1/2 < zoomWeight traceRadius *
      axial g slope 1 (m j) (o i) (oddAddress (m j) t)) ∨
    (∀ᶠ i in atTop, ∀ᶠ j in atTop, SmallCrossing g slope (m j) (o i) t) := by
  by_cases h : ∃ᶠ i in atTop, ∃ᶠ j in atTop, 1/2 < zoomWeight traceRadius *
      axial g slope 1 (m j) (o i) (oddAddress (m j) t)
  · exact Or.inl h
  right
  filter_upwards [not_frequently.mp h] with i hi
  have small : t < (0:ℕ)+ (1:ℝ) := by norm_num; linarith
  filter_upwards [not_frequently.mp hi,hm.tendsto_atTop.eventually (retained hg hs),
    hm.tendsto_atTop.eventually (oddScale_eventually (p := 0) ht small)] with j hj hN htN
  exact (hN (o i) t ht tr sm htN.1).resolve_left hj

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.ordered_retention
