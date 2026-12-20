import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordComparison

/-! # The time average is one physical Wilson observable -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

variable {N p n : ℕ}

variable {m b : ℕ}

def block (g : GaugeGroup) (slope : ℝ) (N p m : ℕ) (x : Sites g slope N p n)
    (U : halfField g slope N p) :=
  ∑ i : Fin (m+1), ((m:ℝ)+1)⁻¹ *
    word g slope N p (advance (retreat x m) (2*i.val)) U

theorem block_cont (g : GaugeGroup) (slope : ℝ) (N p m : ℕ) (x : Sites g slope N p n) :
    Continuous (block g slope N p m x) :=
  continuous_finsetSum _ fun _ _ => (word_cont _ _ _ _ _).const_mul _

theorem block_price (hz : 0 < traceNormalization g slope N)
    {x : Sites g slope N p n} (pad : Padded g slope N p m x) :
    blockPrice g slope N p m x =
      pairing g slope N p (block g slope N p m x) (block g slope N p m x) := by
  let W := ravelWilsonFamily g slope
  let μ := law g slope N p
  have : IsFiniteMeasure μ := by
    have : IsProbabilityMeasure W.haar := W.probability
    change IsFiniteMeasure (wilsonLaw g (ravelLattice g slope N p) (W.beta N p) W.haar)
    infer_instance
  let X := fun i : Fin (m+1) => word g slope N p (advance (retreat x m) (2*i.val))
  have cx (i) : Continuous (X i) := word_cont _ _ _ _ _
  refine Eq.trans ?_ (SlicePacket.weighted_form μ X X cx cx (fun _ => ((m:ℝ)+1)⁻¹)).symm
  unfold blockPrice reflectedAverage
  simp only [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [joined_moment hz (pad.room.fits (by omega)) (pad.room.fits (by omega)),Complex.ofReal_re]
  change reflForm μ (X i) (X j) / _ = _
  rw [div_eq_mul_inv,← inv_pow,pow_two,mul_comm]

theorem block_optimal (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    {x : Sites g slope N p n} (pad : Padded g slope N p m x) :
    IsLeast (admissibleCost g slope N p (block g slope N p m x))
      (blockPrice g slope N p m x) := by
  rw [block_price hz pad]
  exact optimal_cost hs _ _ (block_cont _ _ _ _ _ _)

theorem block_admits_central (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    {x : Sites g slope N p n} (pad : Padded g slope N p m x)
    {B : ℝ} (h : B ∈ admissibleCost g slope N p (block g slope N p m x)) :
    B ∈ admissibleCost g slope N p (word g slope N p x) := by
  refine ⟨h.1,fun Y cy => ?_⟩
  have le := (block_comparison hs hz pad).2.trans ((block_optimal hs hz pad).2 h)
  exact ((optimal_cost hs N p (word_cont g slope N p x)).1.2 _ cy).trans
    (mul_le_mul_of_nonneg_right le (pairing_nonneg hs N p cy))

theorem all_word_comparison (hg : g.IsSimple) (hs : 0 < slope) :
    ∀ᶠ N in atTop, ∀ p n b m k, ∀ x : Sites g slope N p n, ∀ y : Sites g slope N p b,
      Padded g slope N p m x → Padded g slope N p k y →
      let X := block g slope N p m x
      let Y := block g slope N p k y
      ‖moment g slope N p (join x y)‖^2 ≤
        sInf (admissibleCost g slope N p X) * sInf (admissibleCost g slope N p Y) := by
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  filter_upwards [env] with N h p n b m k x y px py
  have hz := h.2.2.1
  dsimp only
  rw [(block_optimal hs.le hz px).csInf_eq,(block_optimal hs.le hz py).csInf_eq]
  exact mixed_block_bound hs.le hz px py

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.all_word_comparison
