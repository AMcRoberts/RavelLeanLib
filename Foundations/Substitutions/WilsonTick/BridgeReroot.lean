import Foundations.Substitutions.WilsonTick.BridgeLocalType
import Foundations.Substitutions.WilsonTick.Factor

/-! A bridge proposal draws a causal successor. Its auxiliary future can
be integrated out before the physical history continues. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice Doeblin YM.Next.Foundations

noncomputable section

variable {n : Side} {a : Axis}

/-- The auxiliary far leaf and threads are sampled with the middle leaf
integrated out. The prefactor is the actual vacuum weight of the two-step law. -/
def threadedProposal (β : ℝ) (X Z : Leaf SUtwo a n) (u v : Thread SUtwo a n) : ℝ :=
  let μ := trans n SUtwo a
  let k := heatR (G := SUtwo) (n := n) a β
  let h := top μ k
  let l := lam μ k
  (h Z / (l ^ 2 * h X)) *
    ∫ W, Slice.weight a β X W u * Slice.weight a β W Z v ∂μ

private lemma middle_integral_pos (β : ℝ) (X Z : Leaf SUtwo a n) (u v : Thread SUtwo a n) :
    0 < ∫ W, Slice.weight a β X W u * Slice.weight a β W Z v ∂trans n SUtwo a := by
  simp_rw [threaded_middle_factor]
  rw [integral_const_mul]
  exact mul_pos (by unfold evenPart; positivity) (middle_partition_pos β (endSignal X Z u v))

/-- The proposed end and the conditional middle law multiply back to
the original physical two-step weight. -/
theorem threaded_proposal_factor (β : ℝ) (X Y Z : Leaf SUtwo a n) (u v : Thread SUtwo a n) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let h := top μ k
    let l := lam μ k
    threadedProposal β X Z u v * threadedMiddle β X Z u v Y =
      (h Z / (l ^ 2 * h X)) * (Slice.weight a β X Y u * Slice.weight a β Y Z v) := by
  have hz := (middle_integral_pos β X Z u v).ne'
  dsimp only [threadedProposal, threadedMiddle]
  rw [mul_assoc, mul_div_cancel₀ _ hz]

/-- Integrating out the proposed end and threads gives the original one-tick
row. A match of the middle leaves can therefore be kept while the physical
future is drawn afresh from that common leaf. -/
theorem threaded_proposal_reroot {β : ℝ} (hβ : 0 ≤ β) (X Y : Leaf SUtwo a n) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let h := top μ k
    (∫ Z, ∫ u, ∫ v, threadedProposal β X Z u v * threadedMiddle β X Z u v Y
      ∂threads n SUtwo a ∂threads n SUtwo a ∂μ) = rowDensity μ k h X Y := by
  let μ := trans n SUtwo a
  let k := heatR (G := SUtwo) (n := n) a β
  let h := top μ k
  let l := lam μ k
  have hh : Ground μ k l h := heat_ground hβ
  have e (Z : Leaf SUtwo a n) :
      (∫ u, ∫ v, threadedProposal β X Z u v * threadedMiddle β X Z u v Y
        ∂threads n SUtwo a ∂threads n SUtwo a) =
        rowDensity μ k h X Y * rowDensity μ k h Y Z := by
    simp_rw [threaded_proposal_factor, integral_const_mul]
    rw [integral_mul_const, hh.rowDensity_two_step]
    rfl
  change _ = rowDensity μ k h X Y
  simp_rw [e]
  rw [integral_const_mul, (slab_bounds hβ).rowDensity_one (μ := μ) hh.weight Y, mul_one]

/-- A slice gauge change at the source is immaterial to the physical row. -/
theorem heat_source_orbit (β : ℝ) (X Y : Leaf SUtwo a n) (s : Thread SUtwo a n) :
    heatR a β (repaint a X s) Y = heatR a β X Y := by
  rw [heatR_symm a β (repaint a X s) Y, heat_repaint, heatR_symm a β Y X]

/-- Once two Wilson children have the same gauge orbit, the exact transition
row is common. All subsequent physical descendants can share that row. -/
theorem physical_row_source_orbit (β : ℝ) (X Y : Leaf SUtwo a n) (s : Thread SUtwo a n) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let h := top μ k
    rowDensity μ k h (repaint a X s) Y = rowDensity μ k h X Y := by
  dsimp only [rowDensity, op]
  simp_rw [heat_source_orbit]

/-- Reciprocal proposals give the same normalized child. The endpoint
frames are inverted along with the ordering of the slabs. -/
theorem reciprocal_proposal_matches (β : ℝ) (X Z : Leaf SUtwo a n) (u v : Thread SUtwo a n) :
    threadedMiddle β X Z u v = threadedMiddle β Z X v⁻¹ u⁻¹ := by
  apply same_end_signal_match
  funext e
  simp [endSignal, add_comm]

end

end Foundations.Substitutions.WilsonTick
