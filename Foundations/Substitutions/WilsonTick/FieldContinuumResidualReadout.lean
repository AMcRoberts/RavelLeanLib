import Foundations.Substitutions.WilsonTick.FieldContinuumCommonAnchor
import Foundations.Substitutions.WilsonTick.FieldContinuumCoefficients

/-! Charge omitted Wilson matches to the actual transported stencils. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations YM.RG

noncomputable section

variable {a : Axis} {n : Side}

open Classical in
/-- Absolute coefficient mass of the slots that can see an edit of the
given lattice link from this base site. Periodic occurrences are all
included through the original wrap map. -/
def transportedLinkInfluence (b : Slot → ℝ) (origin : Site n) (l : Edge (Site n)) : ℝ :=
  4 * ∑' s : Slot, if ∃ e : Edge Cover, e.1 ∈ s.stencil ∧ e.1 + step e.2 ∈ s.stencil ∧
      (wrap n e.1+origin,e.2) = l then |b s| else 0

/-- Read the transported Wilson row at a bridge slice, holding the
original temporal links and every other slice fixed. -/
def transportedLeafReadout (b : Slot → ℝ) (origin : Site n) (F : Circle SUtwo a n)
    (mark : Per n) (V : Leaf SUtwo a n) : ℝ :=
  ‖wilsonContinuumRow (G := SUtwo) b (expandAt origin (chain a (replaceLeaf F mark V)))‖

private theorem transported_leaf_readout_cont (b : Slot → ℝ) (origin : Site n)
    (F : Circle SUtwo a n) (mark : Per n) {σ C : ℝ} (hσ : 0 ≤ σ)
    (hb : SumBudget (fun s => |b s| * Real.exp (σ*s.length)) C) :
    Continuous (transportedLeafReadout b origin F mark) := by
  have h : Continuous (fun V => replaceLeaf F mark V) := by
    unfold replaceLeaf
    exact continuous_const.update mark (continuous_id.prodMk continuous_const)
  have hC : Continuous (fun V => expandAt origin (chain a (replaceLeaf F mark V))) := by
    apply continuous_pi
    intro e
    exact (continuous_apply (wrap n e.1+origin,e.2)).comp ((chain_cont a).comp h)
  exact ((wilson_continuum_row_continuous (G := SUtwo) b hσ hb).comp hC).norm

/-- A single missed link is priced by its real path dependencies. -/
theorem transported_leaf_readout_update_bound (b : Slot → ℝ) (origin : Site n)
    (F : Circle SUtwo a n) (mark : Per n) {σ C : ℝ} (hσ : 0 ≤ σ)
    (hb : SumBudget (fun s => |b s| * Real.exp (σ*s.length)) C)
    (e : Tile a n) (V : Leaf SUtwo a n) (u : SUtwo.El) :
    |transportedLeafReadout b origin F mark V -
      transportedLeafReadout b origin F mark (Function.update V e u)| ≤
        transportedLinkInfluence b origin (plane a mark e.1,e.2.val) := by
  classical
  let l : Edge (Site n) := (plane a mark e.1,e.2.val)
  let U := chain a (replaceLeaf F mark V)
  let Z := chain a (replaceLeaf F mark (Function.update V e u))
  have edit : Z = Function.update U l u := by
    have id : replaceLeaf (replaceLeaf F mark V) mark (Function.update V e u) =
        replaceLeaf F mark (Function.update V e u) := by
      unfold replaceLeaf
      simp [Function.update_self,Function.update_idem]
    have h := chain_replace_one (replaceLeaf F mark V) mark e u
    rw [show (replaceLeaf F mark V mark).1 = V by simp [replaceLeaf],id] at h
    exact h
  let U' : CoverConfig SUtwo := expandAt origin U
  let Z' : CoverConfig SUtwo := expandAt origin Z
  let p := fun s : Slot => ∃ d : Edge Cover, d.1 ∈ s.stencil ∧ d.1+step d.2 ∈ s.stencil ∧
    (wrap n d.1+origin,d.2) = l
  let i := fun s : Slot => if p s then |b s| else 0
  let j := fun s : Slot => if Agrees (↑s.stencil : Set Cover) U' Z' then 0 else |b s|
  have sv : Summable (fun s => |b s|) :=
    hb.2.1.of_nonneg_of_le (fun _ => abs_nonneg _) (fun s =>
      le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity)))
  have si : Summable i := sv.of_nonneg_of_le
    (fun s => by unfold i; split <;> positivity) (fun s => by unfold i; split <;> simp)
  have sj : Summable j := sv.of_nonneg_of_le
    (fun s => by unfold j; split <;> positivity) (fun s => by unfold j; split <;> simp)
  have le (s : Slot) : j s ≤ i s := by
    by_cases h : p s
    · simp only [i,if_pos h,j]
      split <;> simp
    · have ag : Agrees (↑s.stencil : Set Cover) U' Z' := by
        intro d h₁ h₂
        have ne : (wrap n d.1+origin,d.2) ≠ l := fun eq => h ⟨d,h₁,h₂,eq⟩
        change U (wrap n d.1+origin,d.2) = Z (wrap n d.1+origin,d.2)
        rw [edit,Function.update_of_ne ne]
      simp [i,j,h,ag]
  change |‖wilsonContinuumRow b U'‖ - ‖wilsonContinuumRow b Z'‖| ≤ 4 * ∑' s, i s
  refine ((abs_norm_sub_norm_le _ _).trans (wilson_continuum_row_mismatch hσ hb U' Z')).trans ?_
  exact mul_le_mul_of_nonneg_left (sj.tsum_le_tsum le si) (by norm_num)

/-- Every missed link now contributes its native stencil weight
to the residual. The existing common replacement measures spend
the remainder of the original conditional variance. -/
theorem common_anchors_pay_transported_readout (hn : 2 ≤ n.val)
    (F G : Circle SUtwo a n) (t : Per n) (ht : (1 : Per n) ≠ 0)
    {β r R : ℝ} (hβ : 0 ≤ β) (hR : 0 ≤ R) (hr : 0 < r) (hr₁ : r ≤ 1)
    (c : Flat a × (Flat a → Fin 3)) (b : Slot → ℝ) (origin : Site n) {σ C : ℝ}
    (hσ : 0 ≤ σ) (hb : SumBudget (fun s => |b s| * Real.exp (σ*s.length)) C) :
    let Y := (F (t+1)).1
    let s := endSignal (F t).1 (F (t+1+1)).1 (F t).2 (F (t+1)).2
    let S := wilsonCommonAnchorLinks β R F G t c
    let η := wilsonCommonAnchorLaw β r R F G t c
    let f := transportedLeafReadout b origin F (t+1)
    let w := fun e : Tile a n => transportedLinkInfluence b origin (plane a (t+1) e.1,e.2.val)
    let B := Finset.univ.filter (fun e : Tile a n => bridgeCellClass e = c)
    let α := commonAnchorFraction R * (Real.exp (-2) * (r^2 * Real.exp (-1) / 128))
    (α/2) * (bridgeClassSweepLoss β s c Y f - ∑ e ∈ B \ S, (w e)^2/2) ≤
      bridgeClassReplacementSweep β s c Y f S η := by
  classical
  intro Y s S η f w B α
  have cf : Continuous f := transported_leaf_readout_cont b origin F (t+1) hσ hb
  have h := (wilson_common_anchors_pay_selected hn F G t ht hβ hR hr hr₁ c f cf).2
  have res := bridge_class_residual_le_influence β s c Y f cf S w
    (transported_leaf_readout_update_bound b origin F (t+1) hσ hb)
  have a₀ : 0 ≤ α/2 := by unfold α commonAnchorFraction Radial.K; positivity
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left res _) a₀).trans h

end
end Foundations.Substitutions.WilsonTick
