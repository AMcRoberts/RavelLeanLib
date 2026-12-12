import Foundations.Substitutions.WilsonTick.FieldContinuumReferenceRecut

namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped symmDiff

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

theorem held_framed_mask_action_empty (β : ℝ) (H : Finset (PinnedLink N a n))
    (U : ShellInteriorField H → Thread SUtwo a n) (z : PairedHistory N a n) :
    heldFramedMaskAction β H U ∅ z = 0 := by
  classical
  unfold heldFramedMaskAction pinnedContourLogAction
  have : pinnedCutInteractions (∅ : Finset (PinnedLink N a n)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨_,⟨_,_,h⟩,_⟩ := Finset.mem_filter.mp hi
    exact Finset.notMem_empty _ h
  simp [this]

theorem held_cut_parity_card_le (R : ℕ → Finset (PinnedLink N a n)) (M : ℕ) :
    (heldCutParity R M).card ≤ ∑ k ∈ Finset.range M, (R k).card := by
  classical
  induction M with
  | zero => simp [heldCutParity]
  | succ M ih =>
    rw [Finset.sum_range_succ]
    exact (Finset.card_le_card Finset.symmDiff_subset_union).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right ih _))

theorem held_cut_parity_subset (R : ℕ → Finset (PinnedLink N a n)) (M : ℕ) :
    heldCutParity R M ⊆ (Finset.range M).biUnion R := by
  classical
  induction M with
  | zero => simp [heldCutParity]
  | succ M ih =>
    intro x hx
    rcases Finset.mem_symmDiff.mp hx with ⟨h,_⟩|⟨h,_⟩
    · obtain ⟨k,hk,hx⟩ := Finset.mem_biUnion.mp (ih h)
      exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega),hx⟩
    · exact Finset.mem_biUnion.mpr ⟨M,Finset.mem_range.mpr (by omega),h⟩

/-- The `loop_area` budget: the complete parity action of `M` stages is
bounded pointwise by the full-coupling incident charge of its addresses,
so by `24β·cap` times the summed stage sizes. With stages of bounded
size `s` this is the budget `C·M` with `C = 24β·cap·s`. -/
theorem held_cut_parity_action_le_stage_sizes (hn : 2 ≤ n.val) {β : ℝ} (β0 : 0 ≤ β)
    (H : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (R : ℕ → Finset (PinnedLink N a n)) (M : ℕ)
    (free : ∀ k < M, Disjoint (R k) H) (parent : ∀ k < M, ∀ e : Tile a n, (0,e) ∉ R k)
    (terminal : ∀ k < M, ∀ e : Tile a n, (Fin.last N,e) ∉ R k) (z : PairedHistory N a n) :
    heldFramedMaskAction β H U (heldCutParity R M) z ≤
      24*β*(∑ k ∈ Finset.range M, ((R k).card:ℝ))*(pinnedIncidentCapacity a:ℝ) := by
  classical
  let P := heldCutParity R M
  have sub := held_cut_parity_subset R M
  have pH : Disjoint P H := by
    refine Finset.disjoint_left.mpr fun x hx hh => ?_
    obtain ⟨k,hk,hx⟩ := Finset.mem_biUnion.mp (sub hx)
    exact Finset.disjoint_left.mp (free k (Finset.mem_range.mp hk)) hx hh
  have p0 (e : Tile a n) : (0,e) ∉ P := fun hx => by
    obtain ⟨k,hk,hx⟩ := Finset.mem_biUnion.mp (sub hx)
    exact parent k (Finset.mem_range.mp hk) e hx
  have es : (∅ : Finset (PinnedLink N a n)) ∆ P = P := by
    ext x; simp [Finset.mem_symmDiff]
  have pT (e : Tile a n) : (Fin.last N,e) ∉ (∅ : Finset (PinnedLink N a n)) ∆ P := by
    rw [es]
    intro hx
    obtain ⟨k,hk,hx⟩ := Finset.mem_biUnion.mp (sub hx)
    exact terminal k (Finset.mem_range.mp hk) e hx
  have h := held_framed_signed_recut_le_changed_addresses hn β0 H ∅ P U
    (Finset.disjoint_empty_left _) pH (fun _ h => Finset.notMem_empty _ h) p0 pT z
  rw [held_framed_mask_action_empty,zero_add,es] at h
  refine h.trans ?_
  have card : (P.card:ℝ) ≤ ∑ k ∈ Finset.range M, ((R k).card:ℝ) := by
    exact_mod_cast held_cut_parity_card_le R M
  have cap : (0:ℝ) ≤ pinnedIncidentCapacity a := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left card (by positivity)) cap

end

end Foundations.Substitutions.WilsonTick
