import Foundations.Substitutions.Bell.BinarySelection

/-! # Selection by one shared event

A setting can independently retain or remove source cells. A hidden
record determines the remainder of the prepared cut. Selecting a run
depends only on the minimizing root at one fixed receiver. There is
a most permissive setting common to every hidden record. -/
namespace Foundations.Substitutions.Bell.PeakSelection
open Evolution.CausalSectors Evolution.BoundaryClock Evolution.AncestryMemory
open Evolution.SharedPeak PisotSpec.NonunitReturnSeparation
open scoped Classical
noncomputable section
variable {n : ℕ} {u : Fin n → ℝ} {p : Addr n} {I : Type*}

/-- Keep all acceptable optional cells and no unacceptable ones. -/
def favorable (U : Finset (Addr n)) (good : Addr n → Prop) := U.filter good

theorem dominates (inj : Function.Injective (observedLength u))
    (base U W : Finset (Addr n)) (inside : W ⊆ U) (hp : p ∈ base)
    (good : Addr n → Prop) (yes : good (origin (base ∪ W) u p)) :
    good (origin (base ∪ favorable U good) u p) := by
  let S := base ∪ W
  let V := base ∪ favorable U good
  obtain ⟨a,ap,ae⟩ := origin_spec u (show p ∈ S from Finset.mem_union_left _ hp)
  obtain ⟨b,bp,be⟩ := origin_spec u (show p ∈ V from Finset.mem_union_left _ hp)
  have av : origin S u p ∈ V := by
    rcases Finset.mem_union.mp a with old|add
    · exact Finset.mem_union_left _ old
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨inside add,yes⟩)
  rcases Finset.mem_union.mp b with old|add
  · have bs : origin V u p ∈ S := Finset.mem_union_left _ old
    have eq : origin V u p = origin S u p := inj (le_antisymm
      (be.symm.trans_le (first_le av ap)) (ae.symm.trans_le (first_le bs bp)))
    change good (origin V u p)
    rwa [eq]
  · exact (Finset.mem_filter.mp add).2

variable [Fintype I]

def kept (base : I → Finset (Addr n)) (u : Fin n → ℝ) (p : Addr n)
    (good : Addr n → Prop) (W : Finset (Addr n)) :=
  Finset.univ.filter fun h => good (origin (base h ∪ W) u p)

/-- Uniform independent preparations give each pair equal prior mass.
Equal retained setting counts then force the same hidden records,
not just the same number of records. -/
theorem equal_support (inj : Function.Injective (observedLength u))
    (base : I → Finset (Addr n)) (hp : ∀ h, p ∈ base h)
    (U : Finset (Addr n)) (good : Addr n → Prop)
    (fair : ∀ W ⊆ U, (kept base u p good W).card =
      (kept base u p good (favorable U good)).card)
    (W : Finset (Addr n)) (inside : W ⊆ U) :
    kept base u p good W = kept base u p good (favorable U good) := by
  apply Finset.eq_of_subset_of_card_le _ (fair W inside).ge
  intro h hh
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    dominates inj (base h) U W inside (hp h) good (Finset.mem_filter.mp hh).2⟩

def law (s : Finset I) (i : I) : ℝ := if i ∈ s then (s.card:ℝ)⁻¹ else 0

theorem normalized (s : Finset I) (ne : s.Nonempty) : ∑ i, law s i = 1 := by
  have pos := Finset.card_pos.mpr ne
  unfold law
  rw [← Finset.sum_filter]
  simp [ne_of_gt pos]

/-- Apply the address-graph Bell theorem with the peak-selected law. -/
theorem fair_score (inj : Function.Injective (observedLength u))
    (base : I → Finset (Addr n)) (hp : ∀ h, p ∈ base h)
    (U : Finset (Addr n)) (good : Addr n → Prop)
    (settings : Fin 4 → Finset (Addr n)) (sub : ∀ c, settings c ⊆ U)
    (full : ∀ W ⊆ U, ∃ c, settings c = W)
    (fair : ∀ c d, (kept base u p good (settings c)).card =
      (kept base u p good (settings d)).card)
    (support : (kept base u p good (settings 0)).Nonempty)
    (lose : I → Fin 4) :
    chsh (fun c => law (kept base u p good (settings c))) lose = 2 := by
  obtain ⟨d,hd⟩ := full (favorable U good) (Finset.filter_subset _ _)
  have same (c) := equal_support inj base hp U good (by
    intro W hw
    obtain ⟨j,rfl⟩ := full W hw
    rw [← hd]
    exact fair j d) (settings c) (sub c)
  apply independent _ _ (normalized _ support)
  intro c i
  rw [same c,same 0]

/-- The geometric predicate used in the experiment is a test on the
root itself, as required by the support argument. -/
theorem joint_iff (inj : Function.Injective (observedLength u))
    {S : Finset (Addr n)} {x y : Addr n} (hx : x ∈ S) (hy : y ∈ S)
    (hp : p ∈ S) (xp : x ≤ p) (yp : y ≤ p) :
    (date S u x = date S u p - observedLength u (p-x) ∧
     date S u y = date S u p - observedLength u (p-y)) ↔
      origin S u p ≤ x ∧ origin S u p ≤ y :=
  and_congr (backward_iff inj hx hp xp) (backward_iff inj hy hp yp)

end
end Foundations.Substitutions.Bell.PeakSelection
