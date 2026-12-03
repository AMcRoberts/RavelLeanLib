import Foundations.Substitutions.Dynamics.PisotTrapSpec
import Mathlib.Combinatorics.Enumerative.InclusionExclusion

/-!
# Counting trap capacity from source-image constraints

The objects counted are DISTINCT source substitutions (or source choices), not
trap witnesses. A substitution may support many closed sets. Inclusion-exclusion
removes that multiplicity before a caller count is compared with the capacity.

For arbitrary image lengths, a proposed trap imposes a binary constraint on the
two images at each overlap. Every indexed overlapping child is retained. Thus
intersections of trap events are finite constraint problems on source images.
Weights may retain the original incidence matrix, e.g. as a formal monomial.

No irreducibility assumption enters the capacity formula. A supplied finite
carrier is NOT asserted to contain all real traps. The coverage premise in the
upper-bound theorem states precisely that separate geometric obligation.
-/

open scoped BigOperators
open Classical

namespace PisotSpec.Subst.TrapCapacity

variable {n : ℕ}

/-- The complete indexed-child constraint involving just two source images. -/
def ImagePairClosed (β : ℝ) (ℓ : Fin n → ℝ) (T : Finset (Overlap n))
    (o : Overlap n) (w v : List (Fin n)) : Prop :=
  ∀ (j k : ℕ) (hj : j < w.length) (hk : k < v.length),
    let c : Overlap n := (w[j], v[k], β * o.2.2 + pos ℓ v k - pos ℓ w j)
    IsOverlap ℓ c → c ∈ T

theorem imagePairClosed_iff (σ : Subst n) (β : ℝ) (ℓ : Fin n → ℝ)
    (T : Finset (Overlap n)) (o : Overlap n) :
    ImagePairClosed β ℓ T o (σ.img o.1) (σ.img o.2.1) ↔
      ∀ c, σ.IsChild β ℓ o c → c ∈ T := by
  constructor
  · intro h c hc
    obtain ⟨j, k, hj, hk, rfl, hov⟩ := hc
    exact h j k hj hk hov
  · intro h j k hj hk
    dsimp only
    intro hov
    exact h _ ⟨j, k, hj, hk, rfl, hov⟩

/-- Geometry of a proposed support, independent of the source image choices. -/
def Shape (ℓ : Fin n → ℝ) (T : Finset (Overlap n)) : Prop :=
  T.Nonempty ∧ ∀ o ∈ T, IsOverlap ℓ o ∧ ¬ coincident o

def Supports (σ : Subst n) (β : ℝ) (ℓ : Fin n → ℝ)
    (T : Finset (Overlap n)) : Prop :=
  Shape ℓ T ∧ ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T

theorem supports_iff_image_constraints (σ : Subst n) (β : ℝ) (ℓ : Fin n → ℝ)
    (T : Finset (Overlap n)) :
    Supports σ β ℓ T ↔ Shape ℓ T ∧
      ∀ o ∈ T, ImagePairClosed β ℓ T o (σ.img o.1) (σ.img o.2.1) := by
  simp only [Supports, imagePairClosed_iff]

/-- All candidate supports in a supplied finite carrier. No caller list is used. -/
noncomputable def shapes (ℓ : Fin n → ℝ) (S : Finset (Overlap n)) :
    Finset (Finset (Overlap n)) := S.powerset.filter (Shape ℓ)

section SourcePool

variable {Ω : Type*} [DecidableEq Ω]

/-- Source pool membership can impose the original matrix, image bounds and
primitivity. The trap event itself tests all indexed children. -/
noncomputable def event (pool : Finset Ω) (source : Ω → Subst n)
    (β : ℝ) (ℓ : Fin n → ℝ) (T : Finset (Overlap n)) : Finset Ω :=
  pool.filter fun s => Supports (source s) β ℓ T

noncomputable def capacitySet (pool : Finset Ω) (source : Ω → Subst n)
    (β : ℝ) (ℓ : Fin n → ℝ) (S : Finset (Overlap n)) : Finset Ω :=
  (shapes ℓ S).biUnion (event pool source β ℓ)

theorem mem_capacitySet (pool : Finset Ω) (source : Ω → Subst n)
    (β : ℝ) (ℓ : Fin n → ℝ) (S : Finset (Overlap n)) (s : Ω) :
    s ∈ capacitySet pool source β ℓ S ↔
      s ∈ pool ∧ ∃ T ⊆ S, Supports (source s) β ℓ T := by
  simp only [capacitySet, shapes, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_powerset, event]
  constructor
  · rintro ⟨T, ⟨hTS, hshape⟩, hs, hT⟩
    exact ⟨hs, T, hTS, hT⟩
  · rintro ⟨hs, T, hTS, hT⟩
    exact ⟨T, ⟨hTS, hT.1⟩, hs, hT⟩

/-- An intersection event consists only of simultaneous binary image constraints.
This is the input to finite variable elimination; it needs no dynamical verdict. -/
theorem mem_event_intersection (pool : Finset Ω) (source : Ω → Subst n)
    (β : ℝ) (ℓ : Fin n → ℝ) (F : Finset (Finset (Overlap n)))
    (hF : F.Nonempty) (s : Ω) :
    s ∈ F.inf' hF (event pool source β ℓ) ↔
      s ∈ pool ∧ ∀ T ∈ F, Shape ℓ T ∧
        ∀ o ∈ T, ImagePairClosed β ℓ T o
          ((source s).img o.1) ((source s).img o.2.1) := by
  simp only [Finset.mem_inf', event, Finset.mem_filter, supports_iff_image_constraints]
  constructor
  · intro h
    obtain ⟨T, hT⟩ := hF
    exact ⟨(h T hT).1, fun U hU => (h U hU).2⟩
  · rintro ⟨hs, h⟩ T hT
    exact ⟨hs, h T hT⟩

/-- Exact weighted capacity. In particular, integer weights 1 count each source
once; polynomial weights retain original incidence entries coefficient by coefficient.
The alternating sum accounts for all intersections between trap supports. -/
theorem capacity_weight_identity {G : Type*} [AddCommGroup G]
    (pool : Finset Ω) (source : Ω → Subst n) (β : ℝ) (ℓ : Fin n → ℝ)
    (S : Finset (Overlap n)) (weight : Ω → G) :
    ∑ s ∈ capacitySet pool source β ℓ S, weight s =
      ∑ F : (shapes ℓ S).powerset.filter (·.Nonempty),
        (-1 : ℤ) ^ (F.val.card + 1) •
          ∑ s ∈ F.val.inf' (Finset.mem_filter.mp F.property).2
            (event pool source β ℓ), weight s := by
  exact Finset.inclusion_exclusion_sum_biUnion (shapes ℓ S)
    (event pool source β ℓ) weight

/-- A real witness in the carrier contributes to the capacity without requiring
a seam or a claim that module membership alone makes an overlap real. -/
theorem real_witness_mem_capacity (pool : Finset Ω) (source : Ω → Subst n)
    (β : ℝ) (ℓ : Fin n → ℝ) (S T : Finset (Overlap n)) (s : Ω)
    (hs : s ∈ pool) (hTS : T ⊆ S)
    (hreal : ∃ o ∈ T, (source s).RealOverlap β ℓ o)
    (hshape : ∀ o ∈ T, IsOverlap ℓ o ∧ ¬ coincident o)
    (hclosed : ∀ o ∈ T, ∀ c, (source s).IsChild β ℓ o c → c ∈ T) :
    s ∈ capacitySet pool source β ℓ S := by
  obtain ⟨o, ho, _⟩ := hreal
  exact (mem_capacitySet pool source β ℓ S s).mpr
    ⟨hs, T, hTS, ⟨⟨⟨o, ho⟩, hshape⟩, hclosed⟩⟩

/-- The finite-carrier coverage obligation is explicit. It suffices to bound the
number of actual trapped sources; caller classification is not a premise. -/
theorem actual_count_le_capacity (pool actual : Finset Ω) (source : Ω → Subst n)
    (β : ℝ) (ℓ : Fin n → ℝ) (S : Finset (Overlap n))
    (hpool : actual ⊆ pool)
    (coverage : ∀ s ∈ actual, ∃ T ⊆ S, Supports (source s) β ℓ T) :
    actual.card ≤ (capacitySet pool source β ℓ S).card := by
  apply Finset.card_le_card
  intro s hs
  exact (mem_capacitySet pool source β ℓ S s).mpr ⟨hpool hs, coverage s hs⟩

omit [DecidableEq Ω]

/-- Saturating even an UPPER bound suffices. No recovery of a caller from an
arbitrary trap is required by this theorem. Both sets contain source outcomes. -/
theorem exhaustion_of_capacity (actual callers : Finset Ω) (U : ℕ)
    (sound : callers ⊆ actual) (upper : actual.card ≤ U)
    (filled : U ≤ callers.card) : actual = callers := by
  exact (Finset.eq_of_subset_of_card_le sound (upper.trans filled)).symm

theorem exclusion_of_capacity (actual callers : Finset Ω) (U : ℕ)
    (sound : callers ⊆ actual) (upper : actual.card ≤ U)
    (filled : U ≤ callers.card) (excluded : Ω → Prop)
    (disjoint : ∀ s ∈ callers, ¬ excluded s) :
    ∀ s ∈ actual, ¬ excluded s := by
  rw [exhaustion_of_capacity actual callers U sound upper filled]
  exact disjoint

end SourcePool

/-- An exact identity is stronger than necessary: matching growth/entry bounds
already propagate saturation. `grow` must be monotone; entrants are the same
independently justified number on both sides. -/
theorem saturation_by_growth_bounds (capacity filled entrants : ℕ → ℕ)
    (grow : ℕ → ℕ → ℕ) (mono : ∀ k, Monotone (grow k))
    (base : capacity 0 ≤ filled 0)
    (capacity_step : ∀ k, capacity (k + 1) ≤ grow k (capacity k) + entrants k)
    (caller_step : ∀ k, grow k (filled k) + entrants k ≤ filled (k + 1)) :
    ∀ k, capacity k ≤ filled k := by
  intro k
  induction k with
  | zero => exact base
  | succ k ih =>
    exact (capacity_step k).trans
      ((Nat.add_le_add_right (mono k ih) _).trans (caller_step k))

end PisotSpec.Subst.TrapCapacity
