import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
The canonical maximal closed trap of an arbitrary finite directed carrier.
After |V| simultaneous predecessor steps from the empty set, escape is stable.
The complement contains EVERY closed set avoiding the forbidden vertices.
No seam hypothesis, spectral assumption, or choice of a trap witness is used.
Forbidden vertices may include coincidence and sources of edges leaving the
carrier. Such exits must never disappear through graph truncation.
-/

namespace PisotSpec.FiniteTrapCore

open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def advance (edge : V → V → Prop) (bad S : Finset V) : Finset V :=
  S ∪ bad ∪ Finset.univ.filter fun v => ∃ w ∈ S, edge v w

noncomputable def escaped (edge : V → V → Prop) (bad : Finset V) : ℕ → Finset V
  | 0 => ∅
  | k + 1 => advance edge bad (escaped edge bad k)

theorem subset_advance (edge : V → V → Prop) (bad S : Finset V) :
    S ⊆ advance edge bad S := by
  intro v hv
  simp [advance, hv]

theorem stable_or_card (edge : V → V → Prop) (bad : Finset V) (k : ℕ) :
    escaped edge bad (k + 1) = escaped edge bad k ∨
      k ≤ (escaped edge bad k).card := by
  induction k with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ k ih =>
    rcases ih with h | h
    · left
      change advance edge bad (escaped edge bad (k + 1)) = _
      rw [h]
      exact h
    · by_cases heq : escaped edge bad (k + 1) = escaped edge bad k
      · left
        change advance edge bad (escaped edge bad (k + 1)) = _
        rw [heq]
        exact heq
      · right
        have hs := subset_advance edge bad (escaped edge bad k)
        have hlt : (escaped edge bad k).card < (escaped edge bad (k + 1)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs, Ne.symm heq⟩)
        omega

theorem stable_at_card (edge : V → V → Prop) (bad : Finset V) :
    escaped edge bad (Fintype.card V + 1) = escaped edge bad (Fintype.card V) := by
  rcases stable_or_card edge bad (Fintype.card V) with h | h
  · exact h
  · have full : escaped edge bad (Fintype.card V) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by simpa using h)
    change advance edge bad (escaped edge bad (Fintype.card V)) = _
    rw [full]
    simp [advance]

noncomputable def core (edge : V → V → Prop) (bad : Finset V) : Finset V :=
  Finset.univ \ escaped edge bad (Fintype.card V)

def ClosedAvoiding (edge : V → V → Prop) (bad T : Finset V) : Prop :=
  (∀ v ∈ T, v ∉ bad) ∧ ∀ v ∈ T, ∀ w, edge v w → w ∈ T

theorem core_closed (edge : V → V → Prop) (bad : Finset V) :
    ClosedAvoiding edge bad (core edge bad) := by
  have stable := stable_at_card edge bad
  have hmem : ∀ v ∈ core edge bad, v ∉ escaped edge bad (Fintype.card V) :=
    fun v hv => (Finset.mem_sdiff.mp hv).2
  constructor
  · intro v hv hb
    apply hmem v hv
    rw [← stable]
    simp [escaped, advance, hb]
  · intro v hv w he
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hw
    apply hmem v hv
    rw [← stable]
    simp only [escaped, advance, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact Or.inr ⟨w, hw, he⟩

theorem closed_avoids_escaped (edge : V → V → Prop) (bad T : Finset V)
    (hT : ClosedAvoiding edge bad T) (k : ℕ) :
    ∀ v ∈ T, v ∉ escaped edge bad k := by
  induction k with
  | zero => simp [escaped]
  | succ k ih =>
    intro v hv he
    simp only [escaped, advance, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and] at he
    rcases he with (he | hb) | ⟨w, hw, hed⟩
    · exact ih v hv he
    · exact hT.1 v hv hb
    · exact ih w (hT.2 v hv w hed) hw

theorem closed_subset_core (edge : V → V → Prop) (bad T : Finset V)
    (hT : ClosedAvoiding edge bad T) : T ⊆ core edge bad := by
  intro v hv
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
    closed_avoids_escaped edge bad T hT _ v hv⟩

/-- A seed is trapped iff it belongs to one canonical set. Counting witnesses
to closed subsets is unnecessary and would overcount source outcomes. -/
theorem seeded_trap_iff (edge : V → V → Prop) (bad seeds : Finset V) :
    (∃ T : Finset V, ClosedAvoiding edge bad T ∧ ∃ v ∈ seeds, v ∈ T) ↔
      ∃ v ∈ seeds, v ∈ core edge bad := by
  constructor
  · rintro ⟨T, hT, v, hs, hv⟩
    exact ⟨v, hs, closed_subset_core edge bad T hT hv⟩
  · rintro ⟨v, hs, hv⟩
    exact ⟨core edge bad, core_closed edge bad, v, hs, hv⟩

section FiniteSupport

variable {W : Type*} [DecidableEq W]

/-- Every finite closed trap with a child at every vertex has a nonempty closed
subtrap in which EVERY vertex has a predecessor. The ambient type need not be
finite. This permits a bound independent of the original seed's coordinates. -/
theorem closed_subtrap_with_predecessors (edge : W → W → Prop) (T : Finset W)
    (hne : T.Nonempty)
    (closed : ∀ u ∈ T, ∀ v, edge u v → v ∈ T)
    (outgoing : ∀ u ∈ T, ∃ v, edge u v) :
    ∃ U : Finset W, U ⊆ T ∧ U.Nonempty ∧
      (∀ u ∈ U, ∀ v, edge u v → v ∈ U) ∧
      (∀ v ∈ U, ∃ u ∈ U, edge u v) := by
  let family := T.powerset.filter fun S =>
    S.Nonempty ∧ ∀ u ∈ S, ∀ v, edge u v → v ∈ S
  have hT : T ∈ family :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl T), hne, closed⟩
  obtain ⟨U, hU, hmin⟩ := family.exists_min_image Finset.card ⟨T, hT⟩
  obtain ⟨hUT, hUne, hUc⟩ : U ⊆ T ∧ U.Nonempty ∧
      ∀ u ∈ U, ∀ v, edge u v → v ∈ U := by
    simpa [family] using hU
  let B := U.filter fun v => ∃ u ∈ U, edge u v
  have hBU : B ⊆ U := Finset.filter_subset _ _
  have hBne : B.Nonempty := by
    obtain ⟨u, hu⟩ := hUne
    obtain ⟨v, huv⟩ := outgoing u (hUT hu)
    exact ⟨v, Finset.mem_filter.mpr ⟨hUc u hu v huv, u, hu, huv⟩⟩
  have hBc : ∀ u ∈ B, ∀ v, edge u v → v ∈ B := by
    intro u hu v huv
    exact Finset.mem_filter.mpr ⟨hUc u (hBU hu) v huv, u, hBU hu, huv⟩
  have hB : B ∈ family := by
    simp only [family, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hBU.trans hUT, hBne, hBc⟩
  have heq : B = U := Finset.eq_of_subset_of_card_le hBU (hmin B hB)
  refine ⟨U, hUT, hUne, hUc, ?_⟩
  intro v hv
  have : v ∈ B := heq.symm ▸ hv
  exact (Finset.mem_filter.mp this).2

/-- A finite predecessor-covered set under a contracting driven coordinate has
a uniform radius D/(1-r). No bound on the starting seed occurs in the result.
Apply to each contracting Archimedean norm or non-Archimedean absolute value;
the latter's stronger ultrametric inequality also implies this hypothesis. -/
theorem recurrent_coordinate_bound (U : Finset W) (hne : U.Nonempty)
    (size : W → ℝ) (r D : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (incoming : ∀ v ∈ U, ∃ u ∈ U, size v ≤ r * size u + D) :
    ∀ v ∈ U, size v ≤ D / (1 - r) := by
  obtain ⟨vmax, hvmax, hmax⟩ := U.exists_max_image size hne
  obtain ⟨u, hu, hstep⟩ := incoming vmax hvmax
  have hprod := mul_le_mul_of_nonneg_left (hmax u hu) hr0
  have hbound : size vmax ≤ D / (1 - r) := by
    apply (le_div_iff₀ (by linarith : 0 < 1 - r)).mpr
    linear_combination hstep + hprod
  intro v hv
  exact (hmax v hv).trans hbound

end FiniteSupport

end PisotSpec.FiniteTrapCore
