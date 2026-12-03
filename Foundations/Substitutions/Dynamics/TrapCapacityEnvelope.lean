import Foundations.Substitutions.Dynamics.FiniteTrapCore
import Foundations.Spectral.VandermondeFiniteness

/-!
A finite capacity carrier, independent of a trap's seed and source ordering.

Use integer power-basis coordinates after clearing one common denominator of
the original lengths. Every actual prefix difference then has integer digits.
The physical overlap supplies one bound; the contracting conjugates supply the
others. Finite closed supports have predecessor-covered subtraps, so their
contracting bounds depend only on the allowed digit bounds, not on their seeds.

This theorem applies uniformly to unit and nonunit minimal polynomials. It does
not identify lattice membership with return admissibility. To apply it to a real
trap, first retain descendants of its real seed and their original lattice lifts.
-/

namespace PisotSpec.TrapCapacityEnvelope

open Classical
open scoped BigOperators

abbrev State (n d : ℕ) := (Fin n × Fin n) × (Fin d → ℤ)

def eval {d : ℕ} (roots : Fin d → ℂ) (v : Fin d → ℤ) (j : Fin d) : ℂ :=
  ∑ k, (v k : ℂ) * roots j ^ (k : ℕ)

noncomputable def radius {d : ℕ} (physical : Fin d) (B : ℝ) (r D : Fin d → ℝ) (j : Fin d) : ℝ :=
  if j = physical then B else D j / (1 - r j)

def envelope {n d : ℕ} (roots : Fin d → ℂ) (bounds : Fin d → ℝ) : Set (State n d) :=
  {s | ∀ j, ‖eval roots s.2 j‖ ≤ bounds j}

theorem envelope_finite {n d : ℕ} (roots : Fin d → ℂ)
    (distinct : Function.Injective roots) (bounds : Fin d → ℝ) :
    (envelope (n := n) roots bounds).Finite := by
  have hf := Foundations.Spectral.finite_of_injective_eval_bounded roots distinct bounds
  have hp := (Set.toFinite (Set.univ : Set (Fin n × Fin n))).prod hf
  apply hp.subset
  intro s hs
  exact ⟨Set.mem_univ _, hs⟩

/-- Uniform over every word ordering on the alphabet. -/
theorem word_sum_norm_bound {A : Type*} (value : A → ℂ) (R : ℝ)
    (bound : ∀ a, ‖value a‖ ≤ R) (w : List A) :
    ‖(w.map value).sum‖ ≤ (w.length : ℝ) * R := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc
      ‖value a + (w.map value).sum‖ ≤ ‖value a‖ + ‖(w.map value).sum‖ := norm_add_le _ _
      _ ≤ R + (w.length : ℝ) * R := add_le_add (bound a) ih
      _ = ((w.length : ℝ) + 1) * R := by ring

/-- The digit bound uses only the image-length bound and the evaluated lengths.
It is independent of source orderings, their NC verdicts, and factor callers. -/
theorem prefix_difference_bound {A : Type*} (value : A → ℂ) (R : ℝ)
    (hR : 0 ≤ R) (bound : ∀ a, ‖value a‖ ≤ R)
    (w v : List A) (L j k : ℕ) (hw : w.length ≤ L) (hv : v.length ≤ L) :
    ‖((v.take k).map value).sum - ((w.take j).map value).sum‖ ≤ 2 * (L : ℝ) * R := by
  have h1 := word_sum_norm_bound value R bound (v.take k)
  have h2 := word_sum_norm_bound value R bound (w.take j)
  have hvNat : (v.take k).length ≤ L := by simp only [List.length_take]; omega
  have hwNat : (w.take j).length ≤ L := by simp only [List.length_take]; omega
  have hv' : ((v.take k).length : ℝ) ≤ L := by exact_mod_cast hvNat
  have hw' : ((w.take j).length : ℝ) ≤ L := by exact_mod_cast hwNat
  have h3 := norm_sub_le (((v.take k).map value).sum) (((w.take j).map value).sum)
  have h4 := mul_le_mul_of_nonneg_right hv' hR
  have h5 := mul_le_mul_of_nonneg_right hw' hR
  nlinarith

/-- Every finite closed coefficient trap has a nonempty closed subtrap inside
one common finite envelope. The envelope uses only the fixed root/digit data;
it does not inspect the list of NC source outcomes or their factor callers. -/
theorem subtrap_in_envelope {n d : ℕ} (roots : Fin d → ℂ)
    (physical : Fin d) (B : ℝ) (r D : Fin d → ℝ)
    (contract : ∀ j, j ≠ physical → 0 ≤ r j ∧ r j < 1)
    (edge : State n d → State n d → Prop) (T : Finset (State n d))
    (hne : T.Nonempty)
    (closed : ∀ u ∈ T, ∀ v, edge u v → v ∈ T)
    (outgoing : ∀ u ∈ T, ∃ v, edge u v)
    (physical_bound : ∀ v ∈ T, ‖eval roots v.2 physical‖ ≤ B)
    (digit_bound : ∀ u ∈ T, ∀ v ∈ T, edge u v → ∀ j, j ≠ physical →
      ‖eval roots v.2 j‖ ≤ r j * ‖eval roots u.2 j‖ + D j) :
    ∃ U : Finset (State n d), U ⊆ T ∧ U.Nonempty ∧
      (∀ u ∈ U, ∀ v, edge u v → v ∈ U) ∧
      ∀ v ∈ U, v ∈ envelope roots (radius physical B r D) := by
  obtain ⟨U, hUT, hUne, hUc, hUi⟩ :=
    FiniteTrapCore.closed_subtrap_with_predecessors edge T hne closed outgoing
  refine ⟨U, hUT, hUne, hUc, ?_⟩
  intro v hv j
  by_cases hj : j = physical
  · subst j
    simpa [radius] using physical_bound v (hUT hv)
  · have hcoord := FiniteTrapCore.recurrent_coordinate_bound U hUne
      (fun s => ‖eval roots s.2 j‖) (r j) (D j) (contract j hj).1 (contract j hj).2
    have hb : ∀ w ∈ U, ∃ u ∈ U,
        ‖eval roots w.2 j‖ ≤ r j * ‖eval roots u.2 j‖ + D j := by
      intro w hw
      obtain ⟨u, hu, he⟩ := hUi w hw
      exact ⟨u, hu, digit_bound u (hUT hu) w (hUT hw) he j hj⟩
    simpa [radius, hj] using hcoord hb v hv

end PisotSpec.TrapCapacityEnvelope
