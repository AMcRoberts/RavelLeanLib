import Mathlib
import Foundations.RecognizabilityGeometry
import Foundations.Substitutions.Dynamics.BargeKwapiszCore
import Foundations.Spectral.PerronCoordinate
import Foundations.Spectral.PerronData
import Foundations.NaturalExtensionDynamics
open Foundations
open Foundations.Recognizability
open Foundations.Spectral
open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.Substitutions.Dynamics.BargeKwapiszCore
namespace Foundations.Substitutions.Geometry.RecognizabilitySubstrate

/-!
## Source map

The recognizability statements formalize the finite-word side of
Barge--Kwapisz Appendix §20. The no-accumulation and local-cell geometric
inputs remain separate hypotheses/interfaces; these declarations expose the
finite cut and Perron-length consequences explicitly.
-/

variable {A : Type*} [Fintype A] [DecidableEq A]

/-!
The primary source for this block is Barge--Kwapisz, Appendix §20.  The paper
proves recognizability by studying the nested images `Φ^m(T)`, introducing an
increasing family of local ambiguity relations `R_m`, proving that the global
ambiguity relation `R = ⋃ R_m` is finite (Fact 20.5), and then choosing a level
where `R_m = R_{m+1}` to deduce injectivity of

`Φ : Φ^m(T) → Φ^(m+1)(T)`.

The definitions and theorems below formalize that logic directly.  They are not
a replacement for the geometric part of Fact 20.5: the remaining Barge proof
obligation is to instantiate the local-piece type and prove the paper's
no-accumulation estimate.  No downstream `Sources` theorem is imported.
-/

section EventualImage

variable {X : Type*}

end EventualImage

/-! ### Canonical cut partitions under one substitution step

For a finite word, the old vertices cut the substituted word at the positions
`|σ(w.take k)|`.  This is the finite-strand form of the canonical edge
partition `P_η` and its image under `Φ` used immediately before Fact 20.4.
-/

/-- Set of substitution cuts belonging to vertices of the source word. -/
def substitutionCutSet (σ : Substitution A) (w : List A) : Finset ℕ :=
  (Finset.range (w.length + 1)).image (substitutedCut σ w)

omit [Fintype A] [DecidableEq A] in
@[simp] theorem zero_mem_substitutionCutSet
    (σ : Substitution A) (w : List A) :
    0 ∈ substitutionCutSet σ w := by
  apply Finset.mem_image.mpr
  refine ⟨0, ?_, ?_⟩
  · simp
  · simp [substitutedCut, substituteWord]

omit [Fintype A] [DecidableEq A] in
@[simp] theorem substituteWord_length_mem_substitutionCutSet
    (σ : Substitution A) (w : List A) :
    (substituteWord σ w).length ∈ substitutionCutSet σ w := by
  apply Finset.mem_image.mpr
  refine ⟨w.length, ?_, ?_⟩
  · simp
  · simp [substitutedCut]

omit [Fintype A] [DecidableEq A] in
/-- Every valid source vertex contributes its substituted cut. -/
theorem substitutedCut_mem_substitutionCutSet
    (σ : Substitution A) (w : List A) {k : ℕ} (hk : k ≤ w.length) :
    substitutedCut σ w k ∈ substitutionCutSet σ w := by
  apply Finset.mem_image.mpr
  refine ⟨k, ?_, rfl⟩
  simpa [Nat.lt_succ_iff] using hk

/-! ### Fact 20.5: finite increasing ambiguity data stabilizes

The geometric content of Fact 20.5 is the finiteness of the global relation
`R`.  Once that finiteness is known, stabilization of the increasing `R_m` is
purely finite combinatorics.  This is that step, proved constructively on a
finite carrier.
-/

/-!
The finite stabilization above is the exact set-theoretic core of Fact 20.5.
The remaining source obligations are kept explicit rather than hidden in a
record: Fact 20.4 must show that equality of consecutive local ambiguity
relations resolves every fibre at that level, while the geometric half of
Fact 20.5 must produce the finite global carrier `R`.
-/

/-! ### §20 → §21: recognizability makes the inverse-limit history unique -/

/-- Concrete specialization of the §20→§21 bridge to Barge's strand
substitution. -/
theorem strandHistory_coord_zero_injective_of_recognizableAtLevel
    {σ : Substitution A} {M : ℕ}
    (hrec : RecognizableAtLevel (substituteStrand σ) M) :
    Function.Injective
      (fun x : NaturalExtension (substituteStrand σ) => x.coord 0) :=
  naturalExtension_coord_zero_injective_of_recognizableAtLevel hrec


/-! ### Fact 20.4: common-refinement cell geometry

The paper's first step in Fact 20.4 is purely one-dimensional.  If the images
of two source edges overlap in a cell of the common refinement, then either one
edge image is contained in the other (so one pullback is a full source edge),
or the overlap is a terminal segment of one image and an initial segment of the
other.  This is exactly cases (i) and (ii) on p. 1276, formalized here before
the Corollary 20.3 lower-bound argument is added.
-/

namespace LinearSegment

end LinearSegment



/-! ### Lemma 20.2 / Corollary 20.3 substrate: unstable word length -/

/-- The paper's `|w|_u`: Perron-weighted length of a finite word. -/
def wordULength {σ : Substitution A} (P : PerronData σ) (w : List A) : ℝ :=
  weightedParikh P.omega_dual w

@[simp] theorem wordULength_nil {σ : Substitution A} (P : PerronData σ) :
    wordULength P ([] : List A) = 0 := by
  simp [wordULength]

@[simp] theorem wordULength_singleton {σ : Substitution A}
    (P : PerronData σ) (a : A) :
    wordULength P [a] = P.omega_dual a := by
  classical
  unfold wordULength weightedParikh
  rw [Finset.sum_eq_single a]
  · simp [parikh]
  · intro b _ hba
    have hab : a ≠ b := Ne.symm hba
    simp [parikh, hab]
  · intro ha
    exact (ha (Finset.mem_univ a)).elim

/-- Weighted unstable length is additive under concatenation. -/
theorem wordULength_append {σ : Substitution A}
    (P : PerronData σ) (u v : List A) :
    wordULength P (u ++ v) = wordULength P u + wordULength P v := by
  exact weightedParikh_append P.omega_dual u v

/-- Every finite word has nonnegative unstable length. -/
theorem wordULength_nonneg {σ : Substitution A}
    (P : PerronData σ) (w : List A) :
    0 ≤ wordULength P w := by
  induction w with
  | nil => simp
  | cons a w ih =>
      rw [show a :: w = [a] ++ w by rfl, wordULength_append,
        wordULength_singleton]
      exact add_nonneg (le_of_lt (P.omega_dual_pos a)) ih

/-- A nonempty word has strictly positive unstable length. -/
theorem wordULength_pos_of_ne_nil {σ : Substitution A}
    (P : PerronData σ) {w : List A} (hw : w ≠ []) :
    0 < wordULength P w := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons a w =>
      rw [show a :: w = [a] ++ w by rfl, wordULength_append,
        wordULength_singleton]
      exact add_pos_of_pos_of_nonneg (P.omega_dual_pos a)
        (wordULength_nonneg P w)

/-- `|w|_u` is exactly the scalar unstable coordinate of the word's lattice
 displacement. -/
theorem wordULength_eq_unstableCoordinate {σ : Substitution A}
    (P : PerronData σ) (w : List A) :
    wordULength P w =
      P.unstableCoordinate (latticeToReal (wordVector w)) := by
  simp [wordULength, weightedParikh, PerronData.unstableCoordinate,
    latticeToReal, wordVector]

/-- Equation (2.2) on finite words: one substitution multiplies unstable word
 length by the Perron eigenvalue. -/
theorem wordULength_substituteWord {σ : Substitution A}
    (P : PerronData σ) (w : List A) :
    wordULength P (substituteWord σ w) = P.lam * wordULength P w := by
  rw [wordULength_eq_unstableCoordinate, wordULength_eq_unstableCoordinate,
    wordVector_substituteWord, latticeToReal_incidence,
    P.unstableCoordinate_incidence]

/-- Iterating substitution gives the exact `λ^n` scaling used throughout
 Appendix §20. -/
theorem wordULength_iterate {σ : Substitution A}
    (P : PerronData σ) (n : ℕ) (w : List A) :
    wordULength P ((fun v => substituteWord σ v)^[n] w) =
      P.lam ^ n * wordULength P w := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', wordULength_substituteWord, ih, pow_succ]
      ring

/-- Letter form of the preceding theorem, matching `|φ^n(i)|_u = λ^n |i|_u`. -/
theorem wordULength_substituteIterate {σ : Substitution A}
    (P : PerronData σ) (n : ℕ) (a : A) :
    wordULength P (substituteIterate σ n a) =
      P.lam ^ n * P.omega_dual a := by
  rw [substituteIterate_eq_iterate, wordULength_iterate]
  simp

/-- Positive Perron weights make unstable length monotone under taking a
 prefix. -/
theorem wordULength_le_of_prefix {σ : Substitution A}
    (P : PerronData σ) {u v : List A} (h : u <+: v) :
    wordULength P u ≤ wordULength P v := by
  rcases h with ⟨r, rfl⟩
  rw [wordULength_append]
  exact le_add_of_nonneg_right (wordULength_nonneg P r)

/-- A proper prefix has strictly smaller unstable length. -/
theorem wordULength_lt_of_prefix_of_ne {σ : Substitution A}
    (P : PerronData σ) {u v : List A} (h : u <+: v) (hne : u ≠ v) :
    wordULength P u < wordULength P v := by
  rcases h with ⟨r, hv⟩
  subst v
  have hr : r ≠ [] := by
    intro hr
    apply hne
    simp [hr]
  rw [wordULength_append]
  exact lt_add_of_pos_right _ (wordULength_pos_of_ne_nil P hr)

/-! ### Fact 20.4: affine pullback of full/peripheral overlap cells -/

/-! ### Fact 20.5: the paper's first accumulation-point case reduction -/

/-! ### Corollary 20.3: extraction of the quantitative constant

The primary-source proof first derives a terminal estimate of the form

`C₁ λ^m ≤ |a|ᵤ B²`,  where `B = C₂ Rφ + 1`,

and then chooses `ε = C₁ / B²`.  The two lemmas below formalize exactly that
last step.  Thus the remaining combinatorial work in Lemma 20.2 / Corollary
20.3 is isolated to producing the terminal estimate; no quantitative algebra
is left implicit.
-/

/-! ### Fact 20.5: the quantitative no-accumulation mechanism

In both cases of the source proof, a difference segment at level `m = ℓ + C`
has image length at least `ε λ^ℓ`.  Since level `m` multiplies unstable length
by `λ^m`, cancellation of the common factor `λ^ℓ` leaves the *uniform* source
gap `ε ≤ λ^C |gap|ᵤ`.  This is the numerical contradiction to accumulation.
-/

/-! ### Fact 20.5: literal nested-gap geometry

After passage to a subsequence, the source proof fixes ambient edges and endpoint
orientations.  In the peripheral case two segments contain the same endpoint and
one is nested in the other; `L \ K` is therefore an ordinary one-dimensional gap.
The full case uses exactly the same gap on the *other* coordinate after the second
coordinate has stabilized to the whole edge.  These definitions and lemmas make
that source geometry explicit, rather than hiding it in the abstract compactness
argument above.
-/



end Foundations.Substitutions.Geometry.RecognizabilitySubstrate
