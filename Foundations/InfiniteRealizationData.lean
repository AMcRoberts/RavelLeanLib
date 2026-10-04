import Mathlib

/-!
# Infinite affine realization interfaces

Abstract "one-edge affine recursion" interfaces for infinite edge streams:

* `InfiniteAffineRealization.Data Edge E` — a semantic realization
  `point : (ℕ → Edge) → E` satisfying the shift law
  `point edge = affine (edge 0) (point (drop edge 1))`, with the additive
  extension `AdditiveData` splitting that affine step into a linear part plus
  a digit contribution.
* `AdelicInfiniteRealization.Data` — the product of an Archimedean and a
  finite-place realization sharing the same edge type.

Promoted from the former `BargeKwapiszGeometricTheory` scratch workbench; the retired scratch path is historical provenance, not a current import: both
namespaces were already declared under `Foundations` there, and neither
depends on any substitution, alphabet, or path type — only on an abstract
`Edge` type.
-/

namespace Foundations
namespace InfiniteAffineRealization

/-- Semantic realization of infinite edge streams with an exact one-edge
affine recursion. -/
structure Data (Edge E : Type*) where
  point : (ℕ → Edge) → E
  affine : Edge → E → E
  shift : ∀ edge, point edge = affine (edge 0) (point (fun n => edge (n + 1)))

namespace Data

@[simp] theorem point_shift {Edge E : Type*} (R : Data Edge E)
    (edge : ℕ → Edge) :
    R.point edge = R.affine (edge 0) (R.point (fun n => edge (n + 1))) :=
  R.shift edge

/-- Drop the first `n` symbols of an infinite edge history. -/
def drop {Edge : Type*} (edge : ℕ → Edge) (n : ℕ) : ℕ → Edge :=
  fun k => edge (n + k)

@[simp] theorem drop_zero {Edge : Type*} (edge : ℕ → Edge) :
    drop edge 0 = edge := by
  funext k
  simp [drop]

@[simp] theorem drop_succ {Edge : Type*} (edge : ℕ → Edge) (n : ℕ) :
    drop edge (n + 1) = drop (fun k => edge (k + 1)) n := by
  funext k
  simp [drop]
  congr 1
  omega

/-- Apply the first `n` edge maps to a tail point.  This is the variable-edge
analogue of an iterate of one affine contraction. -/
def applyPrefix {Edge E : Type*} (R : Data Edge E)
    (edge : ℕ → Edge) : ℕ → E → E
  | 0 => id
  | n + 1 => fun x => R.affine (edge 0)
      (applyPrefix R (fun k => edge (k + 1)) n x)

@[simp] theorem applyPrefix_zero {Edge E : Type*} (R : Data Edge E)
    (edge : ℕ → Edge) (x : E) :
    applyPrefix R edge 0 x = x := rfl

@[simp] theorem applyPrefix_succ {Edge E : Type*} (R : Data Edge E)
    (edge : ℕ → Edge) (n : ℕ) (x : E) :
    applyPrefix R edge (n + 1) x =
      R.affine (edge 0) (applyPrefix R (fun k => edge (k + 1)) n x) := rfl

/-- Exact finite-prefix decomposition of an infinite realization. -/
theorem point_eq_applyPrefix_drop {Edge E : Type*} (R : Data Edge E)
    (edge : ℕ → Edge) (n : ℕ) :
    R.point edge = applyPrefix R edge n (R.point (drop edge n)) := by
  induction n generalizing edge with
  | zero =>
      rw [drop_zero]
      rfl
  | succ n ih =>
      rw [R.point_shift]
      rw [ih (edge := fun k => edge (k + 1))]
      rw [drop_succ]
      rfl

/-- Injectivity of every one-edge map propagates through every finite symbolic
prefix. -/
theorem applyPrefix_injective {Edge E : Type*} (R : Data Edge E)
    (hinj : ∀ e, Function.Injective (R.affine e))
    (edge : ℕ → Edge) (n : ℕ) :
    Function.Injective (applyPrefix R edge n) := by
  induction n generalizing edge with
  | zero =>
      intro x y hxy
      exact hxy
  | succ n ih =>
      intro x y hxy
      apply ih (edge := fun k => edge (k + 1))
      apply hinj (edge 0)
      exact hxy

/-- Two prefixes that agree symbol-by-symbol induce the same finite affine
map.  This keeps common-prefix cancellation independent of a concrete coding
of finite words. -/
theorem applyPrefix_eq_of_eqOn_lt {Edge E : Type*} (R : Data Edge E)
    {edge₁ edge₂ : ℕ → Edge} {n : ℕ}
    (hprefix : ∀ k, k < n → edge₁ k = edge₂ k) :
    applyPrefix R edge₁ n = applyPrefix R edge₂ n := by
  induction n generalizing edge₁ edge₂ with
  | zero => rfl
  | succ n ih =>
      have h0 : edge₁ 0 = edge₂ 0 := hprefix 0 (Nat.zero_lt_succ n)
      have htail : ∀ k, k < n → edge₁ (k + 1) = edge₂ (k + 1) := by
        intro k hk
        exact hprefix (k + 1) (by omega)
      funext x
      simp only [applyPrefix_succ]
      rw [h0, ih htail]

/-- **General common-prefix fibre normalization.**  For an infinite affine
realization with injective edge maps, a common symbolic prefix contributes no
fibre ambiguity: equality of the two full points is equivalent to equality of
the residual tail points after that prefix.  This is the presentation-free
counterpart of β-adic desuspension in the exact local model. -/
theorem point_eq_iff_drop_eq_of_commonPrefix {Edge E : Type*}
    (R : Data Edge E)
    (hinj : ∀ e, Function.Injective (R.affine e))
    (edge₁ edge₂ : ℕ → Edge) (n : ℕ)
    (hprefix : ∀ k, k < n → edge₁ k = edge₂ k) :
    R.point edge₁ = R.point edge₂ ↔
      R.point (drop edge₁ n) = R.point (drop edge₂ n) := by
  have hmap : applyPrefix R edge₁ n = applyPrefix R edge₂ n :=
    R.applyPrefix_eq_of_eqOn_lt hprefix
  rw [R.point_eq_applyPrefix_drop edge₁ n,
    R.point_eq_applyPrefix_drop edge₂ n, ← hmap]
  exact (R.applyPrefix_injective hinj edge₁ n).eq_iff

/-- The first symbolic disagreement of two infinite histories. -/
def FirstDifferenceAt {Edge : Type*}
    (edge₁ edge₂ : ℕ → Edge) (n : ℕ) : Prop :=
  (∀ k, k < n → edge₁ k = edge₂ k) ∧ edge₁ n ≠ edge₂ n

/-- A nonidentical pair of streams has a least disagreement.  Recording this
least index is the canonical normalization used by the fibre/contact argument. -/
theorem exists_firstDifferenceAt {Edge : Type*}
    {edge₁ edge₂ : ℕ → Edge} (hne : edge₁ ≠ edge₂) :
    ∃ n, FirstDifferenceAt edge₁ edge₂ n := by
  classical
  have hex : ∃ n, edge₁ n ≠ edge₂ n := by
    by_contra h
    push Not at h
    exact hne (funext h)
  let n := Nat.find hex
  have hdiff : edge₁ n ≠ edge₂ n := Nat.find_spec hex
  have hprefix : ∀ k, k < n → edge₁ k = edge₂ k := by
    intro k hk
    by_contra hkdiff
    have hmin : n ≤ k := Nat.find_min' hex hkdiff
    omega
  exact ⟨n, hprefix, hdiff⟩

/-- **First-divergence fibre normalization.**  Every nontrivial equal-point
fibre of an injective infinite affine realization can be represented after
removing a common prefix by two equal-point tails whose head symbols already
differ.  Thus all residual fibre ambiguity lives at genuine contact events,
not in shared symbolic history. -/
theorem exists_normalized_equal_tail_of_point_eq_of_ne
    {Edge E : Type*} (R : Data Edge E)
    (hinj : ∀ e, Function.Injective (R.affine e))
    {edge₁ edge₂ : ℕ → Edge}
    (hne : edge₁ ≠ edge₂) (heq : R.point edge₁ = R.point edge₂) :
    ∃ n,
      FirstDifferenceAt edge₁ edge₂ n ∧
      R.point (drop edge₁ n) = R.point (drop edge₂ n) ∧
      (drop edge₁ n) 0 ≠ (drop edge₂ n) 0 := by
  rcases exists_firstDifferenceAt hne with ⟨n, hprefix, hdiff⟩
  refine ⟨n, ⟨hprefix, hdiff⟩, ?_, ?_⟩
  · exact (R.point_eq_iff_drop_eq_of_commonPrefix
      hinj edge₁ edge₂ n hprefix).1 heq
  · exact hdiff

end Data

/-- Additive presentation of an infinite affine realization.  The symbolic
edge contributes a translation digit while one common additive endomorphism
carries the residual tail.  This is the abstract skew-product form used by
Barge--Kwapisz difference/contact dynamics. -/
structure AdditiveData (Edge E : Type*) [AddCommGroup E] extends Data Edge E where
  linear : E →+ E
  digit : Edge → E
  affine_eq : ∀ e x, affine e x = digit e + linear x

namespace AdditiveData

variable {Edge E : Type*} [AddCommGroup E]

/-- Exact one-edge recurrence for the difference of two infinite realized
points.  This is the symbolic contact/skew-product equation: the first-edge
digit difference is the cocycle, and the common linear action transports the
tail difference. -/
theorem point_sub_point_eq
    (R : AdditiveData Edge E) (edge₁ edge₂ : ℕ → Edge) :
    R.point edge₁ - R.point edge₂ =
      (R.digit (edge₁ 0) - R.digit (edge₂ 0)) +
        R.linear
          (R.point (fun n => edge₁ (n + 1)) -
            R.point (fun n => edge₂ (n + 1))) := by
  rw [R.shift edge₁, R.shift edge₂, R.affine_eq, R.affine_eq, map_sub]
  abel

/-- Realized symbolic points selected by an arbitrary admissibility predicate.
Keeping admissibility external makes the contact object reusable for graph
paths, cylinder restrictions, central subtiles, and history fibres. -/
def realizedSet (R : AdditiveData Edge E)
    (Admissible : (ℕ → Edge) → Prop) : Set E :=
  {x | ∃ edge, Admissible edge ∧ R.point edge = x}

/-- Exact difference/contact set of two symbolic populations. -/
def differenceSet (R : AdditiveData Edge E)
    (Left Right : (ℕ → Edge) → Prop) : Set E :=
  {z | ∃ edge₁ edge₂,
    Left edge₁ ∧ Right edge₂ ∧ R.point edge₁ - R.point edge₂ = z}

/-- Zero in the symbolic difference set is exactly a common realized point.
This is the representation-independent contact criterion used later by Rauzy
boundary and coincidence arguments. -/
theorem zero_mem_differenceSet_iff
    (R : AdditiveData Edge E)
    (Left Right : (ℕ → Edge) → Prop) :
    (0 : E) ∈ R.differenceSet Left Right ↔
      ∃ edge₁ edge₂,
        Left edge₁ ∧ Right edge₂ ∧ R.point edge₁ = R.point edge₂ := by
  constructor
  · rintro ⟨edge₁, edge₂, hleft, hright, hzero⟩
    refine ⟨edge₁, edge₂, hleft, hright, ?_⟩
    exact sub_eq_zero.mp hzero
  · rintro ⟨edge₁, edge₂, hleft, hright, heq⟩
    refine ⟨edge₁, edge₂, hleft, hright, ?_⟩
    exact sub_eq_zero.mpr heq

/-- Set-theoretic overlap of two realized symbolic populations is equivalent
to zero contact.  Unlike a finite overlap classifier, this theorem speaks only
about the semantic infinite realizations. -/
theorem realizedSet_inter_nonempty_iff_zero_mem_differenceSet
    (R : AdditiveData Edge E)
    (Left Right : (ℕ → Edge) → Prop) :
    (R.realizedSet Left ∩ R.realizedSet Right).Nonempty ↔
      (0 : E) ∈ R.differenceSet Left Right := by
  constructor
  · rintro ⟨x, ⟨edge₁, hleft, hx₁⟩, ⟨edge₂, hright, hx₂⟩⟩
    apply (R.zero_mem_differenceSet_iff Left Right).2
    exact ⟨edge₁, edge₂, hleft, hright, hx₁.trans hx₂.symm⟩
  · intro hzero
    rcases (R.zero_mem_differenceSet_iff Left Right).1 hzero with
      ⟨edge₁, edge₂, hleft, hright, heq⟩
    refine ⟨R.point edge₁, ?_, ?_⟩
    · exact ⟨edge₁, hleft, rfl⟩
    · exact ⟨edge₂, hright, heq.symm⟩

/-- A symbolic population is tail-stable when deleting any finite common
history keeps the residual history admissible.  Prefix--suffix path spaces and
natural-extension cylinders have this property in the contact applications. -/
def TailClosed (P : (ℕ → Edge) → Prop) : Prop :=
  ∀ edge n, P edge → P (InfiniteAffineRealization.Data.drop edge n)

/-- **Normalize a nontrivial semantic contact to first divergence.**  If two
tail-stable symbolic populations realize the same point through injective edge
maps, then after deleting their maximal common prefix they still belong to the
same populations, still realize the same point, and their first edge differs.
This is the exact infinite analogue of passing a boundary/contact pair to its
first genuine branch event. -/
theorem exists_firstEdge_equal_contact
    (R : AdditiveData Edge E)
    (hinj : ∀ e, Function.Injective (R.affine e))
    {Left Right : (ℕ → Edge) → Prop}
    (hLeft : TailClosed Left) (hRight : TailClosed Right)
    {edge₁ edge₂ : ℕ → Edge}
    (hleft : Left edge₁) (hright : Right edge₂)
    (hne : edge₁ ≠ edge₂) (heq : R.point edge₁ = R.point edge₂) :
    ∃ n,
      InfiniteAffineRealization.Data.FirstDifferenceAt edge₁ edge₂ n ∧
      Left (InfiniteAffineRealization.Data.drop edge₁ n) ∧
      Right (InfiniteAffineRealization.Data.drop edge₂ n) ∧
      R.point (InfiniteAffineRealization.Data.drop edge₁ n) =
        R.point (InfiniteAffineRealization.Data.drop edge₂ n) ∧
      (InfiniteAffineRealization.Data.drop edge₁ n) 0 ≠
        (InfiniteAffineRealization.Data.drop edge₂ n) 0 := by
  rcases InfiniteAffineRealization.Data.exists_normalized_equal_tail_of_point_eq_of_ne
      R.toData hinj hne heq with ⟨n, hfirst, htailEq, hhead⟩
  exact ⟨n, hfirst, hLeft edge₁ n hleft, hRight edge₂ n hright, htailEq, hhead⟩

/-- Difference-set form of first-divergence normalization.  The normalized
tails again give a zero contact, but now it is witnessed by distinct head
symbols. -/
theorem exists_firstEdge_zero_contact
    (R : AdditiveData Edge E)
    (hinj : ∀ e, Function.Injective (R.affine e))
    {Left Right : (ℕ → Edge) → Prop}
    (hLeft : TailClosed Left) (hRight : TailClosed Right)
    {edge₁ edge₂ : ℕ → Edge}
    (hleft : Left edge₁) (hright : Right edge₂)
    (hne : edge₁ ≠ edge₂) (heq : R.point edge₁ = R.point edge₂) :
    ∃ leftTail rightTail,
      Left leftTail ∧ Right rightTail ∧
      leftTail 0 ≠ rightTail 0 ∧
      (0 : E) ∈ R.differenceSet (fun e => e = leftTail) (fun e => e = rightTail) := by
  rcases R.exists_firstEdge_equal_contact hinj hLeft hRight hleft hright hne heq with
    ⟨n, _hfirst, hleftTail, hrightTail, htailEq, hhead⟩
  let leftTail := InfiniteAffineRealization.Data.drop edge₁ n
  let rightTail := InfiniteAffineRealization.Data.drop edge₂ n
  refine ⟨leftTail, rightTail, ?_, ?_, ?_, ?_⟩
  · simpa [leftTail] using hleftTail
  · simpa [rightTail] using hrightTail
  · simpa [leftTail, rightTail] using hhead
  · apply (R.zero_mem_differenceSet_iff
      (fun e => e = leftTail) (fun e => e = rightTail)).2
    refine ⟨leftTail, rightTail, rfl, rfl, ?_⟩
    change R.point (InfiniteAffineRealization.Data.drop edge₁ n) =
      R.point (InfiniteAffineRealization.Data.drop edge₂ n)
    exact htailEq

/-- The contact difference itself obeys the same affine skew recurrence.  This
is the algebraic state update consumed by boundary/contact graphs. -/
def differenceAffine (R : AdditiveData Edge E)
    (left right : Edge) (z : E) : E :=
  (R.digit left - R.digit right) + R.linear z

@[simp] theorem point_sub_point_eq_differenceAffine
    (R : AdditiveData Edge E) (edge₁ edge₂ : ℕ → Edge) :
    R.point edge₁ - R.point edge₂ =
      R.differenceAffine (edge₁ 0) (edge₂ 0)
        (R.point (fun n => edge₁ (n + 1)) -
          R.point (fun n => edge₂ (n + 1))) := by
  exact R.point_sub_point_eq edge₁ edge₂

/-- Equal realized points satisfy the exact one-step contact equation.  After
first-divergence normalization the two head symbols differ, so this equation
is the genuine boundary/contact transition rather than a shared-prefix
identity. -/
theorem differenceAffine_tail_eq_zero_of_point_eq
    (R : AdditiveData Edge E) {edge₁ edge₂ : ℕ → Edge}
    (heq : R.point edge₁ = R.point edge₂) :
    R.differenceAffine (edge₁ 0) (edge₂ 0)
      (R.point (fun n => edge₁ (n + 1)) -
        R.point (fun n => edge₂ (n + 1))) = 0 := by
  rw [← R.point_sub_point_eq_differenceAffine edge₁ edge₂]
  exact sub_eq_zero.mpr heq

/-- Conversely the one-step zero-contact equation is exactly equality of the
full realized points. -/
theorem point_eq_iff_differenceAffine_tail_eq_zero
    (R : AdditiveData Edge E) (edge₁ edge₂ : ℕ → Edge) :
    R.point edge₁ = R.point edge₂ ↔
      R.differenceAffine (edge₁ 0) (edge₂ 0)
        (R.point (fun n => edge₁ (n + 1)) -
          R.point (fun n => edge₂ (n + 1))) = 0 := by
  constructor
  · intro heq
    rw [← R.point_sub_point_eq_differenceAffine edge₁ edge₂]
    exact sub_eq_zero.mpr heq
  · intro hzero
    have hsub : R.point edge₁ - R.point edge₂ = 0 := by
      rw [R.point_sub_point_eq_differenceAffine edge₁ edge₂]
      exact hzero
    exact sub_eq_zero.mp hsub

end AdditiveData
end InfiniteAffineRealization
end Foundations

namespace Foundations
namespace AdelicInfiniteRealization

open InfiniteAffineRealization

/-- Archimedean and finite infinite realizations of one symbolic history. -/
structure Data (Edge E F : Type*) where
  arch : InfiniteAffineRealization.Data Edge E
  finite : InfiniteAffineRealization.Data Edge F

namespace Data

/-- Product realization on the full adelic carrier. -/
def product {Edge E F : Type*} (R : Data Edge E F) :
    InfiniteAffineRealization.Data Edge (E × F) where
  point edge := (R.arch.point edge, R.finite.point edge)
  affine e z := (R.arch.affine e z.1, R.finite.affine e z.2)
  shift := by
    intro edge
    apply Prod.ext
    · exact R.arch.shift edge
    · exact R.finite.shift edge

@[simp] theorem product_point
    {Edge E F : Type*} (R : Data Edge E F) (edge : ℕ → Edge) :
    R.product.point edge = (R.arch.point edge, R.finite.point edge) := rfl

@[simp] theorem product_affine
    {Edge E F : Type*} (R : Data Edge E F) (e : Edge) (z : E × F) :
    R.product.affine e z =
      (R.arch.affine e z.1, R.finite.affine e z.2) := rfl

/-- Injectivity of the Archimedean and finite edge actions makes the full
adelic one-edge action injective. -/
theorem product_affine_injective
    {Edge E F : Type*} (R : Data Edge E F)
    (harch : ∀ e, Function.Injective (R.arch.affine e))
    (hfinite : ∀ e, Function.Injective (R.finite.affine e))
    (e : Edge) : Function.Injective (R.product.affine e) := by
  intro x y hxy
  apply Prod.ext
  · apply harch e
    exact congrArg Prod.fst hxy
  · apply hfinite e
    exact congrArg Prod.snd hxy

/-- Common symbolic history can be stripped directly in the full adelic
product whenever both component edge actions are injective. -/
theorem product_point_eq_iff_drop_eq_of_commonPrefix
    {Edge E F : Type*} (R : Data Edge E F)
    (harch : ∀ e, Function.Injective (R.arch.affine e))
    (hfinite : ∀ e, Function.Injective (R.finite.affine e))
    (edge₁ edge₂ : ℕ → Edge) (n : ℕ)
    (hprefix : ∀ k, k < n → edge₁ k = edge₂ k) :
    R.product.point edge₁ = R.product.point edge₂ ↔
      R.product.point (InfiniteAffineRealization.Data.drop edge₁ n) =
        R.product.point (InfiniteAffineRealization.Data.drop edge₂ n) := by
  exact InfiniteAffineRealization.Data.point_eq_iff_drop_eq_of_commonPrefix
    R.product (R.product_affine_injective harch hfinite) edge₁ edge₂ n hprefix

/-- Full adelic first-divergence normalization.  A nontrivial fibre pair can
always be shifted to a genuine first-edge contact while preserving equality of
the full adelic point. -/
theorem exists_normalized_product_equal_tail_of_point_eq_of_ne
    {Edge E F : Type*} (R : Data Edge E F)
    (harch : ∀ e, Function.Injective (R.arch.affine e))
    (hfinite : ∀ e, Function.Injective (R.finite.affine e))
    {edge₁ edge₂ : ℕ → Edge}
    (hne : edge₁ ≠ edge₂)
    (heq : R.product.point edge₁ = R.product.point edge₂) :
    ∃ n,
      InfiniteAffineRealization.Data.FirstDifferenceAt edge₁ edge₂ n ∧
      R.product.point (InfiniteAffineRealization.Data.drop edge₁ n) =
        R.product.point (InfiniteAffineRealization.Data.drop edge₂ n) ∧
      (InfiniteAffineRealization.Data.drop edge₁ n) 0 ≠
        (InfiniteAffineRealization.Data.drop edge₂ n) 0 := by
  exact InfiniteAffineRealization.Data.exists_normalized_equal_tail_of_point_eq_of_ne
    R.product (R.product_affine_injective harch hfinite) hne heq

theorem product_point_eq_iff
    {Edge E F : Type*} (R : Data Edge E F)
    (edge₁ edge₂ : ℕ → Edge) :
    R.product.point edge₁ = R.product.point edge₂ ↔
      R.arch.point edge₁ = R.arch.point edge₂ ∧
        R.finite.point edge₁ = R.finite.point edge₂ := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨ha, hf⟩
    exact Prod.ext ha hf

/-- A finite observation interface for a finite adelic presentation. -/
structure ObservationFamily
    {Edge F : Type*} (R : InfiniteAffineRealization.Data Edge F) where
  Obs : ℕ → Type*
  observe : (n : ℕ) → F → Obs n
  separates : ∀ x y, x = y ↔ ∀ n, observe n x = observe n y

/-- Full adelic equality can be tested by Archimedean equality together with
all observations of any separating finite presentation. -/
theorem product_point_eq_iff_observations
    {Edge E F : Type*} (R : Data Edge E F)
    (O : ObservationFamily R.finite)
    (edge₁ edge₂ : ℕ → Edge) :
    R.product.point edge₁ = R.product.point edge₂ ↔
      R.arch.point edge₁ = R.arch.point edge₂ ∧
        ∀ n, O.observe n (R.finite.point edge₁) =
          O.observe n (R.finite.point edge₂) := by
  rw [R.product_point_eq_iff edge₁ edge₂]
  constructor
  · rintro ⟨ha, hf⟩
    exact ⟨ha, (O.separates _ _).1 hf⟩
  · rintro ⟨ha, hf⟩
    exact ⟨ha, (O.separates _ _).2 hf⟩

end Data
end AdelicInfiniteRealization
end Foundations
