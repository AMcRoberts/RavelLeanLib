import Mathlib
import Foundations.Dynamics.FirstEntry
import Foundations.Dynamics.RecurrenceWordArithmetic

/-!
# Generic measure-preserving recurrence and symbolic-window support

Paper-independent dynamical and measurable foundations extracted from the old
support monolith.  No substitution instance is built here.
-/

namespace Foundations

open Set Matrix MeasureTheory

/-! ## 7. Concrete symbolic-shift foundations

This section begins the the source argument-specific symbolic layer directly, rather than
representing it by an interface assumption.  It defines selected shifts and
finite cylinders on one-sided symbolic sequences and proves their exact
translation laws. -/

section SymbolicShift

variable {α : Type*}

/-- Shift a one-sided symbolic sequence forward by exactly `k` coordinates. -/
def shiftBy (k : ℕ) (x : ℕ → α) : ℕ → α := fun n => x (n + k)

@[simp] theorem shiftBy_zero (x : ℕ → α) : shiftBy 0 x = x := by
  funext n
  simp [shiftBy]

/-- Successive selected shifts add their offsets. -/
theorem shiftBy_add (j k : ℕ) (x : ℕ → α) :
    shiftBy j (shiftBy k x) = shiftBy (j + k) x := by
  funext n
  simp [shiftBy, Nat.add_comm, Nat.add_left_comm]

/-- The finite cylinder requiring the word `w` to occur starting at coordinate
`t`.  The indexing convention `i + t` is chosen so selected shifts compose
without any hidden sign convention. -/
def cylinderAt (w : List α) (t : ℕ) : Set (ℕ → α) :=
  {x | ∀ i : Fin w.length, x (i.1 + t) = w.get i}

@[simp] theorem mem_cylinderAt {w : List α} {t : ℕ} {x : ℕ → α} :
    x ∈ cylinderAt w t ↔ ∀ i : Fin w.length, x (i.1 + t) = w.get i := Iff.rfl

/-- Pulling a cylinder back by a selected shift translates its cylinder time by
that shift amount. -/
theorem mem_cylinderAt_shiftBy (w : List α) (t k : ℕ) (x : ℕ → α) :
    shiftBy k x ∈ cylinderAt w t ↔ x ∈ cylinderAt w (t + k) := by
  constructor
  · intro h i
    simpa [shiftBy, Nat.add_assoc] using h i
  · intro h i
    simpa [shiftBy, Nat.add_assoc] using h i

/-- A zero-length cylinder is the whole symbolic space. -/
@[simp] theorem cylinderAt_nil (t : ℕ) :
    cylinderAt ([] : List α) t = Set.univ := by
  ext x
  simp [cylinderAt]

end SymbolicShift

/-! ## 8. Mathlib-proved analytic foundations used later -/


section MathlibFoundations

/-- Locally compact R₁ spaces are Baire spaces (Mathlib's second Baire theorem). -/
theorem locallyCompactR1_baire
    (X : Type*) [TopologicalSpace X] [LocallyCompactSpace X] [R1Space X] :
    BaireSpace X := by
  infer_instance

/-- Every nonempty open set has positive additive Haar measure. -/
theorem haar_measure_pos_of_nonempty_open
    {G : Type*}
    [TopologicalSpace G] [MeasurableSpace G]
    [AddGroup G] [IsTopologicalAddGroup G]
    (μ : Measure G) [μ.IsAddHaarMeasure]
    {U : Set G} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < μ U := by
  exact hU.measure_pos μ hne

/-- Left translation preserves an additive Haar measure. -/
theorem haar_add_left_invariant
    {G : Type*}
    [TopologicalSpace G] [MeasurableSpace G]
    [AddGroup G] [IsTopologicalAddGroup G]
    (μ : Measure G) [μ.IsAddHaarMeasure] (g : G) :
    Measure.map (fun x : G => g + x) μ = μ := by
  exact MeasureTheory.map_add_left_eq_self μ g

/-- Complex Stone-Weierstrass, directly from Mathlib. -/
theorem complex_stone_weierstrass
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (A : StarSubalgebra ℂ C(X, ℂ)) (hA : A.SeparatesPoints) :
    A.topologicalClosure = ⊤ := by
  exact ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hA

/-- On a compact finite-measure space, complex-valued continuous functions are
dense in `L²`. -/
theorem complex_continuousMap_toLp_two_denseRange
    {X : Type*}
    [TopologicalSpace X] [NormalSpace X]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [SecondCountableTopologyEither X ℂ]
    (μ : Measure X) [μ.WeaklyRegular] [IsFiniteMeasure μ] :
    DenseRange ⇑(ContinuousMap.toLp (E := ℂ) (2 : ENNReal) μ ℂ) := by
  exact ContinuousMap.toLp_denseRange ℂ μ ℂ (by norm_num)

end MathlibFoundations

/-! ## 9. Finite abelian character separation (fully closed) -/

section FiniteCharacterSeparation

/-- For a finite abelian group, complex additive characters separate a nonzero
point from zero. -/
theorem finite_addChar_separates_zero
    {G : Type*} [AddCommGroup G] [Finite G] {a : G} (ha : a ≠ 0) :
    ∃ χ : AddChar G ℂ, χ a ≠ 1 := by
  exact (AddChar.exists_apply_ne_zero).2 ha

/-- Finite abelian characters separate any two distinct points. -/
theorem finite_addChar_separates_points
    {G : Type*} [AddCommGroup G] [Finite G] {a b : G} (hab : a ≠ b) :
    ∃ χ : AddChar G ℂ, χ a ≠ χ b := by
  by_contra hnone
  apply hab
  apply AddChar.doubleDualEmb_injective
  ext χ
  by_contra hχ
  exact hnone ⟨χ, hχ⟩

/-- The complex characters of a finite abelian group form a basis of the full
complex function space on that group. -/
noncomputable def finite_addChar_basis
    (G : Type*) [AddCommGroup G] [Finite G] :
    Module.Basis (AddChar G ℂ) ℂ (G → ℂ) :=
  AddChar.complexBasis G

@[simp] theorem finite_addChar_basis_apply
    {G : Type*} [AddCommGroup G] [Finite G] (χ : AddChar G ℂ) :
    finite_addChar_basis G χ = (χ : G → ℂ) := by
  exact AddChar.complexBasis_apply χ

/-- Evaluation by all finite characters is injective. -/
theorem finite_addChar_jointly_injective
    {G : Type*} [AddCommGroup G] [Finite G] {a b : G}
    (h : ∀ χ : AddChar G ℂ, χ a = χ b) : a = b := by
  apply AddChar.doubleDualEmb_injective
  ext χ
  exact h χ

end FiniteCharacterSeparation

/-! ## 10. Selected-return extraction without renewal asymptotics

These lemmas formalize the deterministic core of the direct replacement for
the source argument Proposition 4.  They require no spectral asymptotics: once every
sufficiently late hit belongs to the selected return-time sequence, any late hit
produces a selected hit, and hence a unique first selected hit. -/

section SelectedReturnExtraction

variable {Ω : Type*}

/-- If a hit occurs after the cutoff and every late hit time is represented by
`N`, then some selected time hits. -/
theorem exists_selected_hit_of_exists_late_hit
    (C : ℕ → Set Ω) (N : ℕ → ℕ) (cutoff : ℕ) (x : Ω)
    (hcover : ∀ n, cutoff ≤ n → x ∈ C n → ∃ k, N k = n)
    (hlate : ∃ n, cutoff ≤ n ∧ x ∈ C n) :
    ∃ k, x ∈ C (N k) := by
  rcases hlate with ⟨n, hcn, hhit⟩
  rcases hcover n hcn hhit with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  simpa [hk] using hhit

/-- Under the same coverage condition, a late hit yields a unique first hit
along the selected sequence. -/
theorem exists_unique_firstEntryAlong_of_exists_late_hit
    (C : ℕ → Set Ω) (N : ℕ → ℕ) (cutoff : ℕ) (x : Ω)
    [DecidablePred (fun k => x ∈ C (N k))]
    (hcover : ∀ n, cutoff ≤ n → x ∈ C n → ∃ k, N k = n)
    (hlate : ∃ n, cutoff ≤ n ∧ x ∈ C n) :
    ∃! k, x ∈ FirstEntryAlong C N k := by
  have hsel : ∃ k, x ∈ C (N k) :=
    exists_selected_hit_of_exists_late_hit C N cutoff x hcover hlate
  rcases exists_firstEntry (C := fun k => C (N k)) hsel with ⟨k, hk⟩
  refine ⟨k, hk, ?_⟩
  intro j hj
  exact firstEntry_unique hj hk

/-- Almost-everywhere late hits plus pointwise selected-time coverage give
almost-everywhere unique first selected entry.  This is the measure-theoretic
shape used in the direct exhaustion proof. -/
theorem ae_exists_unique_firstEntryAlong_of_ae_late_hit
    [MeasurableSpace Ω] (μ : Measure Ω)
    (C : ℕ → Set Ω) (N : ℕ → ℕ) (cutoff : ℕ)
    [∀ x, DecidablePred (fun k => x ∈ C (N k))]
    (hcover : ∀ x n, cutoff ≤ n → x ∈ C n → ∃ k, N k = n)
    (hlate : ∀ᵐ x ∂μ, ∃ n, cutoff ≤ n ∧ x ∈ C n) :
    ∀ᵐ x ∂μ, ∃! k, x ∈ FirstEntryAlong C N k := by
  filter_upwards [hlate] with x hx
  exact exists_unique_firstEntryAlong_of_exists_late_hit C N cutoff x
    (hcover x) hx

/-- If arbitrarily late hits exist, then the late-hit premise above holds for
every cutoff.  This isolates the only infinitary input needed by the direct
Proposition 4 argument. -/
theorem exists_late_hit_of_forall_cutoff
    (C : ℕ → Set Ω) (x : Ω)
    (h : ∀ m, ∃ n, m ≤ n ∧ x ∈ C n) (cutoff : ℕ) :
    ∃ n, cutoff ≤ n ∧ x ∈ C n := by
  exact h cutoff


end SelectedReturnExtraction

/-! ## 11. Product/fiber set identities used before Fubini

The following are purely set-theoretic facts needed to express simultaneous
returns on a product system without introducing an abstract interface. -/

section ProductFiber

variable {X Y : Type*}

/-- Vertical fiber of a subset of a product. -/
def verticalFiber (S : Set (X × Y)) (x : X) : Set Y :=
  {y | (x, y) ∈ S}

@[simp] theorem mem_verticalFiber (S : Set (X × Y)) (x : X) (y : Y) :
    y ∈ verticalFiber S x ↔ (x, y) ∈ S := Iff.rfl

/-- Fiber commutes exactly with countable unions. -/
theorem verticalFiber_iUnion (S : ℕ → Set (X × Y)) (x : X) :
    verticalFiber (⋃ n, S n) x = ⋃ n, verticalFiber (S n) x := by
  ext y
  simp [verticalFiber]

/-- If the fixed left point belongs to the left factor, the vertical fiber of
that rectangle is exactly its right factor.  This formulation deliberately
avoids introducing a `Decidable (x ∈ A)` requirement. -/
theorem verticalFiber_prod_of_mem (A : Set X) (B : Set Y) (x : X)
    (hx : x ∈ A) :
    verticalFiber (A ×ˢ B) x = B := by
  ext y
  constructor
  · intro hy
    exact hy.2
  · intro hy
    exact ⟨hx, hy⟩

/-- If the fixed left point does not belong to the left factor, the vertical
fiber of the rectangle is empty. -/
theorem verticalFiber_prod_of_not_mem (A : Set X) (B : Set Y) (x : X)
    (hx : x ∉ A) :
    verticalFiber (A ×ˢ B) x = ∅ := by
  ext y
  constructor
  · intro hy
    exact (hx hy.1).elim
  · intro hy
    exact False.elim hy

/-- Simultaneous membership in two coordinate events is exactly membership in
the corresponding rectangle fiber. -/
theorem mem_verticalFiber_prod_iff (A : Set X) (B : Set Y) (x : X) (y : Y) :
    y ∈ verticalFiber (A ×ˢ B) x ↔ x ∈ A ∧ y ∈ B := by
  rfl

end ProductFiber

/-! ## 12. the source argument-specific fiber selection from nested a.e. information

Fubini/Tonelli supplies statements of the form `∀ᵐ x, ∀ᵐ y, P x y`.  The
paper then fixes a base point lying in a positive-measure cylinder and having
the good vertical-fiber property.  The extraction step is not a named Mathlib
theorem, so we formalize it here. -/

section GoodFiberSelection

variable {X Y : Type*}
variable [MeasurableSpace X] [MeasurableSpace Y]

/-- From an almost-everywhere good family of vertical fibers on the restricted
measure of a positive-measure base set, choose an actual base point in that set
whose vertical fiber is good almost everywhere. -/
theorem exists_good_fiber_in_set
    (μ : MeasureTheory.Measure X) (ν : MeasureTheory.Measure Y)
    (A : Set X) (hA : MeasurableSet A) (hApos : μ A ≠ 0)
    (P : X → Y → Prop)
    (hgood : ∀ᵐ x ∂(μ.restrict A), ∀ᵐ y ∂ν, P x y) :
    ∃ x, x ∈ A ∧ ∀ᵐ y ∂ν, P x y := by
  have hmem : ∀ᵐ x ∂(μ.restrict A), x ∈ A :=
    self_mem_ae_restrict hA
  have hboth : ∀ᵐ x ∂(μ.restrict A), x ∈ A ∧ (∀ᵐ y ∂ν, P x y) :=
    hmem.and hgood
  have hne : (ae (μ.restrict A)).NeBot :=
    ae_restrict_neBot.mpr hApos
  exact @Filter.Eventually.exists X
    (fun x => x ∈ A ∧ (∀ᵐ y ∂ν, P x y))
    (ae (μ.restrict A)) hne hboth

end GoodFiberSelection

/-! ## 13. Simultaneous-return rectangles and their fibers

This is the concrete set language used in the source argument's product argument. -/

section SimultaneousReturn

variable {Ω : Type*}

/-- The product event that both coordinates lie in the same time-indexed set. -/
def simultaneousHit (C : ℕ → Set Ω) (n : ℕ) : Set (Ω × Ω) :=
  C n ×ˢ C n

/-- For a fixed point that hits `C n`, the vertical fiber of the simultaneous
hit event at time `n` is precisely `C n`. -/
theorem verticalFiber_simultaneousHit_of_mem
    (C : ℕ → Set Ω) (n : ℕ) (x : Ω) (hx : x ∈ C n) :
    verticalFiber (simultaneousHit C n) x = C n := by
  exact verticalFiber_prod_of_mem (C n) (C n) x hx

/-- For a fixed point that misses `C n`, the simultaneous-hit vertical fiber is
empty. -/
theorem verticalFiber_simultaneousHit_of_not_mem
    (C : ℕ → Set Ω) (n : ℕ) (x : Ω) (hx : x ∉ C n) :
    verticalFiber (simultaneousHit C n) x = ∅ := by
  exact verticalFiber_prod_of_not_mem (C n) (C n) x hx

/-- Membership in a simultaneous-hit fiber is exactly simultaneous membership
of the fixed and free coordinates. -/
theorem mem_verticalFiber_simultaneousHit_iff
    (C : ℕ → Set Ω) (n : ℕ) (x y : Ω) :
    y ∈ verticalFiber (simultaneousHit C n) x ↔ x ∈ C n ∧ y ∈ C n := by
  rfl

end SimultaneousReturn

/-! ## 14. Product-a.e. to good-fiber conversion

Mathlib proves the Fubini null-set implication `Measure.ae_ae_of_ae_prod`.
The next theorems specialize it to the exact shape used in the source argument's argument
and combine it with the concrete positive-measure fiber selection above. -/

section ProductAEToFiber

variable {X Y : Type*}
variable [MeasurableSpace X] [MeasurableSpace Y]

/-- A product almost-everywhere predicate yields nested almost-everywhere
validity of its vertical sections. -/
theorem ae_ae_of_ae_prod_predicate
    (μ : MeasureTheory.Measure X) (ν : MeasureTheory.Measure Y) [SFinite ν]
    (P : X → Y → Prop)
    (hprod : ∀ᵐ z ∂(μ.prod ν), P z.1 z.2) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, P x y := by
  exact Measure.ae_ae_of_ae_prod hprod

/-- If a predicate holds almost everywhere for the product of the restricted
base measure and the fiber measure, then one can choose an actual base point
inside the positive-measure base set whose vertical fiber is good a.e. -/
theorem exists_good_fiber_in_set_of_ae_prod
    (μ : MeasureTheory.Measure X) (ν : MeasureTheory.Measure Y) [SFinite ν]
    (A : Set X) (hA : MeasurableSet A) (hApos : μ A ≠ 0)
    (P : X → Y → Prop)
    (hprod : ∀ᵐ z ∂((μ.restrict A).prod ν), P z.1 z.2) :
    ∃ x, x ∈ A ∧ ∀ᵐ y ∂ν, P x y := by
  apply exists_good_fiber_in_set μ ν A hA hApos P
  exact Measure.ae_ae_of_ae_prod hprod

end ProductAEToFiber

/-! ## 15. Infinitely many simultaneous returns and selected first entry

This packages the exact infinitary predicate used after product recurrence.
No renewal asymptotics are used: arbitrarily late simultaneous hits plus the
selected-time coverage condition imply an a.e. unique first selected hit. -/

section InfiniteSimultaneousReturns

variable {Ω : Type*}

/-- `x` and `y` hit the same time-indexed event at arbitrarily late times. -/
def arbitrarilyLateSimultaneousHit
    (C : ℕ → Set Ω) (x y : Ω) : Prop :=
  ∀ m, ∃ n, m ≤ n ∧ x ∈ C n ∧ y ∈ C n

/-- A simultaneous-return predicate is symmetric in its two coordinates. -/
theorem arbitrarilyLateSimultaneousHit_comm
    (C : ℕ → Set Ω) (x y : Ω) :
    arbitrarilyLateSimultaneousHit C x y ↔
      arbitrarilyLateSimultaneousHit C y x := by
  constructor <;> intro h m
  · rcases h m with ⟨n, hmn, hx, hy⟩
    exact ⟨n, hmn, hy, hx⟩
  · rcases h m with ⟨n, hmn, hy, hx⟩
    exact ⟨n, hmn, hx, hy⟩

/-- Arbitrarily late simultaneous hits give arbitrarily late hits of the free
coordinate once the fixed coordinate is ignored. -/
theorem arbitrarilyLateSimultaneousHit.right_late
    {C : ℕ → Set Ω} {x y : Ω}
    (h : arbitrarilyLateSimultaneousHit C x y) :
    ∀ m, ∃ n, m ≤ n ∧ y ∈ C n := by
  intro m
  rcases h m with ⟨n, hmn, _hx, hy⟩
  exact ⟨n, hmn, hy⟩

/-- Once all sufficiently late hits of `y` occur at selected times `N k`,
arbitrarily late simultaneous returns produce a unique first selected hit of
`y`. -/
theorem exists_unique_firstEntryAlong_of_arbitrarilyLateSimultaneousHit
    (C : ℕ → Set Ω) (N : ℕ → ℕ) (cutoff : ℕ) (x y : Ω)
    [DecidablePred (fun k => y ∈ C (N k))]
    (hcover : ∀ n, cutoff ≤ n → y ∈ C n → ∃ k, N k = n)
    (hsim : arbitrarilyLateSimultaneousHit C x y) :
    ∃! k, y ∈ FirstEntryAlong C N k := by
  apply exists_unique_firstEntryAlong_of_exists_late_hit C N cutoff y hcover
  exact hsim.right_late cutoff

/-- Product-a.e. arbitrarily late simultaneous returns on a positive-measure
base set yield a concrete base point for which almost every free coordinate has
a unique first selected hit, provided late free-coordinate hits are covered by
the selected sequence. -/
theorem exists_base_ae_unique_firstEntryAlong
    [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ]
    (A : Set Ω) (hA : MeasurableSet A) (hApos : μ A ≠ 0)
    (C : ℕ → Set Ω) (N : ℕ → ℕ) (cutoff : ℕ)
    [∀ y, DecidablePred (fun k => y ∈ C (N k))]
    (hprod : ∀ᵐ z ∂((μ.restrict A).prod μ),
      arbitrarilyLateSimultaneousHit C z.1 z.2)
    (hcover : ∀ y n, cutoff ≤ n → y ∈ C n → ∃ k, N k = n) :
    ∃ x, x ∈ A ∧
      ∀ᵐ y ∂μ, ∃! k, y ∈ FirstEntryAlong C N k := by
  rcases exists_good_fiber_in_set_of_ae_prod μ μ A hA hApos
      (arbitrarilyLateSimultaneousHit C) hprod with ⟨x, hxA, hxgood⟩
  refine ⟨x, hxA, ?_⟩
  filter_upwards [hxgood] with y hy
  exact exists_unique_firstEntryAlong_of_arbitrarilyLateSimultaneousHit
    C N cutoff x y (hcover y) hy

end InfiniteSimultaneousReturns

/-! ## 16. Product Poincaré recurrence gives simultaneous returns

This closes the next dynamical bridge directly.  The diagonal product map of a
measure-preserving transformation is measure preserving, its iterates act
coordinatewise, and Poincaré recurrence on a rectangle therefore yields
arbitrarily late simultaneous returns of both coordinates to the base set. -/

section ProductRecurrence

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A finite measure-preserving system returns to a null-measurable set at
arbitrarily late times for almost every point initially in that set. -/
theorem measurePreserving_ae_arbitrarilyLate_return
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → Ω} {s : Set Ω}
    (hf : MeasurePreserving f μ μ) (hs : NullMeasurableSet s μ) :
    ∀ᵐ x ∂μ, x ∈ s → ∀ m, ∃ n, m ≤ n ∧ f^[n] x ∈ s := by
  have hrec := hf.conservative.ae_mem_imp_frequently_image_mem hs
  filter_upwards [hrec] with x hx
  intro hxs m
  have hfreq := hx hxs
  rcases (Filter.frequently_atTop.mp hfreq) m with ⟨n, hmn, hnmem⟩
  exact ⟨n, hmn, hnmem⟩

/-- The diagonal action on a product space. -/
def diagonalProductMap (f : Ω → Ω) : Ω × Ω → Ω × Ω :=
  Prod.map f f

/-- Iterating the diagonal product map is the same as iterating each coordinate.
This statement is purely algebraic and therefore does not carry any measurable-space
assumption. -/
theorem diagonalProductMap_iterate
    {X : Type*} (f : X → X) (n : ℕ) (x y : X) :
    (diagonalProductMap f)^[n] (x, y) = (f^[n] x, f^[n] y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [Function.iterate_succ_apply']
      rw [ih]
      rfl

/-- The diagonal product of a measure-preserving transformation preserves the
product measure. -/
theorem measurePreserving_diagonalProductMap
    {μ : Measure Ω} [SFinite μ] {f : Ω → Ω}
    (hf : MeasurePreserving f μ μ) :
    MeasurePreserving (diagonalProductMap f) (μ.prod μ) (μ.prod μ) := by
  exact hf.prod hf

/-- Poincaré recurrence on the product system gives arbitrarily late times at
which both coordinates simultaneously return to the same measurable set. -/
theorem measurePreserving_ae_arbitrarilyLate_simultaneous_return
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → Ω} {A : Set Ω}
    (hf : MeasurePreserving f μ μ) (hA : MeasurableSet A) :
    ∀ᵐ z ∂(μ.prod μ), z ∈ A ×ˢ A →
      ∀ m, ∃ n, m ≤ n ∧ f^[n] z.1 ∈ A ∧ f^[n] z.2 ∈ A := by
  have hprod : MeasurePreserving (diagonalProductMap f)
      (μ.prod μ) (μ.prod μ) :=
    measurePreserving_diagonalProductMap hf
  have hrect : NullMeasurableSet (A ×ˢ A) (μ.prod μ) :=
    (hA.prod hA).nullMeasurableSet
  have hrec := measurePreserving_ae_arbitrarilyLate_return hprod hrect
  filter_upwards [hrec] with z hz
  intro hzA m
  rcases hz hzA m with ⟨n, hmn, hn⟩
  rw [diagonalProductMap_iterate] at hn
  exact ⟨n, hmn, hn.1, hn.2⟩

end ProductRecurrence


/-! ## 17. Extracting explicit selected return times

the source argument subsequently works with a sequence `N₀ < N₁ < ...` of return times.
The following lemmas construct a strictly increasing subsequence directly from
arbitrarily-late recurrence.  No enumeration or recurrence sequence is assumed.
-/

section SelectedReturnExtraction

/-- A predicate holds arbitrarily far out in `ℕ` exactly when it holds
frequently along the `atTop` filter. -/
theorem arbitrarilyLate_iff_frequently_atTop {P : ℕ → Prop} :
    (∀ m, ∃ n, m ≤ n ∧ P n) ↔ ∃ᶠ n in Filter.atTop, P n := by
  constructor
  · intro h
    exact Filter.frequently_atTop.mpr h
  · intro h
    exact Filter.frequently_atTop.mp h

/-- Arbitrarily-late occurrences contain a strictly increasing sequence of
occurrence times. -/
theorem exists_strictMono_times_of_arbitrarilyLate
    {P : ℕ → Prop} (h : ∀ m, ∃ n, m ≤ n ∧ P n) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ ∀ k, P (N k) := by
  exact Filter.extraction_of_frequently_atTop
    (Filter.frequently_atTop.mpr h)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For almost every recurrent point in a finite measure-preserving system,
there is an explicit strictly increasing sequence of return times. -/
theorem measurePreserving_ae_exists_strictMono_return_times
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → Ω} {s : Set Ω}
    (hf : MeasurePreserving f μ μ) (hs : NullMeasurableSet s μ) :
    ∀ᵐ x ∂μ, x ∈ s →
      ∃ N : ℕ → ℕ, StrictMono N ∧ ∀ k, f^[N k] x ∈ s := by
  have hlate := measurePreserving_ae_arbitrarilyLate_return hf hs
  filter_upwards [hlate] with x hx
  intro hxs
  exact exists_strictMono_times_of_arbitrarilyLate (hx hxs)

/-- Product recurrence likewise yields an explicit increasing sequence of
simultaneous return times for almost every starting pair in a rectangle. -/
theorem measurePreserving_ae_exists_strictMono_simultaneous_return_times
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → Ω} {A : Set Ω}
    (hf : MeasurePreserving f μ μ) (hA : MeasurableSet A) :
    ∀ᵐ z ∂(μ.prod μ), z ∈ A ×ˢ A →
      ∃ N : ℕ → ℕ, StrictMono N ∧
        ∀ k, f^[N k] z.1 ∈ A ∧ f^[N k] z.2 ∈ A := by
  have hlate := measurePreserving_ae_arbitrarilyLate_simultaneous_return hf hA
  filter_upwards [hlate] with z hz
  intro hzA
  exact exists_strictMono_times_of_arbitrarilyLate (hz hzA)

/-- A strictly monotone sequence of natural numbers is unbounded in the weak
form needed for cutoff arguments. -/
theorem StrictMono.exists_ge_nat {N : ℕ → ℕ} (hN : StrictMono N) (m : ℕ) :
    ∃ k, m ≤ N k := by
  exact ⟨m, hN.le_apply⟩

/-- Arbitrarily-late occurrences have a canonical strictly increasing
*complete* enumeration: every occurrence appears exactly somewhere in the
range.  This is the formal replacement for assuming an enumeration `N_k` of
all return times. -/
theorem exists_complete_enumeration_of_arbitrarilyLate
    {P : ℕ → Prop} (h : ∀ m, ∃ n, m ≤ n ∧ P n) :
    ∃ N : ℕ → ℕ, StrictMono N ∧
      (∀ k, P (N k)) ∧ (∀ n, P n → ∃ k, N k = n) := by
  rcases exists_strictMono_times_of_arbitrarilyLate h with ⟨M, hMmono, hMP⟩
  have hinf : {n | P n}.Infinite :=
    Set.infinite_of_injective_forall_mem hMmono.injective hMP
  refine ⟨Nat.nth P, Nat.nth_strictMono hinf, ?_, ?_⟩
  · intro k
    exact Nat.nth_mem_of_infinite hinf k
  · intro n hn
    have hrange : n ∈ Set.range (Nat.nth P) := by
      rw [Nat.range_nth_of_infinite hinf]
      exact hn
    rcases hrange with ⟨k, hk⟩
    exact ⟨k, hk⟩

/-- For almost every recurrent point, all of its return times can therefore be
canonically enumerated by a strictly increasing sequence. -/
theorem measurePreserving_ae_exists_complete_return_enumeration
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → Ω} {s : Set Ω}
    (hf : MeasurePreserving f μ μ) (hs : NullMeasurableSet s μ) :
    ∀ᵐ x ∂μ, x ∈ s →
      ∃ N : ℕ → ℕ, StrictMono N ∧
        (∀ k, f^[N k] x ∈ s) ∧
        (∀ n, f^[n] x ∈ s → ∃ k, N k = n) := by
  have hlate := measurePreserving_ae_arbitrarilyLate_return hf hs
  filter_upwards [hlate] with x hx
  intro hxs
  exact exists_complete_enumeration_of_arbitrarilyLate (hx hxs)


/-- If `N` completely enumerates the hit times of a fixed base point `x`, then
any simultaneous hit of `(x,y)` occurs at a selected time `N k`.  This is the
coverage fact actually used in the source argument's direct first-entry exhaustion. -/
theorem simultaneous_hit_selected_of_complete_left
    {Ω : Type*} (C : ℕ → Set Ω) (N : ℕ → ℕ) (x y : Ω)
    (hcomplete : ∀ n, x ∈ C n → ∃ k, N k = n)
    {n : ℕ} (hx : x ∈ C n) (hy : y ∈ C n) :
    ∃ k, N k = n ∧ y ∈ C (N k) := by
  rcases hcomplete n hx with ⟨k, hk⟩
  refine ⟨k, hk, ?_⟩
  simpa [hk] using hy

/-- Complete enumeration of the fixed coordinate's hit times plus arbitrarily
late simultaneous hits gives a unique first selected hit of the free
coordinate.  No separate coverage assumption on `y` is needed. -/
theorem exists_unique_firstEntryAlong_of_complete_left
    {Ω : Type*} (C : ℕ → Set Ω) (N : ℕ → ℕ) (x y : Ω)
    [DecidablePred (fun j => y ∈ C (N j))]
    (hcomplete : ∀ n, x ∈ C n → ∃ k, N k = n)
    (hsim : arbitrarilyLateSimultaneousHit C x y) :
    ∃! k, y ∈ FirstEntryAlong C N k := by
  rcases hsim 0 with ⟨n, _hn, hx, hy⟩
  rcases simultaneous_hit_selected_of_complete_left C N x y hcomplete hx hy with
    ⟨k, hk, hyk⟩
  have hsel : ∃ j, y ∈ C (N j) := ⟨k, hyk⟩
  letI : DecidablePred (fun j => y ∈ C (N j)) := inferInstance
  rcases exists_firstEntry (C := fun j => C (N j)) hsel with ⟨j, hj⟩
  refine ⟨j, hj, ?_⟩
  intro i hi
  exact firstEntry_unique hi hj

/-- The preceding pointwise statement lifts directly to almost every free
coordinate once a fixed base point has product/Fubini simultaneous recurrence. -/
theorem ae_exists_unique_firstEntryAlong_of_complete_left
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (C : ℕ → Set Ω) (N : ℕ → ℕ) (x : Ω)
    [∀ y, DecidablePred (fun j => y ∈ C (N j))]
    (hcomplete : ∀ n, x ∈ C n → ∃ k, N k = n)
    (hsim : ∀ᵐ y ∂μ, arbitrarilyLateSimultaneousHit C x y) :
    ∀ᵐ y ∂μ, ∃! k, y ∈ FirstEntryAlong C N k := by
  filter_upwards [hsim] with y hy
  letI : DecidablePred (fun j => y ∈ C (N j)) := inferInstance
  exact exists_unique_firstEntryAlong_of_complete_left C N x y hcomplete hy

/-- A complete return-time enumeration for a point gives an exact range
characterization of its orbit-hit predicate. -/
theorem complete_return_enumeration_range
    {Ω : Type*} (f : Ω → Ω) (A : Set Ω) (x : Ω) (N : ℕ → ℕ)
    (hcomplete : (∀ k, f^[N k] x ∈ A) ∧
      (∀ n, f^[n] x ∈ A → ∃ k, N k = n)) :
    Set.range N = {n | f^[n] x ∈ A} := by
  ext n
  constructor
  · rintro ⟨k, rfl⟩
    exact hcomplete.1 k
  · intro hn
    rcases hcomplete.2 n hn with ⟨k, hk⟩
    exact ⟨k, hk⟩

/-- Product recurrence plus complete enumeration of the base coordinate's
return times yields the exact first-entry conclusion used in the direct
replacement of the source argument Proposition 4. -/
theorem ae_unique_first_selected_return_of_complete_base
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → Ω) (A : Set Ω)
    [DecidablePred (fun z : Ω => z ∈ A)]
    (x : Ω) (N : ℕ → ℕ)
    (hcomplete : ∀ n, f^[n] x ∈ A → ∃ k, N k = n)
    (hsim : ∀ᵐ y ∂μ,
      ∀ m, ∃ n, m ≤ n ∧ f^[n] x ∈ A ∧ f^[n] y ∈ A) :
    ∀ᵐ y ∂μ,
      ∃! k, y ∈ FirstEntryAlong (fun n => {z | f^[n] z ∈ A}) N k := by
  let C : ℕ → Set Ω := fun n => {z | f^[n] z ∈ A}
  letI : ∀ y, DecidablePred (fun n => y ∈ C n) := fun y n => inferInstance
  have hsimC : ∀ᵐ y ∂μ, arbitrarilyLateSimultaneousHit C x y := by
    filter_upwards [hsim] with y hy
    intro m
    rcases hy m with ⟨n, hmn, hx, hy'⟩
    exact ⟨n, hmn, hx, hy'⟩
  have hcompleteC : ∀ n, x ∈ C n → ∃ k, N k = n := by
    intro n hn
    exact hcomplete n hn
  exact ae_exists_unique_firstEntryAlong_of_complete_left
    μ C N x hcompleteC hsimC

/-- If the fixed base point has arbitrarily late hits, Lean can construct a
strictly increasing sequence enumerating *all* of its hit times.  If almost
every free coordinate has arbitrarily late simultaneous hits with that base
point, the same constructed sequence gives almost-everywhere unique first
selected entry.  This packages the direct replacement for the renewal step
without assuming a pre-existing sequence `N`. -/
theorem exists_complete_base_enumeration_ae_unique_firstEntry
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (C : ℕ → Set Ω) (x : Ω)
    [∀ y, DecidablePred (fun n => y ∈ C n)]
    (hxlate : ∀ m, ∃ n, m ≤ n ∧ x ∈ C n)
    (hsim : ∀ᵐ y ∂μ, arbitrarilyLateSimultaneousHit C x y) :
    ∃ N : ℕ → ℕ,
      StrictMono N ∧
      (∀ k, x ∈ C (N k)) ∧
      (∀ n, x ∈ C n → ∃ k, N k = n) ∧
      (∀ᵐ y ∂μ, ∃! k, y ∈ FirstEntryAlong C N k) := by
  let P : ℕ → Prop := fun n => x ∈ C n
  have hP : ∀ m, ∃ n, m ≤ n ∧ P n := hxlate
  rcases exists_complete_enumeration_of_arbitrarilyLate hP with
    ⟨N, hmono, hmem, hcomplete⟩
  refine ⟨N, hmono, hmem, hcomplete, ?_⟩
  letI : ∀ y, DecidablePred (fun k => y ∈ C (N k)) := fun y k => inferInstance
  exact ae_exists_unique_firstEntryAlong_of_complete_left
    μ C N x hcomplete hsim

/-- The same construction specialized to orbit returns.  The resulting `N` is
strictly increasing, hits `A` at every selected time, covers every return time
of the base point, and gives almost-everywhere unique first selected return. -/
theorem exists_complete_orbit_return_enumeration_ae_unique_firstEntry
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → Ω) (A : Set Ω) (x : Ω)
    [DecidablePred (fun z : Ω => z ∈ A)]
    (hxlate : ∀ m, ∃ n, m ≤ n ∧ f^[n] x ∈ A)
    (hsim : ∀ᵐ y ∂μ,
      ∀ m, ∃ n, m ≤ n ∧ f^[n] x ∈ A ∧ f^[n] y ∈ A) :
    ∃ N : ℕ → ℕ,
      StrictMono N ∧
      (∀ k, f^[N k] x ∈ A) ∧
      (∀ n, f^[n] x ∈ A → ∃ k, N k = n) ∧
      (∀ᵐ y ∂μ,
        ∃! k, y ∈ FirstEntryAlong (fun n => {z | f^[n] z ∈ A}) N k) := by
  let C : ℕ → Set Ω := fun n => {z | f^[n] z ∈ A}
  letI : ∀ y, DecidablePred (fun n => y ∈ C n) := fun y n => inferInstance
  have hxlateC : ∀ m, ∃ n, m ≤ n ∧ x ∈ C n := hxlate
  have hsimC : ∀ᵐ y ∂μ, arbitrarilyLateSimultaneousHit C x y := by
    filter_upwards [hsim] with y hy
    intro m
    rcases hy m with ⟨n, hmn, hx, hyA⟩
    exact ⟨n, hmn, hx, hyA⟩
  rcases exists_complete_base_enumeration_ae_unique_firstEntry
      μ C x hxlateC hsimC with ⟨N, hmono, hhit, hcomplete, hfirst⟩
  exact ⟨N, hmono, hhit, hcomplete, hfirst⟩


end SelectedReturnExtraction

/-! ## 18. End-to-end direct Proposition 4 replacement

The previous sections established each ingredient separately.  This section
composes them without adding any new mathematical premise beyond finite
measure preservation, measurability, and positive measure of the base set.
The theorem below chooses the base point, constructs the complete increasing
return-time enumeration, and proves almost-everywhere unique first selected
entry on the base set itself.
-/

section DirectPropositionFour

variable {Ω : Type*} [MeasurableSpace Ω]

/-- In a finite measure-preserving system, every measurable positive-measure
set has a base point `x` and a strictly increasing sequence `N` enumerating
all return times of `x` to the set, such that almost every point of the base
set (with respect to the restricted measure) has a unique first entry along
those selected times.

This is the direct recurrence/Fubini replacement for the renewal-asymptotic
part of the source argument Proposition 4. -/
theorem measurePreserving_exists_complete_base_firstEntry
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → Ω} {A : Set Ω}
    [DecidablePred (fun z : Ω => z ∈ A)]
    (hf : MeasurePreserving f μ μ)
    (hA : MeasurableSet A) (hApos : μ A ≠ 0) :
    ∃ x, x ∈ A ∧
      ∃ N : ℕ → ℕ,
        StrictMono N ∧
        (∀ k, f^[N k] x ∈ A) ∧
        (∀ n, f^[n] x ∈ A → ∃ k, N k = n) ∧
        (∀ᵐ y ∂(μ.restrict A),
          ∃! k, y ∈ FirstEntryAlong
            (fun n => {z | f^[n] z ∈ A}) N k) := by
  let C : ℕ → Set Ω := fun n => {z | f^[n] z ∈ A}
  letI : ∀ y, DecidablePred (fun n => y ∈ C n) := fun y n => inferInstance

  have hsingle : ∀ᵐ x ∂μ, x ∈ A →
      ∀ m, ∃ n, m ≤ n ∧ x ∈ C n := by
    have hrec := measurePreserving_ae_arbitrarilyLate_return
      hf hA.nullMeasurableSet
    filter_upwards [hrec] with x hx
    intro hxA m
    rcases hx hxA m with ⟨n, hmn, hn⟩
    exact ⟨n, hmn, hn⟩

  have hprod : ∀ᵐ z ∂(μ.prod μ), z ∈ A ×ˢ A →
      ∀ m, ∃ n, m ≤ n ∧ f^[n] z.1 ∈ A ∧ f^[n] z.2 ∈ A :=
    measurePreserving_ae_arbitrarilyLate_simultaneous_return hf hA

  have hnest : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      (x, y) ∈ A ×ˢ A → arbitrarilyLateSimultaneousHit C x y := by
    have h := Measure.ae_ae_of_ae_prod hprod
    filter_upwards [h] with x hx
    filter_upwards [hx] with y hy
    intro hxy m
    rcases hy hxy m with ⟨n, hmn, hxn, hyn⟩
    exact ⟨n, hmn, hxn, hyn⟩

  have hbase : ∀ᵐ x ∂μ, x ∈ A →
      (∀ m, ∃ n, m ≤ n ∧ x ∈ C n) ∧
      (∀ᵐ y ∂μ, y ∈ A → arbitrarilyLateSimultaneousHit C x y) := by
    filter_upwards [hsingle, hnest] with x hxsingle hxfiber
    intro hxA
    refine ⟨hxsingle hxA, ?_⟩
    filter_upwards [hxfiber] with y hy
    intro hyA
    exact hy ⟨hxA, hyA⟩

  have hbaseRestrict : ∀ᵐ x ∂(μ.restrict A), x ∈ A →
      (∀ m, ∃ n, m ≤ n ∧ x ∈ C n) ∧
      (∀ᵐ y ∂μ, y ∈ A → arbitrarilyLateSimultaneousHit C x y) :=
    MeasureTheory.ae_restrict_of_ae hbase

  have hmem : ∀ᵐ x ∂(μ.restrict A), x ∈ A :=
    self_mem_ae_restrict hA

  have hchosen : ∀ᵐ x ∂(μ.restrict A),
      x ∈ A ∧
      (∀ m, ∃ n, m ≤ n ∧ x ∈ C n) ∧
      (∀ᵐ y ∂μ, y ∈ A → arbitrarilyLateSimultaneousHit C x y) := by
    filter_upwards [hmem, hbaseRestrict] with x hxA hxbase
    exact ⟨hxA, (hxbase hxA).1, (hxbase hxA).2⟩

  have hne : (ae (μ.restrict A)).NeBot :=
    ae_restrict_neBot.mpr hApos
  rcases (@Filter.Eventually.exists Ω
      (fun x => x ∈ A ∧
        (∀ m, ∃ n, m ≤ n ∧ x ∈ C n) ∧
        (∀ᵐ y ∂μ, y ∈ A → arbitrarilyLateSimultaneousHit C x y))
      (ae (μ.restrict A)) hne hchosen) with
    ⟨x, hxA, hxlate, hxfiber⟩

  have hsimRestrict : ∀ᵐ y ∂(μ.restrict A),
      arbitrarilyLateSimultaneousHit C x y := by
    rw [MeasureTheory.ae_restrict_iff' hA]
    exact hxfiber

  rcases exists_complete_base_enumeration_ae_unique_firstEntry
      (μ.restrict A) C x hxlate hsimRestrict with
    ⟨N, hmono, hhit, hcomplete, hfirst⟩
  refine ⟨x, hxA, N, hmono, ?_, ?_, ?_⟩
  · intro k
    exact hhit k
  · intro n hn
    exact hcomplete n hn
  · simpa [C] using hfirst

end DirectPropositionFour

end Foundations
