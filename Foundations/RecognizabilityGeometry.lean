import Mathlib
import Foundations.NaturalExtensionDynamics

/-!
# Barge–Kwapisz Appendix §20 recognizability (abstract combinatorics)

Barge–Kwapisz, Appendix §20: recognizability of nested images `Φ^m(T)` via an
increasing family of local ambiguity relations `R_m`, finiteness of the
global ambiguity relation `R = ⋃ R_m` (Fact 20.5), and injectivity of
`Φ : Φ^m(T) → Φ^(m+1)(T)` from a level where `R_m = R_{m+1}` stabilizes.
Also includes Fact 20.4 common-refinement cell geometry, Lemma 20.2 /
Corollary 20.3's unstable-word-length substrate, and the quantitative
no-accumulation mechanism.

Promoted from the former `BargeKwapiszGeometricTheory` scratch workbench
(namespace `Recognizability`); that retired path is historical provenance, not a live
import.  The primary mathematical source is Barge--Kwapisz Appendix §20.  This extracted
layer is abstract over an arbitrary local-piece type and ambiguity relation, never one
specific substitution; concrete substitution/word lemmas remain in the substitution
core where they are used.
-/

namespace Foundations
namespace Recognizability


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

/-- `Φ^m(T)` in Appendix §20, abstracted as the range of the `m`-th iterate. -/
def EventualImage (f : X → X) (m : ℕ) : Set X :=
  Set.range (f^[m])

/-- Barge--Kwapisz Theorem 20.1 at one fixed level: `f` is injective on
`f^m(X)`. -/
def RecognizableAtLevel (f : X → X) (m : ℕ) : Prop :=
  Set.InjOn f (EventualImage f m)

/-- The eventual images form a decreasing tower. -/
theorem eventualImage_succ_subset (f : X → X) (m : ℕ) :
    EventualImage f (m + 1) ⊆ EventualImage f m := by
  rintro x ⟨y, rfl⟩
  refine ⟨f y, ?_⟩
  simpa only [Function.iterate_succ_apply]

/-- Once injectivity holds at a level, it also holds on the next, smaller
image. -/
theorem recognizableAtLevel_succ
    (f : X → X) {m : ℕ} (h : RecognizableAtLevel f m) :
    RecognizableAtLevel f (m + 1) := by
  intro x hx y hy hxy
  exact h (eventualImage_succ_subset f m hx)
    (eventualImage_succ_subset f m hy) hxy

/-- Explicit ambiguity predicate for the failure of Theorem 20.1 at level
`m`. -/
def AmbiguousAt (f : X → X) (m : ℕ) (x y : X) : Prop :=
  x ∈ EventualImage f m ∧ y ∈ EventualImage f m ∧
    f x = f y ∧ x ≠ y

/-- Injectivity on the level-`m` image is exactly the absence of a distinct
pair in one fibre. -/
theorem recognizableAtLevel_iff_no_ambiguity (f : X → X) (m : ℕ) :
    RecognizableAtLevel f m ↔ ∀ x y, ¬ AmbiguousAt f m x y := by
  constructor
  · intro hinj x y hamb
    rcases hamb with ⟨hx, hy, hxy, hne⟩
    exact hne (hinj hx hy hxy)
  · intro hnone x hx y hy hxy
    by_contra hne
    exact hnone x y ⟨hx, hy, hxy, hne⟩

end EventualImage

/-- The common refinement of two finite cut partitions has exactly the union
of their cut sets, matching `∂(P ∨ Q) = ∂P ∪ ∂Q` in Appendix §20. -/
def commonCutRefinement (P Q : Finset ℕ) : Finset ℕ := P ∪ Q

@[simp] theorem mem_commonCutRefinement
    (P Q : Finset ℕ) (k : ℕ) :
    k ∈ commonCutRefinement P Q ↔ k ∈ P ∨ k ∈ Q := by
  simp [commonCutRefinement]

/-! ### Fact 20.5: finite increasing ambiguity data stabilizes

The geometric content of Fact 20.5 is the finiteness of the global relation
`R`.  Once that finiteness is known, stabilization of the increasing `R_m` is
purely finite combinatorics.  This is that step, proved constructively on a
finite carrier.
-/

/-- An increasing family of finite ambiguity sets which exhausts a fixed
finite carrier is eventually equal to the whole carrier. -/
theorem finite_monotone_exhaustion_stabilizes
    {W : Type*} [DecidableEq W]
    (R : Finset W) (Rm : ℕ → Finset W)
    (hmono : Monotone Rm)
    (hsub : ∀ m, Rm m ⊆ R)
    (hexhaust : ∀ w ∈ R, ∃ m, w ∈ Rm m) :
    ∃ M, ∀ m, M ≤ m → Rm m = R := by
  classical
  have hcover : ∀ S : Finset W,
      (∀ w ∈ S, ∃ m, w ∈ Rm m) →
        ∃ M, ∀ w ∈ S, w ∈ Rm M := by
    intro S hS
    induction S using Finset.induction_on with
    | empty =>
        exact ⟨0, by simp⟩
    | @insert a S ha ih =>
        have hS' : ∀ w ∈ S, ∃ m, w ∈ Rm m := by
          intro w hw
          exact hS w (by simp [hw])
        rcases ih hS' with ⟨MS, hMS⟩
        rcases hS a (by simp) with ⟨Ma, hMa⟩
        refine ⟨max MS Ma, ?_⟩
        intro w hw
        simp only [Finset.mem_insert] at hw
        rcases hw with rfl | hw
        · exact hmono (Nat.le_max_right _ _) hMa
        · exact hmono (Nat.le_max_left _ _) (hMS w hw)
  rcases hcover R hexhaust with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  intro m hmm
  apply Finset.ext
  intro w
  constructor
  · intro hw
    exact hsub m hw
  · intro hw
    exact hmono hmm (hM w hw)

/-!
The finite stabilization above is the exact set-theoretic core of Fact 20.5.
The remaining source obligations are kept explicit rather than hidden in a
record: Fact 20.4 must show that equality of consecutive local ambiguity
relations resolves every fibre at that level, while the geometric half of
Fact 20.5 must produce the finite global carrier `R`.
-/

/-- Logical last step of the Appendix §20 proof, with its two source facts
visible as hypotheses.  In the completed paper formalization, `hstable`
will be discharged by Fact 20.4 and the final partition argument, while
`hsub`/`hexhaust` come from the concrete finite global relation of Fact 20.5. -/
theorem recognizableLevel_of_finite_ambiguity_stabilization
    {X W : Type*} [DecidableEq W] {f : X → X}
    (R : Finset W) (Rm : ℕ → Finset W)
    (hmono : Monotone Rm)
    (hsub : ∀ m, Rm m ⊆ R)
    (hexhaust : ∀ w ∈ R, ∃ m, w ∈ Rm m)
    (hstable : ∀ m, Rm (m + 1) = Rm m → RecognizableAtLevel f m) :
    ∃ M, RecognizableAtLevel f M := by
  rcases finite_monotone_exhaustion_stabilizes R Rm hmono hsub hexhaust with
    ⟨M, hM⟩
  refine ⟨M, hstable M ?_⟩
  calc
    Rm (M + 1) = R := hM (M + 1) (Nat.le_succ M)
    _ = Rm M := (hM M (le_rfl)).symm

/-- Once Appendix §20 yields one recognizable level, the conclusion persists
on every deeper eventual image. -/
theorem recognizableAtLaterLevels
    {X : Type*} {f : X → X} {M : ℕ}
    (hM : RecognizableAtLevel f M) :
    ∀ n, RecognizableAtLevel f (M + n) := by
  intro n
  induction n with
  | zero => simpa using hM
  | succ n ih =>
      simpa [Nat.add_assoc] using recognizableAtLevel_succ f ih


/-! ### §20 → §21: recognizability makes the inverse-limit history unique -/

/-- A later coordinate of a natural-extension point is an `M`-step preimage of
an earlier coordinate.  This is the shifted form of the bonding equations. -/
theorem naturalExtension_iterate_coord
    {X : Type*} {f : X → X}
    (x : Foundations.NaturalExtension f) (n M : ℕ) :
    (f^[M]) (x.coord (n + M)) = x.coord n := by
  induction M with
  | zero => simp
  | succ M ih =>
      calc
        (f^[M + 1]) (x.coord (n + (M + 1))) =
            (f^[M]) (f (x.coord (n + (M + 1)))) := by
              rw [Function.iterate_succ_apply]
        _ = (f^[M]) (x.coord (n + M)) := by
              congr 1
              simpa [Nat.add_assoc] using x.bond (n + M)
        _ = x.coord n := ih

/-- Every coordinate of an inverse-limit history lies in every eventual image:
it has arbitrarily deep predecessors supplied by later coordinates. -/
theorem naturalExtension_coord_mem_eventualImage
    {X : Type*} {f : X → X}
    (x : Foundations.NaturalExtension f) (M n : ℕ) :
    x.coord n ∈ EventualImage f M := by
  refine ⟨x.coord (n + M), ?_⟩
  exact naturalExtension_iterate_coord x n M

/-- Barge Appendix §20's eventual injectivity is exactly enough to make the
zeroth-coordinate projection of the inverse limit injective.  Thus once
recognizability has been proved, no extra hidden desubstitution history remains
in §21. -/
theorem naturalExtension_coord_zero_injective_of_recognizableAtLevel
    {X : Type*} {f : X → X} {M : ℕ}
    (hrec : RecognizableAtLevel f M) :
    Function.Injective (fun x : Foundations.NaturalExtension f => x.coord 0) := by
  intro x y hzero
  apply Foundations.NaturalExtension.ext_coord
  intro n
  induction n with
  | zero => exact hzero
  | succ n ih =>
      apply hrec
      · exact naturalExtension_coord_mem_eventualImage x M (n + 1)
      · exact naturalExtension_coord_mem_eventualImage y M (n + 1)
      · rw [x.bond n, y.bond n, ih]

/-- Combining the finite-ambiguity stabilization step of §20 with the
inverse-limit argument of §21.  The paper-specific geometric obligations stay
visible as hypotheses until Facts 20.4 and 20.5 are formalized below this
interface. -/
theorem naturalExtension_coord_zero_injective_of_finite_ambiguity_stabilization
    {X W : Type*} [DecidableEq W] {f : X → X}
    (R : Finset W) (Rm : ℕ → Finset W)
    (hmono : Monotone Rm)
    (hsub : ∀ m, Rm m ⊆ R)
    (hexhaust : ∀ w ∈ R, ∃ m, w ∈ Rm m)
    (hstable : ∀ m, Rm (m + 1) = Rm m → RecognizableAtLevel f m) :
    Function.Injective (fun x : Foundations.NaturalExtension f => x.coord 0) := by
  rcases recognizableLevel_of_finite_ambiguity_stabilization
      R Rm hmono hsub hexhaust hstable with ⟨M, hM⟩
  exact naturalExtension_coord_zero_injective_of_recognizableAtLevel hM

/-! ### Fact 20.4: common-refinement cell geometry

The paper's first step in Fact 20.4 is purely one-dimensional.  If the images
of two source edges overlap in a cell of the common refinement, then either one
edge image is contained in the other (so one pullback is a full source edge),
or the overlap is a terminal segment of one image and an initial segment of the
other.  This is exactly cases (i) and (ii) on p. 1276, formalized here before
the Corollary 20.3 lower-bound argument is added.
-/

/-- A closed oriented segment on the unstable line. -/
structure LinearSegment where
  lo : ℝ
  hi : ℝ
  ordered : lo ≤ hi

namespace LinearSegment

/-- `K ⊂ I` in the one-dimensional part of Appendix §20. -/
def IsSubsegment (K I : LinearSegment) : Prop :=
  I.lo ≤ K.lo ∧ K.hi ≤ I.hi

/-- `K` is the whole source edge `I`. -/
def IsFullIn (K I : LinearSegment) : Prop :=
  K.lo = I.lo ∧ K.hi = I.hi

/-- `K` contains the infimum endpoint of `I`. -/
def IsInfPeripheralIn (K I : LinearSegment) : Prop :=
  K.IsSubsegment I ∧ K.lo = I.lo

/-- `K` contains the supremum endpoint of `I`. -/
def IsSupPeripheralIn (K I : LinearSegment) : Prop :=
  K.IsSubsegment I ∧ K.hi = I.hi

/-- Unstable length of a segment. -/
def uLength (K : LinearSegment) : ℝ := K.hi - K.lo

@[simp] theorem uLength_nonneg (K : LinearSegment) : 0 ≤ K.uLength := by
  simp only [uLength]
  linarith [K.ordered]

/-- Subsegments cannot have larger unstable length. -/
theorem uLength_le_of_isSubsegment {K I : LinearSegment}
    (h : K.IsSubsegment I) : K.uLength ≤ I.uLength := by
  rcases h with ⟨hlo, hhi⟩
  simp only [uLength]
  linarith

end LinearSegment

/-- `image` is the image of `source` under `n` inflation steps along the
unstable line.  Barge--Kwapisz use exactly `|image|_u = λ^n |source|_u`. -/
def IsInflatedLength (lam : ℝ) (n : ℕ)
    (image source : LinearSegment) : Prop :=
  image.uLength = lam ^ n * source.uLength

/-- Two pullbacks of the same common-refinement cell have equal unstable
length when both are expanded by the same Perron factor.  This is the equality
`|K|_u = |K'|_u = |M|_u / λ^n` in Fact 20.4. -/
theorem pullback_uLength_eq_of_common_inflated_image
    {lam : ℝ} (hlam : 0 < lam) {n : ℕ}
    {M K L : LinearSegment}
    (hK : IsInflatedLength lam n M K)
    (hL : IsInflatedLength lam n M L) :
    K.uLength = L.uLength := by
  unfold IsInflatedLength at hK hL
  have hpow : 0 < lam ^ n := pow_pos hlam n
  nlinarith

/-- The quantitative step used at the end of Fact 20.4: a lower bound
`ε λ^n` on the image cell descends to the lower bound `ε` on its pullback. -/
theorem pullback_uLength_ge_of_inflated_image_ge
    {lam eps : ℝ} (hlam : 0 < lam) {n : ℕ}
    {M K : LinearSegment}
    (hK : IsInflatedLength lam n M K)
    (hM : eps * lam ^ n ≤ M.uLength) :
    eps ≤ K.uLength := by
  unfold IsInflatedLength at hK
  have hpow : 0 < lam ^ n := pow_pos hlam n
  nlinarith

/-- `M` is the intersection cell of two linearly ordered edge images `I,J`.
Writing it with `max/min` makes the common-refinement operation explicit. -/
def IsCommonRefinementCell
    (M I J : LinearSegment) : Prop :=
  M.lo = max I.lo J.lo ∧ M.hi = min I.hi J.hi

/-- **Fact 20.4, interval dichotomy.**  A common-refinement cell is either a
full copy of one participating edge image or an opposite peripheral pair.
This is the paper's cases (i)/(ii), independent of the later a-priori bound. -/
theorem commonRefinementCell_full_or_opposite_peripheral
    {M I J : LinearSegment}
    (hM : IsCommonRefinementCell M I J) :
    M.IsFullIn I ∨ M.IsFullIn J ∨
      (M.IsSupPeripheralIn I ∧ M.IsInfPeripheralIn J) ∨
      (M.IsInfPeripheralIn I ∧ M.IsSupPeripheralIn J) := by
  rcases hM with ⟨hlo, hhi⟩
  rcases le_total I.lo J.lo with hloIJ | hloJI
  · have hMlo : M.lo = J.lo := by
      simpa [max_eq_right hloIJ] using hlo
    rcases le_total I.hi J.hi with hhiIJ | hhiJI
    · have hMhi : M.hi = I.hi := by
        simpa [min_eq_left hhiIJ] using hhi
      exact Or.inr (Or.inr (Or.inl ⟨
        ⟨⟨by simpa [hMlo] using hloIJ, by simp [hMhi]⟩, hMhi⟩,
        ⟨⟨by simp [hMlo], by simpa [hMhi] using hhiIJ⟩, hMlo⟩
      ⟩))
    · have hMhi : M.hi = J.hi := by
        simpa [min_eq_right hhiJI] using hhi
      exact Or.inr (Or.inl ⟨hMlo, hMhi⟩)
  · have hMlo : M.lo = I.lo := by
      simpa [max_eq_left hloJI] using hlo
    rcases le_total I.hi J.hi with hhiIJ | hhiJI
    · have hMhi : M.hi = I.hi := by
        simpa [min_eq_left hhiIJ] using hhi
      exact Or.inl ⟨hMlo, hMhi⟩
    · have hMhi : M.hi = J.hi := by
        simpa [min_eq_right hhiJI] using hhi
      exact Or.inr (Or.inr (Or.inr ⟨
        ⟨⟨by simp [hMlo], by simpa [hMhi] using hhiJI⟩, hMlo⟩,
        ⟨⟨by simpa [hMlo] using hloJI, by simp [hMhi]⟩, hMhi⟩
      ⟩))

/-- The common-refinement cell is a subsegment of the first edge image. -/
theorem commonRefinementCell_subsegment_left
    {M I J : LinearSegment}
    (hM : IsCommonRefinementCell M I J) :
    M.IsSubsegment I := by
  rcases hM with ⟨hlo, hhi⟩
  constructor
  · rw [hlo]
    exact le_max_left _ _
  · rw [hhi]
    exact min_le_left _ _

/-- The common-refinement cell is also a subsegment of the second edge image. -/
theorem commonRefinementCell_subsegment_right
    {M I J : LinearSegment}
    (hM : IsCommonRefinementCell M I J) :
    M.IsSubsegment J := by
  rcases hM with ⟨hlo, hhi⟩
  constructor
  · rw [hlo]
    exact le_max_right _ _
  · rw [hhi]
    exact min_le_right _ _

/-- Hence the overlap length is bounded by each participating edge image, as
used implicitly when Fact 20.4 pulls `M` back through `Φ^n`. -/
theorem commonRefinementCell_uLength_le
    {M I J : LinearSegment}
    (hM : IsCommonRefinementCell M I J) :
    M.uLength ≤ I.uLength ∧ M.uLength ≤ J.uLength := by
  exact ⟨
    LinearSegment.uLength_le_of_isSubsegment
      (commonRefinementCell_subsegment_left hM),
    LinearSegment.uLength_le_of_isSubsegment
      (commonRefinementCell_subsegment_right hM)
  ⟩


end Recognizability


/-! =========================================================================
Kernel-certified recognizability promotion

This includes the executable prefix--suffix evaluator,
the exact integer/stable §18 realization bridge, displayed strong-coincidence
witness format, and displayed residue/Dedekind finite-place certificates.
========================================================================= -/


open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.RauzyAdelic
open Foundations.RauzyTiling
open Foundations.RauzyBoundaryGraph
open scoped Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

namespace Recognizability

/-! ### Lemma 20.2 / Corollary 20.3 substrate: unstable word length -/

/-! ### Fact 20.4: affine pullback of full/peripheral overlap cells -/

/-- The actual one-dimensional action of `Φ^n` on an edge is positive affine:
 translation followed by multiplication by `λ^n`. -/
def IsPositiveAffineImage (lam : ℝ) (n : ℕ) (t : ℝ)
    (image source : LinearSegment) : Prop :=
  image.lo = t + lam ^ n * source.lo ∧
  image.hi = t + lam ^ n * source.hi

/-- Positive affine images satisfy the unstable-length scaling already used in
 the preceding affine-scaling lemma. -/
theorem isInflatedLength_of_positiveAffineImage
    {lam t : ℝ} {n : ℕ} {image source : LinearSegment}
    (h : IsPositiveAffineImage lam n t image source) :
    IsInflatedLength lam n image source := by
  rcases h with ⟨hlo, hhi⟩
  unfold IsInflatedLength LinearSegment.uLength
  rw [hlo, hhi]
  ring

/-- Pulling a full image cell back through the same positive affine map gives a
 full source segment. -/
theorem pullback_full_of_positiveAffineImage
    {lam : ℝ} (hlam : 0 < lam) {n : ℕ} {t : ℝ}
    {M K image source : LinearSegment}
    (hMK : IsPositiveAffineImage lam n t M K)
    (hIS : IsPositiveAffineImage lam n t image source)
    (hfull : M.IsFullIn image) :
    K.IsFullIn source := by
  rcases hMK with ⟨hMlo, hMhi⟩
  rcases hIS with ⟨hIlo, hIhi⟩
  rcases hfull with ⟨hlo, hhi⟩
  have hp : 0 < lam ^ n := pow_pos hlam n
  constructor <;> nlinarith

/-- Inf-peripheral cells pull back to inf-peripheral source segments under a
 positive affine edge map. -/
theorem pullback_infPeripheral_of_positiveAffineImage
    {lam : ℝ} (hlam : 0 < lam) {n : ℕ} {t : ℝ}
    {M K image source : LinearSegment}
    (hKsub : K.IsSubsegment source)
    (hMK : IsPositiveAffineImage lam n t M K)
    (hIS : IsPositiveAffineImage lam n t image source)
    (hinf : M.IsInfPeripheralIn image) :
    K.IsInfPeripheralIn source := by
  refine ⟨hKsub, ?_⟩
  rcases hMK with ⟨hMlo, -⟩
  rcases hIS with ⟨hIlo, -⟩
  have heq := hinf.2
  have hp : 0 < lam ^ n := pow_pos hlam n
  nlinarith

/-- Sup-peripheral cells pull back to sup-peripheral source segments. -/
theorem pullback_supPeripheral_of_positiveAffineImage
    {lam : ℝ} (hlam : 0 < lam) {n : ℕ} {t : ℝ}
    {M K image source : LinearSegment}
    (hKsub : K.IsSubsegment source)
    (hMK : IsPositiveAffineImage lam n t M K)
    (hIS : IsPositiveAffineImage lam n t image source)
    (hsup : M.IsSupPeripheralIn image) :
    K.IsSupPeripheralIn source := by
  refine ⟨hKsub, ?_⟩
  rcases hMK with ⟨-, hMhi⟩
  rcases hIS with ⟨-, hIhi⟩
  have heq := hsup.2
  have hp : 0 < lam ^ n := pow_pos hlam n
  nlinarith

/-- **Fact 20.4, pulled back.**  The image-overlap dichotomy from the preceding
 transports through the two positive affine edge maps to the source edges:
 one pullback is full, or the two pullbacks are opposite peripheral segments. -/
theorem fact20_4_pullback_full_or_opposite_peripheral
    {lam : ℝ} (hlam : 0 < lam) {n : ℕ}
    {M imageI imageJ K L I J : LinearSegment} {tI tJ : ℝ}
    (hcell : IsCommonRefinementCell M imageI imageJ)
    (hKsub : K.IsSubsegment I) (hLsub : L.IsSubsegment J)
    (hMK : IsPositiveAffineImage lam n tI M K)
    (hII : IsPositiveAffineImage lam n tI imageI I)
    (hML : IsPositiveAffineImage lam n tJ M L)
    (hJJ : IsPositiveAffineImage lam n tJ imageJ J) :
    K.IsFullIn I ∨ L.IsFullIn J ∨
      (K.IsSupPeripheralIn I ∧ L.IsInfPeripheralIn J) ∨
      (K.IsInfPeripheralIn I ∧ L.IsSupPeripheralIn J) := by
  rcases commonRefinementCell_full_or_opposite_peripheral hcell with
      hfullI | hfullJ | hop | hop
  · exact Or.inl (pullback_full_of_positiveAffineImage hlam hMK hII hfullI)
  · exact Or.inr (Or.inl
      (pullback_full_of_positiveAffineImage hlam hML hJJ hfullJ))
  · exact Or.inr (Or.inr (Or.inl ⟨
      pullback_supPeripheral_of_positiveAffineImage hlam hKsub hMK hII hop.1,
      pullback_infPeripheral_of_positiveAffineImage hlam hLsub hML hJJ hop.2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨
      pullback_infPeripheral_of_positiveAffineImage hlam hKsub hMK hII hop.1,
      pullback_supPeripheral_of_positiveAffineImage hlam hLsub hML hJJ hop.2⟩))

/-- A full segment has the same unstable length as its containing edge. -/
theorem LinearSegment.uLength_eq_of_isFullIn
    {K I : LinearSegment} (h : K.IsFullIn I) :
    K.uLength = I.uLength := by
  rcases h with ⟨hlo, hhi⟩
  simp [LinearSegment.uLength, hlo, hhi]

/-- The quantitative end of Fact 20.4.  Full-edge cases use the uniform edge
 lower bound; opposite-peripheral cases use exactly the Corollary 20.3 image
 lower bound `ε λ^n ≤ |M|_u`. -/
theorem fact20_4_pullback_lower_bound
    {lam eps : ℝ} (hlam : 0 < lam) {n : ℕ}
    {M K L I J : LinearSegment}
    (hK : IsInflatedLength lam n M K)
    (hL : IsInflatedLength lam n M L)
    (hshape : K.IsFullIn I ∨ L.IsFullIn J ∨
      (K.IsSupPeripheralIn I ∧ L.IsInfPeripheralIn J) ∨
      (K.IsInfPeripheralIn I ∧ L.IsSupPeripheralIn J))
    (hI : eps ≤ I.uLength) (hJ : eps ≤ J.uLength)
    (hperipheral :
      ((K.IsSupPeripheralIn I ∧ L.IsInfPeripheralIn J) ∨
       (K.IsInfPeripheralIn I ∧ L.IsSupPeripheralIn J)) →
        eps * lam ^ n ≤ M.uLength) :
    eps ≤ K.uLength ∧ eps ≤ L.uLength := by
  have hKL : K.uLength = L.uLength :=
    pullback_uLength_eq_of_common_inflated_image hlam hK hL
  rcases hshape with hfullK | hfullL | hop | hop
  · have hKeps : eps ≤ K.uLength := by
      rw [LinearSegment.uLength_eq_of_isFullIn hfullK]
      exact hI
    refine ⟨hKeps, ?_⟩
    calc
      eps ≤ K.uLength := hKeps
      _ = L.uLength := hKL
  · have hLeps : eps ≤ L.uLength := by
      rw [LinearSegment.uLength_eq_of_isFullIn hfullL]
      exact hJ
    refine ⟨?_, hLeps⟩
    calc
      eps ≤ L.uLength := hLeps
      _ = K.uLength := hKL.symm
  · have hM := hperipheral (Or.inl hop)
    exact ⟨
      pullback_uLength_ge_of_inflated_image_ge hlam hK hM,
      pullback_uLength_ge_of_inflated_image_ge hlam hL hM⟩
  · have hM := hperipheral (Or.inr hop)
    exact ⟨
      pullback_uLength_ge_of_inflated_image_ge hlam hK hM,
      pullback_uLength_ge_of_inflated_image_ge hlam hL hM⟩

/-! ### Fact 20.5: the paper's first accumulation-point case reduction -/

/-- A segment is peripheral in an edge if it contains at least one endpoint. -/
def LinearSegment.IsPeripheralIn (K I : LinearSegment) : Prop :=
  K.IsInfPeripheralIn I ∨ K.IsSupPeripheralIn I

/-- Full segments are peripheral (in fact at both ends). -/
theorem LinearSegment.IsFullIn.isPeripheralIn
    {K I : LinearSegment} (h : K.IsFullIn I) :
    K.IsPeripheralIn I := by
  left
  exact ⟨⟨by rw [h.1], by rw [h.2]⟩, h.1⟩

/-- This is the logical case split at the start of the proof of Fact 20.5:
 for an admissible pair, if the first component is not peripheral then the
 second component must be full.  It is the source of alternative (ii) in the
 paper after passing to a fixed pair of alphabet edges. -/
theorem fact20_5_full_other_of_not_peripheral
    {K L I J : LinearSegment}
    (hshape : K.IsFullIn I ∨ L.IsFullIn J ∨
      (K.IsSupPeripheralIn I ∧ L.IsInfPeripheralIn J) ∨
      (K.IsInfPeripheralIn I ∧ L.IsSupPeripheralIn J))
    (hK : ¬ K.IsPeripheralIn I) :
    L.IsFullIn J := by
  rcases hshape with hfullK | hfullL | hop | hop
  · exact (hK hfullK.isPeripheralIn).elim
  · exact hfullL
  · exact (hK (Or.inr hop.1)).elim
  · exact (hK (Or.inl hop.1)).elim

/-- Symmetric form of the same Fact 20.5 case reduction. -/
theorem fact20_5_full_other_of_not_peripheral_right
    {K L I J : LinearSegment}
    (hshape : K.IsFullIn I ∨ L.IsFullIn J ∨
      (K.IsSupPeripheralIn I ∧ L.IsInfPeripheralIn J) ∨
      (K.IsInfPeripheralIn I ∧ L.IsSupPeripheralIn J))
    (hL : ¬ L.IsPeripheralIn J) :
    K.IsFullIn I := by
  rcases hshape with hfullK | hfullL | hop | hop
  · exact hfullK
  · exact (hL hfullL.isPeripheralIn).elim
  · exact (hL (Or.inl hop.2)).elim
  · exact (hL (Or.inr hop.2)).elim


/-! ### Corollary 20.3: extraction of the quantitative constant

The primary-source proof first derives a terminal estimate of the form

`C₁ λ^m ≤ |a|ᵤ B²`,  where `B = C₂ Rφ + 1`,

and then chooses `ε = C₁ / B²`.  The two lemmas below formalize exactly that
last step.  Thus the remaining combinatorial work in Lemma 20.2 / Corollary
20.3 is isolated to producing the terminal estimate; no quantitative algebra
is left implicit.
-/

/-- The explicit constant used in the last line of the proof of Corollary
20.3.  In the notation of the paper, `B = C₂ Rφ + 1`. -/
noncomputable def cor20_3Epsilon (C1 B : ℝ) : ℝ :=
  C1 / B ^ 2

theorem cor20_3Epsilon_pos
    {C1 B : ℝ} (hC1 : 0 < C1) (hB : 0 < B) :
    0 < cor20_3Epsilon C1 B := by
  unfold cor20_3Epsilon
  exact div_pos hC1 (pow_pos hB 2)

/-- The final quantitative implication in the source proof of Corollary 20.3:
the terminal estimate `C₁ λ^m ≤ |a|ᵤ B²` is exactly the desired uniform lower
bound `(C₁/B²) λ^m ≤ |a|ᵤ`. -/
theorem cor20_3_lower_bound_of_terminal_estimate
    {C1 B lam aU : ℝ} {m : ℕ}
    (hB : 0 < B)
    (hterminal : C1 * lam ^ m ≤ aU * B ^ 2) :
    cor20_3Epsilon C1 B * lam ^ m ≤ aU := by
  have hB2 : 0 < B ^ 2 := pow_pos hB 2
  have hdiv : (C1 * lam ^ m) / B ^ 2 ≤ aU :=
    (div_le_iff₀ hB2).2 hterminal
  unfold cor20_3Epsilon
  calc
    (C1 / B ^ 2) * lam ^ m = (C1 * lam ^ m) / B ^ 2 := by ring
    _ ≤ aU := hdiv


/-- The paper's literal choice
`εφ = C₁ (C₂ Rφ + 1)⁻²`, written without negative powers. -/
noncomputable def cor20_3PaperEpsilon (C1 C2 Rphi : ℝ) : ℝ :=
  cor20_3Epsilon C1 (C2 * Rphi + 1)

theorem cor20_3PaperEpsilon_pos
    {C1 C2 Rphi : ℝ}
    (hC1 : 0 < C1) (hC2 : 0 ≤ C2) (hR : 0 ≤ Rphi) :
    0 < cor20_3PaperEpsilon C1 C2 Rphi := by
  have hB : 0 < C2 * Rphi + 1 := by
    nlinarith [mul_nonneg hC2 hR]
  exact cor20_3Epsilon_pos hC1 hB

/-- Literal specialization of the terminal-estimate step with
`B = C₂ Rφ + 1`. -/
theorem cor20_3_paper_lower_bound_of_terminal_estimate
    {C1 C2 Rphi lam aU : ℝ} {m : ℕ}
    (hC2 : 0 ≤ C2) (hR : 0 ≤ Rphi)
    (hterminal :
      C1 * lam ^ m ≤ aU * (C2 * Rphi + 1) ^ 2) :
    cor20_3PaperEpsilon C1 C2 Rphi * lam ^ m ≤ aU := by
  have hB : 0 < C2 * Rphi + 1 := by
    nlinarith [mul_nonneg hC2 hR]
  exact cor20_3_lower_bound_of_terminal_estimate hB hterminal

/-- With the source terminal estimate in hand, the quantitative conclusion of
Fact 20.4 is immediate.  This packages precisely the hand-off
Corollary 20.3 → Fact 20.4 on p. 1276. -/
theorem fact20_4_pullback_lower_bound_of_cor20_3_terminal
    {lam C1 B : ℝ} (hlam : 0 < lam) (hB : 0 < B) {n : ℕ}
    {M K L I J : LinearSegment}
    (hK : IsInflatedLength lam n M K)
    (hL : IsInflatedLength lam n M L)
    (hshape : K.IsFullIn I ∨ L.IsFullIn J ∨
      (K.IsSupPeripheralIn I ∧ L.IsInfPeripheralIn J) ∨
      (K.IsInfPeripheralIn I ∧ L.IsSupPeripheralIn J))
    (hI : cor20_3Epsilon C1 B ≤ I.uLength)
    (hJ : cor20_3Epsilon C1 B ≤ J.uLength)
    (hterminal :
      ((K.IsSupPeripheralIn I ∧ L.IsInfPeripheralIn J) ∨
       (K.IsInfPeripheralIn I ∧ L.IsSupPeripheralIn J)) →
        C1 * lam ^ n ≤ M.uLength * B ^ 2) :
    cor20_3Epsilon C1 B ≤ K.uLength ∧
      cor20_3Epsilon C1 B ≤ L.uLength := by
  apply fact20_4_pullback_lower_bound
    (eps := cor20_3Epsilon C1 B) hlam hK hL hshape hI hJ
  intro hop
  exact cor20_3_lower_bound_of_terminal_estimate hB (hterminal hop)

/-! ### Fact 20.5: the quantitative no-accumulation mechanism

In both cases of the source proof, a difference segment at level `m = ℓ + C`
has image length at least `ε λ^ℓ`.  Since level `m` multiplies unstable length
by `λ^m`, cancellation of the common factor `λ^ℓ` leaves the *uniform* source
gap `ε ≤ λ^C |gap|ᵤ`.  This is the numerical contradiction to accumulation.
-/

/-- Exact cancellation used in both cases of Fact 20.5. -/
theorem fact20_5_uniform_gap_of_scaled_gap
    {lam eps image gap : ℝ} (hlam : 0 < lam)
    {ell C m : ℕ}
    (hm : m = ell + C)
    (hscale : image = lam ^ m * gap)
    (hcor : eps * lam ^ ell ≤ image) :
    eps ≤ lam ^ C * gap := by
  have hell : 0 < lam ^ ell := pow_pos hlam ell
  have h :
      lam ^ ell * eps ≤ lam ^ ell * (lam ^ C * gap) := by
    calc
      lam ^ ell * eps = eps * lam ^ ell := by ring
      _ ≤ image := hcor
      _ = lam ^ m * gap := hscale
      _ = lam ^ ell * (lam ^ C * gap) := by
        rw [hm, pow_add]
        ring
  by_contra hnot
  have hlt0 : lam ^ C * gap < eps := lt_of_not_ge hnot
  have hlt :
      lam ^ ell * (lam ^ C * gap) < lam ^ ell * eps :=
    mul_lt_mul_of_pos_left hlt0 hell
  exact (not_lt_of_ge h) hlt

/-- Division form of the preceding estimate:
`ε / λ^C ≤ |gap|ᵤ`, exactly the positive constant that cannot tend to zero in
the two subsequences considered in the proof of Fact 20.5. -/
theorem fact20_5_uniform_gap_div
    {lam eps image gap : ℝ} (hlam : 0 < lam)
    {ell C m : ℕ}
    (hm : m = ell + C)
    (hscale : image = lam ^ m * gap)
    (hcor : eps * lam ^ ell ≤ image) :
    eps / lam ^ C ≤ gap := by
  have hpow : 0 < lam ^ C := pow_pos hlam C
  have h := fact20_5_uniform_gap_of_scaled_gap hlam hm hscale hcor
  apply (div_le_iff₀ hpow).2
  simpa [mul_comm] using h

/-- A uniformly separated subset of a pseudometric space is discrete.  This is
the topological form of the no-accumulation conclusion proved geometrically in
Fact 20.5. -/
theorem isDiscrete_of_uniform_separation
    {X : Type*} [PseudoMetricSpace X] {R : Set X} {delta : ℝ}
    (hdelta : 0 < delta)
    (hsep : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → delta ≤ dist x y) :
    IsDiscrete R := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  refine ⟨Metric.ball x delta, Metric.isOpen_ball, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hyball, hyR⟩
    by_cases hxy : x = y
    · exact hxy.symm
    · have hge := hsep x hx y hyR hxy
      have hlt : dist x y < delta := by
        simpa [dist_comm] using hyball
      exact (not_lt_of_ge hge hlt).elim
  · intro hy
    subst y
    exact ⟨by simpa using hdelta, hx⟩

/-- Compactness plus the source's uniform no-accumulation estimate gives the
finiteness conclusion of Fact 20.5. -/
theorem fact20_5_finite_of_compact_uniform_separation
    {X : Type*} [PseudoMetricSpace X] {R : Set X} {delta : ℝ}
    (hcompact : IsCompact R)
    (hdelta : 0 < delta)
    (hsep : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → delta ≤ dist x y) :
    R.Finite := by
  exact hcompact.finite (isDiscrete_of_uniform_separation hdelta hsep)

/-- Sequence form of the same contradiction, matching the proof's choice of
two distinct ambiguity pairs whose Hausdorff distance tends to zero. -/
theorem fact20_5_uniform_separation_forbids_accumulation
    {X : Type*} [PseudoMetricSpace X] {R : Set X} {delta : ℝ}
    (hdelta : 0 < delta)
    (hsep : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → delta ≤ dist x y)
    {x : X} (hx : x ∈ R) (u : ℕ → X)
    (hu : ∀ n, u n ∈ R) (hne : ∀ n, u n ≠ x) :
    ¬ Filter.Tendsto u Filter.atTop (nhds x) := by
  intro ht
  rw [Metric.tendsto_atTop] at ht
  rcases ht delta hdelta with ⟨N, hN⟩
  have hlt : dist (u N) x < delta := hN N (le_rfl)
  have hge : delta ≤ dist (u N) x :=
    hsep (u N) (hu N) x hx (hne N)
  exact (not_lt_of_ge hge) hlt


/-! ### Fact 20.5: literal nested-gap geometry

After passage to a subsequence, the source proof fixes ambient edges and endpoint
orientations.  In the peripheral case two segments contain the same endpoint and
one is nested in the other; `L \ K` is therefore an ordinary one-dimensional gap.
The full case uses exactly the same gap on the *other* coordinate after the second
coordinate has stabilized to the whole edge.  These definitions and lemmas make
that source geometry explicit, rather than hiding it in the abstract compactness
argument above.
-/

/-- Right-hand difference segment `[K.hi,L.hi]`, used when two nested segments
share their infimum endpoint. -/
def rightGap (K L : LinearSegment) (h : K.hi ≤ L.hi) : LinearSegment where
  lo := K.hi
  hi := L.hi
  ordered := h

/-- Left-hand difference segment `[L.lo,K.lo]`, used when two nested segments
share their supremum endpoint. -/
def leftGap (K L : LinearSegment) (h : L.lo ≤ K.lo) : LinearSegment where
  lo := L.lo
  hi := K.lo
  ordered := h

@[simp] theorem rightGap_uLength
    (K L : LinearSegment) (h : K.hi ≤ L.hi) :
    (rightGap K L h).uLength = L.hi - K.hi := by
  rfl

@[simp] theorem leftGap_uLength
    (K L : LinearSegment) (h : L.lo ≤ K.lo) :
    (leftGap K L h).uLength = K.lo - L.lo := by
  rfl

/-- If nested segments have the same infimum endpoint, the unstable length of
`L \ K` is exactly the difference of their unstable lengths. -/
theorem rightGap_uLength_eq_length_sub
    {K L : LinearSegment} (hlo : K.lo = L.lo) (hhi : K.hi ≤ L.hi) :
    (rightGap K L hhi).uLength = L.uLength - K.uLength := by
  change L.hi - K.hi = (L.hi - L.lo) - (K.hi - K.lo)
  rw [hlo]
  ring

/-- Supremum-endpoint version of `rightGap_uLength_eq_length_sub`. -/
theorem leftGap_uLength_eq_length_sub
    {K L : LinearSegment} (hhi : K.hi = L.hi) (hlo : L.lo ≤ K.lo) :
    (leftGap K L hlo).uLength = L.uLength - K.uLength := by
  change K.lo - L.lo = (L.hi - L.lo) - (K.hi - K.lo)
  rw [hhi]
  ring

/-- **Fact 20.5, peripheral case (infimum orientation).**  Once Corollary 20.3
supplies the image lower bound at level `ell = m-C`, the source gap between two
nested peripheral segments is uniformly bounded below by `eps / λ^C`. -/
theorem fact20_5_infPeripheral_nested_gap
    {lam eps image : ℝ} (hlam : 0 < lam)
    {ell C m : ℕ} (hm : m = ell + C)
    {K L : LinearSegment} (hlo : K.lo = L.lo) (hhi : K.hi ≤ L.hi)
    (hscale : image = lam ^ m * (rightGap K L hhi).uLength)
    (hcor : eps * lam ^ ell ≤ image) :
    eps / lam ^ C ≤ L.uLength - K.uLength := by
  have hgap : eps / lam ^ C ≤ (rightGap K L hhi).uLength :=
    fact20_5_uniform_gap_div hlam hm hscale hcor
  rw [rightGap_uLength_eq_length_sub hlo hhi] at hgap
  exact hgap

/-- **Fact 20.5, peripheral case (supremum orientation).** -/
theorem fact20_5_supPeripheral_nested_gap
    {lam eps image : ℝ} (hlam : 0 < lam)
    {ell C m : ℕ} (hm : m = ell + C)
    {K L : LinearSegment} (hhi : K.hi = L.hi) (hlo : L.lo ≤ K.lo)
    (hscale : image = lam ^ m * (leftGap K L hlo).uLength)
    (hcor : eps * lam ^ ell ≤ image) :
    eps / lam ^ C ≤ L.uLength - K.uLength := by
  have hgap : eps / lam ^ C ≤ (leftGap K L hlo).uLength :=
    fact20_5_uniform_gap_div hlam hm hscale hcor
  rw [leftGap_uLength_eq_length_sub hhi hlo] at hgap
  exact hgap

/-- Endpoint sup-distance for source segments.  On a fixed edge this is the
coordinate form of the Hausdorff convergence used in the proof of Fact 20.5. -/
noncomputable def endpointSupDistance (K L : LinearSegment) : ℝ :=
  max |K.lo - L.lo| |K.hi - L.hi|

@[simp] theorem endpointSupDistance_nonneg (K L : LinearSegment) :
    0 ≤ endpointSupDistance K L := by
  unfold endpointSupDistance
  exact le_trans (abs_nonneg _) (le_max_left _ _)

/-- The endpoint distance dominates displacement of the right endpoint. -/
theorem abs_hi_sub_le_endpointSupDistance (K L : LinearSegment) :
    |K.hi - L.hi| ≤ endpointSupDistance K L := by
  exact le_max_right _ _

/-- The endpoint distance dominates displacement of the left endpoint. -/
theorem abs_lo_sub_le_endpointSupDistance (K L : LinearSegment) :
    |K.lo - L.lo| ≤ endpointSupDistance K L := by
  exact le_max_left _ _

/-- A uniform right-gap lower bound gives the corresponding endpoint separation.
This is the static contradiction used when the peripheral pairs converge in the
Hausdorff metric. -/
theorem endpointSupDistance_ge_of_same_inf_length_gap
    {K L : LinearSegment} (hlo : K.lo = L.lo) {delta : ℝ}
    (hgap : delta ≤ L.uLength - K.uLength) :
    delta ≤ endpointSupDistance K L := by
  have hlen : L.uLength - K.uLength = L.hi - K.hi := by
    simp only [LinearSegment.uLength]
    rw [← hlo]
    ring
  have habs : L.hi - K.hi ≤ |K.hi - L.hi| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  exact le_trans (by simpa [hlen] using hgap)
    (le_trans habs (abs_hi_sub_le_endpointSupDistance K L))

/-- Supremum-endpoint counterpart. -/
theorem endpointSupDistance_ge_of_same_sup_length_gap
    {K L : LinearSegment} (hhi : K.hi = L.hi) {delta : ℝ}
    (hgap : delta ≤ L.uLength - K.uLength) :
    delta ≤ endpointSupDistance K L := by
  have hlen : L.uLength - K.uLength = K.lo - L.lo := by
    simp only [LinearSegment.uLength]
    rw [← hhi]
    ring
  have habs : K.lo - L.lo ≤ |K.lo - L.lo| := le_abs_self _
  exact le_trans (by simpa [hlen] using hgap)
    (le_trans habs (abs_lo_sub_le_endpointSupDistance K L))

/-- Fact 20.5's peripheral subsequence therefore has a fixed positive endpoint
separation once the Corollary 20.3 estimate has been applied. -/
theorem fact20_5_infPeripheral_endpoint_separation
    {lam eps image : ℝ} (hlam : 0 < lam)
    {ell C m : ℕ} (hm : m = ell + C)
    {K L : LinearSegment} (hlo : K.lo = L.lo) (hhi : K.hi ≤ L.hi)
    (hscale : image = lam ^ m * (rightGap K L hhi).uLength)
    (hcor : eps * lam ^ ell ≤ image) :
    eps / lam ^ C ≤ endpointSupDistance K L := by
  apply endpointSupDistance_ge_of_same_inf_length_gap hlo
  exact fact20_5_infPeripheral_nested_gap hlam hm hlo hhi hscale hcor

/-- Same conclusion for the opposite endpoint orientation. -/
theorem fact20_5_supPeripheral_endpoint_separation
    {lam eps image : ℝ} (hlam : 0 < lam)
    {ell C m : ℕ} (hm : m = ell + C)
    {K L : LinearSegment} (hhi : K.hi = L.hi) (hlo : L.lo ≤ K.lo)
    (hscale : image = lam ^ m * (leftGap K L hlo).uLength)
    (hcor : eps * lam ^ ell ≤ image) :
    eps / lam ^ C ≤ endpointSupDistance K L := by
  apply endpointSupDistance_ge_of_same_sup_length_gap hhi
  exact fact20_5_supPeripheral_nested_gap hlam hm hhi hlo hscale hcor


/-- Once the concrete ambiguity relation has the compactness and uniform
separation proved in Fact 20.5, the already-formalized monotone-exhaustion
argument gives Barge--Kwapisz Theorem 20.1 with no further topology. -/
theorem recognizableLevel_of_compact_uniform_ambiguity
    {X W : Type*} [PseudoMetricSpace W] [DecidableEq W]
    {f : X → X} (R : Set W) (Rm : ℕ → Finset W) {delta : ℝ}
    (hcompact : IsCompact R)
    (hdelta : 0 < delta)
    (hsep : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → delta ≤ dist x y)
    (hmono : Monotone Rm)
    (hsub : ∀ m, ↑(Rm m) ⊆ R)
    (hexhaust : ∀ w ∈ R, ∃ m, w ∈ Rm m)
    (hstable : ∀ m, Rm (m + 1) = Rm m → RecognizableAtLevel f m) :
    ∃ M, RecognizableAtLevel f M := by
  have hfinite : R.Finite :=
    fact20_5_finite_of_compact_uniform_separation hcompact hdelta hsep
  let RF : Finset W := hfinite.toFinset
  have hsub' : ∀ m, Rm m ⊆ RF := by
    intro m w hw
    have hwR : w ∈ R := hsub m hw
    simpa [RF] using hfinite.mem_toFinset.mpr hwR
  have hexhaust' : ∀ w ∈ RF, ∃ m, w ∈ Rm m := by
    intro w hw
    have hwR : w ∈ R := hfinite.mem_toFinset.mp (by simpa [RF] using hw)
    exact hexhaust w hwR
  exact recognizableLevel_of_finite_ambiguity_stabilization
    RF Rm hmono hsub' hexhaust' hstable

/-- The same source chain continued through Appendix §21: compact
no-accumulation of the ambiguity relation implies that coordinate zero
determines the entire inverse-limit history. -/
theorem naturalExtension_coord_zero_injective_of_compact_uniform_ambiguity
    {X W : Type*} [PseudoMetricSpace W] [DecidableEq W]
    {f : X → X} (R : Set W) (Rm : ℕ → Finset W) {delta : ℝ}
    (hcompact : IsCompact R)
    (hdelta : 0 < delta)
    (hsep : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → delta ≤ dist x y)
    (hmono : Monotone Rm)
    (hsub : ∀ m, ↑(Rm m) ⊆ R)
    (hexhaust : ∀ w ∈ R, ∃ m, w ∈ Rm m)
    (hstable : ∀ m, Rm (m + 1) = Rm m → RecognizableAtLevel f m) :
    Function.Injective (fun x : Foundations.NaturalExtension f => x.coord 0) := by
  rcases recognizableLevel_of_compact_uniform_ambiguity
      R Rm hcompact hdelta hsep hmono hsub hexhaust hstable with ⟨M, hM⟩
  exact naturalExtension_coord_zero_injective_of_recognizableAtLevel hM

end Recognizability

end Foundations
