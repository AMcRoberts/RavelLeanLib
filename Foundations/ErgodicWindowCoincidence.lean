import Mathlib

/-!
# Ergodic finite-window coincidence counting kernel

The Barge–Kwapisz–Minervino–Thuswaldner §4.2–4.5 finite-window counting
mechanism, stated abstractly over an arbitrary measurable dynamical system
`(Y, T, μ)` and a coding map `h : X → Y`: `FiniteWindowSystem`,
`FiberCardLE`/`WindowCardLE`, the fibre-cardinality/window-cardinality
equivalence, `ExactFiniteFiber`, and the ergodic intersection kernel
(`invariant_compl_measure_zero_of_ergodic`,
`exists_mem_all_of_ergodic_window_loci`) proving that an ergodic system's
window-cardinality-compression loci force a coincidence-rank bound almost
everywhere.

This is a companion to `Foundations.Ergodic`: general ergodic-theory
machinery, not specific to any one substitution or Rauzy fractal.

Promoted from the former `BargeKwapiszGeometricTheory` scratch workbench
(namespace `CoincidenceTheorem`).  The obsolete scratch path is provenance only.
The finite-window contradiction formalizes the Barge--Kwapisz coincidence-rank
argument abstractly; the geometric hypotheses that connect these loci to Rauzy tiles
belong to the surrounding geometric development, rather than to this generic kernel.
The natural-extension window layer now lives in `Foundations.NaturalExtensionDynamics`.
-/

namespace Foundations

def PairwiseNoncoincident {X : Type*} (R : X → X → Prop)
    (s : Finset X) : Prop :=
  (↑s : Set X).Pairwise (fun x y => ¬ R x y)

theorem PairwiseNoncoincident.mono
    {X : Type*} [DecidableEq X] {R : X → X → Prop}
    {s t : Finset X} (hs : PairwiseNoncoincident R s) (hts : t ⊆ s) :
    PairwiseNoncoincident R t := by
  intro x hx y hy hxy
  exact hs (hts hx) (hts hy) hxy

/-- The finite fiber of a map on a finite state space. -/
def finiteFiber {X Y : Type*} [Fintype X] [DecidableEq X]
    [DecidableEq Y] (h : X → Y) (y : Y) : Finset X :=
  Finset.univ.filter (fun x => h x = y)

@[simp] theorem mem_finiteFiber
    {X Y : Type*} [Fintype X] [DecidableEq X] [DecidableEq Y]
    (h : X → Y) (y : Y) (x : X) :
    x ∈ finiteFiber h y ↔ h x = y := by
  simp [finiteFiber]

theorem noncoincident_family_card_le_fiber
    {X Y : Type*} [Fintype X] [DecidableEq X] [DecidableEq Y]
    (h : X → Y) (y : Y) {s : Finset X}
    (hs : ∀ x ∈ s, h x = y) :
    s.card ≤ (finiteFiber h y).card := by
  exact Finset.card_le_card (by
    intro x hx
    simp [finiteFiber, hs x hx])

namespace CoincidenceTheorem

universe u v w

/-- A family of finite observations which can simultaneously separate every
finite family of points.  No topology or dynamics is built into this object;
those enter only when the BBK window loci are shown open and invariant. -/
structure FiniteWindowSystem (X : Type u) where
  Window : ℕ → Type v
  observe : (N : ℕ) → X → Window N
  separatesFinite :
    ∀ s : Finset X, ∃ N : ℕ,
      Set.InjOn (observe N) (↑s : Set X)

/-- `FiberCardLE h y c` means that the fibre over `y` contains no finite
subfamily of cardinality larger than `c`.  This formulation avoids assuming
in advance that the fibre is finite; when it is finite it is exactly the usual
cardinality inequality. -/
def FiberCardLE {X : Type u} {Y : Type v}
    (h : X → Y) (y : Y) (c : ℕ) : Prop :=
  ∀ s : Finset X, (↑s : Set X) ⊆ h ⁻¹' {y} → s.card ≤ c

/-- A finite-window version of the same cardinality bound.  Only subfamilies
which the depth-`N` observation sees injectively are counted. -/
def WindowCardLE {X : Type u} {Y : Type v}
    (W : FiniteWindowSystem X) (h : X → Y)
    (N c : ℕ) (y : Y) : Prop :=
  ∀ s : Finset X, (↑s : Set X) ⊆ h ⁻¹' {y} →
    Set.InjOn (W.observe N) (↑s : Set X) → s.card ≤ c

/-- The easy half of the finite-window comparison. -/
theorem windowCardLE_of_fiberCardLE
    {X : Type u} {Y : Type v}
    (W : FiniteWindowSystem X) {h : X → Y} {y : Y} {c N : ℕ}
    (hc : FiberCardLE h y c) :
    WindowCardLE W h N c y := by
  intro s hs _
  exact hc s hs

/-- **Finite windows detect genuine finite fibre cardinality.**

This is the representation-free counting kernel of BBK (4.4): once finite
windows separate every finite family, being bounded by `c` in every finite
window is equivalent to being genuinely bounded by `c` in the fibre. -/
theorem fiberCardLE_iff_all_windowCardLE
    {X : Type u} {Y : Type v}
    (W : FiniteWindowSystem X) {h : X → Y} {y : Y} {c : ℕ} :
    FiberCardLE h y c ↔ ∀ N : ℕ, WindowCardLE W h N c y := by
  constructor
  · intro hc N
    exact windowCardLE_of_fiberCardLE W hc
  · intro hwin s hs
    obtain ⟨N, hsep⟩ := W.separatesFinite s
    exact hwin N s hs hsep

/-- A proof-relevant finite fibre.  The displayed `points` are exactly all
preimages of `y`, not merely a finite subfamily. -/
structure ExactFiniteFiber {X : Type u} {Y : Type v}
    (h : X → Y) (y : Y) where
  points : Finset X
  exact : ∀ x : X, x ∈ points ↔ h x = y

namespace ExactFiniteFiber

/-- Every finite subset of an exact fibre is contained in its displayed point
set. -/
theorem subset_points
    {X : Type u} {Y : Type v} {h : X → Y} {y : Y}
    (F : ExactFiniteFiber h y) {s : Finset X}
    (hs : (↑s : Set X) ⊆ h ⁻¹' {y}) :
    s ⊆ F.points := by
  intro x hx
  apply (F.exact x).2
  have hxy : h x ∈ ({y} : Set Y) := hs hx
  simpa using hxy

/-- An exact fibre with `c` displayed points really satisfies the global
`≤ c` finite-cardinality bound. -/
theorem fiberCardLE
    {X : Type u} {Y : Type v} {h : X → Y} {y : Y}
    (F : ExactFiniteFiber h y) :
    FiberCardLE h y F.points.card := by
  intro s hs
  exact Finset.card_le_card (F.subset_points hs)

/-- If two distinct points in an exact `c`-fibre collide in one finite
observation, any subfamily which that observation sees injectively has at most
`c-1` elements.  This is the finite counting move used in BBK (4.5). -/
theorem windowCardLE_pred_of_collision
    {X : Type u} {Y : Type v}
    (W : FiniteWindowSystem X) {h : X → Y} {y : Y}
    (F : ExactFiniteFiber h y)
    {N : ℕ} {x z : X}
    (hx : x ∈ F.points) (hz : z ∈ F.points)
    (hxz : x ≠ z)
    (hobs : W.observe N x = W.observe N z) :
    WindowCardLE W h N (F.points.card - 1) y := by
  classical
  intro s hs hsep
  have hsub : s ⊆ F.points := F.subset_points hs
  by_cases hxs : x ∈ s
  · have hzs : z ∉ s := by
      intro hzs
      exact hxz (hsep hxs hzs hobs)
    have hsubErase : s ⊆ F.points.erase z := by
      intro a ha
      have haF : a ∈ F.points := hsub ha
      have haz : a ≠ z := by
        intro haz
        subst a
        exact hzs ha
      exact Finset.mem_erase.mpr ⟨haz, haF⟩
    calc
      s.card ≤ (F.points.erase z).card := Finset.card_le_card hsubErase
      _ = F.points.card - 1 := Finset.card_erase_of_mem hz
  · have hsubErase : s ⊆ F.points.erase x := by
      intro a ha
      have haF : a ∈ F.points := hsub ha
      have hax : a ≠ x := by
        intro hax
        subst a
        exact hxs ha
      exact Finset.mem_erase.mpr ⟨hax, haF⟩
    calc
      s.card ≤ (F.points.erase x).card := Finset.card_le_card hsubErase
      _ = F.points.card - 1 := Finset.card_erase_of_mem hx

end ExactFiniteFiber

/-- A lower bound on fibre cardinality, again stated by an explicit finite
witness so it remains meaningful without any prior finiteness theorem. -/
def FiberCardGE {X : Type u} {Y : Type v}
    (h : X → Y) (y : Y) (c : ℕ) : Prop :=
  ∃ s : Finset X, s.card = c ∧ (↑s : Set X) ⊆ h ⁻¹' {y}

/-- A fibre containing `c>0` displayed points cannot at the same time satisfy
the bound `≤ c-1`. -/
theorem not_fiberCardLE_pred_of_fiberCardGE
    {X : Type u} {Y : Type v} {h : X → Y} {y : Y} {c : ℕ}
    (hcpos : 0 < c) (hge : FiberCardGE h y c) :
    ¬ FiberCardLE h y (c - 1) := by
  rintro hle
  obtain ⟨s, hcard, hs⟩ := hge
  have hle' : s.card ≤ c - 1 := hle s hs
  rw [hcard] at hle'
  omega

/-- If every fibre has at least `c` points, no target can satisfy all of the
`c-1` finite-window bounds.  This is the final purely combinatorial
contradiction used after the ergodic/window argument has produced such a
target. -/
theorem no_all_pred_windows_of_global_lower_bound
    {X : Type u} {Y : Type v}
    (W : FiniteWindowSystem X) {h : X → Y} {c : ℕ}
    (hcpos : 0 < c)
    (hlower : ∀ y : Y, FiberCardGE h y c) :
    ¬ ∃ y : Y, ∀ N : ℕ, WindowCardLE W h N (c - 1) y := by
  rintro ⟨y, hy⟩
  have hle : FiberCardLE h y (c - 1) :=
    (fiberCardLE_iff_all_windowCardLE W).2 hy
  exact not_fiberCardLE_pred_of_fiberCardGE hcpos (hlower y) hle

end CoincidenceTheorem

namespace CoincidenceTheorem

open MeasureTheory

/-- A measurable invariant set of nonzero measure is conull in an ergodic
system. -/
theorem invariant_compl_measure_zero_of_ergodic
    {Y : Type*} [MeasurableSpace Y]
    {T : Y → Y} {μ : Measure Y} (herg : Ergodic T μ)
    {U : Set Y} (hUmeas : MeasurableSet U)
    (hUinv : T ⁻¹' U = U) (hUpos : μ U ≠ 0) :
    μ Uᶜ = 0 := by
  have hzero : μ U = 0 ∨ μ Uᶜ = 0 :=
    herg.toPreErgodic.measure_self_or_compl_eq_zero hUmeas hUinv
  exact hzero.resolve_left hUpos

/-- Countably many sets with null complements have a common point as soon as
the ambient measure is nontrivial.  No measurability hypothesis is needed at
this final step. -/
theorem exists_mem_all_of_compl_measure_zero
    {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (hμ : μ Set.univ ≠ 0)
    (U : ℕ → Set Y) (hnull : ∀ N : ℕ, μ (U N)ᶜ = 0) :
    ∃ y : Y, ∀ N : ℕ, y ∈ U N := by
  by_contra hcommon
  push Not at hcommon
  have hcover : (⋃ N : ℕ, (U N)ᶜ) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_univ, iff_true]
    exact hcommon y
  have hzero : μ (⋃ N : ℕ, (U N)ᶜ) = 0 :=
    measure_iUnion_null hnull
  rw [hcover] at hzero
  exact hμ hzero

/-- The exact ergodic/Baire-style kernel consumed by the BBK minimal-fibre
argument: depthwise positive measurable invariant loci have a simultaneous
point. -/
theorem exists_mem_all_of_ergodic_window_loci
    {Y : Type*} [MeasurableSpace Y]
    {T : Y → Y} {μ : Measure Y} (herg : Ergodic T μ)
    (hμ : μ Set.univ ≠ 0)
    (U : ℕ → Set Y)
    (hmeas : ∀ N : ℕ, MeasurableSet (U N))
    (hinv : ∀ N : ℕ, T ⁻¹' (U N) = U N)
    (hpos : ∀ N : ℕ, μ (U N) ≠ 0) :
    ∃ y : Y, ∀ N : ℕ, y ∈ U N := by
  apply exists_mem_all_of_compl_measure_zero μ hμ U
  intro N
  exact invariant_compl_measure_zero_of_ergodic herg
    (hmeas N) (hinv N) (hpos N)

/-- If the depth-`N` loci are exactly the targets satisfying a `c-1`
finite-window bound, then positive invariant loci contradict a global lower
fibre-cardinality bound `c`.  This packages the logical end of the Coincidence
Theorem while leaving construction of those loci to the geometry. -/
theorem no_positive_invariant_pred_window_loci
    {X : Type*} {Y : Type*} [MeasurableSpace Y]
    (W : FiniteWindowSystem X)
    {h : X → Y} {T : Y → Y} {μ : Measure Y}
    (herg : Ergodic T μ) (hμ : μ Set.univ ≠ 0)
    {c : ℕ} (hcpos : 0 < c)
    (hlower : ∀ y : Y, FiberCardGE h y c)
    (U : ℕ → Set Y)
    (hU : ∀ N y, y ∈ U N ↔ WindowCardLE W h N (c - 1) y)
    (hmeas : ∀ N : ℕ, MeasurableSet (U N))
    (hinv : ∀ N : ℕ, T ⁻¹' (U N) = U N)
    (hpos : ∀ N : ℕ, μ (U N) ≠ 0) : False := by
  obtain ⟨y, hy⟩ := exists_mem_all_of_ergodic_window_loci
    herg hμ U hmeas hinv hpos
  apply no_all_pred_windows_of_global_lower_bound W hcpos hlower
  exact ⟨y, fun N => (hU N y).1 (hy N)⟩

end CoincidenceTheorem

namespace CoincidenceTheorem

/-- A single finite-valued observation which is injective on every fibre gives
a uniform finite-to-one bound.  This is the abstract counting content of the
bounded central-substrand catalogue at the end of BBK Theorem 4.2. -/
theorem fiberCardLE_of_finite_observation
    {X Y W : Type*} [Fintype W]
    (h : X → Y) (obs : X → W)
    (hinj : ∀ y : Y, Set.InjOn obs (h ⁻¹' {y})) :
    ∀ y : Y, FiberCardLE h y (Fintype.card W) := by
  classical
  intro y s hs
  have hinjS : Set.InjOn obs (↑s : Set X) :=
    (hinj y).mono hs
  have hcard : (s.image obs).card = s.card :=
    Finset.card_image_iff.mpr hinjS
  calc
    s.card = (s.image obs).card := hcard.symm
    _ ≤ (Finset.univ : Finset W).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card W := Finset.card_univ

/-- A relation cannot occur between two distinct points of a minimal exact
`c`-fibre if such an occurrence can be transported to one target satisfying
all depthwise `c-1` window bounds.  This is the logical form of the final
contradiction in the Coincidence Theorem; the relation will later be geometric
coincidence. -/
theorem no_relation_in_minimal_fiber_of_all_window_compression
    {X : Type*} {Y : Type*}
    (W : FiniteWindowSystem X) {h : X → Y} {y : Y}
    (F : ExactFiniteFiber h y)
    (hpos : 0 < F.points.card)
    (hlower : ∀ q : Y, FiberCardGE h q F.points.card)
    (R : X → X → Prop)
    (hcompress :
      ∀ {x z : X}, x ∈ F.points → z ∈ F.points → x ≠ z → R x z →
        ∃ q : Y, ∀ N : ℕ,
          WindowCardLE W h N (F.points.card - 1) q) :
    ∀ {x z : X}, x ∈ F.points → z ∈ F.points → x ≠ z → ¬ R x z := by
  intro x z hx hz hxz hR
  obtain ⟨q, hq⟩ := hcompress hx hz hxz hR
  exact no_all_pred_windows_of_global_lower_bound W hpos hlower ⟨q, hq⟩

/-- Ergodic depthwise compression loci imply the previous all-window
compression hypothesis.  Keeping this as a separate theorem makes the exact
geometric obligation visible: for every depth, coincidence must produce a
positive measurable invariant locus on which one window collision has already
reduced the visible cardinality. -/
theorem no_relation_in_minimal_fiber_of_ergodic_compression_loci
    {X : Type*} {Y : Type*} [MeasurableSpace Y]
    (W : FiniteWindowSystem X)
    {h : X → Y} {T : Y → Y} {μ : MeasureTheory.Measure Y}
    (herg : Ergodic T μ) (hμ : μ Set.univ ≠ 0)
    {y : Y} (F : ExactFiniteFiber h y)
    (hpos : 0 < F.points.card)
    (hlower : ∀ q : Y, FiberCardGE h q F.points.card)
    (R : X → X → Prop)
    (locus : X → X → ℕ → Set Y)
    (hlocus : ∀ {x z : X}, x ∈ F.points → z ∈ F.points → x ≠ z → R x z →
      ∀ N : ℕ,
        MeasurableSet (locus x z N) ∧
        T ⁻¹' (locus x z N) = locus x z N ∧
        μ (locus x z N) ≠ 0 ∧
        ∀ q ∈ locus x z N,
          WindowCardLE W h N (F.points.card - 1) q) :
    ∀ {x z : X}, x ∈ F.points → z ∈ F.points → x ≠ z → ¬ R x z := by
  apply no_relation_in_minimal_fiber_of_all_window_compression W F hpos hlower R
  intro x z hx hz hxz hR
  let U : ℕ → Set Y := fun N => locus x z N
  have hmeas : ∀ N, MeasurableSet (U N) :=
    fun N => (hlocus hx hz hxz hR N).1
  have hinv : ∀ N, T ⁻¹' (U N) = U N :=
    fun N => (hlocus hx hz hxz hR N).2.1
  have hpositive : ∀ N, μ (U N) ≠ 0 :=
    fun N => (hlocus hx hz hxz hR N).2.2.1
  obtain ⟨q, hq⟩ := exists_mem_all_of_ergodic_window_loci
    herg hμ U hmeas hinv hpositive
  refine ⟨q, fun N => ?_⟩
  exact (hlocus hx hz hxz hR N).2.2.2 q (hq N)

end CoincidenceTheorem

namespace CoincidenceTheorem

/-- A proof-relevant statement that the coincidence rank over one target is at
least `c`: it exhibits `c` points in one fibre which are pairwise
noncoincident. -/
def CoincidenceRankGE {X Y : Type*}
    (R : X → X → Prop) (h : X → Y) (y : Y) (c : ℕ) : Prop :=
  ∃ s : Finset X,
    s.card = c ∧
    (↑s : Set X) ⊆ h ⁻¹' {y} ∧
    PairwiseNoncoincident R s

/-- An exact fibre which is pairwise noncoincident witnesses coincidence rank
at least its own cardinality. -/
theorem ExactFiniteFiber.coincidenceRankGE
    {X Y : Type*} {h : X → Y} {y : Y}
    (F : ExactFiniteFiber h y) (R : X → X → Prop)
    (hnon : ∀ {x z : X}, x ∈ F.points → z ∈ F.points → x ≠ z → ¬ R x z) :
    CoincidenceRankGE R h y F.points.card := by
  refine ⟨F.points, rfl, ?_, ?_⟩
  · intro x hx
    have hxy : h x = y := (F.exact x).1 hx
    simpa [hxy]
  · intro x hx z hz hxz
    exact hnon hx hz hxz

/-- The BBK minimal-fibre contradiction therefore supplies the first
coincidence-rank inequality constructively: a minimal exact fibre is itself a
pairwise-noncoincident family. -/
theorem minimal_fiber_coincidenceRankGE_of_all_window_compression
    {X Y : Type*}
    (W : FiniteWindowSystem X) {h : X → Y} {y : Y}
    (F : ExactFiniteFiber h y)
    (hpos : 0 < F.points.card)
    (hlower : ∀ q : Y, FiberCardGE h q F.points.card)
    (R : X → X → Prop)
    (hcompress :
      ∀ {x z : X}, x ∈ F.points → z ∈ F.points → x ≠ z → R x z →
        ∃ q : Y, ∀ N : ℕ,
          WindowCardLE W h N (F.points.card - 1) q) :
    CoincidenceRankGE R h y F.points.card := by
  apply F.coincidenceRankGE R
  exact no_relation_in_minimal_fiber_of_all_window_compression
    W F hpos hlower R hcompress

/-- Ergodic depthwise coincidence-compression loci give the same explicit
coincidence-rank witness. -/
theorem minimal_fiber_coincidenceRankGE_of_ergodic_compression_loci
    {X : Type*} {Y : Type*} [MeasurableSpace Y]
    (W : FiniteWindowSystem X)
    {h : X → Y} {T : Y → Y} {μ : MeasureTheory.Measure Y}
    (herg : Ergodic T μ) (hμ : μ Set.univ ≠ 0)
    {y : Y} (F : ExactFiniteFiber h y)
    (hpos : 0 < F.points.card)
    (hlower : ∀ q : Y, FiberCardGE h q F.points.card)
    (R : X → X → Prop)
    (locus : X → X → ℕ → Set Y)
    (hlocus : ∀ {x z : X}, x ∈ F.points → z ∈ F.points → x ≠ z → R x z →
      ∀ N : ℕ,
        MeasurableSet (locus x z N) ∧
        T ⁻¹' (locus x z N) = locus x z N ∧
        μ (locus x z N) ≠ 0 ∧
        ∀ q ∈ locus x z N,
          WindowCardLE W h N (F.points.card - 1) q) :
    CoincidenceRankGE R h y F.points.card := by
  apply F.coincidenceRankGE R
  exact no_relation_in_minimal_fiber_of_ergodic_compression_loci
    W herg hμ F hpos hlower R locus hlocus

end CoincidenceTheorem

end Foundations
