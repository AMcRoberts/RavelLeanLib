import Mathlib
import Foundations.PrimeIdealLattices
import Foundations.FiniteAdelicCarrier.ExecutableRuntime
import Foundations.FiniteAdelicCarrier.ExecutableCompletionTowers
import Foundations.Substitutions.Dynamics.ExactQCarrier
import Foundations.Substitutions.Geometry.ProperExactQRealization
import Foundations.Spectral.PerronData
import Foundations.Spectral.PerronCoordinate
import Foundations.Spectral.QNativeLocalFieldRealization
import Foundations.RauzySubstitutionCombinatorics
import Foundations.WordSubstitution

open Foundations
open Foundations.Spectral
open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.Substitutions.Dynamics.ExactQCarrier
open Foundations.Substitutions.Geometry
open Foundations.FiniteAdelicCarrier.Executable
open scoped BigOperators Matrix Topology


/-! ### Canonical Q-native MT product realization

The abstract proper-realization theorem above is useful internally, but the
construction-facing MT object must not be an arbitrary proper space.  Its
ambient space is the product of the stable Archimedean factor and the selected
non-Archimedean local-field factor, and both factors realize the same exact
`Q(b)` strand state.  The structures below encode precisely those two pieces
and derive the `ProperExactQAffineRealization`; the latter is no longer meant
to be supplied independently by the final BK--MT certificate. -/

namespace Foundations.Substitutions.Geometry

/-!
## Source map

The product realization follows the Barge--Kwapisz stable-coordinate picture and the
non-unit adelic Rauzy-fractal extension developed by Minervino--Thuswaldner (building on
Arnoux--Ito and related geometric-representation work): one exact rational/integral state
is viewed simultaneously in the contracting real factor and the selected finite-place
completion.  Here “MT” denotes that Minervino--Thuswaldner representation.  The
finite-place observations are auxiliary coordinates, not a second constructor state.
-/

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics.ExactQCarrier
variable {B : Type*} [Fintype B] [DecidableEq B]
open scoped Topology

/-- Optional compatibility between a genuine local-field realization and the
integral prime-power observation tower.  This is deliberately separate from
`QNativeLocalFieldRealization`: the MT representation lives in the local
field, while the inverse-limit tower observes its integral locus. -/
structure QNativeLocalObservationCompatibility
    (F : DisplayedFiniteAdelicCompletionFamily)
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (K : QNativeLocalFieldRealization F L) where
  integral : Set L
  integral_closed : IsClosed integral
  point_integral : ∀ x, K.point x ∈ integral
  affine_integral : ∀ digit z, z ∈ integral → K.affineHomeomorph digit z ∈ integral
  finiteObservation : {z : L // z ∈ integral} → F.LocalPoint
  finiteObservation_pointOfVector : ∀ x,
    finiteObservation ⟨K.point x, point_integral x⟩ = F.pointOfVector x
  finiteObservation_affine : ∀ (hF : F.Valid) digit
      (z : {z : L // z ∈ integral}),
    finiteObservation
        ⟨K.affineHomeomorph digit z.1, affine_integral digit z.1 z.2⟩ =
      F.affinePoint hF digit (finiteObservation z)

end Foundations.Substitutions.Geometry

namespace Foundations.Spectral.QNativeLocalFieldRealization

open _root_.Foundations.WordSubstitution
variable {B : Type*} [Fintype B] [DecidableEq B]
variable {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]

/-- Exact-Q realization induced by a genuine local-field realization of the
power-basis carrier. -/
noncomputable def exactQRealization
    (F : DisplayedFiniteAdelicCompletionFamily)
    (K : QNativeLocalFieldRealization F L)
    {σ : Substitution B} (AT : AlphabetTable B) (weight : B → ZVector)
    (hweight : ExactWeightTransportValid F.ring σ weight) :
    ExactQAffineRealization σ L where
  point x := K.point (latticePowerBasisVector F.ring.rank AT weight x)
  affine e z := K.affineHomeomorph (e.powerBasisDigit F.ring.rank weight) z
  step e x := by
    rw [latticePowerBasisVector_mtExactStep F.ring AT σ weight hweight e x]
    symm
    exact K.affine_pointOfVector
      (e.powerBasisDigit F.ring.rank weight)
      (latticePowerBasisVector F.ring.rank AT weight x)

end Foundations.Spectral.QNativeLocalFieldRealization

namespace Foundations.Substitutions.Geometry

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics.ExactQCarrier
variable {B : Type*} [Fintype B] [DecidableEq B]

/-- The Archimedean part of the MT representation, equipped with the genuine
homeomorphic affine action induced by the incidence map.  This isolates the
non-singularity requirement where it belongs instead of hiding it inside an
arbitrary product-space certificate. -/
structure QNativeStableRealization
    {σ : Substitution B} (P : PerronData σ) where
  affineHomeomorph : PrefixSuffixStep B → (B → ℝ) ≃ₜ (B → ℝ)
  affineHomeomorph_apply : ∀ e z,
    affineHomeomorph e z =
      stablePrefixVector P e.pre + incidenceApplyReal σ z

/-- Full MT representation data assembled from the two mathematically correct
factors.  Boundedness is stated only for the resulting exact Q-image.  Prime-
power observations are a separate optional compatibility because they are
naturally defined only on the integral locus of the local factor. -/
structure QNativeMTRepresentation
    (F : DisplayedFiniteAdelicCompletionFamily)
    {σ : Substitution B} (P : PerronData σ)
    (AT : AlphabetTable B) (weight : B → ZVector)
    (hweight : ExactWeightTransportValid F.ring σ weight)
    (L : Type*) [PseudoMetricSpace L] [T2Space L] [ProperSpace L] where
  stable : QNativeStableRealization P
  localField : QNativeLocalFieldRealization F L
  qImage_bounded : ∀ b : B,
    Bornology.IsBounded
      (((stableExactQRealization P).prod
        (localField.exactQRealization F AT weight hweight)).qImage b)

namespace QNativeMTRepresentation

variable {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]

/-- The exact semantic point is the pair of stable-real and local-field
realizations of one and the same strand-lattice state. -/
noncomputable def exact
    (F : DisplayedFiniteAdelicCompletionFamily)
    {σ : Substitution B} (P : PerronData σ)
    (AT : AlphabetTable B) (weight : B → ZVector)
    (hweight : ExactWeightTransportValid F.ring σ weight)
    (R : QNativeMTRepresentation F P AT weight hweight L) :
    ExactQAffineRealization σ ((B → ℝ) × L) :=
  (stableExactQRealization P).prod
    (R.localField.exactQRealization F AT weight hweight)

/-- The product affine branch is a homeomorphism because each mathematically
correct MT factor has a homeomorphic branch action. -/
noncomputable def affineHomeomorph
    (F : DisplayedFiniteAdelicCompletionFamily)
    {σ : Substitution B} (P : PerronData σ)
    (AT : AlphabetTable B) (weight : B → ZVector)
    (hweight : ExactWeightTransportValid F.ring σ weight)
    (R : QNativeMTRepresentation F P AT weight hweight L)
    (e : PrefixSuffixStep B) : ((B → ℝ) × L) ≃ₜ ((B → ℝ) × L) :=
  Homeomorph.prodCongr (R.stable.affineHomeomorph e)
    (R.localField.affineHomeomorph (e.powerBasisDigit F.ring.rank weight))

@[simp] theorem affineHomeomorph_apply
    (F : DisplayedFiniteAdelicCompletionFamily)
    {σ : Substitution B} (P : PerronData σ)
    (AT : AlphabetTable B) (weight : B → ZVector)
    (hweight : ExactWeightTransportValid F.ring σ weight)
    (R : QNativeMTRepresentation F P AT weight hweight L)
    (e : PrefixSuffixStep B) (z : (B → ℝ) × L) :
    R.affineHomeomorph F P AT weight hweight e z =
      (R.exact F P AT weight hweight).affine e z := by
  apply Prod.ext
  · exact R.stable.affineHomeomorph_apply e z.1
  · rfl


/-- Canonical proper Q-native MT realization derived from the stable and local
factors.  No arbitrary semantic carrier appears here. -/
noncomputable def proper
    (F : DisplayedFiniteAdelicCompletionFamily)
    {σ : Substitution B} (P : PerronData σ)
    (AT : AlphabetTable B) (weight : B → ZVector)
    (hweight : ExactWeightTransportValid F.ring σ weight)
    (R : QNativeMTRepresentation F P AT weight hweight L) :
    ProperExactQAffineRealization σ AT ((B → ℝ) × L) where
  exact := R.exact F P AT weight hweight
  affine_continuous e := by
    exact (R.affineHomeomorph F P AT weight hweight e).continuous.congr
      (fun z => R.affineHomeomorph_apply F P AT weight hweight e z)
  qImage_bounded := R.qImage_bounded

end QNativeMTRepresentation

namespace QNativeLocalObservationCompatibility

variable {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]

/-- Finite prime-power observations commute with every local-field MT branch
on the preserved integral locus. -/
theorem finiteObservation_branch
    {F : DisplayedFiniteAdelicCompletionFamily}
    {K : QNativeLocalFieldRealization F L}
    (O : QNativeLocalObservationCompatibility F K) (hF : F.Valid)
    (digit : ZVector) (z : {z : L // z ∈ O.integral}) :
    O.finiteObservation
        ⟨K.affineHomeomorph digit z.1, O.affine_integral digit z.1 z.2⟩ =
      F.affinePoint hF digit (O.finiteObservation z) :=
  O.finiteObservation_affine hF digit z

/-- Closed locus of MT points whose finite-place component is integral. -/
def integralLocus
    (F : DisplayedFiniteAdelicCompletionFamily)
    {σ : Substitution B} (P : PerronData σ)
    (AT : AlphabetTable B) (weight : B → ZVector)
    (hweight : ExactWeightTransportValid F.ring σ weight)
    (R : QNativeMTRepresentation F P AT weight hweight L)
    (O : QNativeLocalObservationCompatibility F R.localField) :
    Set ((B → ℝ) × L) :=
  {z | z.2 ∈ O.integral}

/-- The integral locus is closed in the full MT product. -/
theorem integralLocus_isClosed
    (F : DisplayedFiniteAdelicCompletionFamily)
    {σ : Substitution B} (P : PerronData σ)
    (AT : AlphabetTable B) (weight : B → ZVector)
    (hweight : ExactWeightTransportValid F.ring σ weight)
    (R : QNativeMTRepresentation F P AT weight hweight L)
    (O : QNativeLocalObservationCompatibility F R.localField) :
    IsClosed (integralLocus F P AT weight hweight R O) := by
  exact O.integral_closed.preimage continuous_snd

/-- Every represented exact Q-state lies in the integral local locus. -/
theorem qImage_subset_integralLocus
    (F : DisplayedFiniteAdelicCompletionFamily)
    {σ : Substitution B} (P : PerronData σ)
    (AT : AlphabetTable B) (weight : B → ZVector)
    (hweight : ExactWeightTransportValid F.ring σ weight)
    (R : QNativeMTRepresentation F P AT weight hweight L)
    (O : QNativeLocalObservationCompatibility F R.localField)
    (b : B) :
    (R.exact F P AT weight hweight).qImage b ⊆
      integralLocus F P AT weight hweight R O := by
  rintro z ⟨x, _hx, rfl⟩
  exact O.point_integral
    (latticePowerBasisVector F.ring.rank AT weight x)

/-- Every completed Q-native MT subtile remains in the closed integral local
locus whenever an observation compatibility is supplied. -/
theorem subtile_subset_integralLocus
    (F : DisplayedFiniteAdelicCompletionFamily)
    {σ : Substitution B} (P : PerronData σ)
    (AT : AlphabetTable B) (weight : B → ZVector)
    (hweight : ExactWeightTransportValid F.ring σ weight)
    (R : QNativeMTRepresentation F P AT weight hweight L)
    (O : QNativeLocalObservationCompatibility F R.localField)
    (b : B) :
    (R.proper F P AT weight hweight).subtile b ⊆
      integralLocus F P AT weight hweight R O := by
  unfold ProperExactQAffineRealization.subtile
  exact closure_minimal
    (qImage_subset_integralLocus F P AT weight hweight R O b)
    (integralLocus_isClosed F P AT weight hweight R O)

/-- Exact Q-points lie in the integral local locus. -/
theorem local_exact_integral
    (F : DisplayedFiniteAdelicCompletionFamily)
    {σ : Substitution B} (P : PerronData σ)
    (AT : AlphabetTable B) (weight : B → ZVector)
    (hweight : ExactWeightTransportValid F.ring σ weight)
    (R : QNativeMTRepresentation F P AT weight hweight L)
    (O : QNativeLocalObservationCompatibility F R.localField)
    (x : StrandLattice B) :
    ((R.exact F P AT weight hweight).point x).2 ∈ O.integral := by
  exact O.point_integral
    (latticePowerBasisVector F.ring.rank AT weight x)

/-- Finite prime-power observations factor through the integral local component
of the canonical Q-native MT point. -/
theorem finiteObservation_exact
    (F : DisplayedFiniteAdelicCompletionFamily)
    {σ : Substitution B} (P : PerronData σ)
    (AT : AlphabetTable B) (weight : B → ZVector)
    (hweight : ExactWeightTransportValid F.ring σ weight)
    (R : QNativeMTRepresentation F P AT weight hweight L)
    (O : QNativeLocalObservationCompatibility F R.localField)
    (x : StrandLattice B) :
    O.finiteObservation
        ⟨((R.exact F P AT weight hweight).point x).2,
          local_exact_integral F P AT weight hweight R O x⟩ =
      F.pointOfVector
        (latticePowerBasisVector F.ring.rank AT weight x) := by
  exact O.finiteObservation_pointOfVector
    (latticePowerBasisVector F.ring.rank AT weight x)

end QNativeLocalObservationCompatibility

end Foundations.Substitutions.Geometry


/-! ### Concrete zero-left-extension criterion for `0 ↦ 001, 1 ↦ 00`

For the simplest non-unit example the zero-digit automaton has a distinguished
self-loop at `0`.  Consequently a nonempty finite prefix--suffix walk is
left-zero-extendable exactly when its first parent is `0`; the empty walk is
admissible exactly for label `0`.  This replaces the earlier fixed-point
position machinery by the exact MT `Q(b)` criterion itself.
-/

open Foundations.WordSubstitution

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- Power-basis realization of exact `Q(b)`.  This is a view of the exact
strand-lattice carrier, not its definition. -/
def exactQPowerBasis
    (R : ExactPowerBasisRing) (AT : AlphabetTable B)
    (σ : Substitution B) (weight : B → ZVector) (b : B) : Set ZVector :=
  latticePowerBasisVector R.rank AT weight '' exactQ σ b

/-- Finite simultaneous observation of one completed local point. -/
def _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedFiniteAdelicCompletionFamily.localPrefixData
    (F : DisplayedFiniteAdelicCompletionFamily) (z : F.LocalPoint) (N : ℕ) :
    List (List ZVector) :=
  (List.finRange F.places.length).map
    (fun i => (z i).prefixFrom 0 N)

@[simp] theorem _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedFiniteAdelicCompletionFamily.localPrefixData_pointOfVector
    (F : DisplayedFiniteAdelicCompletionFamily) (q : ZVector) (N : ℕ) :
    F.localPrefixData (F.pointOfVector q) N = F.vectorPrefixData q N := by
  rfl

/-- The selected finite-place MT piece is the profinite closure of the exact
`Q(b)` diagonal image.  One exact lattice point must realize every selected
local place simultaneously at the requested precision. -/
def _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedFiniteAdelicCompletionFamily.mtQLocalSubtile
    (F : DisplayedFiniteAdelicCompletionFamily)
    (AT : AlphabetTable B) (σ : Substitution B)
    (weight : B → ZVector) (b : B) : Set F.LocalPoint :=
  {z | ∀ N : ℕ, ∃ x : StrandLattice B,
      x ∈ exactQ σ b ∧
      F.localPrefixData z N =
        F.vectorPrefixData (latticePowerBasisVector F.ring.rank AT weight x) N}

/-- The single diagonal semantic realization of an exact constructor state in
the full non-unit MT representation: stable real coordinate together with all
selected completed finite places. -/
noncomputable def _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedFiniteAdelicCompletionFamily.mtQPoint
    {σ : Substitution B} (F : DisplayedFiniteAdelicCompletionFamily)
    (P : PerronData σ) (AT : AlphabetTable B) (weight : B → ZVector)
    (x : StrandLattice B) :
      Foundations.FiniteAdelicCarrier.Executable.DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint P F :=
  (stableLatticeRealization P x,
    F.pointOfVector (latticePowerBasisVector F.ring.rank AT weight x))

/-- Mixed Archimedean/ideal-adic closure used by the Q-native MT semantics.
The first coordinate is closed in the ordinary topology; the finite-place
coordinate is closed in the projective cylinder topology already represented
by `localPrefixData`.  One approximating point must satisfy both observations
simultaneously. -/
def _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedFiniteAdelicCompletionFamily.mtDiagonalClosure
    {σ : Substitution B} (F : DisplayedFiniteAdelicCompletionFamily)
    (P : PerronData σ) (S : Set (DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint P F)) :
    Set (DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint P F) :=
  {z | ∀ U : Set (B → ℝ), U ∈ 𝓝 z.1 → ∀ N : ℕ,
      ∃ y : DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint P F,
        y ∈ S ∧ y.1 ∈ U ∧ F.localPrefixData z.2 N = F.localPrefixData y.2 N}


/-- The mixed MT diagonal closure is extensive.  This is the first closure-law
needed to reason about completed Q-native branches without importing the unit
central-tile topology. -/
theorem _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedFiniteAdelicCompletionFamily.subset_mtDiagonalClosure
    {σ : Substitution B} (F : DisplayedFiniteAdelicCompletionFamily)
    (P : PerronData σ) (S : Set (DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint P F)) :
  S ⊆ F.mtDiagonalClosure P S := by
  intro z hz
  change ∀ U : Set (B → ℝ), U ∈ 𝓝 z.1 → ∀ N : ℕ,
    ∃ y : DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint P F,
      y ∈ S ∧ y.1 ∈ U ∧ F.localPrefixData z.2 N = F.localPrefixData y.2 N
  intro U hU N
  exact ⟨z, hz, mem_of_mem_nhds hU, rfl⟩

/-- The mixed MT diagonal closure is monotone. -/
theorem _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedFiniteAdelicCompletionFamily.mtDiagonalClosure_mono
    {σ : Substitution B} (F : DisplayedFiniteAdelicCompletionFamily)
    (P : PerronData σ) {S T : Set (DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint P F)}
    (hST : S ⊆ T) :
  F.mtDiagonalClosure P S ⊆ F.mtDiagonalClosure P T := by
  intro z hz
  change ∀ U : Set (B → ℝ), U ∈ 𝓝 z.1 → ∀ N : ℕ,
    ∃ y : DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint P F,
      y ∈ T ∧ y.1 ∈ U ∧ F.localPrefixData z.2 N = F.localPrefixData y.2 N
  intro U hU N
  rcases hz U hU N with ⟨y, hyS, hyU, hylocal⟩
  exact ⟨y, hST hyS, hyU, hylocal⟩

/-- **Idempotence of the Q-native MT closure.**  The mixed neighbourhood /
finite-cylinder definition is a genuine closure operator.  The proof refines
an outer real neighbourhood to an open one before using the inner closure;
the same finite cylinder precision is then threaded through both witnesses. -/
theorem _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedFiniteAdelicCompletionFamily.mtDiagonalClosure_idem
    {σ : Substitution B} (F : DisplayedFiniteAdelicCompletionFamily)
    (P : PerronData σ) (S : Set (DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint P F)) :
    F.mtDiagonalClosure P (F.mtDiagonalClosure P S) =
      F.mtDiagonalClosure P S := by
  apply Set.Subset.antisymm
  · intro z hz
    simp only [DisplayedFiniteAdelicCompletionFamily.mtDiagonalClosure,
      Set.mem_setOf_eq] at hz ⊢
    intro U hU N
    rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVopen, hzV⟩
    have hVnhds : V ∈ 𝓝 z.1 := hVopen.mem_nhds hzV
    rcases hz V hVnhds N with ⟨y, hycl, hyV, hzy⟩
    have hVy : V ∈ 𝓝 y.1 := hVopen.mem_nhds hyV
    rcases hycl V hVy N with ⟨x, hxS, hxV, hyx⟩
    refine ⟨x, hxS, hVU hxV, ?_⟩
    exact hzy.trans hyx
  · exact F.subset_mtDiagonalClosure P (F.mtDiagonalClosure P S)

/-- A set is closed for the MT mixed topology exactly when applying the native
closure changes nothing.  Keeping this predicate internal to the Q-native
representation avoids importing an unrelated topological carrier. -/
def _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedFiniteAdelicCompletionFamily.MTClosed
    {σ : Substitution B} (F : DisplayedFiniteAdelicCompletionFamily)
    (P : PerronData σ) (S : Set (DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint P F)) : Prop :=
  F.mtDiagonalClosure P S = S

/-- Every MT diagonal closure is MT-closed. -/
theorem _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedFiniteAdelicCompletionFamily.mtClosed_mtDiagonalClosure
    {σ : Substitution B} (F : DisplayedFiniteAdelicCompletionFamily)
    (P : PerronData σ) (S : Set (DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint P F)) :
    F.MTClosed P (F.mtDiagonalClosure P S) :=
  F.mtDiagonalClosure_idem P S

/-- Full Minervino--Thuswaldner subtile as the closure of one diagonal exact
`Q(b)` image.  The Archimedean side uses ordinary neighbourhoods; the local
side uses the completion's exact finite cylinders.  Crucially, the *same* exact
`x ∈ Q(b)` must satisfy both requirements. -/
def _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedFiniteAdelicCompletionFamily.mtQSubtile
    {σ : Substitution B} (F : DisplayedFiniteAdelicCompletionFamily)
    (P : PerronData σ) (AT : AlphabetTable B) (weight : B → ZVector)
    (b : B) : Set (DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint P F) :=
  {z | ∀ U : Set (B → ℝ), U ∈ 𝓝 z.1 → ∀ N : ℕ,
      ∃ x : StrandLattice B,
        x ∈ exactQ σ b ∧
        stableLatticeRealization P x ∈ U ∧
        F.localPrefixData z.2 N =
          F.vectorPrefixData (latticePowerBasisVector F.ring.rank AT weight x) N}

/-- Every exact `Q(b)` state belongs to the full MT subtile through its single
diagonal semantic realization. -/
theorem _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedFiniteAdelicCompletionFamily.mtQPoint_mem_mtQSubtile
    {σ : Substitution B} (F : DisplayedFiniteAdelicCompletionFamily)
    (P : PerronData σ) (AT : AlphabetTable B) (weight : B → ZVector)
    (b : B) {x : StrandLattice B} (hx : x ∈ exactQ σ b) :
    F.mtQPoint P AT weight x ∈ F.mtQSubtile P AT weight b := by
  change ∀ U : Set (B → ℝ), U ∈ 𝓝 (F.mtQPoint P AT weight x).1 → ∀ N : ℕ,
    ∃ y : StrandLattice B,
      y ∈ exactQ σ b ∧ stableLatticeRealization P y ∈ U ∧
        F.localPrefixData (F.mtQPoint P AT weight x).2 N =
          F.vectorPrefixData (latticePowerBasisVector F.ring.rank AT weight y) N
  intro U hU N
  refine ⟨x, hx, ?_, ?_⟩
  · exact mem_of_mem_nhds hU
  · exact F.localPrefixData_pointOfVector
      (latticePowerBasisVector F.ring.rank AT weight x) N

/-- Forgetting the Archimedean coordinate of a full Q-native MT point leaves a
point of the finite-place Q-native completion. -/
theorem _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedFiniteAdelicCompletionFamily.mtQSubtile_finite_projection
    {σ : Substitution B} (F : DisplayedFiniteAdelicCompletionFamily)
    (P : PerronData σ) (AT : AlphabetTable B) (weight : B → ZVector)
    (b : B) {z : DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint P F}
    (hz : z ∈ F.mtQSubtile P AT weight b) :
    z.2 ∈ F.mtQLocalSubtile AT σ weight b := by
  change ∀ U : Set (B → ℝ), U ∈ 𝓝 z.1 → ∀ N : ℕ,
    ∃ x : StrandLattice B,
      x ∈ exactQ σ b ∧ stableLatticeRealization P x ∈ U ∧
        F.localPrefixData z.2 N =
          F.vectorPrefixData (latticePowerBasisVector F.ring.rank AT weight x) N at hz
  intro N
  rcases hz Set.univ (by simp) N with ⟨x, hx, _, hlocal⟩
  exact ⟨x, hx, hlocal⟩


/-! ### Exact Q-representation equation before completion

The set recursion above is authoritative.  This layer proves that the *single*
diagonal MT realization intertwines that exact recursion with the expected
Archimedean/finite-place affine maps.  Thus the graph-directed semantic equation
is not an independent hypothesis: it is the image of the exact `Q(b)` equation.
-/

/-! ### Algebraic beta-localization of the integral local towers

The displayed inverse limits are the integral prime-ideal completions.  MT's
local field is obtained only after inverting `β`.  The pre-localization below
records that missing algebraic step directly on the Q-native finite-place
semantics.  Topology/metric completion can then be placed on the resulting
quotient rather than incorrectly declaring the integral tower itself to be a
local field. -/

/-- Multiplication by `β` on the integral finite-place completion. -/
noncomputable def _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedFiniteAdelicCompletionFamily.betaLocalPoint
    (F : DisplayedFiniteAdelicCompletionFamily) (hF : F.Valid)
    (z : F.LocalPoint) : F.LocalPoint :=
  F.affinePoint hF (zzero F.ring.rank) z

/-- A pre-localized point represents `β⁻ⁿ z`, where `z` is an integral
completion point and `denominatorPower = n`. -/
structure BetaLocalizedLocalPre
    (F : DisplayedFiniteAdelicCompletionFamily) where
  denominatorPower : Nat
  integralPoint : F.LocalPoint

/-- Eventual equality in the direct limit obtained by inverting `β`.
`(n,z) ~ (m,w)` means that, after multiplying through by a sufficiently high
common power of `β`, the two integral representatives agree. -/
noncomputable def BetaLocalizedLocalPre.Rel
    (F : DisplayedFiniteAdelicCompletionFamily) (hF : F.Valid)
    (x y : BetaLocalizedLocalPre F) : Prop :=
  ∃ k : Nat,
    (F.betaLocalPoint hF)^[y.denominatorPower + k] x.integralPoint =
      (F.betaLocalPoint hF)^[x.denominatorPower + k] y.integralPoint

@[refl] theorem BetaLocalizedLocalPre.rel_refl
    (F : DisplayedFiniteAdelicCompletionFamily) (hF : F.Valid)
    (x : BetaLocalizedLocalPre F) :
    BetaLocalizedLocalPre.Rel F hF x x := by
  exact ⟨0, rfl⟩

@[symm] theorem BetaLocalizedLocalPre.rel_symm
    (F : DisplayedFiniteAdelicCompletionFamily) (hF : F.Valid)
    {x y : BetaLocalizedLocalPre F}
    (hxy : BetaLocalizedLocalPre.Rel F hF x y) :
    BetaLocalizedLocalPre.Rel F hF y x := by
  rcases hxy with ⟨k, hk⟩
  exact ⟨k, hk.symm⟩

/-- Eventual equality is transitive even though multiplication by `β` need not
be injective on the integral completion.  This is exactly why the direct-limit
relation is used before forming the local field. -/
@[trans] theorem BetaLocalizedLocalPre.rel_trans
    (F : DisplayedFiniteAdelicCompletionFamily) (hF : F.Valid)
    {x y z : BetaLocalizedLocalPre F}
    (hxy : BetaLocalizedLocalPre.Rel F hF x y)
    (hyz : BetaLocalizedLocalPre.Rel F hF y z) :
    BetaLocalizedLocalPre.Rel F hF x z := by
  rcases hxy with ⟨k, hxy⟩
  rcases hyz with ⟨l, hyz⟩
  refine ⟨y.denominatorPower + k + l, ?_⟩
  set f := F.betaLocalPoint hF with hf
  have e1 : f^[z.denominatorPower + (y.denominatorPower + k + l)] x.integralPoint =
      f^[z.denominatorPower + l] (f^[y.denominatorPower + k] x.integralPoint) := by
    have hn : z.denominatorPower + (y.denominatorPower + k + l) =
        (z.denominatorPower + l) + (y.denominatorPower + k) := by omega
    rw [hn, Function.iterate_add_apply]
  have e2 : f^[z.denominatorPower + l] (f^[y.denominatorPower + k] x.integralPoint) =
      f^[z.denominatorPower + l] (f^[x.denominatorPower + k] y.integralPoint) := by
    rw [hxy]
  have e3 : f^[z.denominatorPower + l] (f^[x.denominatorPower + k] y.integralPoint) =
      f^[x.denominatorPower + k] (f^[z.denominatorPower + l] y.integralPoint) := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
    congr 1
    omega
  have e4 : f^[x.denominatorPower + k] (f^[z.denominatorPower + l] y.integralPoint) =
      f^[x.denominatorPower + k] (f^[y.denominatorPower + l] z.integralPoint) := by
    rw [hyz]
  have e5 : f^[x.denominatorPower + k] (f^[y.denominatorPower + l] z.integralPoint) =
      f^[x.denominatorPower + (y.denominatorPower + k + l)] z.integralPoint := by
    rw [← Function.iterate_add_apply]
    congr 1
    omega
  rw [e1, e2, e3, e4, e5]

/-- The algebraic beta-localization relation is an equivalence relation, so it
can be quotiented before any topology is imposed. -/
noncomputable def betaLocalizedLocalSetoid
    (F : DisplayedFiniteAdelicCompletionFamily) (hF : F.Valid) :
    Setoid (BetaLocalizedLocalPre F) where
  r := BetaLocalizedLocalPre.Rel F hF
  iseqv := ⟨BetaLocalizedLocalPre.rel_refl F hF,
    BetaLocalizedLocalPre.rel_symm F hF,
    BetaLocalizedLocalPre.rel_trans F hF⟩

/-- Algebraic localization of all selected integral ideal-adic completions at
`β`.  This is the correct algebraic precursor of the selected MT local-field
factor; the remaining local-field work is topological/metric, not a change of
exact carrier. -/
noncomputable abbrev BetaLocalizedLocalPoint
    (F : DisplayedFiniteAdelicCompletionFamily) (hF : F.Valid) :=
  Quotient (betaLocalizedLocalSetoid F hF)


/-- An injective map has injective iterates. -/
theorem injective_iterate_of_injective
    {X : Type*} {f : X → X} (hf : Function.Injective f) :
    ∀ n : ℕ, Function.Injective (f^[n]) := by
  intro n
  induction n with
  | zero => simpa using Function.injective_id
  | succ n ih =>
      simpa [Function.iterate_succ_apply'] using ih.comp hf

/-- If multiplication by `β` is injective on the integral completion, then the
zero-denominator layer of the direct limit has exactly the original equality;
localization does not collapse integral points. -/
theorem BetaLocalizedLocalPre.rel_zero_iff
    (F : DisplayedFiniteAdelicCompletionFamily) (hF : F.Valid)
    (hβ : Function.Injective (F.betaLocalPoint hF))
    (z w : F.LocalPoint) :
    BetaLocalizedLocalPre.Rel F hF
      ⟨0, z⟩ ⟨0, w⟩ ↔ z = w := by
  constructor
  · rintro ⟨k, hk⟩
    exact (injective_iterate_of_injective hβ k) (by simpa using hk)
  · rintro rfl
    exact BetaLocalizedLocalPre.rel_refl F hF ⟨0, z⟩

/-- Integral completion points embed into the beta-localization at denominator
zero. -/
noncomputable def betaLocalizedIntegralPoint
    (F : DisplayedFiniteAdelicCompletionFamily) (hF : F.Valid)
    (z : F.LocalPoint) : BetaLocalizedLocalPoint F hF :=
  Quotient.mk _ ⟨0, z⟩

/-- The denominator-zero embedding is faithful whenever integral
multiplication by `β` is injective. -/
theorem betaLocalizedIntegralPoint_injective
    (F : DisplayedFiniteAdelicCompletionFamily) (hF : F.Valid)
    (hβ : Function.Injective (F.betaLocalPoint hF)) :
    Function.Injective (betaLocalizedIntegralPoint F hF) := by
  intro z w hzw
  have hrel : BetaLocalizedLocalPre.Rel F hF
      (⟨0, z⟩ : BetaLocalizedLocalPre F) ⟨0, w⟩ :=
    Quotient.exact hzw
  exact (BetaLocalizedLocalPre.rel_zero_iff F hF hβ z w).1 hrel

/-- Integral exact vectors enter the localized local factor at denominator
power zero. -/
noncomputable def _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedFiniteAdelicCompletionFamily.betaLocalizedPreOfVector
    (F : DisplayedFiniteAdelicCompletionFamily) (x : ZVector) :
    BetaLocalizedLocalPre F where
  denominatorPower := 0
  integralPoint := F.pointOfVector x

/-- Multiplication by `β` on pre-localized representatives. -/
noncomputable def BetaLocalizedLocalPre.betaMul
    (F : DisplayedFiniteAdelicCompletionFamily) (hF : F.Valid)
    (x : BetaLocalizedLocalPre F) : BetaLocalizedLocalPre F where
  denominatorPower := x.denominatorPower
  integralPoint := F.betaLocalPoint hF x.integralPoint

/-- Formal division by `β` increments the localization denominator. -/
def BetaLocalizedLocalPre.betaInv
    {F : DisplayedFiniteAdelicCompletionFamily}
    (x : BetaLocalizedLocalPre F) : BetaLocalizedLocalPre F where
  denominatorPower := x.denominatorPower + 1
  integralPoint := x.integralPoint

/-- Multiplication and formal division by `β` are inverse modulo the direct-
limit relation.  This is the algebraic reason the localized factor has the
correct branch dynamics even though the integral completion does not. -/
theorem BetaLocalizedLocalPre.betaMul_betaInv_rel
    (F : DisplayedFiniteAdelicCompletionFamily) (hF : F.Valid)
    (x : BetaLocalizedLocalPre F) :
    BetaLocalizedLocalPre.Rel F hF
      ((x.betaInv).betaMul F hF) x := by
  refine ⟨0, ?_⟩
  change (F.betaLocalPoint hF)^[x.denominatorPower]
      (F.betaLocalPoint hF x.integralPoint) =
    (F.betaLocalPoint hF)^[x.denominatorPower + 1] x.integralPoint
  simp [Function.iterate_succ_apply, Function.iterate_succ_apply']

/-- The opposite composite is the same representative calculation. -/
theorem BetaLocalizedLocalPre.betaInv_betaMul_rel
    (F : DisplayedFiniteAdelicCompletionFamily) (hF : F.Valid)
    (x : BetaLocalizedLocalPre F) :
    BetaLocalizedLocalPre.Rel F hF
      ((x.betaMul F hF).betaInv) x := by
  exact BetaLocalizedLocalPre.betaMul_betaInv_rel F hF x


/-- A single application of `f` commutes past any number of iterations of `f`
applied first.  Bridges `Function.iterate_succ_apply` and its primed
counterpart, which peel from opposite ends. -/
theorem betaLocalPoint_apply_iterate_comm
    (F : DisplayedFiniteAdelicCompletionFamily) (hF : F.Valid)
    (n : ℕ) (v : F.LocalPoint) :
    F.betaLocalPoint hF ((F.betaLocalPoint hF)^[n] v) =
      (F.betaLocalPoint hF)^[n] (F.betaLocalPoint hF v) :=
  (Function.iterate_succ_apply' (F.betaLocalPoint hF) n v).symm.trans
    (Function.iterate_succ_apply (F.betaLocalPoint hF) n v)

/-- Formal division by `β` respects eventual equality. -/
theorem BetaLocalizedLocalPre.betaInv_rel
    (F : DisplayedFiniteAdelicCompletionFamily) (hF : F.Valid)
    {x y : BetaLocalizedLocalPre F}
    (hxy : BetaLocalizedLocalPre.Rel F hF x y) :
    BetaLocalizedLocalPre.Rel F hF x.betaInv y.betaInv := by
  rcases hxy with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  change (F.betaLocalPoint hF)^[y.denominatorPower + 1 + k] x.integralPoint =
    (F.betaLocalPoint hF)^[x.denominatorPower + 1 + k] y.integralPoint
  have hk' := congrArg (F.betaLocalPoint hF) hk
  rw [betaLocalPoint_apply_iterate_comm, betaLocalPoint_apply_iterate_comm,
    ← Function.iterate_succ_apply, ← Function.iterate_succ_apply] at hk'
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hk'

/-- Multiplication by `β` respects eventual equality. -/
theorem BetaLocalizedLocalPre.betaMul_rel
    (F : DisplayedFiniteAdelicCompletionFamily) (hF : F.Valid)
    {x y : BetaLocalizedLocalPre F}
    (hxy : BetaLocalizedLocalPre.Rel F hF x y) :
    BetaLocalizedLocalPre.Rel F hF (x.betaMul F hF) (y.betaMul F hF) := by
  rcases hxy with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  change (F.betaLocalPoint hF)^[y.denominatorPower + k]
      (F.betaLocalPoint hF x.integralPoint) =
    (F.betaLocalPoint hF)^[x.denominatorPower + k]
      (F.betaLocalPoint hF y.integralPoint)
  rw [← betaLocalPoint_apply_iterate_comm, ← betaLocalPoint_apply_iterate_comm]
  exact congrArg (F.betaLocalPoint hF) hk

/-- Multiplication by `β` on the algebraically localized local factor. -/
noncomputable def betaLocalizedBetaMul
    (F : DisplayedFiniteAdelicCompletionFamily) (hF : F.Valid) :
    BetaLocalizedLocalPoint F hF → BetaLocalizedLocalPoint F hF :=
  Quotient.map (fun x => x.betaMul F hF)
    (fun _ _ h => BetaLocalizedLocalPre.betaMul_rel F hF h)

/-- Division by `β` on the algebraically localized local factor. -/
noncomputable def betaLocalizedBetaInv
    (F : DisplayedFiniteAdelicCompletionFamily) (hF : F.Valid) :
    BetaLocalizedLocalPoint F hF → BetaLocalizedLocalPoint F hF :=
  Quotient.map BetaLocalizedLocalPre.betaInv
    (fun _ _ h => BetaLocalizedLocalPre.betaInv_rel F hF h)

/-- On the localized factor, multiplication and division by `β` are mutually
inverse operations. -/
theorem betaLocalizedBetaMul_betaInv
    (F : DisplayedFiniteAdelicCompletionFamily) (hF : F.Valid)
    (x : BetaLocalizedLocalPoint F hF) :
    betaLocalizedBetaMul F hF (betaLocalizedBetaInv F hF x) = x := by
  refine Quotient.inductionOn x ?_
  intro a
  apply Quotient.sound
  exact BetaLocalizedLocalPre.betaMul_betaInv_rel F hF a

/-- The opposite composite is also the identity. -/
theorem betaLocalizedBetaInv_betaMul
    (F : DisplayedFiniteAdelicCompletionFamily) (hF : F.Valid)
    (x : BetaLocalizedLocalPoint F hF) :
    betaLocalizedBetaInv F hF (betaLocalizedBetaMul F hF x) = x := by
  refine Quotient.inductionOn x ?_
  intro a
  apply Quotient.sound
  exact BetaLocalizedLocalPre.betaInv_betaMul_rel F hF a

/-- Algebraic `β`-multiplication is therefore an equivalence on the localized
local factor.  This is the exact non-Archimedean branch invertibility required
by MT before topology is imposed. -/
noncomputable def betaLocalizedBetaEquiv
    (F : DisplayedFiniteAdelicCompletionFamily) (hF : F.Valid) :
    BetaLocalizedLocalPoint F hF ≃ BetaLocalizedLocalPoint F hF where
  toFun := betaLocalizedBetaMul F hF
  invFun := betaLocalizedBetaInv F hF
  left_inv := betaLocalizedBetaInv_betaMul F hF
  right_inv := betaLocalizedBetaMul_betaInv F hF

/-- Exact integral vectors embed canonically into the beta-localized factor. -/
noncomputable def _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedFiniteAdelicCompletionFamily.betaLocalizedPointOfVector
    (F : DisplayedFiniteAdelicCompletionFamily) (hF : F.Valid)
    (x : ZVector) : BetaLocalizedLocalPoint F hF :=
  Quotient.mk _ (F.betaLocalizedPreOfVector x)

/-- The localized exact embedding intertwines exact multiplication by `β`
with the algebraic beta-equivalence. -/
theorem _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedFiniteAdelicCompletionFamily.betaLocalizedPointOfVector_betaMul
    (F : DisplayedFiniteAdelicCompletionFamily) (hF : F.Valid)
    (x : ZVector) :
    F.betaLocalizedPointOfVector hF (F.ring.betaMul x) =
      betaLocalizedBetaMul F hF (F.betaLocalizedPointOfVector hF x) := by
  apply Quotient.sound
  refine ⟨0, ?_⟩
  change (F.betaLocalPoint hF)^[0]
      (F.pointOfVector (F.ring.betaMul x)) =
    (F.betaLocalPoint hF)^[0]
      (F.betaLocalPoint hF (F.pointOfVector x))
  simp only [Function.iterate_zero_apply]
  funext i
  have h := (F.affineTowerAt i).affinePoint_pointOfVector (hF i) (zzero F.ring.rank) x
  have hr : ∀ n, ((F.places.get i).tower.models n).idealPower.rank = F.ring.rank :=
    (F.affineTowerAt i).runtime_rank (hF i)
  have hnorm := (F.places.get i).tower.pointOfVector_znormalize F.ring.rank hr
    (F.ring.betaMul x)
  simp only [DisplayedFiniteAdelicCompletionFamily.affineTowerAt] at h
  rw [zadd_zzero_left, hnorm] at h
  simpa [DisplayedFiniteAdelicCompletionFamily.betaLocalPoint,
    DisplayedFiniteAdelicCompletionFamily.affinePoint,
    DisplayedFiniteAdelicCompletionFamily.affineTowerAt,
    DisplayedFiniteAdelicCompletionFamily.pointOfVector] using h.symm

/-- Full one-edge affine action on the Q-native MT representation.  Both
coordinates are driven by the same prefix--suffix edge. -/
noncomputable def _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedFiniteAdelicCompletionFamily.mtQAffinePoint
    {σ : Substitution B} (F : DisplayedFiniteAdelicCompletionFamily)
    (hF : F.Valid) (P : PerronData σ) (AT : AlphabetTable B)
    (weight : B → ZVector) (e : PrefixSuffixStep B)
    (z : DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint P F) :
      DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint P F :=
  (stablePrefixVector P e.pre + incidenceApplyReal σ z.1,
    F.affinePoint hF (e.powerBasisDigit F.ring.rank weight) z.2)

/-- The diagonal realization commutes exactly with one constructor edge. -/
theorem _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedFiniteAdelicCompletionFamily.mtQPoint_mtExactStep
    {σ : Substitution B} (F : DisplayedFiniteAdelicCompletionFamily)
    (hF : F.Valid) (P : PerronData σ) (AT : AlphabetTable B)
    (weight : B → ZVector) (hweight : ExactWeightTransportValid F.ring σ weight)
    (e : PrefixSuffixStep B) (x : StrandLattice B) :
    F.mtQPoint P AT weight (mtExactStep σ e x) =
      F.mtQAffinePoint hF P AT weight e (F.mtQPoint P AT weight x) := by
  apply Prod.ext
  · exact stableLatticeRealization_mtExactStep P e x
  · funext i
    unfold DisplayedFiniteAdelicCompletionFamily.mtQPoint
    rw [latticePowerBasisVector_mtExactStep F.ring AT σ weight hweight e x]
    symm
    exact (F.affineTowerAt i).affinePoint_pointOfVector (hF i)
      (e.powerBasisDigit F.ring.rank weight)
      (latticePowerBasisVector F.ring.rank AT weight x)


/-- Finite ideal-adic realization of exact Q-states.  The completed local point
is the diagonal image of the exact power-basis vector; no infinite address is
part of the data. -/
noncomputable def _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedFiniteAdelicCompletionFamily.localExactQRealization
    {σ : Substitution B} (F : DisplayedFiniteAdelicCompletionFamily)
    (hF : F.Valid) (AT : AlphabetTable B) (weight : B → ZVector)
    (hweight : ExactWeightTransportValid F.ring σ weight) :
    ExactQAffineRealization σ F.LocalPoint where
  point x := F.pointOfVector (latticePowerBasisVector F.ring.rank AT weight x)
  affine e z := F.affinePoint hF (e.powerBasisDigit F.ring.rank weight) z
  step e x := by
    funext i
    rw [latticePowerBasisVector_mtExactStep F.ring AT σ weight hweight e x]
    symm
    exact (F.affineTowerAt i).affinePoint_pointOfVector (hF i)
      (e.powerBasisDigit F.ring.rank weight)
      (latticePowerBasisVector F.ring.rank AT weight x)

/-- Full MT realization as the product of the stable and finite realizations of
the *same exact Q-state*. -/
noncomputable def _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedFiniteAdelicCompletionFamily.exactQRealization
    {σ : Substitution B} (F : DisplayedFiniteAdelicCompletionFamily)
    (hF : F.Valid) (P : PerronData σ) (AT : AlphabetTable B)
    (weight : B → ZVector) (hweight : ExactWeightTransportValid F.ring σ weight) :
    ExactQAffineRealization σ
      (DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint P F) :=
  (stableExactQRealization P).prod
    (F.localExactQRealization hF AT weight hweight)

@[simp] theorem DisplayedFiniteAdelicCompletionFamily.exactQRealization_point
    {σ : Substitution B} (F : DisplayedFiniteAdelicCompletionFamily)
    (hF : F.Valid) (P : PerronData σ) (AT : AlphabetTable B)
    (weight : B → ZVector) (hweight : ExactWeightTransportValid F.ring σ weight)
    (x : StrandLattice B) :
    (F.exactQRealization hF P AT weight hweight).point x =
      F.mtQPoint P AT weight x := by
  simp [DisplayedFiniteAdelicCompletionFamily.exactQRealization,
    DisplayedFiniteAdelicCompletionFamily.localExactQRealization,
    DisplayedFiniteAdelicCompletionFamily.mtQPoint,
    stableExactQRealization, ExactQAffineRealization.prod]

@[simp] theorem DisplayedFiniteAdelicCompletionFamily.exactQRealization_affine
    {σ : Substitution B} (F : DisplayedFiniteAdelicCompletionFamily)
    (hF : F.Valid) (P : PerronData σ) (AT : AlphabetTable B)
    (weight : B → ZVector) (hweight : ExactWeightTransportValid F.ring σ weight)
    (e : PrefixSuffixStep B)
    (z : DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint P F) :
    (F.exactQRealization hF P AT weight hweight).affine e z =
      F.mtQAffinePoint hF P AT weight e z := by
  simp [DisplayedFiniteAdelicCompletionFamily.exactQRealization,
    DisplayedFiniteAdelicCompletionFamily.localExactQRealization,
    DisplayedFiniteAdelicCompletionFamily.mtQAffinePoint,
    stableExactQRealization,
    ExactQAffineRealization.prod]

/-- Exact diagonal image of one labelled `Q(b)` set, before closure. -/
def _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedFiniteAdelicCompletionFamily.mtQExactImage
    {σ : Substitution B} (F : DisplayedFiniteAdelicCompletionFamily)
    (P : PerronData σ) (AT : AlphabetTable B) (weight : B → ZVector)
    (b : B) : Set (DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint P F) :=
  F.mtQPoint P AT weight '' exactQ σ b

/-- The concrete Q-native subtile definition is exactly the mixed closure of
the represented exact `Q(b)` image.  This theorem is the semantic cut between
exact construction and completion. -/
theorem _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedFiniteAdelicCompletionFamily.mtQSubtile_eq_mtDiagonalClosure_exactImage
    {σ : Substitution B} (F : DisplayedFiniteAdelicCompletionFamily)
    (P : PerronData σ) (AT : AlphabetTable B) (weight : B → ZVector)
    (b : B) :
    F.mtQSubtile P AT weight b =
      F.mtDiagonalClosure P (F.mtQExactImage P AT weight b) := by
  ext z
  constructor
  · intro hz
    change ∀ U : Set (B → ℝ), U ∈ 𝓝 z.1 → ∀ N : ℕ,
      ∃ x : StrandLattice B, x ∈ exactQ σ b ∧
        stableLatticeRealization P x ∈ U ∧
        F.localPrefixData z.2 N =
          F.vectorPrefixData (latticePowerBasisVector F.ring.rank AT weight x) N at hz
    change ∀ U : Set (B → ℝ), U ∈ 𝓝 z.1 → ∀ N : ℕ,
      ∃ y : DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint P F,
        y ∈ F.mtQExactImage P AT weight b ∧ y.1 ∈ U ∧
          F.localPrefixData z.2 N = F.localPrefixData y.2 N
    intro U hU N
    rcases hz U hU N with ⟨x, hx, hreal, hlocal⟩
    refine ⟨F.mtQPoint P AT weight x, ⟨x, hx, rfl⟩, hreal, ?_⟩
    simpa [DisplayedFiniteAdelicCompletionFamily.mtQPoint] using hlocal
  · intro hz
    change ∀ U : Set (B → ℝ), U ∈ 𝓝 z.1 → ∀ N : ℕ,
      ∃ y : DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint P F,
        y ∈ F.mtQExactImage P AT weight b ∧ y.1 ∈ U ∧
          F.localPrefixData z.2 N = F.localPrefixData y.2 N at hz
    change ∀ U : Set (B → ℝ), U ∈ 𝓝 z.1 → ∀ N : ℕ,
      ∃ x : StrandLattice B, x ∈ exactQ σ b ∧
        stableLatticeRealization P x ∈ U ∧
        F.localPrefixData z.2 N =
          F.vectorPrefixData (latticePowerBasisVector F.ring.rank AT weight x) N
    intro U hU N
    rcases hz U hU N with ⟨y, hy, hreal, hlocal⟩
    rcases hy with ⟨x, hx, rfl⟩
    refine ⟨x, hx, hreal, ?_⟩
    simpa [DisplayedFiniteAdelicCompletionFamily.mtQPoint] using hlocal

/-- Graph-directed right-hand side for the exact represented `Q(b)` image.
The base term is present precisely when the empty zero-extendable address is
admissible at `b`. -/
def _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedFiniteAdelicCompletionFamily.mtQExactImageRHS
    {σ : Substitution B} (F : DisplayedFiniteAdelicCompletionFamily)
    (hF : F.Valid) (P : PerronData σ) (AT : AlphabetTable B)
    (weight : B → ZVector) (b : B) :
      Set (DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint P F) :=
  {z |
    (MTZeroLeftExtendablePath σ b [] ∧ z = F.mtQPoint P AT weight 0) ∨
      ∃ (a : B) (e : PrefixSuffixStep B)
        (y : DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint P F),
        e.Valid σ ∧ e.parent = a ∧ e.letter = b ∧
        y ∈ F.mtQExactImage P AT weight a ∧
        z = F.mtQAffinePoint hF P AT weight e y}

/-- **Exact represented MT graph equation.**  Before taking any closure, the
single diagonal image of `Q(b)` already satisfies the graph-directed equation
forced by the exact prefix--suffix recursion. -/
theorem _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedFiniteAdelicCompletionFamily.mtQExactImage_eq_rhs
    {σ : Substitution B} (F : DisplayedFiniteAdelicCompletionFamily)
    (hF : F.Valid) (P : PerronData σ) (AT : AlphabetTable B)
    (weight : B → ZVector) (hweight : ExactWeightTransportValid F.ring σ weight)
    (b : B) :
    F.mtQExactImage P AT weight b =
      F.mtQExactImageRHS hF P AT weight b := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_exactQ_iff_base_or_step] at hx
    rcases hx with hbase | hstep
    · rcases hbase with ⟨hempty, rfl⟩
      exact Or.inl ⟨hempty, rfl⟩
    · rcases hstep with ⟨a, e, y, hevalid, heparent, heletter, hy, rfl⟩
      refine Or.inr ⟨a, e, F.mtQPoint P AT weight y,
        hevalid, heparent, heletter, ?_, ?_⟩
      · exact ⟨y, hy, rfl⟩
      · exact F.mtQPoint_mtExactStep hF P AT weight hweight e y
  · intro hz
    rcases hz with hbase | hstep
    · rcases hbase with ⟨hempty, rfl⟩
      refine ⟨0, ?_, rfl⟩
      rw [mem_exactQ_iff_base_or_step]
      exact Or.inl ⟨hempty, rfl⟩
    · rcases hstep with ⟨a, e, y, hevalid, heparent, heletter, hy, rfl⟩
      rcases hy with ⟨x, hx, rfl⟩
      refine ⟨mtExactStep σ e x, ?_, ?_⟩
      · rw [mem_exactQ_iff_base_or_step]
        exact Or.inr ⟨a, e, x, hevalid, heparent, heletter, hx, rfl⟩
      · exact F.mtQPoint_mtExactStep hF P AT weight hweight e x

/-- Completed graph-directed right-hand side obtained by applying the single
MT diagonal closure operation to the exact represented right-hand side.  No
new semantic datum is introduced here. -/
def _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedFiniteAdelicCompletionFamily.mtQCompletedRHS
    {σ : Substitution B} (F : DisplayedFiniteAdelicCompletionFamily)
    (hF : F.Valid) (P : PerronData σ) (AT : AlphabetTable B)
    (weight : B → ZVector) (b : B) :
      Set (DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint P F) :=
  F.mtDiagonalClosure P (F.mtQExactImageRHS hF P AT weight b)

/-- **Completed Q-native MT graph equation, closure form.**  The completed
subtile is obtained by applying the representation-space closure to the exact
graph-directed equation.  This is deliberately proved before any stronger
claim that closure commutes with each individual affine branch. -/
theorem _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedFiniteAdelicCompletionFamily.mtQSubtile_eq_completedRHS
    {σ : Substitution B} (F : DisplayedFiniteAdelicCompletionFamily)
    (hF : F.Valid) (P : PerronData σ) (AT : AlphabetTable B)
    (weight : B → ZVector) (hweight : ExactWeightTransportValid F.ring σ weight)
    (b : B) :
    F.mtQSubtile P AT weight b =
      F.mtQCompletedRHS hF P AT weight b := by
  rw [F.mtQSubtile_eq_mtDiagonalClosure_exactImage P AT weight b]
  unfold DisplayedFiniteAdelicCompletionFamily.mtQCompletedRHS
  rw [F.mtQExactImage_eq_rhs hF P AT weight hweight b]



/-- The Q-native MT subtile is closed for the mixed real / ideal-adic closure
operator by construction. -/
theorem _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedFiniteAdelicCompletionFamily.mtQSubtile_mtClosed
    {σ : Substitution B} (F : DisplayedFiniteAdelicCompletionFamily)
    (P : PerronData σ) (AT : AlphabetTable B) (weight : B → ZVector)
    (b : B) :
    F.MTClosed P (F.mtQSubtile P AT weight b) := by
  rw [F.mtQSubtile_eq_mtDiagonalClosure_exactImage P AT weight b]
  exact F.mtClosed_mtDiagonalClosure P (F.mtQExactImage P AT weight b)

/-! ### Branchwise action on the completed Q-native subtiles

The completed equation above is already the exact MT equation in closure form.
The next layer proves the forward branch action itself.  This uses only two
facts intrinsic to the representation: the stable real affine map is
continuous, and an ideal-adic affine map preserves equality of finite cylinder
observations.  No unit-central-tile compactness is used. -/

/-- The stable incidence action is continuous on the finite-dimensional real
strand space. -/
theorem continuous_incidenceApplyReal (σ : Substitution B) :
    Continuous (incidenceApplyReal σ : (B → ℝ) → (B → ℝ)) := by
  unfold incidenceApplyReal
  fun_prop

/-- Hence the real part of one MT edge affine action is continuous. -/
theorem continuous_mtQRealAffine
    {σ : Substitution B} (P : PerronData σ) (e : PrefixSuffixStep B) :
    Continuous (fun x : B → ℝ =>
      stablePrefixVector P e.pre + incidenceApplyReal σ x) := by
  exact continuous_const.add (continuous_incidenceApplyReal σ)

/-- Equality of a finite ideal-adic cylinder is preserved by the completed
affine action `digit + βx`.  This is the finite-observation form of continuity
needed by the Q-native closure. -/
theorem _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedPrimeIdealAffineCompletionTower.affinePoint_prefixFrom_congr
    (T : DisplayedPrimeIdealAffineCompletionTower)
    (hT : T.Valid) (digit : ZVector)
    {z y : PrimeIdealCompletionPoint T.tower} (k N : ℕ)
    (h : z.prefixFrom k N = y.prefixFrom k N) :
    (T.affinePoint hT digit z).prefixFrom k N =
      (T.affinePoint hT digit y).prefixFrom k N := by
  induction N generalizing k with
  | zero => rfl
  | succ N ih =>
      simp only [PrimeIdealCompletionPoint.prefixFrom] at h ⊢
      have hc := List.cons.inj h
      have hhead :
          (T.affinePoint hT digit z).residue k =
            (T.affinePoint hT digit y).residue k := by
        simp [DisplayedPrimeIdealAffineCompletionTower.affinePoint, hc.1]
      exact congrArg₂ List.cons hhead (ih (k + 1) hc.2)

/-- Simultaneous selected-place finite cylinders are preserved by one completed
MT affine branch. -/
theorem _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedFiniteAdelicCompletionFamily.localPrefixData_affinePoint_congr
    (F : DisplayedFiniteAdelicCompletionFamily) (hF : F.Valid)
    (digit : ZVector) {z y : F.LocalPoint} (N : ℕ)
    (h : F.localPrefixData z N = F.localPrefixData y N) :
    F.localPrefixData (F.affinePoint hF digit z) N =
      F.localPrefixData (F.affinePoint hF digit y) N := by
  unfold DisplayedFiniteAdelicCompletionFamily.localPrefixData
  unfold DisplayedFiniteAdelicCompletionFamily.affinePoint
  apply List.map_congr_left
  intro i hi
  have hbound : i.val < (List.finRange F.places.length).length := by
    rw [List.length_finRange]; exact i.isLt
  have hidx : (List.finRange F.places.length)[i.val]'hbound = i := by
    apply Fin.ext
    simp [List.getElem_finRange hbound]
  have hcoord := congrArg (fun L : List (List ZVector) => L[i.val]?) h
  unfold DisplayedFiniteAdelicCompletionFamily.localPrefixData at hcoord
  rw [List.getElem?_map, List.getElem?_eq_getElem hbound, hidx,
    List.getElem?_map, List.getElem?_eq_getElem hbound, hidx] at hcoord
  have hcoord' : (z i).prefixFrom 0 N = (y i).prefixFrom 0 N := by
    simpa using hcoord
  exact (F.affineTowerAt i).affinePoint_prefixFrom_congr
    (hF i) digit 0 N hcoord'

/-- **Forward completed MT branch theorem.**  Every valid exact edge taking
`a` to `b` sends the completed Q-native subtile at `a` into the completed
Q-native subtile at `b`.  This is derived from exact-Q recursion plus the mixed
closure semantics; no extra geometric certificate field is required. -/
theorem _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedFiniteAdelicCompletionFamily.mtQAffinePoint_mem_mtQSubtile
    {σ : Substitution B} (F : DisplayedFiniteAdelicCompletionFamily)
    (hF : F.Valid) (P : PerronData σ) (AT : AlphabetTable B)
    (weight : B → ZVector) (hweight : ExactWeightTransportValid F.ring σ weight)
    {a b : B} (e : PrefixSuffixStep B)
    (hevalid : e.Valid σ) (heparent : e.parent = a) (heletter : e.letter = b)
    {z : DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint P F}
    (hz : z ∈ F.mtQSubtile P AT weight a) :
    F.mtQAffinePoint hF P AT weight e z ∈ F.mtQSubtile P AT weight b := by
  rw [F.mtQSubtile_eq_mtDiagonalClosure_exactImage P AT weight a] at hz
  rw [F.mtQSubtile_eq_mtDiagonalClosure_exactImage P AT weight b]
  change ∀ U : Set (B → ℝ), U ∈ 𝓝 (F.mtQAffinePoint hF P AT weight e z).1 →
    ∀ N : ℕ,
      ∃ y : DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint P F,
        y ∈ F.mtQExactImage P AT weight b ∧ y.1 ∈ U ∧
          F.localPrefixData (F.mtQAffinePoint hF P AT weight e z).2 N =
            F.localPrefixData y.2 N
  intro U hU N
  let fReal : (B → ℝ) → (B → ℝ) := fun x =>
    stablePrefixVector P e.pre + incidenceApplyReal σ x
  have hfcont : Continuous fReal := continuous_mtQRealAffine P e
  have hpre : fReal ⁻¹' U ∈ 𝓝 z.1 := by
    apply hfcont.continuousAt.preimage_mem_nhds
    simpa [fReal, DisplayedFiniteAdelicCompletionFamily.mtQAffinePoint] using hU
  rcases hz (fReal ⁻¹' U) hpre N with ⟨y, hyS, hyReal, hyLocal⟩
  refine ⟨F.mtQAffinePoint hF P AT weight e y, ?_, ?_, ?_⟩
  · rcases hyS with ⟨x, hx, rfl⟩
    refine ⟨mtExactStep σ e x, ?_, ?_⟩
    · rw [mem_exactQ_iff_base_or_step]
      exact Or.inr ⟨a, e, x, hevalid, heparent, heletter, hx, rfl⟩
    · exact F.mtQPoint_mtExactStep hF P AT weight hweight e x
  · simpa [fReal, DisplayedFiniteAdelicCompletionFamily.mtQAffinePoint] using hyReal
  · exact F.localPrefixData_affinePoint_congr hF
      (e.powerBasisDigit F.ring.rank weight) N hyLocal

/-- Set-theoretic form of the forward branch theorem. -/
theorem _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedFiniteAdelicCompletionFamily.mtQAffinePoint_image_subtile_subset
    {σ : Substitution B} (F : DisplayedFiniteAdelicCompletionFamily)
    (hF : F.Valid) (P : PerronData σ) (AT : AlphabetTable B)
    (weight : B → ZVector) (hweight : ExactWeightTransportValid F.ring σ weight)
    {a b : B} (e : PrefixSuffixStep B)
    (hevalid : e.Valid σ) (heparent : e.parent = a) (heletter : e.letter = b) :
    F.mtQAffinePoint hF P AT weight e '' F.mtQSubtile P AT weight a ⊆
      F.mtQSubtile P AT weight b := by
  rintro z ⟨y, hy, rfl⟩
  exact F.mtQAffinePoint_mem_mtQSubtile hF P AT weight hweight e
    hevalid heparent heletter hy


/-- Closure of one completed branch still lies in the target subtile.  This is
strictly stronger than the pointwise branch inclusion: it uses idempotence of
the native MT closure and therefore packages the exact closed-target argument
needed for completed graph recursion. -/
theorem _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedFiniteAdelicCompletionFamily.mtDiagonalClosure_branch_subset
    {σ : Substitution B} (F : DisplayedFiniteAdelicCompletionFamily)
    (hF : F.Valid) (P : PerronData σ) (AT : AlphabetTable B)
    (weight : B → ZVector) (hweight : ExactWeightTransportValid F.ring σ weight)
    {a b : B} (e : PrefixSuffixStep B)
    (hevalid : e.Valid σ) (heparent : e.parent = a) (heletter : e.letter = b) :
    F.mtDiagonalClosure P
        (F.mtQAffinePoint hF P AT weight e '' F.mtQSubtile P AT weight a) ⊆
      F.mtQSubtile P AT weight b := by
  have himg :
      F.mtQAffinePoint hF P AT weight e '' F.mtQSubtile P AT weight a ⊆
        F.mtQSubtile P AT weight b :=
    F.mtQAffinePoint_image_subtile_subset hF P AT weight hweight e
      hevalid heparent heletter
  have hmono := F.mtDiagonalClosure_mono P himg
  rw [F.mtQSubtile_mtClosed P AT weight b] at hmono
  exact hmono

/-- Completed branch right-hand side built from the *completed* source Q-pieces.
The only closure here is the representation-space closure of their graph union;
no exact approximant set appears in this definition. -/
def _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedFiniteAdelicCompletionFamily.mtQCompletedBranchRHS
    {σ : Substitution B} (F : DisplayedFiniteAdelicCompletionFamily)
    (hF : F.Valid) (P : PerronData σ) (AT : AlphabetTable B)
    (weight : B → ZVector) (b : B) :
      Set (DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint P F) :=
  F.mtDiagonalClosure P {z |
    (MTZeroLeftExtendablePath σ b [] ∧ z = F.mtQPoint P AT weight 0) ∨
      ∃ (a : B) (e : PrefixSuffixStep B)
        (y : DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint P F),
        e.Valid σ ∧ e.parent = a ∧ e.letter = b ∧
        y ∈ F.mtQSubtile P AT weight a ∧
        z = F.mtQAffinePoint hF P AT weight e y}

/-- The completed Q-native subtile satisfies the graph equation directly in
terms of completed source subtiles, with the native mixed closure applied once
to the branch union.  This removes the exact-image layer from the completed
semantic recursion. -/
theorem _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedFiniteAdelicCompletionFamily.mtQSubtile_eq_completedBranchRHS
    {σ : Substitution B} (F : DisplayedFiniteAdelicCompletionFamily)
    (hF : F.Valid) (P : PerronData σ) (AT : AlphabetTable B)
    (weight : B → ZVector) (hweight : ExactWeightTransportValid F.ring σ weight)
    (b : B) :
    F.mtQSubtile P AT weight b =
      F.mtQCompletedBranchRHS hF P AT weight b := by
  rw [F.mtQSubtile_eq_completedRHS hF P AT weight hweight b]
  unfold DisplayedFiniteAdelicCompletionFamily.mtQCompletedRHS
  unfold DisplayedFiniteAdelicCompletionFamily.mtQCompletedBranchRHS
  apply Set.Subset.antisymm
  · apply F.mtDiagonalClosure_mono P
    intro z hz
    rcases hz with hbase | hstep
    · exact Or.inl hbase
    · rcases hstep with ⟨a, e, y, hevalid, heparent, heletter, hy, rfl⟩
      rcases hy with ⟨x, hx, rfl⟩
      refine Or.inr ⟨a, e, F.mtQPoint P AT weight x,
        hevalid, heparent, heletter, ?_, rfl⟩
      exact F.mtQPoint_mem_mtQSubtile P AT weight a hx
  · have hEq : F.mtQSubtile P AT weight b =
        F.mtDiagonalClosure P (F.mtQExactImageRHS hF P AT weight b) := by
      rw [F.mtQSubtile_eq_completedRHS hF P AT weight hweight b]
      rfl
    have hsub : {z : DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint P F |
        (MTZeroLeftExtendablePath σ b [] ∧ z = F.mtQPoint P AT weight 0) ∨
          ∃ (a : B) (e : PrefixSuffixStep B)
            (y : DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint P F),
            e.Valid σ ∧ e.parent = a ∧ e.letter = b ∧
            y ∈ F.mtQSubtile P AT weight a ∧
            z = F.mtQAffinePoint hF P AT weight e y} ⊆
        F.mtDiagonalClosure P (F.mtQExactImageRHS hF P AT weight b) := by
      intro z hz
      rcases hz with hbase | hstep
      · rcases hbase with ⟨hempty, rfl⟩
        exact F.subset_mtDiagonalClosure P _ (Or.inl ⟨hempty, rfl⟩)
      · rcases hstep with ⟨a, e, y, hevalid, heparent, heletter, hy, rfl⟩
        rw [← hEq]
        exact F.mtQAffinePoint_mem_mtQSubtile hF P AT weight hweight e
          hevalid heparent heletter hy
    have hmono := F.mtDiagonalClosure_mono P hsub
    rwa [F.mtDiagonalClosure_idem] at hmono

/-!
## Coefficientwise p-power states are diagnostic only

`FiniteLocalPowerBasisModel` above is retained because it is useful for exact
finite arithmetic and for checking displayed local polynomial data.  It is **not**
the certified finite quotient of a selected non-Archimedean place in general.
-/
