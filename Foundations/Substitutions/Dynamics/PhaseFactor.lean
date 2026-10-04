import Mathlib
import Foundations.NaturalExtensionDynamics
import Foundations.Substitutions.Dynamics.RecurrenceLattice
import Foundations.FiniteAdelicCarrier.IncidenceAction
import Foundations.Spectral.PerronCoordinate

/-! Natural, history, and adelic phase factors derived from the exact
substitution recurrence lattice. -/

namespace Foundations.Substitutions.Dynamics

open Foundations
open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.Substitutions.Dynamics.CoincidenceWitness
open Foundations.FiniteAdelicCarrier
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Spectral
open scoped Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

namespace SubstitutionRecurrence


open CoincidenceWitness
open NaturalLatticeTarget

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The intrinsic natural target reflects recurrence-lattice membership.
This is the source-specific hard input consumed by
`ofRepresentatives_eq_of_initial_difference`. -/
theorem naturalTarget_reflects_lattice
    {σ : Substitution A} (hne : NonErasing σ)
    (v : Lattice (A := A))
    (hv :
      (naturalTarget σ hne).endomorphism v ∈
        (naturalTarget σ hne).lattice) :
    v ∈ (naturalTarget σ hne).lattice := by
  change
    (incidenceMatrixInt σ).mulVec v ∈
      saturatedReturnLattice σ hne at hv
  change v ∈ saturatedReturnLattice σ hne
  exact (incidence_mem_saturated_iff hne v).1 hv

/-- Coordinate-zero natural-lattice congruence collapses a complete pair of
compatible representative histories in the intrinsic BBK quotient solenoid. -/
theorem naturalTarget_history_eq_of_initial_difference
    {σ : Substitution A} (hne : NonErasing σ)
    (x y : ℕ → Lattice (A := A))
    (hx : ∀ n,
      (naturalTarget σ hne).endomorphism (x (n + 1)) - x n ∈
        (naturalTarget σ hne).lattice)
    (hy : ∀ n,
      (naturalTarget σ hne).endomorphism (y (n + 1)) - y n ∈
        (naturalTarget σ hne).lattice)
    (hzero : x 0 - y 0 ∈ (naturalTarget σ hne).lattice) :
    (naturalTarget σ hne).ofRepresentatives x hx =
      (naturalTarget σ hne).ofRepresentatives y hy := by
  exact NaturalLatticeTarget.Target.ofRepresentatives_eq_of_initial_difference
    (naturalTarget σ hne) x y hx hy
    (naturalTarget_reflects_lattice hne) hzero

/-- The natural recurrence phase of a finite strand is its basepoint modulo
the incidence-saturated legal return lattice. -/
def naturalPhase
    (σ : Substitution A) (hne : NonErasing σ)
    (γ : FiniteStrand A) :
    Lattice (A := A) ⧸ saturatedReturnLattice σ hne :=
  (γ.base : Lattice (A := A) ⧸ saturatedReturnLattice σ hne)

/-- Strand substitution descends exactly to the natural quotient
endomorphism.  This is the finite-strand commutative square underlying the
BBK geometric realization. -/
theorem naturalPhase_substituteStrand
    (σ : Substitution A) (hne : NonErasing σ)
    (γ : FiniteStrand A) :
    (naturalTarget σ hne).quotientEndomorphism
        (naturalPhase σ hne γ) =
      naturalPhase σ hne (substituteStrand σ γ) := by
  simpa [naturalPhase, naturalTarget, substituteStrand,
    ReturnTowerQuotient.incidenceHom] using
    (NaturalLatticeTarget.Target.quotientEndomorphism_mk
      (naturalTarget σ hne) γ.base)

/-- Translation of a strand is invisible to the natural phase exactly when
the translation vector belongs to the intrinsic saturated return lattice. -/
theorem naturalPhase_translate_eq_iff
    (σ : Substitution A) (hne : NonErasing σ)
    (γ : FiniteStrand A) (v : Lattice (A := A)) :
    naturalPhase σ hne (γ.translate v) =
        naturalPhase σ hne γ ↔
      v ∈ saturatedReturnLattice σ hne := by
  change
    ((v + γ.base : Lattice (A := A)) :
        Lattice (A := A) ⧸ saturatedReturnLattice σ hne) =
      (γ.base :
        Lattice (A := A) ⧸ saturatedReturnLattice σ hne) ↔
      v ∈ saturatedReturnLattice σ hne
  rw [QuotientAddGroup.eq_iff_sub_mem]
  simp

/-- Every genuine legal return witness acts trivially on the natural phase. -/
theorem ReturnWitness.translation_invisible
    {σ : Substitution A} (hne : NonErasing σ)
    {v : Lattice (A := A)}
    (W : ReturnWitness σ v) (γ : FiniteStrand A) :
    naturalPhase σ hne (γ.translate v) =
      naturalPhase σ hne γ := by
  apply (naturalPhase_translate_eq_iff σ hne γ v).2
  exact returnLattice_le_saturated hne (witness_mem_returnLattice W)

/-- The two equal-labeled occurrences making up an actual return witness have
the same natural phase.  This identifies the abstract quotient kernel with
literal substitution-strand recurrence data. -/
theorem ReturnWitness.vertices_eq_in_naturalQuotient
    {σ : Substitution A} (hne : NonErasing σ)
    {v : Lattice (A := A)}
    (W : ReturnWitness σ v) :
    ((wordStrand (substituteIterate σ W.depth W.root)).vertex W.right :
        Lattice (A := A) ⧸ saturatedReturnLattice σ hne) =
      ((wordStrand (substituteIterate σ W.depth W.root)).vertex W.left :
        Lattice (A := A) ⧸ saturatedReturnLattice σ hne) := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  rw [← W.vector]
  exact returnLattice_le_saturated hne (witness_mem_returnLattice W)

/-- A genuine legal return remains phase-invisible after every further
inflation: the recurrence quotient and substitution dynamics stay synchronized
at all finite depths. -/
theorem ReturnWitness.inflated_translation_invisible
    {σ : Substitution A} (hne : NonErasing σ)
    {v : Lattice (A := A)}
    (W : ReturnWitness σ v) (γ : FiniteStrand A) (n : ℕ) :
    naturalPhase σ hne
        ((iterateStrand σ n γ).translate
          (LevelNaturality.advance
            (incidenceMatrixInt σ) n v)) =
      naturalPhase σ hne (iterateStrand σ n γ) := by
  apply (naturalPhase_translate_eq_iff σ hne _ _).2
  apply returnLattice_le_saturated hne
  exact advance_mem_returnLattice hne (witness_mem_returnLattice W) n



open NaturalLatticeTarget

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The basepoints of a substitution inverse-limit history satisfy the exact
incidence bonding equation. -/
theorem strandHistory_base_bond
    {σ : Substitution A}
    (x : NaturalExtension (substituteStrand σ))
    (n : ℕ) :
    (incidenceMatrixInt σ).mulVec ((x.coord (n + 1)).base) =
      (x.coord n).base := by
  have h :=
    congrArg (fun γ : FiniteStrand A => γ.base) (x.bond n)
  simpa [substituteStrand] using h

/-- Reflected stationarity propagates one recurrence-lattice congruence through
every coordinate of two compatible strand histories. -/
theorem strandHistory_base_difference_mem_all
    {σ : Substitution A} (hne : NonErasing σ)
    (x y : NaturalExtension (substituteStrand σ))
    (hzero :
      (x.coord 0).base - (y.coord 0).base ∈
        saturatedReturnLattice σ hne) :
    ∀ n,
      (x.coord n).base - (y.coord n).base ∈
        saturatedReturnLattice σ hne := by
  intro n
  induction n with
  | zero =>
      exact hzero
  | succ n ih =>
      apply naturalTarget_reflects_lattice hne
      change
        (incidenceMatrixInt σ).mulVec
            ((x.coord (n + 1)).base - (y.coord (n + 1)).base) ∈
          saturatedReturnLattice σ hne
      have hsub :=
        (ReturnTowerQuotient.incidenceHom
          (incidenceMatrixInt σ)).map_sub
          ((x.coord (n + 1)).base)
          ((y.coord (n + 1)).base)
      rw [show
        (incidenceMatrixInt σ).mulVec
            ((x.coord (n + 1)).base - (y.coord (n + 1)).base) =
          (incidenceMatrixInt σ).mulVec ((x.coord (n + 1)).base) -
            (incidenceMatrixInt σ).mulVec ((y.coord (n + 1)).base) by
              simpa [ReturnTowerQuotient.incidenceHom] using hsub]
      rw [strandHistory_base_bond x n, strandHistory_base_bond y n]
      exact ih

/-- The canonical natural-lattice factor of an inverse-limit history of finite
strands.  Coordinatewise it remembers only the strand basepoint modulo the
intrinsic saturated return lattice. -/
def historyPhase
    (σ : Substitution A) (hne : NonErasing σ)
    (x : NaturalExtension (substituteStrand σ)) :
    naturalSolenoid σ hne :=
  NaturalExtension.map
    (naturalPhase σ hne)
    (fun γ => (naturalPhase_substituteStrand σ hne γ).symm)
    x

@[simp] theorem historyPhase_coord
    (σ : Substitution A) (hne : NonErasing σ)
    (x : NaturalExtension (substituteStrand σ)) (n : ℕ) :
    (historyPhase σ hne x).coord n =
      naturalPhase σ hne (x.coord n) :=
  rfl

/-- The canonical history factor intertwines the inverse-limit shift. -/
theorem historyPhase_forward
    (σ : Substitution A) (hne : NonErasing σ)
    (x : NaturalExtension (substituteStrand σ)) :
    historyPhase σ hne x.forward =
      (historyPhase σ hne x).forward := by
  apply NaturalExtension.ext_coord
  intro n
  cases n with
  | zero =>
      change
        naturalPhase σ hne (substituteStrand σ (x.coord 0)) =
          (naturalTarget σ hne).quotientEndomorphism
            (naturalPhase σ hne (x.coord 0))
      exact (naturalPhase_substituteStrand σ hne (x.coord 0)).symm
  | succ n =>
      rfl

/-- Equality under the full inverse-limit factor is equivalent to recurrence
congruence at every finite desubstitution level. -/
theorem historyPhase_eq_iff_all_base_differences
    (σ : Substitution A) (hne : NonErasing σ)
    (x y : NaturalExtension (substituteStrand σ)) :
    historyPhase σ hne x = historyPhase σ hne y ↔
      ∀ n,
        (x.coord n).base - (y.coord n).base ∈
          saturatedReturnLattice σ hne := by
  constructor
  · intro h n
    have hn := congrArg (fun z => z.coord n) h
    change
      naturalPhase σ hne (x.coord n) =
        naturalPhase σ hne (y.coord n) at hn
    change
      (((x.coord n).base : Lattice (A := A)) :
          Lattice (A := A) ⧸ saturatedReturnLattice σ hne) =
        (((y.coord n).base : Lattice (A := A)) :
          Lattice (A := A) ⧸ saturatedReturnLattice σ hne) at hn
    exact QuotientAddGroup.eq_iff_sub_mem.mp hn
  · intro h
    apply NaturalExtension.ext_coord
    intro n
    change
      naturalPhase σ hne (x.coord n) =
        naturalPhase σ hne (y.coord n)
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    exact h n

/-- **Exact fibre theorem for the intrinsic BBK history factor.**

For compatible substitution histories, the entire adelic/natural-lattice
inverse-limit fibre is determined at coordinate zero: two histories have the
same geometric phase iff their initial strand basepoints differ by an element
of the intrinsic incidence-saturated legal return lattice `Σ`. -/
theorem historyPhase_eq_iff_initial_base_difference
    (σ : Substitution A) (hne : NonErasing σ)
    (x y : NaturalExtension (substituteStrand σ)) :
    historyPhase σ hne x = historyPhase σ hne y ↔
      (x.coord 0).base - (y.coord 0).base ∈
        saturatedReturnLattice σ hne := by
  constructor
  · intro h
    exact (historyPhase_eq_iff_all_base_differences σ hne x y).1 h 0
  · intro hzero
    apply (historyPhase_eq_iff_all_base_differences σ hne x y).2
    exact strandHistory_base_difference_mem_all hne x y hzero

/-- Equivalently, equality of the full history factor is already detected by
the ordinary finite-strand natural phase at coordinate zero. -/
theorem historyPhase_eq_iff_zero_phase
    (σ : Substitution A) (hne : NonErasing σ)
    (x y : NaturalExtension (substituteStrand σ)) :
    historyPhase σ hne x = historyPhase σ hne y ↔
      naturalPhase σ hne (x.coord 0) =
        naturalPhase σ hne (y.coord 0) := by
  rw [historyPhase_eq_iff_initial_base_difference]
  exact (QuotientAddGroup.eq_iff_sub_mem).symm


end SubstitutionRecurrence

namespace FiniteAdelicCarrier


variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The completed adelic lattice realization is additive, not merely a bare
function.  It is a semantic morphism used to certify the exact machine state;
it is not a constructor-side embedding. -/
noncomputable def embedLatticeHom
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ) :
    StrandLattice A →+ Carrier S P where
  toFun := embedLattice S P
  map_zero' := by
    apply Prod.ext
    · funext a
      simp [embedLattice, latticeToReal, PerronData.prs, PerronData.pru]
    · funext i a
      letI : Fact (S.prime i).Prime := ⟨S.prime_fact i⟩
      simp [embedLattice, latticeToFinitePart]
  map_add' := by
    intro x y
    apply Prod.ext
    · simp only [embedLattice]
      rw [show latticeToReal (x + y) =
          latticeToReal x + latticeToReal y by
        funext a
        simp [latticeToReal]]
      exact perronData_prs_add P _ _
    · exact latticeToFinitePart_add S x y

@[simp] theorem embedLatticeHom_apply
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (x : StrandLattice A) :
    embedLatticeHom S P x = embedLattice S P x :=
  rfl

/-- Semantic image of the intrinsic saturated legal-return lattice in the
completed finite adelic target. -/
noncomputable def adelicReturnSubgroup
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ) :
    AddSubgroup (Carrier S P) :=
  AddSubgroup.map (embedLatticeHom S P)
    (SubstitutionRecurrence.saturatedReturnLattice σ hne)

/-- Semantic completed adelic quotient by genuine substitution returns. -/
abbrev RecurrenceQuotient
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ) :=
  Carrier S P ⧸ adelicReturnSubgroup S P hne

/-- A finite strand's semantic adelic phase: realize its exact integral
basepoint into stable-real × finite-place coordinates and then quotient by the
adelic image of the intrinsic recurrence lattice. -/
noncomputable def adelicPhase
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ) (γ : FiniteStrand A) :
    RecurrenceQuotient S P hne :=
  (embedLattice S P γ.base :
    Carrier S P ⧸ adelicReturnSubgroup S P hne)

/-- Faithfulness of a nonempty finite-place carrier survives quotienting:
two embedded lattice vectors have the same adelic recurrence class exactly
when their difference belongs to the intrinsic saturated return lattice. -/
theorem quotient_embed_eq_iff_return
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ) (hS : 0 < S.count)
    (x y : StrandLattice A) :
    ((embedLattice S P x :
        Carrier S P ⧸ adelicReturnSubgroup S P hne) =
      (embedLattice S P y :
        Carrier S P ⧸ adelicReturnSubgroup S P hne)) ↔
      x - y ∈ SubstitutionRecurrence.saturatedReturnLattice σ hne := by
  rw [QuotientAddGroup.eq_iff_sub_mem]
  change
    embedLatticeHom S P x - embedLatticeHom S P y ∈
        AddSubgroup.map (embedLatticeHom S P)
          (SubstitutionRecurrence.saturatedReturnLattice σ hne) ↔
      x - y ∈ SubstitutionRecurrence.saturatedReturnLattice σ hne
  rw [← (embedLatticeHom S P).map_sub]
  constructor
  · rintro ⟨z, hz, hzx⟩
    have hinj : Function.Injective (embedLatticeHom S P) := by
      intro u v huv
      exact embedLattice_injective_of_nonempty S P hS huv
    have hEq : z = x - y := hinj hzx
    simpa [hEq] using hz
  · intro hxy
    exact ⟨x - y, hxy, rfl⟩

/-- Exact fibre theorem for the concrete finite adelic strand phase. -/
theorem adelicPhase_eq_iff
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ) (hS : 0 < S.count)
    (γ η : FiniteStrand A) :
    adelicPhase S P hne γ = adelicPhase S P hne η ↔
      γ.base - η.base ∈
        SubstitutionRecurrence.saturatedReturnLattice σ hne := by
  exact quotient_embed_eq_iff_return S P hne hS γ.base η.base

/-- The abstract natural-lattice phase and the completed semantic adelic quotient
have exactly the same fibres.  This is the algebraic identification needed to
replace the abstract BBK quotient target by the recovered adelic carrier. -/
theorem naturalPhase_eq_iff_adelicPhase_eq
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ) (hS : 0 < S.count)
    (γ η : FiniteStrand A) :
    SubstitutionRecurrence.naturalPhase σ hne γ =
        SubstitutionRecurrence.naturalPhase σ hne η ↔
      adelicPhase S P hne γ = adelicPhase S P hne η := by
  constructor
  · intro h
    apply (adelicPhase_eq_iff S P hne hS γ η).2
    change
      (((γ.base : SubstitutionRecurrence.Lattice (A := A)) :
          SubstitutionRecurrence.Lattice (A := A) ⧸
            SubstitutionRecurrence.saturatedReturnLattice σ hne) =
        ((η.base : SubstitutionRecurrence.Lattice (A := A)) :
          SubstitutionRecurrence.Lattice (A := A) ⧸
            SubstitutionRecurrence.saturatedReturnLattice σ hne)) at h
    exact QuotientAddGroup.eq_iff_sub_mem.mp h
  · intro h
    change
      (((γ.base : SubstitutionRecurrence.Lattice (A := A)) :
          SubstitutionRecurrence.Lattice (A := A) ⧸
            SubstitutionRecurrence.saturatedReturnLattice σ hne) =
        ((η.base : SubstitutionRecurrence.Lattice (A := A)) :
          SubstitutionRecurrence.Lattice (A := A) ⧸
            SubstitutionRecurrence.saturatedReturnLattice σ hne))
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    exact (adelicPhase_eq_iff S P hne hS γ η).1 h



/-- Incidence on the stable-real × finite-place carrier is additive. -/
noncomputable def incidenceActionHom
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ) :
    Carrier S P →+ Carrier S P where
  toFun := incidenceAction S P
  map_zero' := by
    apply Prod.ext
    · funext a
      simp [incidenceAction, incidenceApplyReal]
    · funext i a
      letI : Fact (S.prime i).Prime := ⟨S.prime_fact i⟩
      simp [incidenceAction, incidenceApplyFinitePart]
  map_add' := by
    intro x y
    apply Prod.ext
    · funext a
      simp [incidenceAction, incidenceApplyReal, mul_add,
        Finset.sum_add_distrib]
    · funext i a
      letI : Fact (S.prime i).Prime := ⟨S.prime_fact i⟩
      simp [incidenceAction, incidenceApplyFinitePart, mul_add,
        Finset.sum_add_distrib]

@[simp] theorem incidenceActionHom_apply
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (z : Carrier S P) :
    incidenceActionHom S P z = incidenceAction S P z :=
  rfl

/-- The additive adelic action intertwines the exact lattice embedding with
integer incidence. -/
theorem incidenceActionHom_embedLatticeHom
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (x : StrandLattice A) :
    incidenceActionHom S P (embedLatticeHom S P x) =
      embedLatticeHom S P ((incidenceMatrixInt σ).mulVec x) := by
  simpa [incidenceActionHom, embedLatticeHom] using
    (embedLattice_incidence S σ P x).symm

/-- The adelic image of the saturated legal-return lattice is incidence
invariant.  Thus the concrete quotient carries its own substitution
endomorphism rather than merely sharing fibres with the abstract quotient. -/
theorem incidenceAction_mem_adelicReturnSubgroup
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ)
    {z : Carrier S P}
    (hz : z ∈ adelicReturnSubgroup S P hne) :
    incidenceActionHom S P z ∈ adelicReturnSubgroup S P hne := by
  rcases hz with ⟨x, hx, rfl⟩
  refine ⟨(incidenceMatrixInt σ).mulVec x,
    (SubstitutionRecurrence.incidence_mem_saturated_iff hne x).2 hx, ?_⟩
  exact (incidenceActionHom_embedLatticeHom S P x).symm

/-- Incidence descends to the semantic completed adelic recurrence quotient. -/
noncomputable def quotientIncidenceAction
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ) :
    RecurrenceQuotient S P hne →+ RecurrenceQuotient S P hne :=
  QuotientAddGroup.map
    (adelicReturnSubgroup S P hne)
    (adelicReturnSubgroup S P hne)
    (incidenceActionHom S P)
    (by
      intro z hz
      exact incidenceAction_mem_adelicReturnSubgroup S P hne hz)

@[simp] theorem quotientIncidenceAction_mk
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ) (z : Carrier S P) :
    quotientIncidenceAction S P hne
        (z : RecurrenceQuotient S P hne) =
      (incidenceAction S P z : RecurrenceQuotient S P hne) := by
  simp [quotientIncidenceAction, incidenceActionHom]

/-- The semantic adelic phase is substitution-equivariant. -/
theorem adelicPhase_substituteStrand
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ) (γ : FiniteStrand A) :
    adelicPhase S P hne (substituteStrand σ γ) =
      quotientIncidenceAction S P hne (adelicPhase S P hne γ) := by
  change
    ((embedLattice S P
        ((incidenceMatrixInt σ).mulVec γ.base) : Carrier S P) :
      RecurrenceQuotient S P hne) =
      quotientIncidenceAction S P hne
        ((embedLattice S P γ.base : Carrier S P) :
          RecurrenceQuotient S P hne)
  rw [quotientIncidenceAction_mk]
  exact congrArg
    (fun z : Carrier S P => (z : RecurrenceQuotient S P hne))
    (embedLattice_incidence S σ P γ.base)

/-- Full inverse-limit semantic history factor into the completed adelic
recurrence quotient.  This is a correctness target, not constructor state. -/
noncomputable def adelicHistoryPhase
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ)
    (x : NaturalExtension (substituteStrand σ)) :
    NaturalExtension (quotientIncidenceAction S P hne) :=
  NaturalExtension.map
    (adelicPhase S P hne)
    (adelicPhase_substituteStrand S P hne)
    x

@[simp] theorem adelicHistoryPhase_coord
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ)
    (x : NaturalExtension (substituteStrand σ)) (n : ℕ) :
    (adelicHistoryPhase S P hne x).coord n =
      adelicPhase S P hne (x.coord n) :=
  rfl

/-- The semantic adelic history factor commutes with inverse-limit shift. -/
theorem adelicHistoryPhase_forward
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ)
    (x : NaturalExtension (substituteStrand σ)) :
    adelicHistoryPhase S P hne x.forward =
      (adelicHistoryPhase S P hne x).forward := by
  exact NaturalExtension.map_forward
    (adelicPhase S P hne)
    (adelicPhase_substituteStrand S P hne) x

/-- **Semantic adelic inverse-limit fibre theorem.**

For a faithful finite-place carrier, equality of the complete adelic history
factor is equivalent to one intrinsic return-lattice congruence at level zero.
All deeper coordinates are forced by reflected stationarity. -/
theorem adelicHistoryPhase_eq_iff_initial_base_difference
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ) (hS : 0 < S.count)
    (x y : NaturalExtension (substituteStrand σ)) :
    adelicHistoryPhase S P hne x = adelicHistoryPhase S P hne y ↔
      (x.coord 0).base - (y.coord 0).base ∈
        SubstitutionRecurrence.saturatedReturnLattice σ hne := by
  constructor
  · intro h
    have h0 := congrArg (fun z => z.coord 0) h
    change
      adelicPhase S P hne (x.coord 0) =
        adelicPhase S P hne (y.coord 0) at h0
    exact (adelicPhase_eq_iff S P hne hS _ _).1 h0
  · intro h0
    have hall :=
      SubstitutionRecurrence.strandHistory_base_difference_mem_all
        hne x y h0
    apply NaturalExtension.ext_coord
    intro n
    change
      adelicPhase S P hne (x.coord n) =
        adelicPhase S P hne (y.coord n)
    exact (adelicPhase_eq_iff S P hne hS _ _).2 (hall n)

/-- The abstract natural-lattice inverse-limit phase and the completed semantic adelic
inverse-limit phase have exactly the same fibres. -/
theorem historyPhase_eq_iff_adelicHistoryPhase_eq
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ) (hS : 0 < S.count)
    (x y : NaturalExtension (substituteStrand σ)) :
    SubstitutionRecurrence.historyPhase σ hne x =
        SubstitutionRecurrence.historyPhase σ hne y ↔
      adelicHistoryPhase S P hne x =
        adelicHistoryPhase S P hne y := by
  rw [SubstitutionRecurrence.historyPhase_eq_iff_initial_base_difference,
    adelicHistoryPhase_eq_iff_initial_base_difference S P hne hS]

/-- Exact injectivity criterion for the completed semantic adelic history factor.  The
remaining coincidence theorem can now target the source-language statement
that return-congruent histories must coincide. -/
theorem adelicHistoryPhase_injective_iff_return_separation
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ) (hS : 0 < S.count) :
    Function.Injective (adelicHistoryPhase S P hne) ↔
      ∀ x y : NaturalExtension (substituteStrand σ),
        (x.coord 0).base - (y.coord 0).base ∈
            SubstitutionRecurrence.saturatedReturnLattice σ hne →
          x = y := by
  constructor
  · intro hinj x y hxy
    apply hinj
    exact (adelicHistoryPhase_eq_iff_initial_base_difference
      S P hne hS x y).2 hxy
  · intro hsep x y hxy
    apply hsep x y
    exact (adelicHistoryPhase_eq_iff_initial_base_difference
      S P hne hS x y).1 hxy


end FiniteAdelicCarrier

namespace SubstitutionRecurrence


/-- Exact injectivity criterion for the intrinsic natural-lattice history
factor.  This is the clean source-side form of the Barge coincidence theorem:
the canonical factor is one-to-one exactly when no two distinct compatible
histories differ by an intrinsic legal return at level zero. -/
theorem historyPhase_injective_iff_return_separation
    (σ : Substitution A) (hne : NonErasing σ) :
    Function.Injective (historyPhase σ hne) ↔
      ∀ x y : NaturalExtension (substituteStrand σ),
        (x.coord 0).base - (y.coord 0).base ∈
            saturatedReturnLattice σ hne →
          x = y := by
  constructor
  · intro hinj x y hxy
    apply hinj
    exact (historyPhase_eq_iff_initial_base_difference σ hne x y).2 hxy
  · intro hsep x y hxy
    apply hsep x y
    exact (historyPhase_eq_iff_initial_base_difference σ hne x y).1 hxy


end SubstitutionRecurrence

namespace FiniteAdelicCarrier

/-- The intrinsic natural-lattice quotient maps canonically to the concrete
adelic quotient by applying the finite adelic lattice embedding. -/
noncomputable def naturalToAdelicQuotient
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ) :
    (SubstitutionRecurrence.Lattice (A := A) ⧸
      SubstitutionRecurrence.saturatedReturnLattice σ hne) →+
      RecurrenceQuotient S P hne :=
  QuotientAddGroup.map
    (SubstitutionRecurrence.saturatedReturnLattice σ hne)
    (adelicReturnSubgroup S P hne)
    (embedLatticeHom S P)
    (by
      intro x hx
      exact ⟨x, hx, rfl⟩)

@[simp] theorem naturalToAdelicQuotient_mk
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ)
    (x : SubstitutionRecurrence.Lattice (A := A)) :
    naturalToAdelicQuotient S P hne
        (x :
          SubstitutionRecurrence.Lattice (A := A) ⧸
            SubstitutionRecurrence.saturatedReturnLattice σ hne) =
      (embedLattice S P x : RecurrenceQuotient S P hne) := by
  simp [naturalToAdelicQuotient, embedLatticeHom]

/-- The concrete finite-strand adelic phase factors exactly through the
intrinsic natural phase. -/
theorem adelicPhase_eq_naturalToAdelic_naturalPhase
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ) (γ : FiniteStrand A) :
    adelicPhase S P hne γ =
      naturalToAdelicQuotient S P hne
        (SubstitutionRecurrence.naturalPhase σ hne γ) := by
  simp [adelicPhase, SubstitutionRecurrence.naturalPhase]

/-- The quotient map intertwines incidence on every phase coming from a finite
strand.  This is the commutative square relating the abstract BBK target and
the completed semantic adelic target on the geometric image. -/
theorem naturalToAdelic_intertwines_on_phase
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ) (γ : FiniteStrand A) :
    naturalToAdelicQuotient S P hne
        ((SubstitutionRecurrence.naturalTarget σ hne).quotientEndomorphism
          (SubstitutionRecurrence.naturalPhase σ hne γ)) =
      quotientIncidenceAction S P hne
        (naturalToAdelicQuotient S P hne
          (SubstitutionRecurrence.naturalPhase σ hne γ)) := by
  rw [SubstitutionRecurrence.naturalPhase_substituteStrand]
  rw [← adelicPhase_eq_naturalToAdelic_naturalPhase]
  rw [← adelicPhase_eq_naturalToAdelic_naturalPhase]
  exact adelicPhase_substituteStrand S P hne γ

/-- Equality of the two complete inverse-limit factors is equivalent for every
pair of histories. -/
theorem historyPhase_eq_iff_adelicHistoryPhase_eq'
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ) (hS : 0 < S.count)
    (x y : NaturalExtension (substituteStrand σ)) :
    SubstitutionRecurrence.historyPhase σ hne x =
        SubstitutionRecurrence.historyPhase σ hne y ↔
      adelicHistoryPhase S P hne x =
        adelicHistoryPhase S P hne y :=
  historyPhase_eq_iff_adelicHistoryPhase_eq S P hne hS x y

/-- Hence the abstract natural-lattice history factor is injective exactly when
the concrete faithful finite-place adelic history factor is injective. -/
theorem historyPhase_injective_iff_adelicHistoryPhase_injective
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ) (hS : 0 < S.count) :
    Function.Injective (SubstitutionRecurrence.historyPhase σ hne) ↔
      Function.Injective (adelicHistoryPhase S P hne) := by
  constructor
  · intro habs x y hxy
    apply habs
    exact
      (historyPhase_eq_iff_adelicHistoryPhase_eq S P hne hS x y).2 hxy
  · intro hadel x y hxy
    apply hadel
    exact
      (historyPhase_eq_iff_adelicHistoryPhase_eq S P hne hS x y).1 hxy

/-- The concrete history factor commutes with every forward shift iterate,
not just one step. -/
theorem adelicHistoryPhase_forward_iterate
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ)
    (x : NaturalExtension (substituteStrand σ)) :
    ∀ n,
      adelicHistoryPhase S P hne
          ((NaturalExtension.forward^[n]) x) =
        (NaturalExtension.forward^[n])
          (adelicHistoryPhase S P hne x)
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply',
        Function.iterate_succ_apply',
        adelicHistoryPhase_forward,
        adelicHistoryPhase_forward_iterate S P hne x n]

/-- The full completed semantic adelic history factor is already detected at coordinate
zero by the finite-strand adelic phase. -/
theorem adelicHistoryPhase_eq_iff_zero_adelicPhase
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ) (hS : 0 < S.count)
    (x y : NaturalExtension (substituteStrand σ)) :
    adelicHistoryPhase S P hne x = adelicHistoryPhase S P hne y ↔
      adelicPhase S P hne (x.coord 0) =
        adelicPhase S P hne (y.coord 0) := by
  rw [adelicHistoryPhase_eq_iff_initial_base_difference S P hne hS,
    adelicPhase_eq_iff S P hne hS]

/-- Hence injectivity of the full adelic inverse-limit factor is exactly the
statement that equality of the level-zero completed semantic adelic phase separates
compatible strand histories. -/
theorem adelicHistoryPhase_injective_iff_zero_phase_separates
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ) (hS : 0 < S.count) :
    Function.Injective (adelicHistoryPhase S P hne) ↔
      ∀ x y : NaturalExtension (substituteStrand σ),
        adelicPhase S P hne (x.coord 0) =
            adelicPhase S P hne (y.coord 0) →
          x = y := by
  constructor
  · intro hinj x y hxy
    apply hinj
    exact (adelicHistoryPhase_eq_iff_zero_adelicPhase
      S P hne hS x y).2 hxy
  · intro hsep x y hxy
    apply hsep x y
    exact (adelicHistoryPhase_eq_iff_zero_adelicPhase
      S P hne hS x y).1 hxy


/-- Intrinsic return congruence always implies equality in the completed semantic adelic
quotient.  No finite-place faithfulness hypothesis is needed in this
direction, so it also applies when the finite-place family is empty. -/
theorem adelicPhase_eq_of_base_difference_mem
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ)
    {γ η : FiniteStrand A}
    (h :
      γ.base - η.base ∈
        SubstitutionRecurrence.saturatedReturnLattice σ hne) :
    adelicPhase S P hne γ = adelicPhase S P hne η := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  change
    embedLatticeHom S P γ.base - embedLatticeHom S P η.base ∈
      AddSubgroup.map (embedLatticeHom S P)
        (SubstitutionRecurrence.saturatedReturnLattice σ hne)
  rw [← (embedLatticeHom S P).map_sub]
  exact ⟨γ.base - η.base, h, rfl⟩

/-- One level-zero intrinsic return congruence therefore collapses the full
completed semantic adelic history factor for every finite-place family, including the
empty unimodular family. -/
theorem adelicHistoryPhase_eq_of_initial_base_difference
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ)
    {x y : NaturalExtension (substituteStrand σ)}
    (h0 :
      (x.coord 0).base - (y.coord 0).base ∈
        SubstitutionRecurrence.saturatedReturnLattice σ hne) :
    adelicHistoryPhase S P hne x =
      adelicHistoryPhase S P hne y := by
  have hall :=
    SubstitutionRecurrence.strandHistory_base_difference_mem_all
      hne x y h0
  apply NaturalExtension.ext_coord
  intro n
  change
    adelicPhase S P hne (x.coord n) =
      adelicPhase S P hne (y.coord n)
  exact adelicPhase_eq_of_base_difference_mem S P hne (hall n)


end FiniteAdelicCarrier

namespace FiniteAdelicCarrier

/-- With at least one finite place, the completed semantic adelic carrier remembers the
entire intrinsic saturated-return quotient faithfully. -/
theorem naturalToAdelicQuotient_injective
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ) (hS : 0 < S.count) :
    Function.Injective (naturalToAdelicQuotient S P hne) := by
  intro q r hqr
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective r
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  apply (quotient_embed_eq_iff_return S P hne hS x y).1
  simpa using hqr

/-- The intrinsic-to-concrete quotient map globally intertwines incidence.
The older phase-level square is now a corollary of a target-level morphism. -/
theorem naturalToAdelic_intertwines
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ)
    (q : SubstitutionRecurrence.Lattice (A := A) ⧸
      SubstitutionRecurrence.saturatedReturnLattice σ hne) :
    naturalToAdelicQuotient S P hne
        ((SubstitutionRecurrence.naturalTarget σ hne).quotientEndomorphism q) =
      quotientIncidenceAction S P hne
        (naturalToAdelicQuotient S P hne q) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  let γ : FiniteStrand A := { base := x, word := [] }
  have hphase :
      (x : SubstitutionRecurrence.Lattice (A := A) ⧸
        SubstitutionRecurrence.saturatedReturnLattice σ hne) =
        SubstitutionRecurrence.naturalPhase σ hne γ := by
    rfl
  rw [hphase]
  exact naturalToAdelic_intertwines_on_phase S P hne γ

/-- The global quotient morphism lifts coordinatewise to the BBK natural
solenoid and the concrete finite-adelic recurrence solenoid. -/
noncomputable def naturalToAdelicHistory
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ) :
    SubstitutionRecurrence.naturalSolenoid σ hne →
      NaturalExtension (quotientIncidenceAction S P hne) :=
  NaturalExtension.map
    (naturalToAdelicQuotient S P hne)
    (naturalToAdelic_intertwines S P hne)

@[simp] theorem naturalToAdelicHistory_coord
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ)
    (z : SubstitutionRecurrence.naturalSolenoid σ hne) (n : ℕ) :
    (naturalToAdelicHistory S P hne z).coord n =
      naturalToAdelicQuotient S P hne (z.coord n) :=
  rfl

/-- The lifted target map commutes with the invertible natural-extension
forward shift. -/
theorem naturalToAdelicHistory_forward
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ)
    (z : SubstitutionRecurrence.naturalSolenoid σ hne) :
    naturalToAdelicHistory S P hne z.forward =
      (naturalToAdelicHistory S P hne z).forward :=
  NaturalExtension.map_forward
    (naturalToAdelicQuotient S P hne)
    (naturalToAdelic_intertwines S P hne) z

/-- Faithfulness of one finite place lifts from the quotient level to the
whole inverse limit. -/
theorem naturalToAdelicHistory_injective
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ) (hS : 0 < S.count) :
    Function.Injective (naturalToAdelicHistory S P hne) :=
  NaturalExtension.map_injective
    (naturalToAdelicQuotient S P hne)
    (naturalToAdelic_intertwines S P hne)
    (naturalToAdelicQuotient_injective S P hne hS)

/-- The completed semantic adelic history factor is not a parallel construction: it is
exactly the intrinsic BBK history factor followed by the global adelic target
map.  This is the target-level factorization needed by the adelic extension. -/
theorem naturalToAdelicHistory_historyPhase
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ)
    (x : NaturalExtension (substituteStrand σ)) :
    naturalToAdelicHistory S P hne
        (SubstitutionRecurrence.historyPhase σ hne x) =
      adelicHistoryPhase S P hne x := by
  apply NaturalExtension.ext_coord
  intro n
  change
    naturalToAdelicQuotient S P hne
        (SubstitutionRecurrence.naturalPhase σ hne (x.coord n)) =
      adelicPhase S P hne (x.coord n)
  exact (adelicPhase_eq_naturalToAdelic_naturalPhase
    S P hne (x.coord n)).symm



/-- The image of the intrinsic saturated-return quotient inside the concrete
adelic recurrence quotient. No product splitting is asserted. -/
noncomputable def naturalImageSubgroup
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ) :
    AddSubgroup (RecurrenceQuotient S P hne) where
  carrier := Set.range (naturalToAdelicQuotient S P hne)
  zero_mem' := by
    exact ⟨0, map_zero (naturalToAdelicQuotient S P hne)⟩
  add_mem' := by
    rintro x y ⟨qx, rfl⟩ ⟨qy, rfl⟩
    refine ⟨qx + qy, ?_⟩
    exact map_add (naturalToAdelicQuotient S P hne) qx qy
  neg_mem' := by
    rintro x ⟨qx, rfl⟩
    refine ⟨-qx, ?_⟩
    exact map_neg (naturalToAdelicQuotient S P hne) qx

/-- The ambient adelic recurrence quotient modulo the intrinsic recurrence
image. This is the conservative algebraic residual behind the finite twisted
quotient/skew-product diagnostics. -/
abbrev AdelicResidualQuotient
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ) :=
  RecurrenceQuotient S P hne ⧸ naturalImageSubgroup S P hne

/-- Incidence preserves the intrinsic image inside the completed semantic adelic target. -/
theorem quotientIncidenceAction_mem_naturalImageSubgroup
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ) {z : RecurrenceQuotient S P hne}
    (hz : z ∈ naturalImageSubgroup S P hne) :
    quotientIncidenceAction S P hne z ∈
      naturalImageSubgroup S P hne := by
  rcases hz with ⟨q, rfl⟩
  refine ⟨(SubstitutionRecurrence.naturalTarget σ hne).quotientEndomorphism q, ?_⟩
  exact naturalToAdelic_intertwines S P hne q

/-- Concrete incidence descends to the residual adelic quotient. -/
noncomputable def residualIncidenceAction
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ) :
    AdelicResidualQuotient S P hne →+
      AdelicResidualQuotient S P hne :=
  QuotientAddGroup.map
    (naturalImageSubgroup S P hne)
    (naturalImageSubgroup S P hne)
    (quotientIncidenceAction S P hne)
    (by
      intro z hz
      exact quotientIncidenceAction_mem_naturalImageSubgroup S P hne hz)

/-- Canonical projection from the completed semantic adelic recurrence quotient to its
algebraic residual. -/
noncomputable def residualProjection
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ) :
    RecurrenceQuotient S P hne →+
      AdelicResidualQuotient S P hne :=
  QuotientAddGroup.mk' (naturalImageSubgroup S P hne)

/-- Every actual finite-strand adelic phase lies in the intrinsic recurrence
image. Extra adelic sheets therefore require completion/additional fibre data,
not merely another integral strand representative. -/
theorem adelicPhase_mem_naturalImageSubgroup
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ) (γ : FiniteStrand A) :
    adelicPhase S P hne γ ∈ naturalImageSubgroup S P hne := by
  refine ⟨SubstitutionRecurrence.naturalPhase σ hne γ, ?_⟩
  exact (adelicPhase_eq_naturalToAdelic_naturalPhase S P hne γ).symm

/-- Coordinatewise, every source history stays in the intrinsic image. -/
theorem adelicHistoryPhase_coord_mem_naturalImageSubgroup
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ)
    (x : NaturalExtension (substituteStrand σ)) (n : ℕ) :
    (adelicHistoryPhase S P hne x).coord n ∈
      naturalImageSubgroup S P hne := by
  rw [adelicHistoryPhase_coord]
  exact adelicPhase_mem_naturalImageSubgroup S P hne (x.coord n)

/-- The algebraic residual projection annihilates every concrete finite-strand
phase. -/
theorem residualProjection_adelicPhase_eq_zero
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ) (γ : FiniteStrand A) :
    residualProjection S P hne (adelicPhase S P hne γ) = 0 := by
  change
    ((adelicPhase S P hne γ : RecurrenceQuotient S P hne) :
      AdelicResidualQuotient S P hne) =
    ((0 : RecurrenceQuotient S P hne) :
      AdelicResidualQuotient S P hne)
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  simpa using adelicPhase_mem_naturalImageSubgroup S P hne γ


end FiniteAdelicCarrier

namespace FiniteAdelicCarrier

/-- The residual projection is zero exactly on the intrinsic recurrence image. -/
theorem residualProjection_eq_zero_iff_mem_naturalImageSubgroup
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ) (z : RecurrenceQuotient S P hne) :
    residualProjection S P hne z = 0 ↔
      z ∈ naturalImageSubgroup S P hne := by
  constructor
  · intro hz
    change
      ((z : RecurrenceQuotient S P hne) : AdelicResidualQuotient S P hne) =
        ((0 : RecurrenceQuotient S P hne) : AdelicResidualQuotient S P hne) at hz
    have hmem := QuotientAddGroup.eq_iff_sub_mem.mp hz
    simpa using hmem
  · intro hz
    change
      ((z : RecurrenceQuotient S P hne) : AdelicResidualQuotient S P hne) =
        ((0 : RecurrenceQuotient S P hne) : AdelicResidualQuotient S P hne)
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    simpa using hz

/-- Every coordinate of every semantically realized adelic history has zero residual sheet. -/
theorem residualProjection_adelicHistoryPhase_coord_eq_zero
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ)
    (x : NaturalExtension (substituteStrand σ)) (n : ℕ) :
    residualProjection S P hne ((adelicHistoryPhase S P hne x).coord n) = 0 := by
  apply (residualProjection_eq_zero_iff_mem_naturalImageSubgroup
    S P hne ((adelicHistoryPhase S P hne x).coord n)).2
  exact adelicHistoryPhase_coord_mem_naturalImageSubgroup S P hne x n

/-- Equivalently, the residual observable is identically zero on the image of
Barge's completed strand-history realization.  Any nontrivial residual sheet
is semantic completion/fibre data; constructor code must keep its finite cocycle
or residue representatives explicitly rather than materializing this quotient. -/
theorem residualProjection_vanishes_on_realized_history
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : NonErasing σ)
    (x : NaturalExtension (substituteStrand σ)) :
    ∀ n, residualProjection S P hne
      ((adelicHistoryPhase S P hne x).coord n) = 0 := by
  intro n
  exact residualProjection_adelicHistoryPhase_coord_eq_zero S P hne x n


end FiniteAdelicCarrier

end Foundations.Substitutions.Dynamics
