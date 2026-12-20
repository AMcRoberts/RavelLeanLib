import Implementation.Substitutions.SourceIncomingContactEnumerator
import Foundations.Substitutions.Dynamics.PisotCarrier
import Foundations.Substitutions.Dynamics.OriginalHistoryMemory

/-!
# Original-letter memory of literal return histories

The generators below come from TWO ACTUAL joint-source witnesses, not from
auxiliary graph eigenvalues or arbitrary integral offsets. The global return
is subtracted before comparing original counts. Incidence saturation retains
the original action, including singular/reducible directions.

This file does not assume that a persistent NC class has a nonzero generator.
That existence assertion is precisely the remaining carrier problem.
-/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Foundations.Substitutions Foundations.Substitutions.Dynamics
open Foundations.WordSubstitution Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.Geometry.ExactGamma
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def sourceOriginalWeightHom (p : SourceData) : StrandLattice (Fin p.N) →+
    QCoordinateState p.rel.length where
  toFun := sourceOriginalWeight p
  map_zero' := by
    unfold sourceOriginalWeight
    rw [latticePowerBasisVector_zero]
    ext i
    simp [rationalizeZVector, zzero, zcoeff]
  map_add' := sourceOriginalWeight_add p

def sourceOriginalAction (p : SourceData) : StrandLattice (Fin p.N) →+
    StrandLattice (Fin p.N) :=
  (incidenceMatrixInt p.sigma).mulVecLin.toAddMonoidHom

def sourceOriginalRationalAction (p : SourceData) : (Fin p.N → ℚ) →ₗ[ℚ] (Fin p.N → ℚ) :=
  ((incidenceMatrixInt p.sigma).map (Int.castRingHom ℚ)).mulVecLin

def sourceOriginalRationalDigit (p : SourceData) (ij : pE p × pE p) : Fin p.N → ℚ :=
  fun a => (sourceIncomingParikhIncrement p ij.1 ij.2 a : ℚ)

theorem sourceOriginalRationalAction_cast (p : SourceData) (D : StrandLattice (Fin p.N)) :
    sourceOriginalRationalAction p (fun a => (D a : ℚ)) =
      fun a => (sourceOriginalAction p D a : ℚ) := by
  ext a
  simp [sourceOriginalRationalAction, sourceOriginalAction, Matrix.mulVec, dotProduct]

theorem sourceOriginalWeight_sum (p : SourceData) (D : StrandLattice (Fin p.N)) :
    sourceOriginalWeight p D = ∑ a, (D a : ℚ) •
      rationalizeZVector p.rel.length (p.weight a) := by
  ext i
  unfold sourceOriginalWeight
  rw [rationalizeZVector_apply, latticePowerBasisVector_coeff _ _ _ _ _ i.isLt]
  simp [finAlphabetTable, List.finRange, List.map_ofFn, List.sum_ofFn,
    rationalizeZVector_apply, Finset.sum_apply]

/-- The weight map is exactly the ORIGINAL positive length functional.
No auxiliary graph or tensor eigenvalue enters the reducibility argument. -/
theorem sourceOriginalWeight_value (p : SourceData) (D : StrandLattice (Fin p.N)) :
    p.expanding.value (sourceOriginalWeight p D) =
      ∑ a, (D a : ℝ) * p.perronData.omega_dual a := by
  rw [sourceOriginalWeight_sum, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [LinearMap.map_smul_of_tower, Rat.smul_def, p.expanding.letter]
  simp

theorem sourceOriginalWeight_kernel_zero_of_irreducible (p : SourceData)
    (irreducible : Irreducible ((incidenceMatrixInt p.sigma).charpoly.map (Int.castRingHom ℚ)))
    {D : StrandLattice (Fin p.N)} (zero : sourceOriginalWeight p D = 0) : D = 0 := by
  by_contra nonzero
  have hv := sourceOriginalWeight_value p D
  rw [zero, map_zero] at hv
  have heigen (b : Fin p.N) : p.perronData.omega_dual b * p.domain.β =
      ∑ a, p.perronData.omega_dual a * (incidenceMatrixInt p.sigma a b : ℝ) := by
    have he := p.perronData.eigen_omega_dual b
    simpa only [incidenceMatrixInt, Matrix.map_apply, Int.cast_natCast, p.lam_eq,
      mul_comm] using he.symm
  have hD : (fun a => (D a : ℚ)) ≠ 0 := by
    intro h
    apply nonzero
    ext a
    have ha := congrFun h a
    change (D a : ℚ) = 0 at ha
    change D a = 0
    exact_mod_cast ha
  have hLam : PisotSpec.Lam p.perronData.omega_dual (fun a => (D a : ℚ)) = 0 := by
    simpa only [PisotSpec.Lam, Rat.cast_intCast, mul_comm] using hv.symm
  exact PisotSpec.no_carrier_of_irreducible (incidenceMatrixInt p.sigma) irreducible
    p.domain.β p.perronData.omega_dual p.perronData.omega_dual_pos heigen
    (fun a => (D a : ℚ)) hD hLam

theorem sourceOriginalWeight_word (p : SourceData) (w : List (Fin p.N)) :
    sourceOriginalWeight p (wordVector w) = SourcePairReturn.wordQ p w := by
  unfold sourceOriginalWeight SourcePairReturn.wordQ
  rw [latticePowerBasisVector_wordVector]

namespace SourcePairReturn

/-- ORIGINAL counts of the local separation. This is not the smaller
power-basis serialized integralDefect, which can forget an original kernel. -/
def SeedWitness.originalDefect {p : SourceData} (s : SeedWitness p) :
    StrandLattice (Fin p.N) :=
  wordVector s.minus.pre - wordVector s.plus.pre - s.returnVector

theorem SeedWitness.originalDefect_weight {p : SourceData} (s : SeedWitness p) :
    sourceOriginalWeight p s.originalDefect = s.state.displacement := by
  change sourceOriginalWeightHom p
    (wordVector s.minus.pre - wordVector s.plus.pre -
      (wordVector s.returnLeft.pre - wordVector s.returnRight.pre)) = _
  rw [map_sub, map_sub, map_sub]
  simp only [sourceOriginalWeightHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    sourceOriginalWeight_word, SeedWitness.state, SeedWitness.globalReturn]

theorem SeedWitness.originalDefect_extend {p : SourceData} (s : SeedWitness p)
    (ij : pE p × pE p) (parents : Parents s.state ij) :
    (s.extend ij parents).originalDefect =
      sourceOriginalAction p s.originalDefect + sourceIncomingParikhIncrement p ij.1 ij.2 := by
  have hw (w : List (Fin p.N)) :
      wordVector (Foundations.WordSubstitution.substituteWord p.sigma w) =
        sourceOriginalAction p (wordVector w) := wordVector_substituteWord p.sigma w
  simp only [SeedWitness.originalDefect, SeedWitness.returnVector, SeedWitness.extend,
    Occurrence.extend, firstEdge, List.append_nil, wordVector_append,
    hw, sourceIncomingParikhIncrement, map_sub]
  abel

/-- Under the SAME actual occurrence choices, the difference of two
original histories is transported by ORIGINAL M. Additive digits cancel. -/
theorem SeedWitness.originalDefect_difference_extend {p : SourceData}
    (s t : SeedWitness p) (same : s.state = t.state) (ij : pE p × pE p)
    (parents : Parents s.state ij) :
    (s.extend ij parents).originalDefect -
        (t.extend ij (same ▸ parents)).originalDefect =
      sourceOriginalAction p (s.originalDefect-t.originalDefect) := by
  rw [s.originalDefect_extend, t.originalDefect_extend, map_sub]
  abel

/-- Keep global return separate from local q in history comparisons.
If their global return agrees, taking the same actual child preserves that
agreement as well as the common geometric state. -/
theorem SeedWitness.same_return_extend {p : SourceData} (s t : SeedWitness p)
    (same : s.state = t.state) (sameReturn : s.globalReturn = t.globalReturn)
    (ij : pE p × pE p) (parents : Parents s.state ij) :
    (s.extend ij parents).state = (t.extend ij (same ▸ parents)).state ∧
      (s.extend ij parents).globalReturn = (t.extend ij (same ▸ parents)).globalReturn := by
  constructor
  · rw [s.extend_state, t.extend_state, same]
  · rw [s.extend_globalReturn, t.extend_globalReturn, sameReturn]

/-- A computable literal-history constructor. Successful output keeps all
four ordered occurrence prefixes and the original return witness at every
step. Parent compatibility is checked, rather than supplied by choice. -/
def SeedWitness.extendAlong? {p : SourceData} :
    SeedWitness p → List (pE p × pE p) → Option (SeedWitness p)
  | s, [] => some s
  | s, ij::es => if h : Parents s.state ij then
      (s.extend ij h).extendAlong? es else none

/-- The finite affine-memory theorem computes the ORIGINAL count payload
of this same literal source-history constructor, at arbitrary depth. -/
theorem SeedWitness.extendAlong_original_counts {p : SourceData} :
    ∀ (es : List (pE p × pE p)) (s t : SeedWitness p), s.extendAlong? es = some t →
      (fun a => (t.originalDefect a : ℚ)) =
        OriginalHistoryMemory.run (sourceOriginalRationalAction p) (sourceOriginalRationalDigit p)
          es (fun a => (s.originalDefect a : ℚ)) := by
  intro es
  induction es with
  | nil =>
    intro s t h
    have ht : s = t := Option.some.inj h
    subst t
    rfl
  | cons ij es ih =>
    intro s t h
    simp only [SeedWitness.extendAlong?] at h
    split_ifs at h with parents
    · rw [ih (s.extend ij parents) t h]
      change OriginalHistoryMemory.run _ _ es _ = OriginalHistoryMemory.run _ _ es _
      congr 1
      rw [sourceOriginalRationalAction_cast, s.originalDefect_extend]
      ext a
      simp [sourceOriginalRationalDigit]

end SourcePairReturn

/-- A candidate carrier C may be arbitrary. Its generators are genuine
history collisions in C, with their literal source witnesses retained. -/
def sourceHistoryDifferences (p : SourceData) (C : Set (SourcePairReturn.State p)) :
    Set (StrandLattice (Fin p.N)) :=
  {D | ∃ s t : SourcePairReturn.SeedWitness p,
    s.state ∈ C ∧ s.state = t.state ∧ D = s.originalDefect-t.originalDefect}

/-- Incidence saturation of the ORIGINAL history differences. This is an
additive subgroup of Z^N, not the state space of an overlap automaton. -/
def sourceHistoryCarrier (p : SourceData) (C : Set (SourcePairReturn.State p)) :
    AddSubgroup (StrandLattice (Fin p.N)) :=
  AddSubgroup.closure {D | ∃ n : ℕ, ∃ h ∈ sourceHistoryDifferences p C,
    D = ((sourceOriginalAction p)^[n]) h}

theorem sourceHistoryDifference_weight_zero (p : SourceData)
    (C : Set (SourcePairReturn.State p)) {D : StrandLattice (Fin p.N)}
    (member : D ∈ sourceHistoryDifferences p C) : sourceOriginalWeight p D = 0 := by
  obtain ⟨s,t,_,same,rfl⟩ := member
  change sourceOriginalWeightHom p (s.originalDefect-t.originalDefect) = 0
  rw [map_sub]
  change sourceOriginalWeight p s.originalDefect - sourceOriginalWeight p t.originalDefect = 0
  rw [s.originalDefect_weight, t.originalDefect_weight, same, sub_self]

theorem sourceOriginalAction_preserves_weight_kernel (p : SourceData)
    {D : StrandLattice (Fin p.N)} (zero : sourceOriginalWeight p D = 0) :
    sourceOriginalWeight p (sourceOriginalAction p D) = 0 := by
  change sourceOriginalWeight p ((incidenceMatrixInt p.sigma).mulVec D) = 0
  rw [sourceOriginalWeight_incidence, zero]
  ext i
  simp [rationalBetaMul, qcoeff]

/-- Every retained history-memory direction is annihilated by the actual
length map BEFORE any Archimedean or adic observation is selected. -/
theorem sourceHistoryCarrier_le_kernel (p : SourceData)
    (C : Set (SourcePairReturn.State p)) :
    sourceHistoryCarrier p C ≤ (sourceOriginalWeightHom p).ker := by
  apply (AddSubgroup.closure_le _).mpr
  rintro D ⟨n,h,hh,rfl⟩
  change sourceOriginalWeight p (((sourceOriginalAction p)^[n]) h) = 0
  induction n with
  | zero => exact sourceHistoryDifference_weight_zero p C hh
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact sourceOriginalAction_preserves_weight_kernel p ih

theorem sourceHistoryCarrier_nonzero_of_difference (p : SourceData)
    (C : Set (SourcePairReturn.State p)) {D : StrandLattice (Fin p.N)}
    (member : D ∈ sourceHistoryDifferences p C) (nonzero : D ≠ 0) :
    sourceHistoryCarrier p C ≠ ⊥ := by
  intro trivial
  have hm : D ∈ sourceHistoryCarrier p C :=
    AddSubgroup.subset_closure ⟨0,D,member,rfl⟩
  rw [trivial, AddSubgroup.mem_bot] at hm
  exact nonzero hm

theorem sourceHistoryCarrier_invariant (p : SourceData)
    (C : Set (SourcePairReturn.State p)) :
    sourceHistoryCarrier p C ≤ (sourceHistoryCarrier p C).comap (sourceOriginalAction p) := by
  apply (AddSubgroup.closure_le _).mpr
  rintro D ⟨n,h,hh,rfl⟩
  change sourceOriginalAction p (((sourceOriginalAction p)^[n]) h) ∈ sourceHistoryCarrier p C
  apply AddSubgroup.subset_closure
  exact ⟨n+1,h,hh, by rw [Function.iterate_succ_apply']⟩

/-- Nonzero memory has an ACTUAL finite pair of source histories. Closing
under M and addition cannot manufacture it from identically zero collisions. -/
theorem sourceHistoryCarrier_eq_bot_iff (p : SourceData)
    (C : Set (SourcePairReturn.State p)) :
    sourceHistoryCarrier p C = ⊥ ↔
      ∀ s t : SourcePairReturn.SeedWitness p, s.state ∈ C → s.state = t.state →
        s.originalDefect = t.originalDefect := by
  constructor
  · intro trivial s t member same
    by_contra different
    exact sourceHistoryCarrier_nonzero_of_difference p C
      ⟨s,t,member,same,rfl⟩ (sub_ne_zero.mpr different) trivial
  · intro single
    apply le_antisymm ?_ bot_le
    apply (AddSubgroup.closure_le _).mpr
    rintro D ⟨n,h,⟨s,t,member,same,rfl⟩,rfl⟩
    rw [single s t member same, sub_self]
    change ((sourceOriginalAction p)^[n]) 0 = 0
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

theorem sourceHistoryCarrier_eq_bot_of_irreducible (p : SourceData)
    (irreducible : Irreducible ((incidenceMatrixInt p.sigma).charpoly.map (Int.castRingHom ℚ)))
    (C : Set (SourcePairReturn.State p)) : sourceHistoryCarrier p C = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro D member
  exact sourceOriginalWeight_kernel_zero_of_irreducible p irreducible
    (sourceHistoryCarrier_le_kernel p C member)

/-- A literal count discrepancy forces reducibility of the ORIGINAL
incidence characteristic polynomial, uniformly for units and nonunits. -/
theorem sourceHistoryDifference_forces_original_reducibility (p : SourceData)
    (C : Set (SourcePairReturn.State p)) {D : StrandLattice (Fin p.N)}
    (member : D ∈ sourceHistoryDifferences p C) (nonzero : D ≠ 0) :
    ¬ Irreducible ((incidenceMatrixInt p.sigma).charpoly.map (Int.castRingHom ℚ)) := by
  intro irreducible
  exact nonzero (sourceOriginalWeight_kernel_zero_of_irreducible p irreducible
    (sourceHistoryDifference_weight_zero p C member))

/-- In the zero-carrier case, any explicit representative witnesses obey
the exact ORIGINAL affine transition. No history choice or field inverse
is used to invent a representative. -/
theorem sourceRepresentative_original_transition (p : SourceData)
    (C : Set (SourcePairReturn.State p)) (trivial : sourceHistoryCarrier p C = ⊥)
    (s t : SourcePairReturn.SeedWitness p) (ij : pE p × pE p)
    (parents : SourcePairReturn.Parents s.state ij) (member : t.state ∈ C)
    (target : t.state = SourcePairReturn.child p s.state ij) :
    t.originalDefect = sourceOriginalAction p s.originalDefect +
      sourceIncomingParikhIncrement p ij.1 ij.2 := by
  have same : t.state = (s.extend ij parents).state := by
    rw [s.extend_state, target]
  have he := (sourceHistoryCarrier_eq_bot_iff p C).mp trivial t
    (s.extend ij parents) member same
  rw [he, s.originalDefect_extend]

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
