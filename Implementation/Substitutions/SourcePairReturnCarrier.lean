import Implementation.Substitutions.SourceTilingInstance
import Foundations.Substitutions.NeighborArith

/-!
# Indexed paired dynamics on the general exact adelic return carrier

The authoritative displacement is in the existing rational power basis. Its
Archimedean and adic coordinates are obtained by the existing single diagonal
realization. Every child retains both occurrence indices. The real inequality
below is only the Archimedean overlap guard; it does not replace the adelic state.
-/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
namespace SourcePairReturn

open Foundations Foundations.Substitutions Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics Foundations.Substitutions.Dynamics.ExactQCarrier
open Foundations.Substitutions.Geometry.ExactGamma
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Spectral.BetaPrimary Foundations.Spectral
open Foundations.Substitutions.Geometry.AdelicRepresentation.GeometricRealization

@[ext] structure State (p : SourceData) where
  plus : Fin p.N
  minus : Fin p.N
  displacement : QCoordinateState p.rel.length
  deriving DecidableEq

/-- Actual tile coincidence includes label agreement, not just zero displacement. -/
def Coincident {p : SourceData} (s : State p) : Prop :=
  s.plus = s.minus ∧ s.displacement = 0

instance {p : SourceData} (s : State p) : Decidable (Coincident s) :=
  inferInstanceAs (Decidable (_ ∧ _))

def Overlap {p : SourceData} (s : State p) : Prop :=
  p.expanding.value s.displacement < p.perronData.omega_dual s.plus ∧
  -p.perronData.omega_dual s.minus < p.expanding.value s.displacement

def InReturnCarrier {p : SourceData} (s : State p) : Prop :=
  s.displacement ∈ sourceLocalizedGroup p

def Parents {p : SourceData} (s : State p) (ij : pE p × pE p) : Prop :=
  pparent p ij.1 = s.plus ∧ pparent p ij.2 = s.minus

instance {p : SourceData} (s : State p) (ij : pE p × pE p) : Decidable (Parents s ij) :=
  inferInstanceAs (Decidable (_ ∧ _))

def child (p : SourceData) (s : State p) (ij : pE p × pE p) : State p where
  plus := pletter p ij.1
  minus := pletter p ij.2
  displacement := rationalBetaMul p.ring s.displacement +
    digitQ p ((pL p).get ij.2) - digitQ p ((pL p).get ij.1)

theorem child_physical (p : SourceData) (s : State p) (ij : pE p × pE p) :
    p.expanding.value (child p s ij).displacement =
      p.domain.β * p.expanding.value s.displacement +
      p.expanding.value (digitQ p ((pL p).get ij.2)) -
      p.expanding.value (digitQ p ((pL p).get ij.1)) := by
  simp only [child, map_sub, map_add, p.expanding.beta, p.lam_eq]

theorem child_mem_return (p : SourceData) (s : State p) (hs : InReturnCarrier s)
    (ij : pE p × pE p) : InReturnCarrier (child p s ij) := by
  have hb := rationalBetaMul_mem_betaLocalizedReturnCarrier p.ring p.sigma
    (finAlphabetTable p.N) p.weight p.nonErasing p.weightTransport hs
  exact (sourceLocalizedGroup p).sub_mem
    ((sourceLocalizedGroup p).add_mem hb (digitQ_mem p _)) (digitQ_mem p _)

/-- The SAME exact update in the full Archimedean–adic target. -/
theorem child_adelic (p : SourceData) (s : State p) (ij : pE p × pE p) :
    sourceGammaTranslation p (child p s ij).displacement =
      sourceMTInflate p (sourceGammaTranslation p s.displacement) +
      sourceGammaTranslation p (digitQ p ((pL p).get ij.2)) -
      sourceGammaTranslation p (digitQ p ((pL p).get ij.1)) := by
  have ha (x y : QCoordinateState p.rel.length) :
      sourceGammaTranslation p (x+y) = sourceGammaTranslation p x + sourceGammaTranslation p y :=
    congrArg Subtype.val ((sourceArithmeticEmbedding p).map_add x y)
  have hs (x y : QCoordinateState p.rel.length) :
      sourceGammaTranslation p (x-y) = sourceGammaTranslation p x - sourceGammaTranslation p y :=
    congrArg Subtype.val ((sourceArithmeticEmbedding p).map_sub x y)
  change sourceGammaTranslation p (rationalBetaMul p.ring s.displacement +
    digitQ p ((pL p).get ij.2) - digitQ p ((pL p).get ij.1)) = _
  rw [hs, ha, rationalBetaMul_eq_ratAct, sourceGammaTranslation_ratAct]

/-- Positive reference weight fixes the orientation of the power-basis evaluation.
This works even when a source's weights use the opposite algebraic normalization. -/
def referenceWeight (p : SourceData) : QCoordinateState p.rel.length :=
  rationalizeZVector p.rel.length (p.weight (unitLetter p))

def positiveTest (p : SourceData) (O : SignOracle p.rel)
    (q : QCoordinateState p.rel.length) : Bool :=
  if posTest O (referenceWeight p) then posTest O q else posTest O (-q)

theorem positiveTest_iff (p : SourceData) (O : SignOracle p.rel) (hO : O.Correct p.domain)
    (q : QCoordinateState p.rel.length) :
    positiveTest p O q = true ↔ 0 < p.expanding.value q := by
  obtain ⟨c, hc0, hc⟩ := source_value_scale_ne_zero p
  have he (v : QCoordinateState p.rel.length) : p.expanding.value v = c * qeval p.domain.β v := hc v
  have href : 0 < c * qeval p.domain.β (referenceWeight p) := by
    rw [← he, referenceWeight, p.expanding.letter]
    exact p.perronData.omega_dual_pos _
  rcases lt_or_gt_of_ne hc0 with hcn | hcp
  · have hr : ¬ 0 < qeval p.domain.β (referenceWeight p) := by nlinarith
    have ht : posTest O (referenceWeight p) = false := by
      apply Bool.eq_false_iff.mpr
      intro ht
      exact hr ((posTest_iff O p.domain hO _).1 ht)
    simp only [positiveTest, ht, Bool.false_eq_true, ↓reduceIte,
      posTest_iff O p.domain hO, qeval_neg, he]
    constructor <;> intro h <;> nlinarith
  · have hr : 0 < qeval p.domain.β (referenceWeight p) := by nlinarith
    have ht := (posTest_iff O p.domain hO _).2 hr
    simp only [positiveTest, ht, ↓reduceIte, posTest_iff O p.domain hO, he]
    constructor <;> intro h <;> nlinarith

def overlapTest (p : SourceData) (O : SignOracle p.rel) (s : State p) : Bool :=
  positiveTest p O (rationalizeZVector p.rel.length (p.weight s.plus) - s.displacement) &&
  positiveTest p O (rationalizeZVector p.rel.length (p.weight s.minus) + s.displacement)

theorem overlapTest_iff (p : SourceData) (O : SignOracle p.rel) (hO : O.Correct p.domain)
    (s : State p) : overlapTest p O s = true ↔ Overlap s := by
  simp only [overlapTest, Bool.and_eq_true, positiveTest_iff p O hO,
    map_sub, map_add, p.expanding.letter, Overlap]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

/-- Every occurrence pair is retained, including distinct pairs with one target. -/
def indexPairs (p : SourceData) : List (pE p × pE p) :=
  (List.finRange (pL p).length).flatMap fun i =>
    (List.finRange (pL p).length).map fun j => (i,j)

@[simp] theorem mem_indexPairs (p : SourceData) (ij : pE p × pE p) :
    ij ∈ indexPairs p := by
  rcases ij with ⟨i,j⟩
  simp [indexPairs]

def children (p : SourceData) (O : SignOracle p.rel) (s : State p) :
    List ((pE p × pE p) × State p) :=
  (indexPairs p).filterMap fun ij =>
    if Parents s ij ∧ overlapTest p O (child p s ij) = true then
      some (ij, child p s ij) else none

theorem mem_children_iff (p : SourceData) (O : SignOracle p.rel) (hO : O.Correct p.domain)
    (s t : State p) (ij : pE p × pE p) :
    (ij,t) ∈ children p O s ↔ Parents s ij ∧ Overlap (child p s ij) ∧ t = child p s ij := by
  unfold children
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨ab, _, hab⟩
    split_ifs at hab with h
    · simp only [Option.some.injEq, Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, ht⟩
      exact ⟨h.1, (overlapTest_iff p O hO _).1 h.2, ht.symm⟩
  · rintro ⟨hp, ho, rfl⟩
    refine ⟨ij, mem_indexPairs p ij, ?_⟩
    simp [hp, (overlapTest_iff p O hO _).2 ho]

/-! ## Literal joint-source witnesses -/

/-- Exact weight of a source word, before choosing any completion. -/
def wordQ (p : SourceData) (w : List (Fin p.N)) : QCoordinateState p.rel.length :=
  rationalizeZVector p.rel.length (wordPowerBasisVector p.rel.length p.weight w)

theorem wordQ_mem (p : SourceData) (w : List (Fin p.N)) :
    wordQ p w ∈ sourceLocalizedGroup p := word_mem p w

theorem wordQ_append (p : SourceData) (u v : List (Fin p.N)) :
    wordQ p (u++v) = wordQ p u + wordQ p v := by
  unfold wordQ
  rw [← latticePowerBasisVector_wordVector p.rel.length (finAlphabetTable p.N) p.weight,
    wordVector_append, latticePowerBasisVector_add, rationalizeZVector_zadd']
  rw [latticePowerBasisVector_wordVector, latticePowerBasisVector_wordVector]

theorem wordQ_substitute (p : SourceData) (w : List (Fin p.N)) :
    wordQ p (Foundations.WordSubstitution.substituteWord p.sigma w) = rationalBetaMul p.ring (wordQ p w) := by
  unfold wordQ
  rw [← latticePowerBasisVector_wordVector p.rel.length (finAlphabetTable p.N) p.weight,
    wordVector_substituteWord,
    latticePowerBasisVector_incidence_of_weightTransport p.ring _ _ _ p.weightTransport,
    ← rationalBetaMul_rationalizeZVector p.ring, latticePowerBasisVector_wordVector]

/-- One literal occurrence: both ordered sides of the cut are retained. -/
structure Occurrence (p : SourceData) (w : List (Fin p.N)) where
  pre : List (Fin p.N)
  label : Fin p.N
  suffix : List (Fin p.N)
  split : w = pre ++ [label] ++ suffix

/-- Substitution of a literal occurrence along one actual source occurrence edge. -/
def Occurrence.extend {p : SourceData} {w : List (Fin p.N)} (o : Occurrence p w)
    (e : PrefixSuffixStep (Fin p.N)) (hp : e.parent = o.label) (he : e.Valid p.sigma) :
    Occurrence p (Foundations.WordSubstitution.substituteWord p.sigma w) where
  pre := Foundations.WordSubstitution.substituteWord p.sigma o.pre ++ e.pre
  label := e.letter
  suffix := e.suffix ++ Foundations.WordSubstitution.substituteWord p.sigma o.suffix
  split := by
    calc
      Foundations.WordSubstitution.substituteWord p.sigma w = Foundations.WordSubstitution.substituteWord p.sigma (o.pre ++ [o.label] ++ o.suffix) :=
        congrArg (Foundations.WordSubstitution.substituteWord p.sigma) o.split
      _ = _ := by
        rw [Foundations.WordSubstitution.substituteWord_append, Foundations.WordSubstitution.substituteWord_append, Foundations.WordSubstitution.substituteWord_singleton, ← hp, he]
        simp [List.append_assoc]

/-- The first occurrence is used on BOTH copies of the same-label return witness. -/
def firstEdge (p : SourceData) (a : Fin p.N) : PrefixSuffixStep (Fin p.N) where
  parent := a
  letter := (p.sigma a).head (p.nonErasing.image_ne_nil a)
  pre := []
  suffix := (p.sigma a).tail

theorem firstEdge_valid (p : SourceData) (a : Fin p.N) : (firstEdge p a).Valid p.sigma := by
  obtain ⟨b,bs,h⟩ := List.exists_cons_of_ne_nil (p.nonErasing.image_ne_nil a)
  simp [PrefixSuffixStep.Valid, firstEdge, h]

/-- All four occurrences are in ONE actual iterate of ONE original source letter. -/
structure SeedWitness (p : SourceData) where
  depth : ℕ
  ancestor : Fin p.N
  plus : Occurrence p (Foundations.WordSubstitution.substituteIterate p.sigma depth ancestor)
  minus : Occurrence p (Foundations.WordSubstitution.substituteIterate p.sigma depth ancestor)
  returnLeft : Occurrence p (Foundations.WordSubstitution.substituteIterate p.sigma depth ancestor)
  returnRight : Occurrence p (Foundations.WordSubstitution.substituteIterate p.sigma depth ancestor)
  sameReturnLabel : returnLeft.label = returnRight.label

/-- Global return translation, kept distinct from local overlap separation. -/
def SeedWitness.globalReturn {p : SourceData} (s : SeedWitness p) :
    QCoordinateState p.rel.length := wordQ p s.returnLeft.pre - wordQ p s.returnRight.pre

def SeedWitness.state {p : SourceData} (s : SeedWitness p) : State p where
  plus := s.plus.label
  minus := s.minus.label
  displacement := wordQ p s.minus.pre - wordQ p s.plus.pre - s.globalReturn

theorem SeedWitness.mem_return {p : SourceData} (s : SeedWitness p) :
    InReturnCarrier s.state :=
  (sourceLocalizedGroup p).sub_mem
    ((sourceLocalizedGroup p).sub_mem (wordQ_mem p _) (wordQ_mem p _))
    ((sourceLocalizedGroup p).sub_mem (wordQ_mem p _) (wordQ_mem p _))

/-- The source witness itself extends, not just its arithmetic coordinates. -/
def SeedWitness.extend {p : SourceData} (s : SeedWitness p) (ij : pE p × pE p)
    (hp : Parents s.state ij) : SeedWitness p where
  depth := s.depth+1
  ancestor := s.ancestor
  plus := s.plus.extend ((pL p).get ij.1) hp.1
    ((finAlphabetTable p.N).mem_steps_decomposition p.sigma (List.get_mem _ _))
  minus := s.minus.extend ((pL p).get ij.2) hp.2
    ((finAlphabetTable p.N).mem_steps_decomposition p.sigma (List.get_mem _ _))
  returnLeft := s.returnLeft.extend (firstEdge p s.returnLeft.label) rfl
    (firstEdge_valid p _)
  returnRight := s.returnRight.extend (firstEdge p s.returnLeft.label)
    s.sameReturnLabel (firstEdge_valid p _)
  sameReturnLabel := rfl

@[simp] theorem wordQ_nil (p : SourceData) : wordQ p [] = 0 := by
  ext i
  simp [wordQ, wordPowerBasisVector, rationalizeZVector, zcoeff, zzero]

theorem SeedWitness.extend_globalReturn {p : SourceData} (s : SeedWitness p)
    (ij : pE p × pE p) (hp : Parents s.state ij) :
    (s.extend ij hp).globalReturn = rationalBetaMul p.ring s.globalReturn := by
  simp only [SeedWitness.extend, SeedWitness.globalReturn, Occurrence.extend, firstEdge,
    wordQ_append, wordQ_nil, add_zero, wordQ_substitute]
  exact (rationalBetaMul_sub p.ring _ _).symm

theorem SeedWitness.extend_state {p : SourceData} (s : SeedWitness p)
    (ij : pE p × pE p) (hp : Parents s.state ij) :
    (s.extend ij hp).state = child p s.state ij := by
  have hg := s.extend_globalReturn ij hp
  apply State.ext
  · rfl
  · rfl
  · change wordQ p (Foundations.WordSubstitution.substituteWord p.sigma s.minus.pre ++ ((pL p).get ij.2).pre) -
      wordQ p (Foundations.WordSubstitution.substituteWord p.sigma s.plus.pre ++ ((pL p).get ij.1).pre) -
      (s.extend ij hp).globalReturn =
        rationalBetaMul p.ring (wordQ p s.minus.pre - wordQ p s.plus.pre - s.globalReturn) +
        digitQ p ((pL p).get ij.2) - digitQ p ((pL p).get ij.1)
    rw [hg, wordQ_append, wordQ_append, wordQ_substitute, wordQ_substitute,
      rationalBetaMul_sub, rationalBetaMul_sub]
    change _ = _ + wordQ p _ - wordQ p _
    abel

/-- Every indexed overlapping child has its own literal same-source return witness. -/
theorem child_has_source_witness (p : SourceData) (O : SignOracle p.rel)
    (hO : O.Correct p.domain) (s : SeedWitness p) (t : State p) (ij : pE p × pE p)
    (ht : (ij,t) ∈ children p O s.state) :
    ∃ w : SeedWitness p, w.state = t ∧ Overlap w.state := by
  obtain ⟨hp, hov, rfl⟩ := (mem_children_iff p O hO s.state t ij).1 ht
  exact ⟨s.extend ij hp, s.extend_state ij hp, by rw [s.extend_state ij hp]; exact hov⟩

#print axioms SeedWitness.extend_state
#print axioms child_has_source_witness

/-! ## Simultaneous Archimedean and adic transport along the same history -/

def evolve (p : SourceData) (edges : ℕ → pE p × pE p) : ℕ → State p → State p
  | 0, s => s
  | n+1, s => child p (evolve p edges n s) (edges n)

theorem evolve_difference (p : SourceData) (edges : ℕ → pE p × pE p)
    (s t : State p) (n : ℕ) :
    (evolve p edges n s).displacement - (evolve p edges n t).displacement =
      rationalBetaPowMul p.ring n (s.displacement-t.displacement) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (rationalBetaMul p.ring (evolve p edges n s).displacement + _ - _) -
      (rationalBetaMul p.ring (evolve p edges n t).displacement + _ - _) = _
    calc
      _ = rationalBetaMul p.ring ((evolve p edges n s).displacement -
          (evolve p edges n t).displacement) := by rw [rationalBetaMul_sub]; abel
      _ = _ := by rw [ih]; rfl

theorem gamma_beta_pow (p : SourceData) (q : QCoordinateState p.rel.length) (n : ℕ) :
    sourceGammaTranslation p (rationalBetaPowMul p.ring n q) =
      (sourceMTInflate p)^[n] (sourceGammaTranslation p q) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rationalBetaPowMul_succ, rationalBetaMul_eq_ratAct,
      sourceGammaTranslation_ratAct, ih, Function.iterate_succ_apply']

theorem physical_difference (p : SourceData) (edges : ℕ → pE p × pE p)
    (s t : State p) (n : ℕ) :
    p.expanding.value ((evolve p edges n s).displacement -
      (evolve p edges n t).displacement) =
      p.domain.β^n * p.expanding.value (s.displacement-t.displacement) := by
  rw [evolve_difference]
  induction n with
  | zero => simp
  | succ n ih => rw [rationalBetaPowMul_succ, p.expanding.beta, p.lam_eq, ih, pow_succ]; ring

/-- The same difference tends to zero in the full contracting representation:
all stable Archimedean coordinates AND all β-primary adic coordinates. -/
theorem adelic_difference_tendsto_zero (p : SourceData) (edges : ℕ → pE p × pE p)
    (s t : State p) :
    Filter.Tendsto (fun n => sourceGammaTranslation p
      ((evolve p edges n s).displacement - (evolve p edges n t).displacement))
      Filter.atTop (nhds 0) := by
  simp only [evolve_difference, gamma_beta_pow]
  exact sourceMTInflate_iterates_tendsto_zero p _
    (sourceArithmeticEmbedding p (s.displacement-t.displacement)).property

/-- In contrast, a nonzero expanding coordinate becomes arbitrarily distant.
Both conclusions describe the SAME exact algebraic difference. -/
theorem archimedean_difference_tendsto_atTop (p : SourceData)
    (edges : ℕ → pE p × pE p) (s t : State p)
    (h : p.expanding.value (s.displacement-t.displacement) ≠ 0) :
    Filter.Tendsto (fun n => |p.expanding.value
      ((evolve p edges n s).displacement - (evolve p edges n t).displacement)|)
      Filter.atTop Filter.atTop := by
  have hp := (tendsto_pow_atTop_atTop_of_one_lt p.domain.one_lt).atTop_mul_const
    (abs_pos.mpr h)
  have he : (fun n => |p.expanding.value
      ((evolve p edges n s).displacement - (evolve p edges n t).displacement)|) =
      (fun n => p.domain.β^n * |p.expanding.value (s.displacement-t.displacement)|) := by
    funext n
    rw [physical_difference, abs_mul, abs_of_pos (pow_pos (lt_trans zero_lt_one p.domain.one_lt) n)]
  rw [he]
  exact hp

/-! ## Direct connection to the existing exact return/contact constructor -/

def integralState (p : SourceData) (a b : Fin p.N) (z : ZVector) :
    ExactReturnCarrierState (Fin p.N × Fin p.N) Unit p.ring :=
  ⟨(a,b), (), z⟩

def occurrenceEdge (p : SourceData) (ij : pE p × pE p) :
    ExactReturnCarrierEdge (Fin p.N × Fin p.N) Unit p.ring where
  sourcePhase := (pparent p ij.1, pparent p ij.2)
  sourceContact := ()
  targetPhase := (pletter p ij.1, pletter p ij.2)
  targetContact := ()
  leftPrefix := wordPowerBasisVector p.rel.length p.weight ((pL p).get ij.2).pre
  rightPrefix := wordPowerBasisVector p.rel.length p.weight ((pL p).get ij.1).pre
  -- The global seed return is stored by SeedWitness.globalReturn; along a
  -- descendant step it is multiplied by β, with no new additive return.
  returnVector := zzero p.rel.length

theorem occurrenceEdge_follows (p : SourceData) (a b : Fin p.N) (z : ZVector)
    (ij : pE p × pE p) :
    (occurrenceEdge p ij).Follows (integralState p a b z) ↔
      Parents (⟨a,b,rationalizeZVector p.rel.length z⟩ : State p) ij := by
  simp [ExactReturnCarrierEdge.Follows, occurrenceEdge, integralState, Parents]

theorem occurrenceEdge_digit (p : SourceData) (ij : pE p × pE p) :
    (occurrenceEdge p ij).qDefectDigit =
      digitQ p ((pL p).get ij.2) - digitQ p ((pL p).get ij.1) := by
  unfold ExactReturnCarrierEdge.qDefectDigit ExactReturnCarrierEdge.defectDigit occurrenceEdge
  exact rationalizeZVector_zsub _ _ _

/-- The paired update is the faithful rational view of the existing exact
integral return carrier update. No replacement state representation is introduced. -/
theorem occurrenceEdge_advance (p : SourceData) (a b : Fin p.N) (z : ZVector)
    (ij : pE p × pE p) :
    (exactReturnCarrierAdvance p.ring (occurrenceEdge p ij) (integralState p a b z)).qDefect =
      (child p ⟨a,b,rationalizeZVector p.rel.length z⟩ ij).displacement := by
  rw [qDefect_exactReturnCarrierAdvance, rationalBetaAffineStep, occurrenceEdge_digit]
  change rationalBetaMul p.ring (rationalizeZVector p.rel.length z) + (_ - _) =
    rationalBetaMul p.ring (rationalizeZVector p.rel.length z) + _ - _
  abel

#print axioms adelic_difference_tendsto_zero
#print axioms archimedean_difference_tendsto_atTop
#print axioms occurrenceEdge_advance

/-! ## The global return is an existing intrinsic return witness -/

theorem Occurrence.index_lt {p : SourceData} {w : List (Fin p.N)} (o : Occurrence p w) :
    o.pre.length < w.length := by
  have h := congrArg List.length o.split
  simp only [List.length_append, List.length_singleton] at h
  omega

theorem Occurrence.take_pre {p : SourceData} {w : List (Fin p.N)} (o : Occurrence p w) :
    w.take o.pre.length = o.pre := by
  calc
    _ = (o.pre ++ [o.label] ++ o.suffix).take o.pre.length :=
      congrArg (fun u : List (Fin p.N) => u.take o.pre.length) o.split
    _ = _ := by simp [List.append_assoc]

theorem Occurrence.label_at {p : SourceData} {w : List (Fin p.N)} (o : Occurrence p w) :
    w[o.pre.length]'o.index_lt = o.label := by
  have h : w[o.pre.length]? = some o.label := by
    calc
      _ = (o.pre ++ [o.label] ++ o.suffix)[o.pre.length]? :=
        congrArg (fun u : List (Fin p.N) => u[o.pre.length]?) o.split
      _ = _ := by simp [List.append_assoc]
  simpa only [List.getElem?_eq_getElem o.index_lt, Option.some.injEq] using h

def SeedWitness.returnVector {p : SourceData} (s : SeedWitness p) : StrandLattice (Fin p.N) :=
  wordVector s.returnLeft.pre - wordVector s.returnRight.pre

/-- A witness in the library's intrinsic legal-return definition, not merely
membership in an arithmetic module. -/
def SeedWitness.intrinsicReturn {p : SourceData} (s : SeedWitness p) :
    SubstitutionRecurrence.ReturnWitness p.sigma s.returnVector where
  root := s.ancestor
  depth := s.depth
  left := s.returnRight.pre.length
  right := s.returnLeft.pre.length
  left_lt := s.returnRight.index_lt
  right_lt := s.returnLeft.index_lt
  sameLabel := by
    rw [s.returnRight.label_at, s.returnLeft.label_at]
    exact s.sameReturnLabel.symm
  vector := by
    simp only [CoincidenceWitness.wordStrand_vertex, s.returnRight.take_pre,
      s.returnLeft.take_pre, SeedWitness.returnVector]

/-- The global translation is the exact weight image of that same witness. -/
theorem SeedWitness.globalReturn_exact {p : SourceData} (s : SeedWitness p) :
    s.globalReturn = rationalizeZVector p.rel.length
      (latticePowerBasisVector p.rel.length (finAlphabetTable p.N) p.weight s.returnVector) := by
  unfold SeedWitness.globalReturn SeedWitness.returnVector wordQ
  rw [latticePowerBasisVector_sub, rationalizeZVector_zsub,
    latticePowerBasisVector_wordVector, latticePowerBasisVector_wordVector]

theorem SeedWitness.globalReturn_mem {p : SourceData} (s : SeedWitness p) :
    s.globalReturn ∈ sourceLocalizedGroup p := by
  rw [s.globalReturn_exact]
  exact rationalizedReturn_mem_betaLocalizedReturnCarrier p.ring p.sigma
    (finAlphabetTable p.N) p.weight
    (SubstitutionRecurrence.witness_mem_returnLattice s.intrinsicReturn)

/-- The integral displacement payload used by the existing return constructor. -/
def SeedWitness.integralDefect {p : SourceData} (s : SeedWitness p) : ZVector :=
  zsub p.rel.length
    (zsub p.rel.length
      (wordPowerBasisVector p.rel.length p.weight s.minus.pre)
      (wordPowerBasisVector p.rel.length p.weight s.plus.pre))
    (zsub p.rel.length
      (wordPowerBasisVector p.rel.length p.weight s.returnLeft.pre)
      (wordPowerBasisVector p.rel.length p.weight s.returnRight.pre))

theorem SeedWitness.integralDefect_exact {p : SourceData} (s : SeedWitness p) :
    rationalizeZVector p.rel.length s.integralDefect = s.state.displacement := by
  simp only [SeedWitness.integralDefect, rationalizeZVector_zsub,
    SeedWitness.state, SeedWitness.globalReturn, wordQ]

#print axioms SeedWitness.globalReturn_mem
#print axioms SeedWitness.integralDefect_exact

/-! ## The exact update at any prime, including unit directions -/

/-- All adic observations are maps of the SAME exact Q(β) payload. The
β-primary MT product selects contracting factors; this observation is available
at every prime and does not discard its unit directions. -/
noncomputable def adicView (p : SourceData) (prime : ℕ) [Fact prime.Prime] :
    QCoordinateState p.rel.length →+ (Fin p.rel.length → ℚ_[prime]) where
  toFun q := fun i => (q i : ℚ_[prime])
  map_zero' := by ext i; simp
  map_add' q r := by ext i; simp

theorem adicView_beta (p : SourceData) (prime : ℕ) [Fact prime.Prime]
    (q : QCoordinateState p.rel.length) :
    adicView p prime (rationalBetaMul p.ring q) =
      act prime (betaCompanionMatrix p.ring) (adicView p prime q) := by
  rw [rationalBetaMul_eq_ratAct]
  exact (act_cast prime (betaCompanionMatrix p.ring) q).symm

theorem child_adic (p : SourceData) (prime : ℕ) [Fact prime.Prime]
    (s : State p) (ij : pE p × pE p) :
    adicView p prime (child p s ij).displacement =
      act prime (betaCompanionMatrix p.ring) (adicView p prime s.displacement) +
      adicView p prime (digitQ p ((pL p).get ij.2)) -
      adicView p prime (digitQ p ((pL p).get ij.1)) := by
  change adicView p prime (rationalBetaMul p.ring s.displacement + _ - _) = _
  rw [map_sub,map_add,adicView_beta]

#print axioms child_adic

#print axioms child_adelic
#print axioms mem_children_iff
end SourcePairReturn
end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
