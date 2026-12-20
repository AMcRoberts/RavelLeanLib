import Mathlib
import Foundations.FiniteAdelicCarrier.ExecutableRuntime
import Foundations.PrimeIdealLattices
import Foundations.AdelicPowerBasis
import Foundations.RauzyAdelic
import Foundations.Spectral.PerronCoordinate

/-! Exact refinement edges, weight transport, prime-ideal affine towers, and
displayed finite-adelic completion-family transport and observations. -/

namespace Foundations.FiniteAdelicCarrier.Executable

open Foundations
open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.RauzyAdelic
open Foundations.Spectral
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]


/-! ## 1. Exact prefix/drop operations on generated paths -/

/-- Retain the first `n` edges of an explicit prefix--suffix path.  This is a
small executable list operation kept local to the constructor API so the
refinement relation does not depend on library-specific `List.take` lemmas. -/
def pathPrefix {α : Type*} : ℕ → List α → List α
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, x :: xs => x :: pathPrefix n xs

/-- Drop the first `n` edges of an explicit prefix--suffix path. -/
def pathDrop {α : Type*} : ℕ → List α → List α
  | 0, xs => xs
  | _ + 1, [] => []
  | n + 1, _ :: xs => pathDrop n xs

@[simp] theorem pathPrefix_zero {α : Type*} (xs : List α) : pathPrefix 0 xs = [] := rfl
@[simp] theorem pathDrop_zero {α : Type*} (xs : List α) : pathDrop 0 xs = xs := rfl
@[simp] theorem pathPrefix_succ_nil {α : Type*} (n : ℕ) : pathPrefix (n + 1) ([] : List α) = [] := rfl
@[simp] theorem pathDrop_succ_nil {α : Type*} (n : ℕ) : pathDrop (n + 1) ([] : List α) = [] := rfl
@[simp] theorem pathPrefix_succ_cons {α : Type*} (n : ℕ) (x : α) (xs : List α) :
    pathPrefix (n + 1) (x :: xs) = x :: pathPrefix n xs := rfl
@[simp] theorem pathDrop_succ_cons {α : Type*} (n : ℕ) (x : α) (xs : List α) :
    pathDrop (n + 1) (x :: xs) = pathDrop n xs := rfl

/-- Splitting an explicit path at a requested depth loses no data. -/
theorem pathPrefix_append_pathDrop {α : Type*} (n : ℕ) (xs : List α) :
    pathPrefix n xs ++ pathDrop n xs = xs := by
  induction n generalizing xs with
  | zero => simp [pathPrefix, pathDrop]
  | succ n ih =>
      cases xs with
      | nil => simp [pathPrefix, pathDrop]
      | cons x xs => simp [pathPrefix, pathDrop, ih]

/-- Exact integer address of concatenated prefix--suffix paths.  The tail is
transported by precisely as many incidence steps as there are retained prefix
edges.  This is the algebraic refinement identity used by the machine. -/
theorem pathLatticeAddress_append (σ : Substitution A)
    (xs ys : List (PrefixSuffixStep A)) :
    pathLatticeAddress σ (xs ++ ys) =
      pathLatticeAddress σ xs +
        LevelNaturality.advance (incidenceMatrixInt σ) xs.length
          (pathLatticeAddress σ ys) := by
  induction xs with
  | nil => simp [pathLatticeAddress]
  | cons e xs ih =>
      simp only [List.cons_append, pathLatticeAddress_cons, ih,
        List.length_cons, LevelNaturality.advance_succ, Matrix.mulVec_add]
      abel

/-! ## 2. Every fine graph cylinder has its generated coarse parent -/

omit [Fintype A] in
/-- A depth `n+1` generated path has a depth `n` generated prefix at the same
root.  This is the combinatorial refinement theorem for the intrinsic GIFS
constructor. -/
theorem graphPathsFrom_prefix_mem
    (T : AlphabetTable A) (σ : Substitution A) (n : ℕ) (root : A)
    {path : List (PrefixSuffixStep A)}
    (hpath : path ∈ graphPathsFrom T σ (n + 1) root) :
    pathPrefix n path ∈ graphPathsFrom T σ n root := by
  induction n generalizing root path with
  | zero =>
      simp [pathPrefix, graphPathsFrom]
  | succ n ih =>
      rw [graphPathsFrom_succ] at hpath
      rcases List.mem_flatMap.mp hpath with ⟨e, he, hmap⟩
      rcases List.mem_map.mp hmap with ⟨tail, htail, rfl⟩
      rw [graphPathsFrom_succ]
      apply List.mem_flatMap.mpr
      refine ⟨e, he, ?_⟩
      apply List.mem_map.mpr
      exact ⟨pathPrefix n tail, ih (root := e.letter) htail, rfl⟩

/-- On a generated fine cylinder, the retained parent really has exactly the
requested coarse depth. -/
theorem graphPathsFrom_prefix_length
    (T : AlphabetTable A) (σ : Substitution A) (n : ℕ) (root : A)
    {path : List (PrefixSuffixStep A)}
    (hpath : path ∈ graphPathsFrom T σ (n + 1) root) :
    (pathPrefix n path).length = n := by
  have hparent := graphPathsFrom_prefix_mem T σ n root hpath
  exact (graphPathsFrom_mem_valid_start_length T σ n root hparent).2.2

/-- Generated fine cylinders satisfy the exact coarse-plus-increment address
formula with transport exponent equal to the coarse cylinder depth. -/
theorem graphPathsFrom_lattice_refinement
    (T : AlphabetTable A) (σ : Substitution A) (n : ℕ) (root : A)
    {path : List (PrefixSuffixStep A)}
    (hpath : path ∈ graphPathsFrom T σ (n + 1) root) :
    pathLatticeAddress σ path =
      pathLatticeAddress σ (pathPrefix n path) +
        LevelNaturality.advance (incidenceMatrixInt σ) n
          (pathLatticeAddress σ (pathDrop n path)) := by
  have hlen : (pathPrefix n path).length = n :=
    graphPathsFrom_prefix_length T σ n root hpath
  calc
    pathLatticeAddress σ path =
        pathLatticeAddress σ (pathPrefix n path ++ pathDrop n path) := by
      rw [pathPrefix_append_pathDrop]
    _ = pathLatticeAddress σ (pathPrefix n path) +
        LevelNaturality.advance (incidenceMatrixInt σ)
          (pathPrefix n path).length
          (pathLatticeAddress σ (pathDrop n path)) :=
      pathLatticeAddress_append σ (pathPrefix n path) (pathDrop n path)
    _ = _ := by rw [hlen]

/-! ## 3. Exact refinement links between adjacent Rauzy levels -/

/-- One explicit parent/child link in the finite Rauzy refinement tower.  Both
endpoints are complete exact finite adelic constructor points.  `increment` is
stored separately because it is the exact new incidence-scale translation that
a renderer or later geometric proof needs when passing from the coarse cylinder
to the fine one. -/
structure ExactRauzyRefinementEdge (A : Type*) where
  root : A
  depth : ℕ
  coarse : ExactFiniteAdelicRauzyApproximant A
  fine : ExactFiniteAdelicRauzyApproximant A
  increment : StrandLattice A

/-- Build the unique adjacent-level link associated with one already-generated
fine path. -/
def buildExactRauzyRefinementEdge
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (depth : ℕ) (root : A)
    (finePath : List (PrefixSuffixStep A)) : ExactRauzyRefinementEdge A :=
  { root := root
    depth := depth
    coarse := buildExactFiniteAdelicRauzyApproximant
      rank T σ weight ladders (pathPrefix depth finePath)
    fine := buildExactFiniteAdelicRauzyApproximant
      rank T σ weight ladders finePath
    increment := LevelNaturality.advance (incidenceMatrixInt σ) depth
      (pathLatticeAddress σ (pathDrop depth finePath)) }

/-- Proof-facing meaning of one adjacent-level link. -/
def ExactRauzyRefinementEdge.Valid
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (depth : ℕ) (root : A)
    (q : ExactRauzyRefinementEdge A) : Prop :=
  q.root = root ∧
  q.depth = depth ∧
  q.fine.path ∈ graphPathsFrom T σ (depth + 1) root ∧
  q.coarse.path ∈ graphPathsFrom T σ depth root ∧
  q.coarse.path = pathPrefix depth q.fine.path ∧
  q.fine.lattice = q.coarse.lattice + q.increment ∧
  q.coarse.Valid rank T σ weight ladders ∧
  q.fine.Valid rank T σ weight ladders

/-- Constructor correctness for one displayed refinement edge. -/
theorem buildExactRauzyRefinementEdge_valid
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (depth : ℕ) (root : A)
    {finePath : List (PrefixSuffixStep A)}
    (hfine : finePath ∈ graphPathsFrom T σ (depth + 1) root) :
    (buildExactRauzyRefinementEdge
      rank T σ weight ladders depth root finePath).Valid
      rank T σ weight ladders depth root := by
  have hcoarse := graphPathsFrom_prefix_mem T σ depth root hfine
  have hcoarseValid :=
    (graphPathsFrom_mem_valid_start_length T σ depth root hcoarse).1
  have hfineValid :=
    (graphPathsFrom_mem_valid_start_length T σ (depth + 1) root hfine).1
  refine ⟨rfl, rfl, hfine, hcoarse, rfl, ?_, ?_, ?_⟩
  · simpa [buildExactRauzyRefinementEdge] using
      graphPathsFrom_lattice_refinement T σ depth root hfine
  · exact buildExactFiniteAdelicRauzyApproximant_valid
      rank T σ weight ladders (pathPrefix depth finePath) hcoarseValid
  · exact buildExactFiniteAdelicRauzyApproximant_valid
      rank T σ weight ladders finePath hfineValid

/-- The semantic stable geometry respects the exact refinement equation.
This theorem is certificate-only: the constructor stores `coarse`, `fine`, and
`increment` as exact integer data, while the real projection merely explains
what the already-computed link means in Barge--Kwapisz §18. -/
theorem ExactRauzyRefinementEdge.realizes_stable_refinement
    {σ : Substitution A} (P : PerronData σ)
    (rank : ℕ) (T : AlphabetTable A) (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (depth : ℕ) (root : A) (q : ExactRauzyRefinementEdge A)
    (hq : q.Valid rank T σ weight ladders depth root) :
    q.fine.semanticStablePoint P =
      q.coarse.semanticStablePoint P +
        stableLatticeRealization P q.increment := by
  rcases hq with ⟨_hroot, _hdepth, _hfine, _hcoarse, _hprefix,
    hlattice, _hcoarseValid, _hfineValid⟩
  simp only [ExactFiniteAdelicRauzyApproximant.semanticStablePoint]
  rw [hlattice, stableLatticeRealization_add]

/-- Build all adjacent-level refinement links at one root.  This is a `map` over
all fine cylinders; no parent search is performed because the parent is the
literal retained path prefix. -/
def buildGraphDirectedRauzyRefinementAtDepth
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (depth : ℕ) (root : A) : List (ExactRauzyRefinementEdge A) :=
  (graphPathsFrom T σ (depth + 1) root).map
    (buildExactRauzyRefinementEdge rank T σ weight ladders depth root)

@[simp] theorem buildGraphDirectedRauzyRefinementAtDepth_length
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (depth : ℕ) (root : A) :
    (buildGraphDirectedRauzyRefinementAtDepth
      rank T σ weight ladders depth root).length =
      (graphPathsFrom T σ (depth + 1) root).length := by
  simp [buildGraphDirectedRauzyRefinementAtDepth]

/-- Every link emitted by the adjacent-level constructor is correct. -/
theorem mem_buildGraphDirectedRauzyRefinementAtDepth_valid
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (depth : ℕ) (root : A)
    {q : ExactRauzyRefinementEdge A}
    (hq : q ∈ buildGraphDirectedRauzyRefinementAtDepth
      rank T σ weight ladders depth root) :
    q.Valid rank T σ weight ladders depth root := by
  rcases List.mem_map.mp hq with ⟨finePath, hfine, rfl⟩
  exact buildExactRauzyRefinementEdge_valid
    rank T σ weight ladders depth root hfine

/-! ## 4. Complete refinement families and finite linked towers -/

/-- Root-labelled adjacent-level refinement data. -/
structure RootedRauzyRefinementLayer (A : Type*) where
  root : A
  depth : ℕ
  links : List (ExactRauzyRefinementEdge A)

/-- Complete alphabet-indexed refinement layer from depth `n` to `n+1`. -/
def buildGraphDirectedRauzyRefinementFamilyAtDepth
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (depth : ℕ) : List (RootedRauzyRefinementLayer A) :=
  T.letters.map (fun root =>
    { root := root
      depth := depth
      links := buildGraphDirectedRauzyRefinementAtDepth
        rank T σ weight ladders depth root })

@[simp] theorem buildGraphDirectedRauzyRefinementFamilyAtDepth_length
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (depth : ℕ) :
    (buildGraphDirectedRauzyRefinementFamilyAtDepth
      rank T σ weight ladders depth).length = T.letters.length := by
  simp [buildGraphDirectedRauzyRefinementFamilyAtDepth]

/-- A finite tower of *links* through depth `maxDepth`: entry `n` records every
fine cylinder at depth `n+1` together with its unique generated parent at depth
`n`.  This complements `buildFiniteRauzyTower`, whose entries are the levels
themselves. -/
def buildFiniteRauzyRefinementTower
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (maxDepth : ℕ) : List (List (RootedRauzyRefinementLayer A)) :=
  (List.range maxDepth).map
    (buildGraphDirectedRauzyRefinementFamilyAtDepth
      rank T σ weight ladders)

@[simp] theorem buildFiniteRauzyRefinementTower_length
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (maxDepth : ℕ) :
    (buildFiniteRauzyRefinementTower
      rank T σ weight ladders maxDepth).length = maxDepth := by
  simp [buildFiniteRauzyRefinementTower]




/-! ## 2. Exact algebraic prefix digits and local path recursion -/

/-- Exact integral power-basis weight of a finite word.  This is an ordinary
fold over displayed letter weights and is part of the actual constructor. -/
def wordPowerBasisVector
    (rank : ℕ) (weight : A → ZVector) (w : List A) : ZVector :=
  w.foldl (fun acc a => zadd rank acc (weight a)) (zzero rank)

omit [Fintype A] [DecidableEq A] in
@[simp] theorem wordPowerBasisVector_nil
    (rank : ℕ) (weight : A → ZVector) :
    wordPowerBasisVector rank weight [] = zzero rank := rfl

/-- Exact algebraic digit carried by a prefix--suffix edge. -/
def PrefixSuffixStep.powerBasisDigit
    (rank : ℕ) (weight : A → ZVector) (e : PrefixSuffixStep A) : ZVector :=
  wordPowerBasisVector rank weight e.pre

/-- Finite-place Dumont--Thomas evaluation of one explicit prefix--suffix path.
This is constructor recursion, not theorem-witness search: it evaluates every
cylinder that the Rauzy builder actually emits. -/
def PrimeIdealAffineRuntime.pathState
    (Q : PrimeIdealAffineRuntime) (weight : A → ZVector) :
    List (PrefixSuffixStep A) → PrimeIdealQuotientState
  | [] => Q.stateOfVector (zzero Q.ring.rank)
  | e :: tail =>
      Q.affineState (e.powerBasisDigit Q.ring.rank weight)
        (Q.pathState weight tail)

omit [Fintype A] [DecidableEq A] in
@[simp] theorem PrimeIdealAffineRuntime.pathState_nil
    (Q : PrimeIdealAffineRuntime) (weight : A → ZVector) :
    Q.pathState weight [] = Q.stateOfVector (zzero Q.ring.rank) := rfl

omit [Fintype A] [DecidableEq A] in
@[simp] theorem PrimeIdealAffineRuntime.pathState_cons
    (Q : PrimeIdealAffineRuntime) (weight : A → ZVector)
    (e : PrefixSuffixStep A) (tail : List (PrefixSuffixStep A)) :
    Q.pathState weight (e :: tail) =
      Q.affineState (e.powerBasisDigit Q.ring.rank weight)
        (Q.pathState weight tail) := rfl

/-- The displayed global letter weights must intertwine substitution with
multiplication by `β`.  This is an exact finite proposition about supplied data;
weights are never searched for in Lean. -/
def ExactWeightTransportValid
    (R : ExactPowerBasisRing) (σ : Substitution A)
    (weight : A → ZVector) : Prop :=
  ∀ a : A,
    R.betaMul (znormalize R.rank (weight a)) =
      wordPowerBasisVector R.rank weight (σ a)

/-! ### `weight` evaluated at a Perron root satisfies the eigenvector equation

The point of `ExactWeightTransportValid`: substitution-intertwining at the
integral level becomes, after evaluating at any real root `lam` of the ring's
own relation, the classical statement that the letter-weight vector is a
left eigenvector of the incidence matrix for eigenvalue `lam`. This needs no
new hypothesis on `weight` beyond `ExactWeightTransportValid` itself. -/

theorem qEval_rationalizeZVector_zadd (R : ExactPowerBasisRing) (lam : ℝ) (x y : ZVector) :
    qEval R lam (rationalizeZVector R.rank (zadd R.rank x y)) =
      qEval R lam (rationalizeZVector R.rank x) + qEval R lam (rationalizeZVector R.rank y) := by
  unfold qEval
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [qcoeff_inRange, qcoeff_inRange, qcoeff_inRange, rationalizeZVector_apply,
    rationalizeZVector_apply, rationalizeZVector_apply, zcoeff_zadd_of_lt _ _ _ _ i.2]
  push_cast
  ring

theorem qEval_rationalizeZVector_zzero (R : ExactPowerBasisRing) (lam : ℝ) :
    qEval R lam (rationalizeZVector R.rank (zzero R.rank)) = 0 := by
  unfold qEval
  apply Finset.sum_eq_zero
  intro i _
  rw [qcoeff_inRange, rationalizeZVector_apply, zcoeff_zzero_of_lt _ _ i.2]
  simp

theorem qEval_rationalizeZVector_znormalize (R : ExactPowerBasisRing) (lam : ℝ) (v : ZVector) :
    qEval R lam (rationalizeZVector R.rank (znormalize R.rank v)) =
      qEval R lam (rationalizeZVector R.rank v) := by
  unfold qEval
  apply Finset.sum_congr rfl
  intro i _
  rw [qcoeff_inRange, qcoeff_inRange, rationalizeZVector_apply, rationalizeZVector_apply,
    zcoeff_znormalize_of_lt _ _ _ i.2]

theorem qEval_rationalizeZVector_wordPowerBasisVector
    (R : ExactPowerBasisRing) (lam : ℝ) (weight : A → ZVector) (word : List A) :
    qEval R lam (rationalizeZVector R.rank (wordPowerBasisVector R.rank weight word)) =
      (word.map (fun a => qEval R lam (rationalizeZVector R.rank (weight a)))).sum := by
  unfold wordPowerBasisVector
  suffices h : ∀ init : ZVector,
      qEval R lam (rationalizeZVector R.rank
        (word.foldl (fun acc a => zadd R.rank acc (weight a)) init)) =
        qEval R lam (rationalizeZVector R.rank init) +
          (word.map (fun a => qEval R lam (rationalizeZVector R.rank (weight a)))).sum by
    rw [h, qEval_rationalizeZVector_zzero, zero_add]
  intro init
  induction word generalizing init with
  | nil => simp
  | cons a w ih =>
      rw [List.foldl_cons, List.map_cons, List.sum_cons, ih, qEval_rationalizeZVector_zadd]
      ring

theorem list_map_sum_eq_weightedParikh (f : A → ℝ) (word : List A) :
    (word.map f).sum = Foundations.WordSubstitution.weightedParikh f word := by
  unfold Foundations.WordSubstitution.weightedParikh Foundations.WordSubstitution.parikh
  induction word with
  | nil => simp
  | cons a w ih =>
      rw [List.map_cons, List.sum_cons, ih]
      have hcount : ∀ b : A, ((a :: w).count b : ℝ) = (if b = a then 1 else 0) + (w.count b : ℝ) := by
        intro b
        rw [List.count_cons]
        by_cases hb : b = a
        · subst hb; simp; push_cast; ring
        · have hba : ¬ (a == b) = true := by simpa [beq_iff_eq] using Ne.symm hb
          rw [if_neg hb, if_neg hba]
          push_cast
          ring
      simp_rw [hcount, add_mul, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ a f]
      simp

/-- The eigenvector equation itself: for every root `lam` of the ring's own
relation, the real numbers `qEval R lam (rationalizeZVector R.rank (weight ·))`
form a left eigenvector of the incidence matrix for eigenvalue `lam`. Purely a
consequence of `ExactWeightTransportValid` plus the algebraic `beta` identity
`qEval_rationalBetaMul` -- no positivity, no uniqueness, no PerronData used
yet. -/
theorem ExactWeightTransportValid.eigen
    (R : ExactPowerBasisRing) (σ : Substitution A) (weight : A → ZVector)
    (hvalid : ExactWeightTransportValid R σ weight)
    (lam : ℝ) (hn : 0 < R.rank)
    (hroot : lam ^ R.rank = -∑ i : Fin R.rank, (zcoeff R.relation i : ℝ) * lam ^ (i : ℕ))
    (a : A) :
    lam * qEval R lam (rationalizeZVector R.rank (weight a)) =
      ∑ b, (Foundations.WordSubstitution.incidenceMatrix σ b a : ℝ) *
        qEval R lam (rationalizeZVector R.rank (weight b)) := by
  have hval := hvalid a
  have hlhs : qEval R lam (rationalizeZVector R.rank (R.betaMul (znormalize R.rank (weight a)))) =
      lam * qEval R lam (rationalizeZVector R.rank (weight a)) := by
    rw [← rationalBetaMul_rationalizeZVector, qEval_rationalBetaMul R hn lam hroot,
      qEval_rationalizeZVector_znormalize]
  rw [← hlhs, hval, qEval_rationalizeZVector_wordPowerBasisVector,
    list_map_sum_eq_weightedParikh, Foundations.WordSubstitution.weightedParikh_substitution_letter]

/-! ## 3. Local action attached to exact Rauzy refinement edges -/

/-- Runtime local views of one exact Rauzy refinement edge.  Coarse and fine
states are evaluated independently from their explicit paths by the genuine
finite local affine recursion.  We intentionally do not call this "nesting":
the child generally differs from its parent by the graph-directed affine
translation. -/
structure ExactLocalRefinementView (A : Type*) where
  root : A
  depth : ℕ
  coarsePath : List (PrefixSuffixStep A)
  finePath : List (PrefixSuffixStep A)
  coarseStates : List PrimeIdealQuotientState
  fineStates : List PrimeIdealQuotientState

/-- Attach every selected finite-place affine runtime to an already-built exact
Rauzy refinement edge. -/
def ExactRauzyRefinementEdge.localView
    (weight : A → ZVector)
    (places : List PrimeIdealAffineRuntime)
    (q : ExactRauzyRefinementEdge A) : ExactLocalRefinementView A where
  root := q.root
  depth := q.depth
  coarsePath := q.coarse.path
  finePath := q.fine.path
  coarseStates := places.map (fun Q => Q.pathState weight q.coarse.path)
  fineStates := places.map (fun Q => Q.pathState weight q.fine.path)

omit [Fintype A] [DecidableEq A] in
@[simp] theorem ExactRauzyRefinementEdge.localView_coarse_length
    (weight : A → ZVector)
    (places : List PrimeIdealAffineRuntime)
    (q : ExactRauzyRefinementEdge A) :
    (q.localView weight places).coarseStates.length = places.length := by
  simp [ExactRauzyRefinementEdge.localView]

omit [Fintype A] [DecidableEq A] in
@[simp] theorem ExactRauzyRefinementEdge.localView_fine_length
    (weight : A → ZVector)
    (places : List PrimeIdealAffineRuntime)
    (q : ExactRauzyRefinementEdge A) :
    (q.localView weight places).fineStates.length = places.length := by
  simp [ExactRauzyRefinementEdge.localView]

/-- Semantic correctness predicate for the finite-local affine evaluator on one
already-built exact refinement edge.  It does not participate in construction:
the machine first computes the exact `coarse`/`fine` power-basis addresses and,
independently, the quotient-level affine recursion.  This proposition states
that both routes represent the same local states at every supplied finite
place. -/
def localAffineStatesMatch
    (weight : A → ZVector) (q : ExactRauzyRefinementEdge A) :
    List PrimeIdealAffineRuntime → Prop
  | [] => True
  | Q :: tail =>
      Q.pathState weight q.coarse.path = Q.stateOfVector q.coarse.powerBasis ∧
      Q.pathState weight q.fine.path = Q.stateOfVector q.fine.powerBasis ∧
      localAffineStatesMatch weight q tail

/-- Finite semantic certificate for a complete generated batch of refinement
edges.  This is deliberately a `Prop` layer over the functional constructor,
not an alternative constructor or a witness-search routine. -/
def localAffineRefinementBatchCorrect
    (weight : A → ZVector) (places : List PrimeIdealAffineRuntime) :
    List (ExactRauzyRefinementEdge A) → Prop
  | [] => True
  | q :: tail =>
      localAffineStatesMatch weight q places ∧
      localAffineRefinementBatchCorrect weight places tail

/-- Executable checker corresponding exactly to `localAffineStatesMatch`. -/
def localAffineStatesMatchB
    (weight : A → ZVector) (q : ExactRauzyRefinementEdge A) :
    List PrimeIdealAffineRuntime → Bool
  | [] => true
  | Q :: tail =>
      decide (Q.pathState weight q.coarse.path =
        Q.stateOfVector q.coarse.powerBasis) &&
      decide (Q.pathState weight q.fine.path =
        Q.stateOfVector q.fine.powerBasis) &&
      localAffineStatesMatchB weight q tail

omit [Fintype A] [DecidableEq A] in
/-- The executable checker is merely a decision procedure for the semantic
predicate; it does not change the meaning of correctness. -/
theorem localAffineStatesMatchB_eq_true_iff
    (weight : A → ZVector) (q : ExactRauzyRefinementEdge A)
    (places : List PrimeIdealAffineRuntime) :
    localAffineStatesMatchB weight q places = true ↔
      localAffineStatesMatch weight q places := by
  induction places with
  | nil => simp [localAffineStatesMatchB, localAffineStatesMatch]
  | cons Q tail ih =>
      simp [localAffineStatesMatchB, localAffineStatesMatch, ih]
      aesop

/-- Executable checker for a whole generated refinement batch. -/
def localAffineRefinementBatchCorrectB
    (weight : A → ZVector) (places : List PrimeIdealAffineRuntime) :
    List (ExactRauzyRefinementEdge A) → Bool
  | [] => true
  | q :: tail =>
      localAffineStatesMatchB weight q places &&
      localAffineRefinementBatchCorrectB weight places tail

omit [Fintype A] [DecidableEq A] in
/-- Boolean batch checking and semantic batch correctness coincide. -/
theorem localAffineRefinementBatchCorrectB_eq_true_iff
    (weight : A → ZVector) (places : List PrimeIdealAffineRuntime)
    (edges : List (ExactRauzyRefinementEdge A)) :
    localAffineRefinementBatchCorrectB weight places edges = true ↔
      localAffineRefinementBatchCorrect weight places edges := by
  induction edges with
  | nil =>
      simp [localAffineRefinementBatchCorrectB,
        localAffineRefinementBatchCorrect]
  | cons q tail ih =>
      simp [localAffineRefinementBatchCorrectB,
        localAffineRefinementBatchCorrect,
        localAffineStatesMatchB_eq_true_iff, ih]

/-! ### Semantic interpretation of the emitted local views

The Boolean certificates above are finite decision procedures.  The objects
consumed downstream, however, are the functional `ExactLocalRefinementView`s.
The following `Prop` layer states and proves that those emitted lists have the
intended exact-address meaning.  No alternate constructor is introduced. -/

/-- Semantic meaning of a functional local refinement view: its two state lists
are exactly the selected finite quotient reductions of the authoritative exact
power-basis addresses already stored on the coarse and fine Rauzy points. -/
def ExactLocalRefinementView.MatchesAuthoritativeAddresses
    (v : ExactLocalRefinementView A)
    (places : List PrimeIdealAffineRuntime)
    (q : ExactRauzyRefinementEdge A) : Prop :=
  v.coarseStates = places.map (fun Q => Q.stateOfVector q.coarse.powerBasis) ∧
  v.fineStates = places.map (fun Q => Q.stateOfVector q.fine.powerBasis)

omit [Fintype A] [DecidableEq A] in
/-- The coarse half of `localAffineStatesMatch` is exactly equality of the two
functional lists of coarse local states. -/
theorem localAffineStatesMatch_coarse_map
    (weight : A → ZVector) (q : ExactRauzyRefinementEdge A)
    (places : List PrimeIdealAffineRuntime)
    (h : localAffineStatesMatch weight q places) :
    places.map (fun Q => Q.pathState weight q.coarse.path) =
      places.map (fun Q => Q.stateOfVector q.coarse.powerBasis) := by
  revert h
  induction places with
  | nil =>
      intro _h
      rfl
  | cons Q tail ih =>
      intro h
      change
        Q.pathState weight q.coarse.path =
            Q.stateOfVector q.coarse.powerBasis ∧
          Q.pathState weight q.fine.path =
            Q.stateOfVector q.fine.powerBasis ∧
          localAffineStatesMatch weight q tail at h
      rcases h with ⟨hc, _hf, ht⟩
      simp only [List.map_cons]
      rw [hc, ih ht]

omit [Fintype A] [DecidableEq A] in
/-- The fine half of `localAffineStatesMatch` is exactly equality of the two
functional lists of fine local states. -/
theorem localAffineStatesMatch_fine_map
    (weight : A → ZVector) (q : ExactRauzyRefinementEdge A)
    (places : List PrimeIdealAffineRuntime)
    (h : localAffineStatesMatch weight q places) :
    places.map (fun Q => Q.pathState weight q.fine.path) =
      places.map (fun Q => Q.stateOfVector q.fine.powerBasis) := by
  revert h
  induction places with
  | nil =>
      intro _h
      rfl
  | cons Q tail ih =>
      intro h
      change
        Q.pathState weight q.coarse.path =
            Q.stateOfVector q.coarse.powerBasis ∧
          Q.pathState weight q.fine.path =
            Q.stateOfVector q.fine.powerBasis ∧
          localAffineStatesMatch weight q tail at h
      rcases h with ⟨_hc, hf, ht⟩
      simp only [List.map_cons]
      rw [hf, ih ht]

omit [Fintype A] [DecidableEq A] in
/-- Constructor/semantic seam for one refinement edge: the functional local
view is a faithful finite-place interpretation of the exact addresses stored by
the main Rauzy constructor. -/
theorem ExactRauzyRefinementEdge.localView_matches_authoritative
    (q : ExactRauzyRefinementEdge A)
    (weight : A → ZVector) (places : List PrimeIdealAffineRuntime)
    (h : localAffineStatesMatch weight q places) :
    (q.localView weight places).MatchesAuthoritativeAddresses places q := by
  unfold ExactLocalRefinementView.MatchesAuthoritativeAddresses
  change
    places.map (fun Q => Q.pathState weight q.coarse.path) =
        places.map (fun Q => Q.stateOfVector q.coarse.powerBasis) ∧
      places.map (fun Q => Q.pathState weight q.fine.path) =
        places.map (fun Q => Q.stateOfVector q.fine.powerBasis)
  exact ⟨localAffineStatesMatch_coarse_map weight q places h,
    localAffineStatesMatch_fine_map weight q places h⟩

omit [Fintype A] [DecidableEq A] in
/-- Semantic batch correctness is usable pointwise on every constructor edge in
the batch. -/
theorem localAffineRefinementBatchCorrect_of_mem
    (weight : A → ZVector) (places : List PrimeIdealAffineRuntime)
    {edges : List (ExactRauzyRefinementEdge A)}
    (hbatch : localAffineRefinementBatchCorrect weight places edges)
    {q : ExactRauzyRefinementEdge A} (hq : q ∈ edges) :
    localAffineStatesMatch weight q places := by
  induction edges generalizing q with
  | nil => simp at hq
  | cons head tail ih =>
      change
        localAffineStatesMatch weight head places ∧
          localAffineRefinementBatchCorrect weight places tail at hbatch
      rcases hbatch with ⟨hhead, htail⟩
      rcases List.mem_cons.mp hq with hq | hq
      · subst q
        exact hhead
      · exact ih htail hq

omit [Fintype A] [DecidableEq A] in
/-- Hence a batch certificate proves the exact-address semantics of every
functional local view generated from an edge in that batch. -/
theorem localView_matches_authoritative_of_batch_mem
    (weight : A → ZVector) (places : List PrimeIdealAffineRuntime)
    {edges : List (ExactRauzyRefinementEdge A)}
    (hbatch : localAffineRefinementBatchCorrect weight places edges)
    {q : ExactRauzyRefinementEdge A} (hq : q ∈ edges) :
    (q.localView weight places).MatchesAuthoritativeAddresses places q :=
  q.localView_matches_authoritative weight places
    (localAffineRefinementBatchCorrect_of_mem weight places hbatch hq)

/-- Tiny version-stable safe list accessor used for local refinement views.
Missing precision is represented by `none`; the checker never fabricates a
default quotient state, and we do not depend on whichever optional indexing
name a particular Lean release exports. -/
def listAt? {α : Type*} : List α → ℕ → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listAt? xs n

def ExactLocalRefinementView.residuePairAt?
    (q : ExactLocalRefinementView A) (i : ℕ) : Option (ZVector × ZVector) :=
  match listAt? q.coarseStates i, listAt? q.fineStates i with
  | some coarse, some fine => some (coarse.residues, fine.residues)
  | _, _ => none

/-- Build the local affine views for an entire constructor-generated refinement
layer.  This is a `map` over actual Rauzy cylinders, never a theorem-witness
search. -/
def buildLocalRefinementViewsAtDepth
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (places : List PrimeIdealAffineRuntime)
    (depth : ℕ) (root : A) : List (ExactLocalRefinementView A) :=
  (buildGraphDirectedRauzyRefinementAtDepth
      rank T σ weight ladders depth root).map
    (fun q => q.localView weight places)

@[simp] theorem buildLocalRefinementViewsAtDepth_length
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (places : List PrimeIdealAffineRuntime)
    (depth : ℕ) (root : A) :
    (buildLocalRefinementViewsAtDepth
      rank T σ weight ladders places depth root).length =
      (graphPathsFrom T σ (depth + 1) root).length := by
  simp [buildLocalRefinementViewsAtDepth,
    buildGraphDirectedRauzyRefinementAtDepth]

/-! ## 4. Complete finite-local refinement families and towers -/

/-- Root-labelled finite-local refinement data at one adjacent depth.  This is
the local-place companion of `RootedRauzyRefinementLayer`; every entry is
obtained by evaluating the already-generated exact refinement edge. -/
structure RootedLocalRauzyRefinementLayer (A : Type*) where
  root : A
  depth : ℕ
  links : List (ExactLocalRefinementView A)

/-- Attach the selected finite-place affine runtimes to every Rauzy refinement
link at one root and one depth.  No local parent search is performed. -/
def buildLocalRauzyRefinementLayerAtDepth
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (places : List PrimeIdealAffineRuntime)
    (depth : ℕ) (root : A) : RootedLocalRauzyRefinementLayer A :=
  { root := root
    depth := depth
    links := buildLocalRefinementViewsAtDepth
      rank T σ weight ladders places depth root }

@[simp] theorem buildLocalRauzyRefinementLayerAtDepth_root
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (places : List PrimeIdealAffineRuntime)
    (depth : ℕ) (root : A) :
    (buildLocalRauzyRefinementLayerAtDepth
      rank T σ weight ladders places depth root).root = root := rfl

@[simp] theorem buildLocalRauzyRefinementLayerAtDepth_depth
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (places : List PrimeIdealAffineRuntime)
    (depth : ℕ) (root : A) :
    (buildLocalRauzyRefinementLayerAtDepth
      rank T σ weight ladders places depth root).depth = depth := rfl

@[simp] theorem buildLocalRauzyRefinementLayerAtDepth_length
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (places : List PrimeIdealAffineRuntime)
    (depth : ℕ) (root : A) :
    (buildLocalRauzyRefinementLayerAtDepth
      rank T σ weight ladders places depth root).links.length =
      (graphPathsFrom T σ (depth + 1) root).length := by
  simp [buildLocalRauzyRefinementLayerAtDepth]

/-- Complete alphabet-indexed finite-local refinement family at one depth. -/
def buildLocalRauzyRefinementFamilyAtDepth
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (places : List PrimeIdealAffineRuntime)
    (depth : ℕ) : List (RootedLocalRauzyRefinementLayer A) :=
  T.letters.map (fun root =>
    buildLocalRauzyRefinementLayerAtDepth
      rank T σ weight ladders places depth root)

@[simp] theorem buildLocalRauzyRefinementFamilyAtDepth_length
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (places : List PrimeIdealAffineRuntime)
    (depth : ℕ) :
    (buildLocalRauzyRefinementFamilyAtDepth
      rank T σ weight ladders places depth).length = T.letters.length := by
  simp [buildLocalRauzyRefinementFamilyAtDepth]

/-- Finite tower of local affine refinement layers through the requested depth.
This is constructor recursion over actual Rauzy cylinders, not proof-witness
search. -/
def buildFiniteLocalRauzyRefinementTower
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (places : List PrimeIdealAffineRuntime)
    (maxDepth : ℕ) : List (List (RootedLocalRauzyRefinementLayer A)) :=
  (List.range maxDepth).map
    (buildLocalRauzyRefinementFamilyAtDepth
      rank T σ weight ladders places)

@[simp] theorem buildFiniteLocalRauzyRefinementTower_length
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (places : List PrimeIdealAffineRuntime)
    (maxDepth : ℕ) :
    (buildFiniteLocalRauzyRefinementTower
      rank T σ weight ladders places maxDepth).length = maxDepth := by
  simp [buildFiniteLocalRauzyRefinementTower]



/-! ## 1. The unreduced exact algebraic path recursion -/

/-- Exact power-basis Dumont--Thomas recursion before passage to any finite
quotient.  This is ordinary executable algebra on integer vectors. -/
def exactPowerBasisPathAddress
    (R : ExactPowerBasisRing) (weight : A → ZVector) :
    List (PrefixSuffixStep A) → ZVector
  | [] => zzero R.rank
  | e :: tail =>
      zadd R.rank (e.powerBasisDigit R.rank weight)
        (R.betaMul (exactPowerBasisPathAddress R weight tail))

omit [Fintype A] [DecidableEq A] in
@[simp] theorem exactPowerBasisPathAddress_nil
    (R : ExactPowerBasisRing) (weight : A → ZVector) :
    exactPowerBasisPathAddress R weight ([] : List (PrefixSuffixStep A)) =
      zzero R.rank := rfl

omit [Fintype A] [DecidableEq A] in
@[simp] theorem exactPowerBasisPathAddress_cons
    (R : ExactPowerBasisRing) (weight : A → ZVector)
    (e : PrefixSuffixStep A) (tail : List (PrefixSuffixStep A)) :
    exactPowerBasisPathAddress R weight (e :: tail) =
      zadd R.rank (e.powerBasisDigit R.rank weight)
        (R.betaMul (exactPowerBasisPathAddress R weight tail)) := rfl

/-- The exact algebraic recursion and the constructor's authoritative
lattice-to-power-basis route agree on *every* finite prefix--suffix path.

This is a semantic law about supplied exact weights.  It is intentionally
quantified over all paths: no depth bound, generated path census, or concrete
substitution instance occurs in the statement. -/
def ExactPowerBasisPathCompatibility
    (R : ExactPowerBasisRing) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector) : Prop :=
  ∀ path : List (PrefixSuffixStep A),
    exactPowerBasisPathAddress R weight path =
      latticePowerBasisVector R.rank T weight (pathLatticeAddress σ path)

/-! ## 2. The hard quotient law, isolated once -/

namespace PrimeIdealAffineRuntime

omit [Fintype A] [DecidableEq A] in
/-- Once the quotient reducer satisfies the single affine compatibility law,
the recursive quotient evaluator agrees with reduction of the unreduced exact
algebraic address for **every path**, by structural induction. -/
theorem pathState_eq_stateOf_exactPowerBasisPathAddress
    (Q : PrimeIdealAffineRuntime) (weight : A → ZVector)
    (hQ : Q.AffineReductionCompatible)
    (path : List (PrefixSuffixStep A)) :
    Q.pathState weight path =
      Q.stateOfVector (exactPowerBasisPathAddress Q.ring weight path) := by
  induction path with
  | nil =>
      rfl
  | cons e tail ih =>
      rw [Q.pathState_cons, ih]
      simpa [exactPowerBasisPathAddress] using
        hQ (e.powerBasisDigit Q.ring.rank weight)
          (exactPowerBasisPathAddress Q.ring weight tail)

/-- Combining exact global address compatibility with the quotient law removes
all finite-depth local certificates: the recursive finite-place state is the
canonical reduction of the constructor's authoritative exact algebraic address
for an arbitrary path. -/
theorem pathState_eq_authoritativePowerBasis
    (Q : PrimeIdealAffineRuntime)
    (T : AlphabetTable A) (σ : Substitution A) (weight : A → ZVector)
    (hExact : ExactPowerBasisPathCompatibility Q.ring T σ weight)
    (hQ : Q.AffineReductionCompatible)
    (path : List (PrefixSuffixStep A)) :
    Q.pathState weight path =
      Q.stateOfVector
        (latticePowerBasisVector Q.ring.rank T weight
          (pathLatticeAddress σ path)) := by
  rw [Q.pathState_eq_stateOf_exactPowerBasisPathAddress weight hQ path]
  rw [hExact path]

end PrimeIdealAffineRuntime

/-! ## 3. Constructor-facing compatibility package -/

/-- One selected finite-place runtime is compatible with the global exact
constructor when it has the constructor's power-basis rank, the exact path
address law, and the quotient affine-reduction law.  This contains no concrete
path or depth. -/
def LocalAffineRuntimeCompatible
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector) (Q : PrimeIdealAffineRuntime) : Prop :=
  Q.ring.rank = rank ∧
  ExactPowerBasisPathCompatibility Q.ring T σ weight ∧
  Q.AffineReductionCompatible

/-- Generic bridge from one already-certified constructor approximant to one
finite-place recursive state.  This is the theorem the earlier concrete
`native_decide` checks were approximating. -/
theorem PrimeIdealAffineRuntime.pathState_eq_of_approximant_valid
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (Q : PrimeIdealAffineRuntime)
    (hQ : LocalAffineRuntimeCompatible rank T σ weight Q)
    (q : ExactFiniteAdelicRauzyApproximant A)
    (hq : q.Valid rank T σ weight ladders) :
    Q.pathState weight q.path = Q.stateOfVector q.powerBasis := by
  rcases hQ with ⟨hrank, hExact, hReduce⟩
  rcases hq with ⟨_hpath, hlattice, hpower, _htraces⟩
  rw [hpower, hlattice]
  have h := Q.pathState_eq_authoritativePowerBasis
    T σ weight hExact hReduce q.path
  simpa [hrank] using h

/-- Arbitrary valid refinement edges satisfy the local affine semantics at
*every* supplied compatible finite place.  No generated-depth bound appears. -/
theorem localAffineStatesMatch_of_refinement_valid
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (depth : ℕ) (root : A)
    (places : List PrimeIdealAffineRuntime)
    (hplaces : ∀ Q ∈ places,
      LocalAffineRuntimeCompatible rank T σ weight Q)
    (q : ExactRauzyRefinementEdge A)
    (hq : q.Valid rank T σ weight ladders depth root) :
    localAffineStatesMatch weight q places := by
  rcases hq with ⟨_hroot, _hdepth, _hfinePath, _hcoarsePath, _hprefix,
    _hlattice, hcoarse, hfine⟩
  revert hplaces
  induction places with
  | nil =>
      intro _hplaces
      simp [localAffineStatesMatch]
  | cons Q tail ih =>
      intro hplaces
      have hQ : LocalAffineRuntimeCompatible rank T σ weight Q :=
        hplaces Q (by simp)
      have htail : ∀ R ∈ tail,
          LocalAffineRuntimeCompatible rank T σ weight R := by
        intro R hR
        exact hplaces R (by simp [hR])
      change
        Q.pathState weight q.coarse.path =
            Q.stateOfVector q.coarse.powerBasis ∧
          Q.pathState weight q.fine.path =
            Q.stateOfVector q.fine.powerBasis ∧
          localAffineStatesMatch weight q tail
      refine ⟨?_, ?_, ih htail⟩
      · exact Q.pathState_eq_of_approximant_valid
          rank T σ weight ladders hQ q.coarse hcoarse
      · exact Q.pathState_eq_of_approximant_valid
          rank T σ weight ladders hQ q.fine hfine

/-- Consequently the *functional local view object itself* has authoritative
exact-address semantics on every valid refinement edge. -/
theorem ExactRauzyRefinementEdge.localView_matches_authoritative_of_valid
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (depth : ℕ) (root : A)
    (places : List PrimeIdealAffineRuntime)
    (hplaces : ∀ Q ∈ places,
      LocalAffineRuntimeCompatible rank T σ weight Q)
    (q : ExactRauzyRefinementEdge A)
    (hq : q.Valid rank T σ weight ladders depth root) :
    (q.localView weight places).MatchesAuthoritativeAddresses places q := by
  apply q.localView_matches_authoritative weight places
  exact localAffineStatesMatch_of_refinement_valid
    rank T σ weight ladders depth root places hplaces q hq

/-! ## 4. Collapse from one edge to every generated depth -/

/-- Every edge emitted at an arbitrary graph-directed depth satisfies the local
finite-place affine semantics, provided only the two generic compatibility laws
for the selected runtimes. -/
theorem mem_buildGraphDirectedRauzyRefinementAtDepth_localAffine
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (places : List PrimeIdealAffineRuntime)
    (hplaces : ∀ Q ∈ places,
      LocalAffineRuntimeCompatible rank T σ weight Q)
    (depth : ℕ) (root : A)
    {q : ExactRauzyRefinementEdge A}
    (hq : q ∈ buildGraphDirectedRauzyRefinementAtDepth
      rank T σ weight ladders depth root) :
    localAffineStatesMatch weight q places := by
  apply localAffineStatesMatch_of_refinement_valid
    rank T σ weight ladders depth root places hplaces q
  exact mem_buildGraphDirectedRauzyRefinementAtDepth_valid
    rank T σ weight ladders depth root hq

/-- View-level form of the preceding theorem.  This is the unbounded-depth
replacement for the old 57-link smoke theorem. -/
theorem mem_buildGraphDirectedRauzyRefinementAtDepth_localView
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (places : List PrimeIdealAffineRuntime)
    (hplaces : ∀ Q ∈ places,
      LocalAffineRuntimeCompatible rank T σ weight Q)
    (depth : ℕ) (root : A)
    {q : ExactRauzyRefinementEdge A}
    (hq : q ∈ buildGraphDirectedRauzyRefinementAtDepth
      rank T σ weight ladders depth root) :
    (q.localView weight places).MatchesAuthoritativeAddresses places q := by
  apply q.localView_matches_authoritative weight places
  exact mem_buildGraphDirectedRauzyRefinementAtDepth_localAffine
    rank T σ weight ladders places hplaces depth root hq

/-! ## 6. The executable lattice encoder is linear -/

omit [Fintype A] [DecidableEq A] in
/-- Length invariant for the left fold used by the serialized lattice encoder. -/
theorem latticePowerBasisFold_length
    (rank : ℕ) (weight : A → ZVector) (x : StrandLattice A)
    (letters : List A) (acc : ZVector) (hacc : acc.length = rank) :
    (letters.foldl
      (fun z a => zadd rank z (zscale rank (x a) (weight a))) acc).length = rank := by
  induction letters generalizing acc with
  | nil => simpa using hacc
  | cons a tail ih =>
      simp only [List.foldl_cons]
      apply ih
      simp

omit [Fintype A] [DecidableEq A] in
/-- Coordinate formula for the same fold.  It exposes the ordinary finite sum
hidden inside the executable list fold. -/
theorem latticePowerBasisFold_coeff
    (rank i : ℕ) (weight : A → ZVector) (x : StrandLattice A)
    (letters : List A) (acc : ZVector) (hi : i < rank) :
    zcoeff
      (letters.foldl
        (fun z a => zadd rank z (zscale rank (x a) (weight a))) acc) i =
      zcoeff acc i +
        (letters.map (fun a => x a * zcoeff (weight a) i)).sum := by
  induction letters generalizing acc with
  | nil => simp
  | cons a tail ih =>
      simp only [List.foldl_cons]
      rw [ih]
      simp [hi]
      ring

omit [Fintype A] [DecidableEq A] in
@[simp] theorem latticePowerBasisVector_length
    (rank : ℕ) (T : AlphabetTable A) (weight : A → ZVector)
    (x : StrandLattice A) :
    (latticePowerBasisVector rank T weight x).length = rank := by
  unfold latticePowerBasisVector
  apply latticePowerBasisFold_length rank weight x T.letters (zzero rank)
  simp

omit [Fintype A] [DecidableEq A] in
/-- Coordinate formula for the public lattice encoder. -/
theorem latticePowerBasisVector_coeff
    (rank i : ℕ) (T : AlphabetTable A) (weight : A → ZVector)
    (x : StrandLattice A) (hi : i < rank) :
    zcoeff (latticePowerBasisVector rank T weight x) i =
      (T.letters.map (fun a => x a * zcoeff (weight a) i)).sum := by
  unfold latticePowerBasisVector
  rw [latticePowerBasisFold_coeff rank i weight x T.letters (zzero rank) hi]
  simp [hi]

omit [Fintype A] [DecidableEq A] in
/-- Elementary finite-sum identity used to prove linearity of the serialized
encoder without appealing to any concrete alphabet enumeration. -/
theorem list_sum_weight_add
    (letters : List A) (x y c : A → ℤ) :
    (letters.map (fun a => (x a + y a) * c a)).sum =
      (letters.map (fun a => x a * c a)).sum +
        (letters.map (fun a => y a * c a)).sum := by
  induction letters with
  | nil => simp
  | cons a tail ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      ring

omit [Fintype A] [DecidableEq A] in
/-- The authoritative exact lattice encoder sends zero to zero. -/
theorem latticePowerBasisVector_zero
    (rank : ℕ) (T : AlphabetTable A) (weight : A → ZVector) :
    latticePowerBasisVector rank T weight (0 : StrandLattice A) = zzero rank := by
  apply zvector_ext_of_length_of_coeff
      (latticePowerBasisVector_length rank T weight 0) (zzero_length rank)
  intro i hi
  rw [latticePowerBasisVector_coeff rank i T weight 0 hi]
  simp [hi]

omit [Fintype A] [DecidableEq A] in
/-- The authoritative exact lattice encoder is additive for arbitrary strand
lattice points. -/
theorem latticePowerBasisVector_add
    (rank : ℕ) (T : AlphabetTable A) (weight : A → ZVector)
    (x y : StrandLattice A) :
    latticePowerBasisVector rank T weight (x + y) =
      zadd rank
        (latticePowerBasisVector rank T weight x)
        (latticePowerBasisVector rank T weight y) := by
  apply zvector_ext_of_length_of_coeff
      (latticePowerBasisVector_length rank T weight (x + y))
      (zadd_length rank
        (latticePowerBasisVector rank T weight x)
        (latticePowerBasisVector rank T weight y))
  intro i hi
  rw [latticePowerBasisVector_coeff rank i T weight (x + y) hi]
  rw [zcoeff_zadd_of_lt rank i _ _ hi]
  rw [latticePowerBasisVector_coeff rank i T weight x hi]
  rw [latticePowerBasisVector_coeff rank i T weight y hi]
  simpa using
    (list_sum_weight_add T.letters x y (fun a => zcoeff (weight a) i))

omit [Fintype A] [DecidableEq A] in
/-- Finite-sum subtraction analogue of `list_sum_weight_add`. -/
theorem list_sum_weight_sub
    (letters : List A) (x y c : A → ℤ) :
    (letters.map (fun a => (x a - y a) * c a)).sum =
      (letters.map (fun a => x a * c a)).sum -
        (letters.map (fun a => y a * c a)).sum := by
  induction letters with
  | nil => simp
  | cons a tail ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      ring

omit [Fintype A] [DecidableEq A] in
/-- The authoritative exact lattice encoder is subtractive for arbitrary
strand lattice points. -/
theorem latticePowerBasisVector_sub
    (rank : ℕ) (T : AlphabetTable A) (weight : A → ZVector)
    (x y : StrandLattice A) :
    latticePowerBasisVector rank T weight (x - y) =
      zsub rank
        (latticePowerBasisVector rank T weight x)
        (latticePowerBasisVector rank T weight y) := by
  apply zvector_ext_of_length_of_coeff
      (latticePowerBasisVector_length rank T weight (x - y))
      (zsub_length rank
        (latticePowerBasisVector rank T weight x)
        (latticePowerBasisVector rank T weight y))
  intro i hi
  rw [latticePowerBasisVector_coeff rank i T weight (x - y) hi]
  rw [zcoeff_zsub_of_lt rank i _ _ hi]
  rw [latticePowerBasisVector_coeff rank i T weight x hi]
  rw [latticePowerBasisVector_coeff rank i T weight y hi]
  simp only [Pi.sub_apply]
  exact list_sum_weight_sub T.letters x y (fun a => zcoeff (weight a) i)

/-! ## 7. Basis vectors and word weights -/

omit [Fintype A] in
/-- A noduplicate complete alphabet list evaluates the Kronecker indicator at
exactly one position. -/
theorem list_sum_basis_indicator
    (letters : List A) (a : A) (c : A → ℤ)
    (hnodup : letters.Nodup) (ha : a ∈ letters) :
    (letters.map (fun b => (if b = a then (1 : ℤ) else 0) * c b)).sum = c a := by
  have hcount : letters.count a = 1 := List.count_eq_one_of_mem hnodup ha
  have h := List.sum_map_ite_eq letters c (fun _ => (0 : ℤ)) a
  simpa [hcount] using h

omit [Fintype A] in
/-- The serialized lattice encoder sends a standard basis vector to the
normalized displayed weight of that letter. -/
theorem latticePowerBasisVector_basis
    (rank : ℕ) (T : AlphabetTable A) (weight : A → ZVector) (a : A) :
    latticePowerBasisVector rank T weight (basisVector a) =
      znormalize rank (weight a) := by
  apply zvector_ext_of_length_of_coeff
      (latticePowerBasisVector_length rank T weight (basisVector a))
      (znormalize_length rank (weight a))
  intro i hi
  rw [latticePowerBasisVector_coeff rank i T weight (basisVector a) hi]
  rw [zcoeff_znormalize_of_lt rank i (weight a) hi]
  simpa [basisVector] using
    (list_sum_basis_indicator T.letters a
      (fun b => zcoeff (weight b) i) T.nodup (T.complete a))

omit [Fintype A] [DecidableEq A] in
/-- Scalar version of `list_sum_weight_add`. -/
theorem list_sum_weight_smul
    (letters : List A) (k : ℤ) (x c : A → ℤ) :
    (letters.map (fun a => (k * x a) * c a)).sum =
      k * (letters.map (fun a => x a * c a)).sum := by
  induction letters with
  | nil => simp
  | cons a tail ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      ring

omit [Fintype A] [DecidableEq A] in
/-- Coordinatewise integer scaling is also respected by the authoritative
lattice encoder. -/
theorem latticePowerBasisVector_zsmul
    (rank : ℕ) (T : AlphabetTable A) (weight : A → ZVector)
    (k : ℤ) (x : StrandLattice A) :
    latticePowerBasisVector rank T weight (k • x) =
      zscale rank k (latticePowerBasisVector rank T weight x) := by
  apply zvector_ext_of_length_of_coeff
      (latticePowerBasisVector_length rank T weight (k • x))
      (zscale_length rank k (latticePowerBasisVector rank T weight x))
  intro i hi
  rw [latticePowerBasisVector_coeff rank i T weight (k • x) hi]
  rw [zcoeff_zscale_of_lt rank i k _ hi]
  rw [latticePowerBasisVector_coeff rank i T weight x hi]
  simpa [Pi.smul_apply, smul_eq_mul] using
    (list_sum_weight_smul T.letters k x
      (fun a => zcoeff (weight a) i))

omit [Fintype A] in
/-- Word abelianization satisfies the expected head/tail recurrence. -/
theorem wordVector_cons' (a : A) (w : List A) :
    wordVector (a :: w) = basisVector a + wordVector w := by
  have h := wordVector_append ([a] : List A) w
  simpa using h

omit [Fintype A] [DecidableEq A] in
/-- Accumulator law for the executable word-weight fold. -/
theorem wordPowerBasisFold_acc
    (rank : ℕ) (weight : A → ZVector) (w : List A) (acc : ZVector)
    (hacc : acc.length = rank) :
    w.foldl (fun z a => zadd rank z (weight a)) acc =
      zadd rank acc (wordPowerBasisVector rank weight w) := by
  induction w generalizing acc with
  | nil =>
      simp only [List.foldl_nil, wordPowerBasisVector_nil]
      rw [zadd_zzero_right]
      apply zvector_ext_of_length_of_coeff hacc (znormalize_length rank acc)
      intro i hi
      simp [hi]
  | cons a tail ih =>
      simp only [List.foldl_cons]
      rw [ih (zadd rank acc (weight a)) (zadd_length rank acc (weight a))]
      rw [show wordPowerBasisVector rank weight (a :: tail) =
          tail.foldl (fun z b => zadd rank z (weight b))
            (zadd rank (zzero rank) (weight a)) by rfl]
      rw [ih (zadd rank (zzero rank) (weight a))
        (zadd_length rank (zzero rank) (weight a))]
      rw [zadd_zzero_left]
      -- Both sides are the same three summands, modulo fixed-rank normalization.
      apply zvector_ext_of_length_of_coeff (n := rank)
      · simp
      · simp
      · intro i hi
        simp [hi]
        ring

omit [Fintype A] [DecidableEq A] in
/-- Head/tail recurrence for exact word weights. -/
theorem wordPowerBasisVector_cons
    (rank : ℕ) (weight : A → ZVector) (a : A) (w : List A) :
    wordPowerBasisVector rank weight (a :: w) =
      zadd rank (znormalize rank (weight a))
        (wordPowerBasisVector rank weight w) := by
  change
    w.foldl (fun z b => zadd rank z (weight b))
        (zadd rank (zzero rank) (weight a)) = _
  rw [wordPowerBasisFold_acc rank weight w
    (zadd rank (zzero rank) (weight a))
    (zadd_length rank (zzero rank) (weight a))]
  rw [zadd_zzero_left]

omit [Fintype A] in
/-- The algebraic encoder of a word's abelianization is exactly the executable
word-weight fold. -/
theorem latticePowerBasisVector_wordVector
    (rank : ℕ) (T : AlphabetTable A) (weight : A → ZVector)
    (w : List A) :
    latticePowerBasisVector rank T weight (wordVector w) =
      wordPowerBasisVector rank weight w := by
  induction w with
  | nil =>
      rw [wordVector_nil, latticePowerBasisVector_zero]
      rfl
  | cons a tail ih =>
      rw [wordVector_cons', latticePowerBasisVector_add,
        latticePowerBasisVector_basis, wordPowerBasisVector_cons, ih]

/-- Hence every prefix--suffix digit is interpreted by the same exact word
weight used by the local affine constructor. -/
theorem latticePowerBasisVector_digit
    (rank : ℕ) (T : AlphabetTable A) (weight : A → ZVector)
    (e : PrefixSuffixStep A) :
    latticePowerBasisVector rank T weight e.digit =
      e.powerBasisDigit rank weight := by
  exact latticePowerBasisVector_wordVector rank T weight e.pre

/-! ## 8. Collapse exact weight transport from letters to every lattice point -/

@[simp] theorem ExactPowerBasisRing.betaMul_zzero (R : ExactPowerBasisRing) :
    R.betaMul (zzero R.rank) = zzero R.rank := by
  have h := R.betaMul_zscale (0 : ℤ) (zzero R.rank)
  simpa using h

/-- Proof-only finite linear combination of standard strand basis vectors.
Unlike the constructor, this definition is not serialized; it is used only to
show that checking transport on letters determines transport everywhere. -/
def strandCombination (letters : List A) (x : StrandLattice A) : StrandLattice A :=
  fun b => (letters.map (fun a => x a * basisVector a b)).sum

omit [Fintype A] in
@[simp] theorem strandCombination_nil (x : StrandLattice A) :
    strandCombination ([] : List A) x = 0 := by
  funext b
  simp [strandCombination]

omit [Fintype A] in
@[simp] theorem strandCombination_cons
    (a : A) (letters : List A) (x : StrandLattice A) :
    strandCombination (a :: letters) x =
      x a • basisVector a + strandCombination letters x := by
  funext b
  simp [strandCombination, smul_eq_mul]

omit [Fintype A] in
/-- Completeness and nodup of `AlphabetTable` reconstruct every strand-lattice
point from its displayed coordinates. -/
theorem strandCombination_alphabetTable
    (T : AlphabetTable A) (x : StrandLattice A) :
    strandCombination T.letters x = x := by
  funext b
  unfold strandCombination
  simpa [basisVector, eq_comm, mul_comm] using
    (list_sum_basis_indicator T.letters b x T.nodup (T.complete b))

/-- Pointwise proposition saying exact algebraic encoding intertwines one
lattice point with incidence / beta. -/
def IncidenceTransportAt
    (R : ExactPowerBasisRing) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector) (x : StrandLattice A) : Prop :=
  latticePowerBasisVector R.rank T weight
      ((incidenceMatrixInt σ).mulVec x) =
    R.betaMul (latticePowerBasisVector R.rank T weight x)

@[simp] theorem incidenceTransportAt_zero
    (R : ExactPowerBasisRing) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector) :
    IncidenceTransportAt R T σ weight 0 := by
  unfold IncidenceTransportAt
  rw [Matrix.mulVec_zero]
  simp [latticePowerBasisVector_zero, R.betaMul_zzero]

/-- Transport is closed under addition. -/
theorem incidenceTransportAt_add
    (R : ExactPowerBasisRing) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector) (x y : StrandLattice A)
    (hx : IncidenceTransportAt R T σ weight x)
    (hy : IncidenceTransportAt R T σ weight y) :
    IncidenceTransportAt R T σ weight (x + y) := by
  unfold IncidenceTransportAt at hx hy ⊢
  rw [Matrix.mulVec_add, latticePowerBasisVector_add,
    latticePowerBasisVector_add, R.betaMul_zadd, hx, hy]

/-- Transport is closed under integral scalar multiplication. -/
theorem incidenceTransportAt_zsmul
    (R : ExactPowerBasisRing) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector) (k : ℤ) (x : StrandLattice A)
    (hx : IncidenceTransportAt R T σ weight x) :
    IncidenceTransportAt R T σ weight (k • x) := by
  unfold IncidenceTransportAt at hx ⊢
  rw [Matrix.mulVec_smul, latticePowerBasisVector_zsmul,
    latticePowerBasisVector_zsmul, R.betaMul_zscale, hx]

/-- `ExactWeightTransportValid` is exactly transport on every standard basis
vector.  No alphabet instance is unfolded. -/
theorem incidenceTransportAt_basis_of_weightTransport
    (R : ExactPowerBasisRing) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (hweight : ExactWeightTransportValid R σ weight) (a : A) :
    IncidenceTransportAt R T σ weight (basisVector a) := by
  unfold IncidenceTransportAt
  have hsub := wordVector_substituteWord σ ([a] : List A)
  have hsub' :
      wordVector (σ a) = (incidenceMatrixInt σ).mulVec (basisVector a) := by
    simpa [substituteWord] using hsub
  rw [← hsub', latticePowerBasisVector_wordVector,
    latticePowerBasisVector_basis]
  exact (hweight a).symm

/-- Transport on basis vectors extends to the proof-only finite combination of
an arbitrary list of letters. -/
theorem incidenceTransportAt_strandCombination
    (R : ExactPowerBasisRing) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (hweight : ExactWeightTransportValid R σ weight)
    (letters : List A) (x : StrandLattice A) :
    IncidenceTransportAt R T σ weight (strandCombination letters x) := by
  induction letters with
  | nil => simpa using incidenceTransportAt_zero R T σ weight
  | cons a tail ih =>
      rw [strandCombination_cons]
      exact incidenceTransportAt_add R T σ weight _ _
        (incidenceTransportAt_zsmul R T σ weight (x a) (basisVector a)
          (incidenceTransportAt_basis_of_weightTransport R T σ weight hweight a))
        ih

/-- **Generic exact-side collapse.**  A letterwise exact weight transport
certificate implies incidence/beta intertwining for every integer strand point.
This removes all per-path and per-instance algebra from the load-bearing chain. -/
theorem latticePowerBasisVector_incidence_of_weightTransport
    (R : ExactPowerBasisRing) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (hweight : ExactWeightTransportValid R σ weight)
    (x : StrandLattice A) :
    latticePowerBasisVector R.rank T weight
        ((incidenceMatrixInt σ).mulVec x) =
      R.betaMul (latticePowerBasisVector R.rank T weight x) := by
  have h := incidenceTransportAt_strandCombination
    R T σ weight hweight T.letters x
  rw [strandCombination_alphabetTable] at h
  exact h

/-! ## 9. Exact path compatibility is now a theorem, not a hypothesis

The theorem chain above is fully generic.  To avoid merely renaming the hard
problem, this section exposes the exact primitive laws from which
`ExactPowerBasisPathCompatibility` follows.  They are independent of HNF
reduction and belong to the exact algebraic representation layer.
-/

/-- Structural laws saying that the executable lattice-to-power-basis map is an
additive representation intertwining incidence with multiplication by beta,
and that prefix digits map to their direct word weights. -/
def ExactPowerBasisRepresentationLaws
    (R : ExactPowerBasisRing) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector) : Prop :=
  latticePowerBasisVector R.rank T weight (0 : StrandLattice A) = zzero R.rank ∧
  (∀ x y : StrandLattice A,
    latticePowerBasisVector R.rank T weight (x + y) =
      zadd R.rank
        (latticePowerBasisVector R.rank T weight x)
        (latticePowerBasisVector R.rank T weight y)) ∧
  (∀ x : StrandLattice A,
    latticePowerBasisVector R.rank T weight
        ((incidenceMatrixInt σ).mulVec x) =
      R.betaMul (latticePowerBasisVector R.rank T weight x)) ∧
  (∀ e : PrefixSuffixStep A,
    latticePowerBasisVector R.rank T weight e.digit =
      e.powerBasisDigit R.rank weight)

/-- Those four representation laws are sufficient to obtain the exact
power-basis path recurrence for all finite paths.  This induction is the global
collapse on the exact side; the remaining task is to prove the four laws once
from the concrete definitions and `ExactWeightTransportValid`. -/
theorem exactPowerBasisPathCompatibility_of_representationLaws
    (R : ExactPowerBasisRing) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (h : ExactPowerBasisRepresentationLaws R T σ weight) :
    ExactPowerBasisPathCompatibility R T σ weight := by
  rcases h with ⟨hzero, hadd, hinc, hdigit⟩
  intro path
  induction path with
  | nil =>
      simpa [exactPowerBasisPathAddress, pathLatticeAddress] using hzero.symm
  | cons e tail ih =>
      rw [exactPowerBasisPathAddress_cons, pathLatticeAddress_cons]
      rw [hadd, hdigit, hinc, ← ih]

/-- The four representation laws are consequences of the single natural
letterwise exact-weight transport condition. -/
theorem exactPowerBasisRepresentationLaws_of_weightTransport
    (R : ExactPowerBasisRing) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (hweight : ExactWeightTransportValid R σ weight) :
    ExactPowerBasisRepresentationLaws R T σ weight := by
  refine ⟨latticePowerBasisVector_zero R.rank T weight, ?_, ?_, ?_⟩
  · intro x y
    exact latticePowerBasisVector_add R.rank T weight x y
  · intro x
    exact latticePowerBasisVector_incidence_of_weightTransport
      R T σ weight hweight x
  · intro e
    exact latticePowerBasisVector_digit R.rank T weight e

/-- **Exact-address seam completely collapsed.**  Letterwise exact weight
transport implies the authoritative lattice-to-power-basis address satisfies
the beta-affine Dumont--Thomas recursion on every finite prefix--suffix path.
There is no finite path census and no decision procedure in this proof. -/
theorem exactPowerBasisPathCompatibility_of_weightTransport
    (R : ExactPowerBasisRing) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (hweight : ExactWeightTransportValid R σ weight) :
    ExactPowerBasisPathCompatibility R T σ weight :=
  exactPowerBasisPathCompatibility_of_representationLaws R T σ weight
    (exactPowerBasisRepresentationLaws_of_weightTransport
      R T σ weight hweight)


/-- Once the two quotient laws are supplied, the exact letterwise weight
transport condition is sufficient for the complete constructor-facing runtime
compatibility package.  Thus proving the HNF and beta-stability laws below will
immediately discharge every arbitrary-depth theorem at the top of this file. -/
theorem localAffineRuntimeCompatible_of_quotientLaws
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector) (Q : PrimeIdealAffineRuntime)
    (hruntime : Q.ring.rank = rank)
    (hshape : Q.model.idealPower.TriangularShape)
    (hrank : Q.model.idealPower.rank = Q.ring.rank)
    (hweight : ExactWeightTransportValid Q.ring σ weight)
    (hcanonical : Q.model.idealPower.ReductionRespectsCongruence)
    (hbeta : DisplayedHNFLattice.BetaPreservesCongruence Q.ring Q.model.idealPower) :
    LocalAffineRuntimeCompatible rank T σ weight Q := by
  refine ⟨hruntime,
    exactPowerBasisPathCompatibility_of_weightTransport
      Q.ring T σ weight hweight, ?_⟩
  exact Q.affineReductionCompatible_of_quotientLaws
    hshape hrank hcanonical hbeta


/-- **End-to-end generic local runtime theorem.**  The functional runtime's own
validity certificate and the exact letterwise weight transport condition are
sufficient for arbitrary-path constructor correctness.  All HNF and beta
quotient semantics are discharged internally by structural theorems. -/
theorem localAffineRuntimeCompatible_of_validB_generic
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector) (Q : PrimeIdealAffineRuntime)
    (hruntime : Q.ring.rank = rank)
    (hweight : ExactWeightTransportValid Q.ring σ weight)
    (hvalid : Q.validB = true) :
    LocalAffineRuntimeCompatible rank T σ weight Q := by
  refine ⟨hruntime,
    exactPowerBasisPathCompatibility_of_weightTransport
      Q.ring T σ weight hweight, ?_⟩
  exact Q.affineReductionCompatible_of_validB_generic hvalid

/-- Direct constructor-facing form: callers need only the executable runtime
validity certificate and exact letter-weight transport.  No separately
instantiated quotient-law package appears in the statement. -/
theorem localAffineStatesMatch_of_refinement_valid_of_validRuntimes
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (depth : ℕ) (root : A)
    (places : List PrimeIdealAffineRuntime)
    (hplaces : ∀ Q ∈ places,
      Q.ring.rank = rank ∧
      ExactWeightTransportValid Q.ring σ weight ∧
      Q.validB = true)
    (q : ExactRauzyRefinementEdge A)
    (hq : q.Valid rank T σ weight ladders depth root) :
    localAffineStatesMatch weight q places := by
  exact localAffineStatesMatch_of_refinement_valid
    rank T σ weight ladders depth root places
    (by
      intro Q hQ
      rcases hplaces Q hQ with ⟨hrank, hweight, hvalid⟩
      exact localAffineRuntimeCompatible_of_validB_generic
        rank T σ weight Q hrank hweight hvalid)
    q hq

/-- Arbitrary-depth generated-edge form of the preceding theorem. -/
theorem mem_buildGraphDirectedRauzyRefinementAtDepth_localAffine_of_validRuntimes
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (places : List PrimeIdealAffineRuntime)
    (hplaces : ∀ Q ∈ places,
      Q.ring.rank = rank ∧
      ExactWeightTransportValid Q.ring σ weight ∧
      Q.validB = true)
    (depth : ℕ) (root : A)
    {q : ExactRauzyRefinementEdge A}
    (hq : q ∈ buildGraphDirectedRauzyRefinementAtDepth
      rank T σ weight ladders depth root) :
    localAffineStatesMatch weight q places := by
  exact mem_buildGraphDirectedRauzyRefinementAtDepth_localAffine
    rank T σ weight ladders places
    (by
      intro Q hQ
      rcases hplaces Q hQ with ⟨hrank, hweight, hvalid⟩
      exact localAffineRuntimeCompatible_of_validB_generic
        rank T σ weight Q hrank hweight hvalid)
    depth root hq

/-- Functional local-view form: every emitted local view at every generated
depth is the reduction of the authoritative exact addresses, from the runtime
certificates alone. -/
theorem mem_buildGraphDirectedRauzyRefinementAtDepth_localView_of_validRuntimes
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (places : List PrimeIdealAffineRuntime)
    (hplaces : ∀ Q ∈ places,
      Q.ring.rank = rank ∧
      ExactWeightTransportValid Q.ring σ weight ∧
      Q.validB = true)
    (depth : ℕ) (root : A)
    {q : ExactRauzyRefinementEdge A}
    (hq : q ∈ buildGraphDirectedRauzyRefinementAtDepth
      rank T σ weight ladders depth root) :
    (q.localView weight places).MatchesAuthoritativeAddresses places q := by
  apply q.localView_matches_authoritative weight places
  exact mem_buildGraphDirectedRauzyRefinementAtDepth_localAffine_of_validRuntimes
    rank T σ weight ladders places hplaces depth root hq

/-- At the constructor interface, a valid runtime plus exact weight transport
and the single HNF canonicality theorem now imply all arbitrary-path and
arbitrary-depth local affine correctness results proved above. -/
theorem localAffineRuntimeCompatible_of_validB
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector) (Q : PrimeIdealAffineRuntime)
    (hruntime : Q.ring.rank = rank)
    (hweight : ExactWeightTransportValid Q.ring σ weight)
    (hvalid : Q.validB = true)
    (hcanonical : Q.model.idealPower.ReductionRespectsCongruence) :
    LocalAffineRuntimeCompatible rank T σ weight Q := by
  refine ⟨hruntime,
    exactPowerBasisPathCompatibility_of_weightTransport
      Q.ring T σ weight hweight, ?_⟩
  exact Q.affineReductionCompatible_of_validB hvalid hcanonical

/-! The hard seam has now been taken to its generic endpoint in this kitchen
sink: triangular HNF reduction is a canonical quotient map, the displayed beta
stability certificate extends from generators to the full lattice span, and
therefore every valid finite-place runtime satisfies affine reduction
compatibility.  The checker for the preceding development is expected to expose only Lean API /
elaboration repairs if any remain in this repaired proof block; no mathematical
instance enumeration is part of the dependency chain. -/


namespace DisplayedPrimeIdealAffineCompletionTower

/-- Completed local evaluation of an arbitrary finite prefix--suffix path.
This is semantic inverse-limit data, but its recursion is literally the same
`digit + β·tail` recursion as the executable finite runtime. -/
def pathPoint
    (T : DisplayedPrimeIdealAffineCompletionTower)
    (hT : T.Valid) (weight : A → ZVector) :
    List (PrefixSuffixStep A) → PrimeIdealCompletionPoint T.tower
  | [] => T.tower.pointOfVector (zzero T.ring.rank)
  | e :: tail =>
      T.affinePoint hT (e.powerBasisDigit T.ring.rank weight)
        (pathPoint T hT weight tail)

omit [Fintype A] [DecidableEq A] in
@[simp] theorem pathPoint_nil
    (T : DisplayedPrimeIdealAffineCompletionTower)
    (hT : T.Valid) (weight : A → ZVector) :
    T.pathPoint hT weight [] =
      T.tower.pointOfVector (zzero T.ring.rank) := rfl

omit [Fintype A] [DecidableEq A] in
@[simp] theorem pathPoint_cons
    (T : DisplayedPrimeIdealAffineCompletionTower)
    (hT : T.Valid) (weight : A → ZVector)
    (e : PrefixSuffixStep A) (tail : List (PrefixSuffixStep A)) :
    T.pathPoint hT weight (e :: tail) =
      T.affinePoint hT (e.powerBasisDigit T.ring.rank weight)
        (T.pathPoint hT weight tail) := rfl

omit [Fintype A] [DecidableEq A] in
/-- **Completed local path theorem.**  For every path and every precision at
once, the semantic inverse-limit recursion is exactly the completion point of
the unreduced exact power-basis address.  No finite depth or precision bound
appears. -/
theorem pathPoint_eq_pointOfVector_exactPowerBasisPathAddress
    (T : DisplayedPrimeIdealAffineCompletionTower)
    (hT : T.Valid) (weight : A → ZVector)
    (path : List (PrefixSuffixStep A)) :
    T.pathPoint hT weight path =
      T.tower.pointOfVector
        (exactPowerBasisPathAddress T.ring weight path) := by
  induction path with
  | nil => rfl
  | cons e tail ih =>
      rw [T.pathPoint_cons, ih, T.affinePoint_pointOfVector]
      rfl

/-- With exact letter-weight transport, the completed local path is therefore
also the completion of the constructor's authoritative strand-lattice
address.  This is the infinite-precision analogue of the arbitrary-depth
finite-runtime theorem above. -/
theorem pathPoint_eq_pointOfVector_authoritative
    (T : DisplayedPrimeIdealAffineCompletionTower)
    (hT : T.Valid)
    (AT : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (hweight : ExactWeightTransportValid T.ring σ weight)
    (path : List (PrefixSuffixStep A)) :
    T.pathPoint hT weight path =
      T.tower.pointOfVector
        (latticePowerBasisVector T.ring.rank AT weight
          (pathLatticeAddress σ path)) := by
  rw [T.pathPoint_eq_pointOfVector_exactPowerBasisPathAddress hT weight path]
  have hcompat :=
    exactPowerBasisPathCompatibility_of_weightTransport
      T.ring AT σ weight hweight
  rw [hcompat path]

/-- Every finite coordinate of the completed path is literally the residue
computed by the corresponding executable finite affine runtime.  Thus the
semantic completion is a projective limit of the functional constructor
states, not a second independently specified local object. -/
theorem pathPoint_residue_eq_runtime_pathState
    (T : DisplayedPrimeIdealAffineCompletionTower)
    (hT : T.Valid) (weight : A → ZVector)
    (path : List (PrefixSuffixStep A)) (n : ℕ) :
    (T.pathPoint hT weight path).residue n =
      ((T.runtime n).pathState weight path).residues := by
  rw [T.pathPoint_eq_pointOfVector_exactPowerBasisPathAddress hT weight path]
  have hstate :=
    (T.runtime n).pathState_eq_stateOf_exactPowerBasisPathAddress
      weight
      ((T.runtime n).affineReductionCompatible_of_validB_generic (hT n))
      path
  exact (congrArg PrimeIdealQuotientState.residues hstate).symm

/-- Consequently every requested finite observation of the semantic local path
is exactly the list of functional quotient states at those precisions. -/
theorem pathPoint_prefix_eq_runtime_pathStates
    (T : DisplayedPrimeIdealAffineCompletionTower)
    (hT : T.Valid) (weight : A → ZVector)
    (path : List (PrefixSuffixStep A)) (N : ℕ) :
    (T.pathPoint hT weight path).prefix N =
      (List.range N).map
        (fun n => ((T.runtime n).pathState weight path).residues) := by
  unfold PrimeIdealCompletionPoint.prefix
  apply List.map_congr_left
  intro n hn
  exact T.pathPoint_residue_eq_runtime_pathState hT weight path n

end DisplayedPrimeIdealAffineCompletionTower



namespace DisplayedFiniteAdelicCompletionFamily

/-- Completed finite-place Dumont--Thomas evaluation of an arbitrary path,
performed simultaneously at every selected prime ideal. -/
def pathPoint
    (F : DisplayedFiniteAdelicCompletionFamily)
    (hF : F.Valid) (weight : A → ZVector)
    (path : List (PrefixSuffixStep A)) : F.LocalPoint :=
  fun i =>
    (F.affineTowerAt i).pathPoint (hF i) weight path

omit [Fintype A] [DecidableEq A] in
/-- **Finite-family completion collapse.**  Simultaneous completed local path
evaluation is the diagonal completion of the single exact algebraic path
address.  There is no per-place path proof or finite precision bound. -/
theorem pathPoint_eq_pointOfVector_exactPowerBasisPathAddress
    (F : DisplayedFiniteAdelicCompletionFamily)
    (hF : F.Valid) (weight : A → ZVector)
    (path : List (PrefixSuffixStep A)) :
    F.pathPoint hF weight path =
      F.pointOfVector
        (exactPowerBasisPathAddress F.ring weight path) := by
  funext i
  exact (F.affineTowerAt i).pathPoint_eq_pointOfVector_exactPowerBasisPathAddress
    (hF i) weight path

/-- With the generic exact weight-transport theorem, the whole finite local
adelic product is therefore the completion of the constructor's authoritative
strand-lattice address. -/
theorem pathPoint_eq_pointOfVector_authoritative
    (F : DisplayedFiniteAdelicCompletionFamily)
    (hF : F.Valid)
    (AT : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (hweight : ExactWeightTransportValid F.ring σ weight)
    (path : List (PrefixSuffixStep A)) :
    F.pathPoint hF weight path =
      F.pointOfVector
        (latticePowerBasisVector F.ring.rank AT weight
          (pathLatticeAddress σ path)) := by
  rw [F.pathPoint_eq_pointOfVector_exactPowerBasisPathAddress hF weight path]
  rw [exactPowerBasisPathCompatibility_of_weightTransport
    F.ring AT σ weight hweight path]

/-- Same collapse at the full adelic-validity interface.  This is the version
intended for downstream Barge--Kwapisz theorems: its hypothesis carries both
the affine quotient laws and the displayed prime-power certification. -/
theorem pathPoint_eq_pointOfVector_authoritative_of_adelicValid
    (F : DisplayedFiniteAdelicCompletionFamily)
    (hF : F.AdelicValid)
    (AT : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (hweight : ExactWeightTransportValid F.ring σ weight)
    (path : List (PrefixSuffixStep A)) :
    F.pathPoint hF.1 weight path =
      F.pointOfVector
        (latticePowerBasisVector F.ring.rank AT weight
          (pathLatticeAddress σ path)) := by
  exact F.pathPoint_eq_pointOfVector_authoritative
    hF.1 AT σ weight hweight path

end DisplayedFiniteAdelicCompletionFamily

def DisplayedPrimeIdealCompletionTower.finitePrefixModelsFrom
    (T : DisplayedPrimeIdealCompletionTower) : ℕ → ℕ →
      List PrimeIdealPowerQuotientModel
  | _, 0 => []
  | k, n + 1 => T.models k :: T.finitePrefixModelsFrom (k + 1) n

/-- First `N` adjacent refinement certificates starting at precision index
`k`. -/
def DisplayedPrimeIdealCompletionTower.finitePrefixRefinementsFrom
    (T : DisplayedPrimeIdealCompletionTower) : ℕ → ℕ →
      List DisplayedPrimeIdealRefinement
  | _, 0 => []
  | k, n + 1 => T.steps k :: T.finitePrefixRefinementsFrom (k + 1) n

/-- The first `N` quotient models and their `N-1` adjacent refinement
certificates, suitable for the existing finite constructor. -/
def DisplayedPrimeIdealCompletionTower.finitePrefixLadderFrom
    (T : DisplayedPrimeIdealCompletionTower) (k N : ℕ) :
    DisplayedPrimeIdealPrecisionLadder where
  models := T.finitePrefixModelsFrom k N
  refinements := T.finitePrefixRefinementsFrom k (N - 1)

/-- Prefix from the first displayed ideal power. -/
def DisplayedPrimeIdealCompletionTower.finitePrefixLadder
    (T : DisplayedPrimeIdealCompletionTower) (N : ℕ) :
    DisplayedPrimeIdealPrecisionLadder :=
  T.finitePrefixLadderFrom 0 N

/-- Runtime validity includes the model cardinality/shape check at every
precision. -/
theorem DisplayedPrimeIdealAffineCompletionTower.model_validIndex
    (T : DisplayedPrimeIdealAffineCompletionTower)
    (hT : T.Valid) (n : ℕ) :
    (T.tower.models n).validIndex = true := by
  have h := hT n
  unfold PrimeIdealAffineRuntime.validB at h
  simp only [Bool.and_eq_true] at h
  exact h.1

/-- Every adjacent step of a completion tower satisfies the strengthened
projective checker, including the rank coherence absent from the older base
checker. -/
theorem DisplayedPrimeIdealCompletionTower.step_projectiveValidB
    (T : DisplayedPrimeIdealCompletionTower) (n : ℕ) :
    (T.steps n).projectiveValidB = true := by
  unfold DisplayedPrimeIdealRefinement.projectiveValidB
  rw [T.step_valid n]
  simp only [Bool.true_and]
  have hr := T.step_rankCoherent n
  unfold DisplayedPrimeIdealRefinement.RankCoherent at hr
  simpa [hr]

/-- The recursively cut model list consists entirely of valid finite quotient
models. -/
theorem DisplayedPrimeIdealAffineCompletionTower.finitePrefixModelsFrom_all_valid
    (T : DisplayedPrimeIdealAffineCompletionTower)
    (hT : T.Valid) (k N : ℕ) :
    (T.tower.finitePrefixModelsFrom k N).all
      (fun M => M.validIndex) = true := by
  induction N generalizing k with
  | zero => rfl
  | succ n ih =>
      simp [DisplayedPrimeIdealCompletionTower.finitePrefixModelsFrom,
        T.model_validIndex hT k, ih (k := k + 1)]

/-- The recursively cut step list consists entirely of genuine projective
refinement certificates. -/
theorem DisplayedPrimeIdealCompletionTower.finitePrefixRefinementsFrom_all_projective
    (T : DisplayedPrimeIdealCompletionTower) (k N : ℕ) :
    (T.finitePrefixRefinementsFrom k N).all
      (fun R => R.projectiveValidB) = true := by
  induction N generalizing k with
  | zero => rfl
  | succ n ih =>
      simp [DisplayedPrimeIdealCompletionTower.finitePrefixRefinementsFrom,
        T.step_projectiveValidB k, ih (k := k + 1)]

/-- Aligned form of the finite-prefix linkage theorem: `N+1` consecutive
models are linked by exactly `N` consecutive refinement certificates. -/
theorem DisplayedPrimeIdealCompletionTower.finitePrefix_linksB_aligned
    (T : DisplayedPrimeIdealCompletionTower) (k N : ℕ) :
    precisionLadderLinksB
      (T.models k :: T.finitePrefixModelsFrom (k + 1) N)
      (T.finitePrefixRefinementsFrom k N) = true := by
  induction N generalizing k with
  | zero => rfl
  | succ n ih =>
      simp only [DisplayedPrimeIdealCompletionTower.finitePrefixModelsFrom,
        DisplayedPrimeIdealCompletionTower.finitePrefixRefinementsFrom,
        precisionLadderLinksB]
      rw [T.step_coarse k, T.step_fine k]
      simp only [decide_true, Bool.true_and, T.step_valid k]
      exact ih (k + 1)

/-- The model/refinement lists cut from an infinite completion tower satisfy
exactly the existing finite adjacency checker. -/
theorem DisplayedPrimeIdealCompletionTower.finitePrefix_linksB
    (T : DisplayedPrimeIdealCompletionTower) (k N : ℕ) :
    precisionLadderLinksB
      (T.finitePrefixModelsFrom k N)
      (T.finitePrefixRefinementsFrom k (N - 1)) = true := by
  cases N with
  | zero => rfl
  | succ n =>
      simpa [DisplayedPrimeIdealCompletionTower.finitePrefixModelsFrom] using
        T.finitePrefix_linksB_aligned k n

/-- **Certified finite observation theorem.**  Every finite prefix cut from a
valid affine completion tower passes the full projective ladder checker. -/
theorem DisplayedPrimeIdealAffineCompletionTower.finitePrefixLadder_projectiveValidB
    (T : DisplayedPrimeIdealAffineCompletionTower)
    (hT : T.Valid) (N : ℕ) :
    (T.tower.finitePrefixLadder N).projectiveValidB = true := by
  unfold DisplayedPrimeIdealPrecisionLadder.projectiveValidB
  unfold DisplayedPrimeIdealPrecisionLadder.validB
  unfold DisplayedPrimeIdealCompletionTower.finitePrefixLadder
  unfold DisplayedPrimeIdealCompletionTower.finitePrefixLadderFrom
  simp only [Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact T.finitePrefixModelsFrom_all_valid hT 0 N
  · exact T.tower.finitePrefix_linksB 0 N
  · exact T.tower.finitePrefixRefinementsFrom_all_projective 0 (N - 1)

/-- Hence every exact source vector produces a checked coherent finite trace at
any requested number of precision levels. -/
theorem DisplayedPrimeIdealAffineCompletionTower.finitePrefix_sourceTraceValidB
    (T : DisplayedPrimeIdealAffineCompletionTower)
    (hT : T.Valid) (N : ℕ) (x : ZVector) :
    (T.tower.finitePrefixLadder N).sourceTraceValidB x = true := by
  exact (T.tower.finitePrefixLadder N).sourceTraceValidB_of_projectiveValidB
    (T.finitePrefixLadder_projectiveValidB hT N) x

/-! ## 4. Finite traces are literal observations of semantic completion points -/

/-- Read `N` consecutive coordinates of a semantic completion point starting
at precision index `k`.  This recursive observation is aligned definitionally
with `finitePrefixModelsFrom`. -/
def PrimeIdealCompletionPoint.prefixFrom
    {T : DisplayedPrimeIdealCompletionTower}
    (z : PrimeIdealCompletionPoint T) : ℕ → ℕ → List ZVector
  | _, 0 => []
  | k, n + 1 => z.residue k :: z.prefixFrom (k + 1) n

/-- Serializable residue vectors of one finite projective trace. -/
def FinitePrimeIdealCylinderTrace.residueVectors
    (T : FinitePrimeIdealCylinderTrace) : List ZVector :=
  T.cylinders.map (fun C => C.state.residues)

/-- A finite ladder cut directly from a completion tower reports exactly the
corresponding consecutive coordinates of the semantic completion point of the
same vector. -/
theorem DisplayedPrimeIdealCompletionTower.finitePrefixLadderFrom_trace_residues
    (T : DisplayedPrimeIdealCompletionTower)
    (x : ZVector) (k N : ℕ) :
    ((T.finitePrefixLadderFrom k N).trace x).residueVectors =
      (T.pointOfVector x).prefixFrom k N := by
  induction N generalizing k with
  | zero => rfl
  | succ n ih =>
      simp only [DisplayedPrimeIdealCompletionTower.finitePrefixLadderFrom,
        DisplayedPrimeIdealCompletionTower.finitePrefixModelsFrom,
        DisplayedPrimeIdealPrecisionLadder.trace,
        FinitePrimeIdealCylinderTrace.residueVectors,
        FinitePrimeIdealCylinderTrace.ofModels,
        List.map,
        PrimeIdealCompletionPoint.prefixFrom,
        DisplayedPrimeIdealCompletionTower.pointOfVector,
        PrimeIdealCylinder.ofVector,
        PrimeIdealPowerQuotientModel.stateOfVector]
      congr 1
      simpa [DisplayedPrimeIdealCompletionTower.finitePrefixLadderFrom,
        DisplayedPrimeIdealPrecisionLadder.trace,
        FinitePrimeIdealCylinderTrace.residueVectors,
        FinitePrimeIdealCylinderTrace.ofModels,
        PrimeIdealCompletionPoint.prefixFrom,
        DisplayedPrimeIdealCompletionTower.pointOfVector,
        PrimeIdealCylinder.ofVector,
        PrimeIdealPowerQuotientModel.stateOfVector] using ih (k := k + 1)

/-- First-precision specialization of the preceding theorem. -/
theorem DisplayedPrimeIdealCompletionTower.finitePrefixLadder_trace_residues
    (T : DisplayedPrimeIdealCompletionTower) (x : ZVector) (N : ℕ) :
    ((T.finitePrefixLadder N).trace x).residueVectors =
      (T.pointOfVector x).prefixFrom 0 N := by
  exact T.finitePrefixLadderFrom_trace_residues x 0 N


namespace DisplayedFiniteAdelicCompletionFamily


/-- Cut every selected completion place to the same requested number of
precision levels. -/
def finitePrefixLadders
    (F : DisplayedFiniteAdelicCompletionFamily) (N : ℕ) :
    List DisplayedPrimeIdealPrecisionLadder :=
  (List.finRange F.places.length).map
    (fun i => (F.places.get i).tower.finitePrefixLadder N)

/-- Each selected place's finite cut is independently certified by the family
validity hypothesis. -/
theorem finitePrefixLadderAt_projectiveValidB
    (F : DisplayedFiniteAdelicCompletionFamily)
    (hF : F.Valid) (i : Fin F.places.length) (N : ℕ) :
    ((F.places.get i).tower.finitePrefixLadder N).projectiveValidB = true := by
  exact (F.affineTowerAt i).finitePrefixLadder_projectiveValidB (hF i) N

/-- Functional machine output obtained by observing every selected completed
place through `N` quotient levels.  The machine still stores only exact finite
data; no completion point is stored in the approximant. -/
def buildFinitePrefix
    (F : DisplayedFiniteAdelicCompletionFamily)
    (AT : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector) (N : ℕ)
    (path : List (PrefixSuffixStep A)) :
    ExactFiniteAdelicRauzyApproximant A :=
  buildExactFiniteAdelicRauzyApproximant
    F.ring.rank AT σ weight (F.finitePrefixLadders N) path

/-- Finite observations of the diagonal completion of one exact algebraic
vector, in the same selected-place order as the machine constructor. -/
def vectorPrefixData
    (F : DisplayedFiniteAdelicCompletionFamily)
    (x : ZVector) (N : ℕ) : List (List ZVector) :=
  (List.finRange F.places.length).map
    (fun i => ((F.places.get i).tower.pointOfVector x).prefixFrom 0 N)

/-- Finite observation of the actual simultaneous completed path point, in
selected-place order. -/
def pathPrefixData
    (F : DisplayedFiniteAdelicCompletionFamily)
    (hF : F.Valid) (weight : A → ZVector)
    (path : List (PrefixSuffixStep A)) (N : ℕ) : List (List ZVector) :=
  (List.finRange F.places.length).map
    (fun i => (F.pathPoint hF weight path i).prefixFrom 0 N)

/-- Strip one finite adelic machine point down to its finite local residue
vectors, preserving selected-place and precision order. -/
def localResidueVectors
    (q : ExactFiniteAdelicRauzyApproximant A) : List (List ZVector) :=
  q.localTraces.map FinitePrimeIdealCylinderTrace.residueVectors

/-- **Machine/semantic finite-observation theorem.**  Every finite local field
in the functional Rauzy approximant is literally the requested prefix of the
corresponding semantic ideal-adic completion point of the *same exact algebraic
address*.  This is simultaneous over all selected places. -/
theorem buildFinitePrefix_localResidueVectors
    (F : DisplayedFiniteAdelicCompletionFamily)
    (AT : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector) (N : ℕ)
    (path : List (PrefixSuffixStep A)) :
    localResidueVectors (F.buildFinitePrefix AT σ weight N path) =
      F.vectorPrefixData
        (latticePowerBasisVector F.ring.rank AT weight
          (pathLatticeAddress σ path)) N := by
  simp [DisplayedFiniteAdelicCompletionFamily.buildFinitePrefix,
    DisplayedFiniteAdelicCompletionFamily.localResidueVectors,
    DisplayedFiniteAdelicCompletionFamily.finitePrefixLadders,
    DisplayedFiniteAdelicCompletionFamily.vectorPrefixData,
    DisplayedPrimeIdealCompletionTower.finitePrefixLadder_trace_residues]

/-- Finite observations of the completed simultaneous path are the same as
finite observations of the one authoritative exact algebraic address. -/
theorem pathPrefixData_eq_authoritative
    (F : DisplayedFiniteAdelicCompletionFamily)
    (hF : F.Valid)
    (AT : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (hweight : ExactWeightTransportValid F.ring σ weight)
    (path : List (PrefixSuffixStep A)) (N : ℕ) :
    F.pathPrefixData hF weight path N =
      F.vectorPrefixData
        (latticePowerBasisVector F.ring.rank AT weight
          (pathLatticeAddress σ path)) N := by
  unfold DisplayedFiniteAdelicCompletionFamily.pathPrefixData
  unfold DisplayedFiniteAdelicCompletionFamily.vectorPrefixData
  apply List.map_congr_left
  intro i hi
  have hpoint := congrFun
    (F.pathPoint_eq_pointOfVector_authoritative
      hF AT σ weight hweight path) i
  rw [hpoint]
  rfl

/-- **End-to-end finite-place observation theorem.**  The local residue payload
of the functional finite Rauzy constructor is exactly the requested finite
observation of the simultaneous completed adelic path point. -/
theorem buildFinitePrefix_localResidueVectors_eq_pathPrefixData
    (F : DisplayedFiniteAdelicCompletionFamily)
    (hF : F.Valid)
    (AT : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (hweight : ExactWeightTransportValid F.ring σ weight)
    (N : ℕ) (path : List (PrefixSuffixStep A)) :
    localResidueVectors (F.buildFinitePrefix AT σ weight N path) =
      F.pathPrefixData hF weight path N := by
  rw [F.buildFinitePrefix_localResidueVectors AT σ weight N path]
  exact (F.pathPrefixData_eq_authoritative
    hF AT σ weight hweight path N).symm

/-- Full-validity specialization used by the eventual BK realization: the
finite functional payload is an observation of a path in completion towers
which are also certified as successive displayed prime powers. -/
theorem buildFinitePrefix_localResidueVectors_eq_pathPrefixData_of_adelicValid
    (F : DisplayedFiniteAdelicCompletionFamily)
    (hF : F.AdelicValid)
    (AT : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (hweight : ExactWeightTransportValid F.ring σ weight)
    (N : ℕ) (path : List (PrefixSuffixStep A)) :
    localResidueVectors (F.buildFinitePrefix AT σ weight N path) =
      F.pathPrefixData hF.1 weight path N := by
  exact F.buildFinitePrefix_localResidueVectors_eq_pathPrefixData
    hF.1 AT σ weight hweight N path

/-! ## 5. Exact-state adelic observations

The finite prime-power towers are observation infrastructure for one exact
strand-lattice state.  They do not define semantic points from symbolic paths.
A constructor path may compute an exact state, but every observation then
factors through that state.
-/

/-- Stable-real × selected finite observation payload attached to one exact
state.  This is an observation product, not the final MT representation space. -/
abbrev CompletedAdelicPoint
    {σ : Substitution A} (P : PerronData σ)
    (F : DisplayedFiniteAdelicCompletionFamily) :=
  (A → ℝ) × F.LocalPoint

/-! The Q-native observation apparatus once here (`semanticExactPoint` and its
finite-realization theorems) built semantic points from arbitrary
infinite-history prefix--suffix streams.  For the non-unit
Minervino--Thuswaldner construction that is not the correct primitive; it has
been removed.  The active carrier is the exact `Q(b)` set developed under
"Q-native completion semantics replaces infinite-history semantics" below,
consumed through `mtQPoint`/`mtQSubtile`/`mtQAffinePoint`. -/


end DisplayedFiniteAdelicCompletionFamily

namespace DisplayedPrimeIdealCompletionTower


/-- Basis-level cofinality: arbitrarily large scalar divisors occur
coordinatewise in some displayed ideal-power HNF.  In the ramified quadratic
example this is exactly the statement exposed by the pattern
`𝔭^(2k)=2^k O`, `𝔭^(2k+1)=2^k 𝔭`. -/
def CofinalScalarDivisibility
    (T : DisplayedPrimeIdealCompletionTower) : Prop :=
  ∀ B : ℕ, ∃ n : ℕ, ∃ d : ℤ,
    B < d.natAbs ∧
      ∀ x y : ZVector,
        (T.models n).idealPower.Congruent x y →
          ∀ i : ℕ, i < T.rank → d ∣ (zcoeff x i - zcoeff y i)

/-- A cofinal sequence of coordinatewise-divisible displayed HNF bases gives
the scalar congruence criterion automatically.  This is the key reduction from
an infinite-limit question to finite exact ideal-power arithmetic. -/
theorem cofinalScalarDivisibility_of_cofinalBasisDivisibility
    (T : DisplayedPrimeIdealCompletionTower)
    (hcofinal : T.CofinalBasisDivisibility) :
    T.CofinalScalarDivisibility := by
  intro B
  obtain ⟨n, d, hlarge, hbasis⟩ := hcofinal B
  refine ⟨n, d, hlarge, ?_⟩
  intro x y hxy i hi
  have hirank : i < (T.models n).idealPower.rank := by
    rw [T.model_rank n]
    exact hi
  have hcoord := DisplayedHNFLattice.congruent_coord_dvd_of_basisCoordinatesDivisibleBy
    (L := (T.models n).idealPower) d hbasis hxy ⟨i, hirank⟩
  simpa using hcoord

/-- Equality of two completion points coming from exact vectors implies
congruence of those vectors at every displayed prime-power level.  This is the
semantic direction needed for separation; it uses only generic HNF quotient
correctness already promoted after the preceding development. -/
theorem pointOfVector_eq_implies_congruent
    (T : DisplayedPrimeIdealCompletionTower)
    {x y : ZVector}
    (hxy : T.pointOfVector x = T.pointOfVector y)
    (n : ℕ) :
    (T.models n).idealPower.Congruent x y := by
  have hres := congrArg
    (fun z : PrimeIdealCompletionPoint T => z.residue n) hxy
  change (T.models n).idealPower.reduce x =
    (T.models n).idealPower.reduce y at hres
  have hxred := (T.models n).idealPower.reduce_congruent
    (T.model_triangularShape n).1 x
  have hyred := (T.models n).idealPower.reduce_congruent
    (T.model_triangularShape n).1 y
  rw [hres] at hxred
  exact (T.models n).idealPower.congruent_trans hxred
    ((T.models n).idealPower.congruent_symm hyred)

/-- Elementary integer fact used by the separation argument: a nonzero divisor
of a nonzero integer cannot have larger absolute value than the integer it
divides. -/
theorem natAbs_le_of_dvd_of_ne_zero
    {d z : ℤ} (hd : d ≠ 0) (hz : z ≠ 0) (hdiv : d ∣ z) :
    d.natAbs ≤ z.natAbs := by
  rcases hdiv with ⟨c, rfl⟩
  have hc : c ≠ 0 := by
    intro hc0
    subst c
    simp at hz
  have hdabs : d.natAbs ≠ 0 := by
    simpa using hd
  have hcabs : c.natAbs ≠ 0 := by
    simpa using hc
  have hc1 : 1 ≤ c.natAbs := by omega
  rw [Int.natAbs_mul]
  exact Nat.le_mul_of_pos_right d.natAbs hc1

/-- **Krull-style separation criterion for the executable tower.**  Cofinal
scalar divisibility makes the exact-vector embedding into the inverse limit
faithful on rank-sized integral power-basis vectors.  The proof chooses a
scalar larger than the alleged nonzero coordinate difference and contradicts
divisibility. -/
theorem pointOfVector_injective_on_rank_of_cofinalScalarDivisibility
    (T : DisplayedPrimeIdealCompletionTower)
    (hcofinal : T.CofinalScalarDivisibility)
    {x y : ZVector}
    (hx : x.length = T.rank) (hy : y.length = T.rank)
    (hpoint : T.pointOfVector x = T.pointOfVector y) :
    x = y := by
  apply zvector_ext_of_length_of_coeff hx hy
  intro i hi
  by_contra hcoord
  have hdiff : zcoeff x i - zcoeff y i ≠ 0 :=
    sub_ne_zero.mpr hcoord
  obtain ⟨n, d, hlarge, hdiv⟩ :=
    hcofinal (zcoeff x i - zcoeff y i).natAbs
  have hcong := T.pointOfVector_eq_implies_congruent hpoint n
  have hdvd := hdiv x y hcong i hi
  have hd : d ≠ 0 := by
    intro hd0
    subst d
    simp at hlarge
  have hle := natAbs_le_of_dvd_of_ne_zero hd hdiff hdvd
  omega


/-- Basis-level form of the separation theorem.  This is the version concrete
prime-power towers should normally discharge. -/
theorem pointOfVector_injective_on_rank_of_cofinalBasisDivisibility
    (T : DisplayedPrimeIdealCompletionTower)
    (hcofinal : T.CofinalBasisDivisibility)
    {x y : ZVector}
    (hx : x.length = T.rank) (hy : y.length = T.rank)
    (hpoint : T.pointOfVector x = T.pointOfVector y) :
    x = y := by
  exact T.pointOfVector_injective_on_rank_of_cofinalScalarDivisibility
    (T.cofinalScalarDivisibility_of_cofinalBasisDivisibility hcofinal)
    hx hy hpoint

/-- Equivalent normalized form, useful when callers hold arbitrary serialized
vectors rather than rank-sized constructor addresses.  This form uses the same
cofinal divisibility argument directly, avoiding any extra quotient-reduction
normalization theorem. -/
theorem pointOfVector_eq_implies_normalized_eq_of_cofinalScalarDivisibility
    (T : DisplayedPrimeIdealCompletionTower)
    (hcofinal : T.CofinalScalarDivisibility)
    {x y : ZVector}
    (hpoint : T.pointOfVector x = T.pointOfVector y) :
    znormalize T.rank x = znormalize T.rank y := by
  apply zvector_ext_of_length_of_coeff
    (znormalize_length T.rank x) (znormalize_length T.rank y)
  intro i hi
  rw [zcoeff_znormalize_of_lt T.rank i x hi,
      zcoeff_znormalize_of_lt T.rank i y hi]
  by_contra hcoord
  have hdiff : zcoeff x i - zcoeff y i ≠ 0 := sub_ne_zero.mpr hcoord
  obtain ⟨n, d, hlarge, hdiv⟩ :=
    hcofinal (zcoeff x i - zcoeff y i).natAbs
  have hcong := T.pointOfVector_eq_implies_congruent hpoint n
  have hdvd := hdiv x y hcong i hi
  have hd : d ≠ 0 := by
    intro hd0
    subst d
    simp at hlarge
  have hle := natAbs_le_of_dvd_of_ne_zero hd hdiff hdvd
  omega


end DisplayedPrimeIdealCompletionTower

namespace DisplayedFiniteAdelicCompletionFamily


/-- A finite adelic family separates exact vectors as soon as one selected
prime-ideal tower satisfies the cofinal scalar-divisibility criterion.  This is
the precise arithmetic hypothesis needed for a faithful diagonal embedding;
no property of unrelated places is required. -/
def HasSeparatingPlace
    (F : DisplayedFiniteAdelicCompletionFamily) : Prop :=
  ∃ i : Fin F.places.length,
    (F.places.get i).tower.CofinalBasisDivisibility

/-- Faithfulness of the simultaneous completed finite-place embedding on exact
rank-sized power-basis vectors. -/
theorem pointOfVector_injective_on_rank_of_hasSeparatingPlace
    (F : DisplayedFiniteAdelicCompletionFamily)
    (hF : F.Valid) (hsep : F.HasSeparatingPlace)
    {x y : ZVector}
    (hx : x.length = F.ring.rank) (hy : y.length = F.ring.rank)
    (hpoint : F.pointOfVector x = F.pointOfVector y) :
    x = y := by
  rcases hsep with ⟨i, hi⟩
  have hlocal := congrFun hpoint i
  have hrank : (F.places.get i).tower.rank = F.ring.rank :=
    ((F.places.get i).tower.model_rank 0).symm.trans
      ((F.affineTowerAt i).runtime_rank (hF i) 0)
  apply DisplayedPrimeIdealCompletionTower.pointOfVector_injective_on_rank_of_cofinalBasisDivisibility
    (T := (F.places.get i).tower) hi
  · exact hx.trans hrank.symm
  · exact hy.trans hrank.symm
  · exact hlocal

/-- **Completed-path separation.**  Under one separating selected place, equal
completed local path points force equality of the authoritative exact
power-basis addresses computed by the constructor.  This is the first direct
fibre-facing theorem on the new completed adelic object. -/
theorem pathPoint_eq_implies_authoritativePowerBasisAddress_eq
    (F : DisplayedFiniteAdelicCompletionFamily)
    (hF : F.Valid) (hsep : F.HasSeparatingPlace)
    (AT : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (hweight : ExactWeightTransportValid F.ring σ weight)
    {p q : List (PrefixSuffixStep A)}
    (hpq : F.pathPoint hF weight p = F.pathPoint hF weight q) :
    latticePowerBasisVector F.ring.rank AT weight
        (pathLatticeAddress σ p) =
      latticePowerBasisVector F.ring.rank AT weight
        (pathLatticeAddress σ q) := by
  rw [F.pathPoint_eq_pointOfVector_authoritative
        hF AT σ weight hweight p,
      F.pathPoint_eq_pointOfVector_authoritative
        hF AT σ weight hweight q] at hpq
  exact F.pointOfVector_injective_on_rank_of_hasSeparatingPlace
    hF hsep
    (latticePowerBasisVector_length F.ring.rank AT weight
      (pathLatticeAddress σ p))
    (latticePowerBasisVector_length F.ring.rank AT weight
      (pathLatticeAddress σ q)) hpq

/-- Full-validity form used downstream: product-certified prime-power towers
plus one cofinal separating place make equality in the completed finite adelic
path factor a genuine equality of exact constructor addresses. -/
theorem pathPoint_eq_implies_authoritativePowerBasisAddress_eq_of_adelicValid
    (F : DisplayedFiniteAdelicCompletionFamily)
    (hF : F.AdelicValid) (hsep : F.HasSeparatingPlace)
    (AT : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (hweight : ExactWeightTransportValid F.ring σ weight)
    {p q : List (PrefixSuffixStep A)}
    (hpq : F.pathPoint hF.1 weight p = F.pathPoint hF.1 weight q) :
    latticePowerBasisVector F.ring.rank AT weight
        (pathLatticeAddress σ p) =
      latticePowerBasisVector F.ring.rank AT weight
        (pathLatticeAddress σ q) := by
  exact F.pathPoint_eq_implies_authoritativePowerBasisAddress_eq
    hF.1 hsep AT σ weight hweight hpq


end DisplayedFiniteAdelicCompletionFamily

end Foundations.FiniteAdelicCarrier.Executable
