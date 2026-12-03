import Mathlib
import Foundations.FiniteAdelicCarrier.ExecutableRuntime
import Foundations.FiniteAdelicCarrier.ExecutableCompletionTowers
import Foundations.Spectral.PerronCoordinate
import Foundations.Substitutions.Dynamics.CoincidenceWitness

/-!
# Exact `Q(b)` carriers, affine transitions, and realization interfaces

The `Q(b)`/prefix--suffix viewpoint is part of the Dumont--Thomas and Rauzy-fractal
tradition developed through Arnoux--Ito and Canterini--Siegel and, for the non-unit adelic
setting used downstream, Minervino--Thuswaldner.  This file provides the exact
power-basis/`ℚ` carrier API used by the executable constructor; it does not claim the
underlying numeration or geometric-representation ideas as new.
-/

namespace Foundations.Substitutions.Dynamics.ExactQCarrier

open Foundations
open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Spectral
open scoped BigOperators Matrix

variable {B : Type*} [Fintype B] [DecidableEq B]

open DisplayedFiniteAdelicCompletionFamily

/-- Normalization to a fixed rank is idempotent: re-truncating an
already-truncated vector changes nothing. -/
theorem znormalize_idem (n : ℕ) (x : ZVector) :
    znormalize n (znormalize n x) = znormalize n x := by
  apply zvector_ext_of_length_of_coeff (znormalize_length n _) (znormalize_length n x)
  intro i hi
  exact zcoeff_znormalize_of_lt n i _ hi

/-- Canonical HNF reduction does not see an extra rank-truncation on its
input: the reducer already normalizes to that rank as its first step. -/
theorem _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedHNFLattice.reduce_znormalize (L : DisplayedHNFLattice) (x : ZVector) :
    L.reduce (znormalize L.rank x) = L.reduce x := by
  unfold DisplayedHNFLattice.reduce
  rw [znormalize_idem]

/-- Consequently the finite quotient reducer is also insensitive to an extra
rank-truncation on its input. -/
theorem _root_.Foundations.FiniteAdelicCarrier.Executable.PrimeIdealPowerQuotientModel.reduce_znormalize
    (M : PrimeIdealPowerQuotientModel) (x : ZVector) :
    M.reduce (znormalize M.idealPower.rank x) = M.reduce x := by
  unfold PrimeIdealPowerQuotientModel.reduce
  rw [DisplayedHNFLattice.reduce_znormalize]

/-- Same fact at an arbitrary rank known to agree with the model's own rank.
Avoids needing the truncation rank to be syntactically `M.idealPower.rank` at
the call site, which it rarely is once several wrapper layers are involved. -/
theorem _root_.Foundations.FiniteAdelicCarrier.Executable.PrimeIdealPowerQuotientModel.reduce_znormalize'
    (M : PrimeIdealPowerQuotientModel) (r : ℕ) (hr : M.idealPower.rank = r)
    (x : ZVector) : M.reduce (znormalize r x) = M.reduce x := by
  subst hr
  exact M.reduce_znormalize x

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- Diagonal exact embedding of an algebraic vector into the underlying
completion tower's point space. -/
def DisplayedPrimeIdealAffineCompletionTower.pointOfVector
    (T : DisplayedPrimeIdealAffineCompletionTower) (x : ZVector) :
    PrimeIdealCompletionPoint T.tower :=
  T.tower.pointOfVector x

/-- The diagonal exact embedding does not see an extra rank-truncation on its
input: every finite residue reducer already normalizes to that rank.  Stated
directly on the raw completion tower and an arbitrary matching rank, so it
applies regardless of which wrapper (`DisplayedPrimeIdealAffineCompletionTower`
or otherwise) is carrying the rank-coherence proof at the call site. -/
theorem _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedPrimeIdealCompletionTower.pointOfVector_znormalize
    (T : DisplayedPrimeIdealCompletionTower) (r : ℕ)
    (hr : ∀ n, (T.models n).idealPower.rank = r) (x : ZVector) :
    T.pointOfVector (znormalize r x) = T.pointOfVector x := by
  apply PrimeIdealCompletionPoint.ext_residue
  funext n
  show (T.models n).reduce (znormalize r x) = (T.models n).reduce x
  rw [← hr n]
  exact PrimeIdealPowerQuotientModel.reduce_znormalize _ x

theorem _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedPrimeIdealAffineCompletionTower.pointOfVector_znormalize
    (T : DisplayedPrimeIdealAffineCompletionTower) (hT : T.Valid) (x : ZVector) :
    T.tower.pointOfVector (znormalize T.ring.rank x) = T.tower.pointOfVector x :=
  T.tower.pointOfVector_znormalize T.ring.rank (T.runtime_rank hT) x

/-- Exact affine action `digit + βx`, applied simultaneously at every selected
finite place.  Each coordinate is the per-tower `affinePoint` at that place. -/
noncomputable def _root_.Foundations.FiniteAdelicCarrier.Executable.DisplayedFiniteAdelicCompletionFamily.affinePoint
    (F : DisplayedFiniteAdelicCompletionFamily) (hF : F.Valid) (digit : ZVector)
    (z : F.LocalPoint) : F.LocalPoint :=
  fun i => (F.affineTowerAt i).affinePoint (hF i) digit (z i)

/-- The target state of a finite prefix--suffix walk.  The empty walk is
viewed as ending at any displayed state; its actual sigma-integer admissibility
is decided by the zero-left-extension condition below. -/
def PrefixSuffixPathEndsAt (target : B) : List (PrefixSuffixStep B) → Prop
  | [] => True
  | path => (path.getLast?).map (fun e => e.letter) = some target

/-- MT integer address of a forward prefix-automaton walk.  A forward walk
`a_k -> ... -> a_0` stores its highest-power digit first, whereas
`pathLatticeAddress` stores its least-power digit first.  Reversing the walk
therefore gives exactly `sum_i digit(p_i) M^i`. -/
def mtPathLatticeAddress (σ : Substitution B)
    (path : List (PrefixSuffixStep B)) : StrandLattice B :=
  pathLatticeAddress σ path.reverse

/-- A finite prefix--suffix walk represents a genuine MT sigma-integer ending
at `b` when arbitrarily many zero digits can be added on the *left* of the
walk.  This is the exact finite form of Minervino--Thuswaldner's condition that
the associated digit string can be left-padded by zeros. -/
def MTZeroLeftExtendablePath
    (σ : Substitution B) (b : B) (path : List (PrefixSuffixStep B)) : Prop :=
  PrefixSuffixPathValid σ path ∧ PrefixSuffixPathEndsAt b path ∧
    ∀ n : ℕ, ∃ head : List (PrefixSuffixStep B),
      head.length = n ∧
        (∀ e ∈ head, e.pre = []) ∧
        PrefixSuffixPathValid σ (head ++ path) ∧
        PrefixSuffixPathEndsAt b (head ++ path)

/-- Every finite prefix address has nonnegative letter coordinates.
This is inherited from word counts and the nonnegative incidence action. -/
theorem pathLatticeAddress_nonnegative (σ : Substitution B) :
    ∀ path : List (PrefixSuffixStep B), ∀ letter, 0 ≤ pathLatticeAddress σ path letter
  | [], letter => by simp [pathLatticeAddress]
  | edge :: tail, letter => by
    rw [pathLatticeAddress_cons]
    change 0 ≤ edge.digit letter + ((incidenceMatrixInt σ).mulVec (pathLatticeAddress σ tail)) letter
    apply add_nonneg
    · unfold PrefixSuffixStep.digit wordVector
      positivity
    · change 0 ≤ ∑ other, (incidenceMatrixInt σ) letter other * pathLatticeAddress σ tail other
      apply Finset.sum_nonneg
      intro other _
      apply mul_nonneg
      · change 0 ≤ (((σ other).count letter : ℕ) : ℤ)
        exact Int.natCast_nonneg _
      · exact pathLatticeAddress_nonnegative σ tail other

/-- Exact Dumont--Thomas `Q(b)` in the constructor's authoritative strand
lattice.  The representation does not depend on a chosen Archimedean or
finite-place realization. -/
def exactQ (σ : Substitution B) (b : B) : Set (StrandLattice B) :=
  {x | ∃ path : List (PrefixSuffixStep B),
      MTZeroLeftExtendablePath σ b path ∧ x = mtPathLatticeAddress σ path}

theorem exactQ_nonnegative (σ : Substitution B) (letter : B) {address : StrandLattice B}
    (legal : address ∈ exactQ σ letter) : ∀ coordinate, 0 ≤ address coordinate := by
  obtain ⟨path, _, rfl⟩ := legal
  exact pathLatticeAddress_nonnegative σ path.reverse

/-- Labelled exact carrier consumed by Condition (F). -/
def exactQStates (σ : Substitution B) : Set (StrandLattice B × B) :=
  {xb | xb.1 ∈ exactQ σ xb.2}

/-- A path made entirely of zero-prefix transitions contributes the zero exact
address, independently of its graph vertices. -/
theorem pathLatticeAddress_eq_zero_of_zeroPrefixes
    (σ : Substitution B) :
    ∀ path : List (PrefixSuffixStep B),
      (∀ e ∈ path, e.pre = []) → pathLatticeAddress σ path = 0
  | [], _ => by simp
  | e :: tail, hzero => by
      have he : e.pre = [] := hzero e (by simp)
      have htail : ∀ e' ∈ tail, e'.pre = [] := by
        intro e' he'
        exact hzero e' (by simp [he'])
      rw [pathLatticeAddress_cons,
        pathLatticeAddress_eq_zero_of_zeroPrefixes σ tail htail]
      simp [PrefixSuffixStep.digit, he]

/-- Prepending a zero-digit walk changes admissibility but not the represented
MT integer. -/
theorem mtPathLatticeAddress_zeroPrefix
    (σ : Substitution B) (head path : List (PrefixSuffixStep B))
    (hzero : ∀ e ∈ head, e.pre = []) :
    mtPathLatticeAddress σ (head ++ path) = mtPathLatticeAddress σ path := by
  have hadvance_zero : ∀ n : ℕ,
      LevelNaturality.advance (incidenceMatrixInt σ) n 0 = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [LevelNaturality.advance_succ, ih]
  rw [mtPathLatticeAddress, List.reverse_append, pathLatticeAddress_append,
    pathLatticeAddress_eq_zero_of_zeroPrefixes σ head.reverse]
  · simp [mtPathLatticeAddress, hadvance_zero]
  · intro e he
    have : e ∈ head := by simpa using he
    exact hzero e this

/-- Proof-facing introduction rule for exact `Q(b)`: exhibit one forward walk
ending at `b` and its arbitrarily long zero left-extensions. -/
theorem mem_exactQ_of_zeroLeftExtendablePath
    (σ : Substitution B) (b : B) (path : List (PrefixSuffixStep B))
    (hpath : MTZeroLeftExtendablePath σ b path) :
    mtPathLatticeAddress σ path ∈ exactQ σ b := by
  exact ⟨path, hpath, rfl⟩



/-- Exact affine update contributed by one prefix--suffix edge.  This is the
constructor-level map whose semantic images become the MT graph-directed maps. -/
def mtExactStep (σ : Substitution B) (e : PrefixSuffixStep B)
    (x : StrandLattice B) : StrandLattice B :=
  e.digit + (incidenceMatrixInt σ).mulVec x

/-- Appending one forward edge places its digit at the new least MT power.
Equivalently, the exact address is updated by `d(e) + Mσ x`. -/
theorem mtPathLatticeAddress_append_singleton
    (σ : Substitution B) (path : List (PrefixSuffixStep B))
    (e : PrefixSuffixStep B) :
    mtPathLatticeAddress σ (path ++ [e]) =
      mtExactStep σ e (mtPathLatticeAddress σ path) := by
  simp [mtPathLatticeAddress, mtExactStep, pathLatticeAddress]

/-- Appending an edge whose parent is the old terminal label preserves finite
prefix--suffix path validity.  The empty path is allowed, as in the MT integer
base case. -/
theorem PrefixSuffixPathValid.append_singleton
    {σ : Substitution B} {path : List (PrefixSuffixStep B)}
    {a : B} {e : PrefixSuffixStep B}
    (hpath : PrefixSuffixPathValid σ path)
    (hend : PrefixSuffixPathEndsAt a path)
    (heparent : e.parent = a) (hevalid : e.Valid σ) :
    PrefixSuffixPathValid σ (path ++ [e]) := by
  induction path with
  | nil =>
      simpa [PrefixSuffixPathValid] using hevalid
  | cons first tail ih =>
      cases tail with
      | nil =>
          have hlast : first.letter = a := by
            simpa [PrefixSuffixPathEndsAt] using hend
          have hcompat : first.Compatible e := by
            simp [PrefixSuffixStep.Compatible, hlast, heparent]
          simp [PrefixSuffixPathValid, hpath.1, hcompat, hevalid]
      | cons second rest =>
          have htailValid : PrefixSuffixPathValid σ (second :: rest) := hpath.2.2
          have htailEnd : PrefixSuffixPathEndsAt a (second :: rest) := by
            simpa [PrefixSuffixPathEndsAt] using hend
          have htailAppend := ih htailValid htailEnd
          change first.Valid σ ∧ first.Compatible second ∧
            PrefixSuffixPathValid σ ((second :: rest) ++ [e])
          exact ⟨hpath.1, hpath.2.1, htailAppend⟩

/-- Removing the final edge of a valid finite prefix--suffix walk preserves
validity.  This is the exact path-level fact needed for the reverse `Q(b)`
recursion. -/
theorem PrefixSuffixPathValid.of_append_singleton
    {σ : Substitution B} {path : List (PrefixSuffixStep B)}
    {e : PrefixSuffixStep B}
    (h : PrefixSuffixPathValid σ (path ++ [e])) :
    PrefixSuffixPathValid σ path := by
  induction path with
  | nil => simp [PrefixSuffixPathValid]
  | cons first tail ih =>
      cases tail with
      | nil =>
          simpa [PrefixSuffixPathValid] using h.1
      | cons second rest =>
          change first.Valid σ ∧ first.Compatible second ∧
            PrefixSuffixPathValid σ (second :: rest)
          change first.Valid σ ∧ first.Compatible second ∧
            PrefixSuffixPathValid σ ((second :: rest) ++ [e]) at h
          exact ⟨h.1, h.2.1, ih h.2.2⟩

/-- The final edge of a valid walk is itself valid. -/
theorem PrefixSuffixPathValid.last_valid_of_append_singleton
    {σ : Substitution B} {path : List (PrefixSuffixStep B)}
    {e : PrefixSuffixStep B}
    (h : PrefixSuffixPathValid σ (path ++ [e])) : e.Valid σ := by
  induction path with
  | nil => simpa [PrefixSuffixPathValid] using h
  | cons first tail ih =>
      cases tail with
      | nil =>
          simpa [PrefixSuffixPathValid] using h.2.2
      | cons second rest =>
          change first.Valid σ ∧ first.Compatible second ∧
            PrefixSuffixPathValid σ ((second :: rest) ++ [e]) at h
          exact ih h.2.2

/-- In a valid walk `path ++ [e]`, the prefix `path` ends at the parent of the
final edge.  The empty prefix is intentionally accepted by
`PrefixSuffixPathEndsAt`. -/
theorem PrefixSuffixPathEndsAt.parent_of_append_singleton
    {σ : Substitution B} {path : List (PrefixSuffixStep B)}
    {e : PrefixSuffixStep B}
    (h : PrefixSuffixPathValid σ (path ++ [e])) :
    PrefixSuffixPathEndsAt e.parent path := by
  induction path with
  | nil => simp [PrefixSuffixPathEndsAt]
  | cons first tail ih =>
      cases tail with
      | nil =>
          have hcompat : first.Compatible e := by
            simpa [PrefixSuffixPathValid] using h.2.1
          simpa [PrefixSuffixPathEndsAt, PrefixSuffixStep.Compatible] using hcompat
      | cons second rest =>
          change first.Valid σ ∧ first.Compatible second ∧
            PrefixSuffixPathValid σ ((second :: rest) ++ [e]) at h
          simpa [PrefixSuffixPathEndsAt] using ih h.2.2

/-- Deleting the final edge of an MT-admissible walk leaves an MT-admissible
walk ending at the parent of that edge.  Thus zero-left-extendability is
stable under exact desubstitution, not merely under forward construction. -/
theorem MTZeroLeftExtendablePath.of_append_singleton
    {σ : Substitution B} {b : B}
    {path : List (PrefixSuffixStep B)} {e : PrefixSuffixStep B}
    (h : MTZeroLeftExtendablePath σ b (path ++ [e])) :
    MTZeroLeftExtendablePath σ e.parent path := by
  refine ⟨PrefixSuffixPathValid.of_append_singleton h.1,
    PrefixSuffixPathEndsAt.parent_of_append_singleton h.1, ?_⟩
  intro n
  rcases h.2.2 n with ⟨head, hlen, hzero, hvalid, _hend⟩
  have hassoc : head ++ (path ++ [e]) = (head ++ path) ++ [e] := by
    simp [List.append_assoc]
  have hvalid' : PrefixSuffixPathValid σ ((head ++ path) ++ [e]) := by
    simpa [List.append_assoc] using hvalid
  exact ⟨head, hlen, hzero,
    PrefixSuffixPathValid.of_append_singleton hvalid',
    PrefixSuffixPathEndsAt.parent_of_append_singleton hvalid'⟩

/-- A nonempty path obtained by appending `e` ends at `e.letter`. -/
theorem PrefixSuffixPathEndsAt.append_singleton
    (σ : Substitution B) (path : List (PrefixSuffixStep B))
    (e : PrefixSuffixStep B) :
    PrefixSuffixPathEndsAt e.letter (path ++ [e]) := by
  simp [PrefixSuffixPathEndsAt]

/-- MT admissibility is closed under a genuine prefix-automaton edge.  This is
the exact `Q(a) -> Q(b)` transition before any Archimedean or finite-place
realization is applied. -/
theorem MTZeroLeftExtendablePath.append_step
    {σ : Substitution B} {a b : B}
    {path : List (PrefixSuffixStep B)} {e : PrefixSuffixStep B}
    (hpath : MTZeroLeftExtendablePath σ a path)
    (hevalid : e.Valid σ) (heparent : e.parent = a)
    (heletter : e.letter = b) :
    MTZeroLeftExtendablePath σ b (path ++ [e]) := by
  have hbaseValid : PrefixSuffixPathValid σ (path ++ [e]) :=
    PrefixSuffixPathValid.append_singleton hpath.1 hpath.2.1 heparent hevalid
  have hbaseEnd : PrefixSuffixPathEndsAt b (path ++ [e]) := by
    simpa [heletter] using PrefixSuffixPathEndsAt.append_singleton σ path e
  refine ⟨hbaseValid, hbaseEnd, ?_⟩
  intro n
  rcases hpath.2.2 n with ⟨head, hlen, hzero, hheadValid, hheadEnd⟩
  refine ⟨head, hlen, hzero, ?_, ?_⟩
  · rw [← List.append_assoc]
    exact PrefixSuffixPathValid.append_singleton hheadValid hheadEnd
      heparent hevalid
  · rw [← List.append_assoc]
    simpa [heletter] using
      PrefixSuffixPathEndsAt.append_singleton σ (head ++ path) e

/-- Exact `Q` is forward invariant under the constructor's affine edge maps.
This is the machine-level half of the Dumont--Thomas set equation. -/
theorem exactQ_step
    {σ : Substitution B} {a b : B} {e : PrefixSuffixStep B}
    (hevalid : e.Valid σ) (heparent : e.parent = a) (heletter : e.letter = b)
    {x : StrandLattice B} (hx : x ∈ exactQ σ a) :
    mtExactStep σ e x ∈ exactQ σ b := by
  rcases hx with ⟨path, hpath, rfl⟩
  refine ⟨path ++ [e], hpath.append_step hevalid heparent heletter, ?_⟩
  symm
  exact mtPathLatticeAddress_append_singleton σ path e


/-- Every exact `Q(b)` state is either the zero address represented by the
empty MT-admissible walk, or is obtained by one exact affine edge map from a
predecessor exact `Q(a)` state.  Together with `exactQ_step`, this is the exact
Dumont--Thomas set recursion before any completion or topology is introduced. -/
theorem exactQ_base_or_step
    {σ : Substitution B} {b : B} {x : StrandLattice B}
    (hx : x ∈ exactQ σ b) :
    (MTZeroLeftExtendablePath σ b [] ∧ x = 0) ∨
      ∃ (a : B) (e : PrefixSuffixStep B) (y : StrandLattice B),
        e.Valid σ ∧ e.parent = a ∧ e.letter = b ∧
        y ∈ exactQ σ a ∧ x = mtExactStep σ e y := by
  rcases hx with ⟨path, hpath, rfl⟩
  by_cases hnil : path = []
  · subst path
    left
    exact ⟨hpath, by simp [mtPathLatticeAddress]⟩
  · right
    let e : PrefixSuffixStep B := path.getLast hnil
    let init : List (PrefixSuffixStep B) := path.dropLast
    have hsplit : init ++ [e] = path := by
      simpa [init, e] using List.dropLast_append_getLast hnil
    have hpath' : MTZeroLeftExtendablePath σ b (init ++ [e]) := by
      simpa [hsplit] using hpath
    have hpred : MTZeroLeftExtendablePath σ e.parent init :=
      MTZeroLeftExtendablePath.of_append_singleton hpath'
    have hevalid : e.Valid σ :=
      PrefixSuffixPathValid.last_valid_of_append_singleton hpath'.1
    have heletter : e.letter = b := by
      have hend := hpath'.2.1
      simpa [PrefixSuffixPathEndsAt] using hend
    refine ⟨e.parent, e, mtPathLatticeAddress σ init,
      hevalid, rfl, heletter, ?_, ?_⟩
    · exact mem_exactQ_of_zeroLeftExtendablePath σ e.parent init hpred
    · rw [← hsplit, mtPathLatticeAddress_append_singleton]

/-- Set-theoretic exact `Q(b)` recursion.  The right-hand side has a base zero
term precisely when the empty walk is MT-admissible at `b`, and otherwise is
the union of all genuine incoming affine edge images of predecessor `Q(a)`
sets. -/
theorem mem_exactQ_iff_base_or_step
    {σ : Substitution B} {b : B} {x : StrandLattice B} :
    x ∈ exactQ σ b ↔
      (MTZeroLeftExtendablePath σ b [] ∧ x = 0) ∨
        ∃ (a : B) (e : PrefixSuffixStep B) (y : StrandLattice B),
          e.Valid σ ∧ e.parent = a ∧ e.letter = b ∧
          y ∈ exactQ σ a ∧ x = mtExactStep σ e y := by
  constructor
  · exact exactQ_base_or_step
  · rintro (hbase | hstep)
    · rcases hbase with ⟨hzero, rfl⟩
      simpa [mtPathLatticeAddress] using
        (mem_exactQ_of_zeroLeftExtendablePath σ b [] hzero)
    · rcases hstep with ⟨a, e, y, hevalid, heparent, heletter, hy, rfl⟩
      exact exactQ_step hevalid heparent heletter hy

/-- Archimedean semantic realization of one exact `Q` transition. -/
theorem stableLatticeRealization_mtExactStep
    {σ : Substitution B} (P : PerronData σ)
    (e : PrefixSuffixStep B) (x : StrandLattice B) :
    stableLatticeRealization P (mtExactStep σ e x) =
      stablePrefixVector P e.pre +
        incidenceApplyReal σ (stableLatticeRealization P x) := by
  rw [mtExactStep, stableLatticeRealization_add,
    stableLatticeRealization_digit, stableLatticeRealization_incidence]

/-- Exact power-basis realization of the same `Q` transition.  This is the
finite-place affine numerator before passage to any quotient or completion. -/
theorem latticePowerBasisVector_mtExactStep
    (R : ExactPowerBasisRing) (AT : AlphabetTable B)
    (σ : Substitution B) (weight : B → ZVector)
    (hweight : ExactWeightTransportValid R σ weight)
    (e : PrefixSuffixStep B) (x : StrandLattice B) :
    latticePowerBasisVector R.rank AT weight (mtExactStep σ e x) =
      zadd R.rank (e.powerBasisDigit R.rank weight)
        (R.betaMul (latticePowerBasisVector R.rank AT weight x)) := by
  rw [mtExactStep, latticePowerBasisVector_add,
    latticePowerBasisVector_digit,
    latticePowerBasisVector_incidence_of_weightTransport R AT σ weight hweight]


/-! ### Exact-Q affine realization interface

Every semantic factor used by the non-unit BK--MT construction is a realization
of the same exact strand-lattice state.  The primitive interface therefore acts
on `StrandLattice B`; it does not accept an infinite symbolic history.  The
commuting law below is the entire semantic contract for one constructor edge.
-/

/-- A semantic realization of the exact MT carrier.  `point` realizes an exact
strand-lattice state, `affine` realizes one prefix--suffix edge, and `step`
certifies that semantic evolution is exactly the image of `mtExactStep`. -/
structure ExactQAffineRealization
    (σ : Substitution B) (X : Type*) where
  point : StrandLattice B → X
  affine : PrefixSuffixStep B → X → X
  step : ∀ (e : PrefixSuffixStep B) (x : StrandLattice B),
    point (mtExactStep σ e x) = affine e (point x)

namespace ExactQAffineRealization

/-- Exact represented `Q(b)` before any completion. -/
def qImage {σ : Substitution B} {X : Type*}
    (R : ExactQAffineRealization σ X) (b : B) : Set X :=
  R.point '' exactQ σ b

/-- The exact represented set equation is functorial for every Q-native affine
realization.  No topology, completion, or symbolic infinite path is involved. -/
theorem mem_qImage_iff_base_or_step
    {σ : Substitution B} {X : Type*}
    (R : ExactQAffineRealization σ X) (b : B) (z : X) :
    z ∈ R.qImage b ↔
      (∃ h0 : MTZeroLeftExtendablePath σ b [], z = R.point 0) ∨
        ∃ (a : B) (e : PrefixSuffixStep B) (y : X),
          e.Valid σ ∧ e.parent = a ∧ e.letter = b ∧
          y ∈ R.qImage a ∧ z = R.affine e y := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_exactQ_iff_base_or_step] at hx
    rcases hx with hbase | hstep
    · rcases hbase with ⟨h0, rfl⟩
      exact Or.inl ⟨h0, rfl⟩
    · rcases hstep with ⟨a, e, y, he, hp, hl, hy, rfl⟩
      refine Or.inr ⟨a, e, R.point y, he, hp, hl, ⟨y, hy, rfl⟩, ?_⟩
      exact R.step e y
  · rintro (hbase | hstep)
    · rcases hbase with ⟨h0, rfl⟩
      refine ⟨0, ?_, rfl⟩
      rw [mem_exactQ_iff_base_or_step]
      exact Or.inl ⟨h0, rfl⟩
    · rcases hstep with ⟨a, e, y, he, hp, hl, hy, rfl⟩
      rcases hy with ⟨x, hx, rfl⟩
      refine ⟨mtExactStep σ e x, ?_, ?_⟩
      · exact exactQ_step he hp hl hx
      · exact R.step e x

/-- Product of two realizations of the same exact Q-state.  This is the only
product construction needed for the full MT representation: both coordinates
are forced to come from the same `x : StrandLattice B`. -/
def prod {σ : Substitution B} {X Y : Type*}
    (RX : ExactQAffineRealization σ X)
    (RY : ExactQAffineRealization σ Y) :
    ExactQAffineRealization σ (X × Y) where
  point x := (RX.point x, RY.point x)
  affine e z := (RX.affine e z.1, RY.affine e z.2)
  step e x := by
    apply Prod.ext
    · exact RX.step e x
    · exact RY.step e x

end ExactQAffineRealization
end Foundations.Substitutions.Dynamics.ExactQCarrier
