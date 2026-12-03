import Mathlib
import Foundations.Substitutions.Geometry.QNativeAdelicRealization
import Foundations.Substitutions.Geometry.ProperExactQRealization
import Foundations.Substitutions.Dynamics.ExactQCarrier
import Foundations.Substitutions.Dynamics.RecurrenceLattice
import Foundations.FiniteAdelicCarrier.ExecutableCompletionTowers
import Foundations.FiniteAdelicCarrier.ReturnCarrier
import Foundations.FiniteAdelicCarrier.ExactCoordinateRowLookup
import Foundations.FiniteDescent
import Foundations.RauzySubstitutionCombinatorics
open Foundations
open Foundations.Spectral
open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.Substitutions.Dynamics.ExactQCarrier
open Foundations.FiniteAdelicCarrier
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.Geometry
open scoped BigOperators Topology

namespace Foundations.Substitutions.Geometry.ExactGamma

/-!
## Source map

This unit is the exact `Q(b)`/`Γ` and anchored-descent layer of the
Minervino--Thuswaldner non-unit construction, expressed using the
Barge--Kwapisz prefix--suffix and return-carrier interfaces. Finite tables are
serialization witnesses only; the promoted statements quantify over the exact
localized carrier.
-/

/-! ## Exact Q(b) carrier and Q-native Minervino--Thuswaldner completion

The non-unit BK--MT path is rooted in the exact Dumont--Thomas `Q(b)` carrier.
The authoritative object is an integer strand-lattice address carried by a
finite prefix--suffix path which can be extended indefinitely by zero digits.
This is the exact finite form of the Minervino--Thuswaldner requirement that a
finite digit string represent a sigma-integer only when it can be left-padded
by zeros.  In particular, arbitrary finite prefix-automaton approximants are
*not* silently identified with `Q(b)`.

Both semantic factors are views of this same exact lattice state:

* `stableLatticeRealization` is the contracting Archimedean view;
* `latticePowerBasisVector` followed by `pointOfVector` is the selected
  prime-ideal-adic view.

The completed MT subtile is therefore expressed directly as the closure of the
single diagonal image of exact `Q(b)`.  No fixed point and no unit central-tile
setup occurs in this layer.
-/




/-! ### Exact MT translation carrier `Γ`

The Dumont--Thomas subtiles and anchored descent use two different exact carriers.
`exactQ σ b` is the finite `(σ,b)`-integer set whose represented closure is the
labelled subtile.  anchored descent, however, is a statement about the
self-replicating translation set `Γ`: the return module localized by powers of
`β`, cut by the Perron interval belonging to the label.  Keeping these objects
separate prevents the finite-address definition of `Q(b)` from making
anchored descent tautological.
-/

/-- Exact rational points lying in the `β`-localization of the legal return
module.  No inverse matrix is chosen: membership means that some forward
`β`-iterate lands exactly on the power-basis image of a legal integral return.
This is the coordinate form of `V · ℤ[β⁻¹]`. -/
def betaLocalizedReturnCarrier
    {B : Type*} [Fintype B] [DecidableEq B]
    (R : ExactPowerBasisRing) (σ : Substitution B)
    (AT : AlphabetTable B) (weight : B → ZVector) :
    Set (QCoordinateState R.rank) :=
  {q | ∃ n : ℕ, ∃ v : StrandLattice B,
      v ∈ SubstitutionRecurrence.returnLattice σ ∧
      rationalBetaPowMul R n q =
        rationalizeZVector R.rank
          (latticePowerBasisVector R.rank AT weight v)}

/-- Zero belongs to the localized legal-return carrier.  This is structural:
zero is in the return subgroup and its exact power-basis realization is zero. -/
theorem zero_mem_betaLocalizedReturnCarrier
    {B : Type*} [Fintype B] [DecidableEq B]
    (R : ExactPowerBasisRing) (σ : Substitution B)
    (AT : AlphabetTable B) (weight : B → ZVector) :
    (0 : QCoordinateState R.rank) ∈
      betaLocalizedReturnCarrier R σ AT weight := by
  refine ⟨0, 0, (SubstitutionRecurrence.returnLattice σ).zero_mem, ?_⟩
  simp only [rationalBetaPowMul, latticePowerBasisVector_zero]
  funext i
  simp [rationalizeZVector, zzero, zcoeff]

/-- The exact localized return carrier is stable under multiplication by
`β`.  The proof uses only legal-return recurrence and the exact incidence/beta
intertwining of the power-basis weights. -/
theorem rationalBetaMul_mem_betaLocalizedReturnCarrier
    {B : Type*} [Fintype B] [DecidableEq B]
    (R : ExactPowerBasisRing) (σ : Substitution B)
    (AT : AlphabetTable B) (weight : B → ZVector)
    (hne : NonErasing σ)
    (hweight : ExactWeightTransportValid R σ weight)
    {q : QCoordinateState R.rank}
    (hq : q ∈ betaLocalizedReturnCarrier R σ AT weight) :
    rationalBetaMul R q ∈ betaLocalizedReturnCarrier R σ AT weight := by
  rcases hq with ⟨n, v, hv, hqv⟩
  refine ⟨n, (incidenceMatrixInt σ).mulVec v,
    SubstitutionRecurrence.incidence_mem_returnLattice hne hv, ?_⟩
  have hcomm : ∀ m : ℕ, rationalBetaPowMul R m (rationalBetaMul R q) =
      rationalBetaMul R (rationalBetaPowMul R m q) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
        simp only [rationalBetaPowMul_succ]
        rw [ih]
  rw [hcomm n, hqv, rationalBetaMul_rationalizeZVector,
    ← latticePowerBasisVector_incidence_of_weightTransport
      R AT σ weight hweight v]

/-- The expanding real embedding needed to cut the localized return module
into the labelled MT translation windows.  It is stated on the exact rational
power-basis carrier, and its normalization on letter weights identifies the
window length with the Perron tile length. -/
structure QNativeExpandingRealization
    {B : Type*} [Fintype B] [DecidableEq B]
    (R : ExactPowerBasisRing) {σ : Substitution B}
    (P : PerronData σ) (AT : AlphabetTable B) (weight : B → ZVector) where
  /-- The expanding coordinate is the actual rational-linear Perron embedding
  of the exact power-basis carrier, not an arbitrary compatible gauge. -/
  value : QCoordinateState R.rank →ₗ[ℚ] ℝ
  beta : ∀ q, value (rationalBetaMul R q) = P.lam * value q
  /-- Dumont--Thomas interval lengths are the left Perron coordinates. -/
  letter : ∀ b,
    value (rationalizeZVector R.rank (weight b)) = P.omega_dual b

/-- Exact labelled MT self-replicating translation carrier.

This is the direct coordinate translation of
`Γ = {(Φ'(x),a) : x ∈ V·ℤ[β⁻¹] ∩ [0,δ(a))}` before applying the representation
map.  The first component stays exact and rational; completion occurs only
when the carrier is represented. -/
def exactGammaStates
    {B : Type*} [Fintype B] [DecidableEq B]
    (R : ExactPowerBasisRing) (σ : Substitution B)
    (AT : AlphabetTable B) (weight : B → ZVector)
    (P : PerronData σ)
    (E : QNativeExpandingRealization R P AT weight) :
    Set (QCoordinateState R.rank × B) :=
  {qb | qb.1 ∈ betaLocalizedReturnCarrier R σ AT weight ∧
      0 ≤ E.value qb.1 ∧ E.value qb.1 < P.omega_dual qb.2}

/-- A list-sum of `f` over letters equals the `Finset`-sum of `f` weighted by
letter counts. General list fact, not specific to `omega_dual`. -/
theorem sum_map_eq_sum_count {B : Type*} [Fintype B] [DecidableEq B] (f : B → ℝ) :
    ∀ l : List B, (l.map f).sum = ∑ i : B, (l.count i : ℝ) * f i
  | [] => by simp
  | a :: t => by
      rw [List.map_cons, List.sum_cons, sum_map_eq_sum_count f t]
      have hcount : ∀ i : B, ((a :: t).count i : ℝ) =
          (if i = a then (1:ℝ) else 0) + (t.count i : ℝ) := by
        intro i
        by_cases h : i = a
        · subst h; simp [List.count_cons]; ring
        · simp [List.count_cons, h, Ne.symm h]
      simp_rw [hcount, add_mul]
      rw [Finset.sum_add_distrib]
      have h1 : ∑ i : B, (if i = a then (1:ℝ) else 0) * f i = f a := by
        simp
      rw [h1]

/-- Every label has the zero translation in the exact MT Gamma carrier.
This follows from rational-linearity of the Perron embedding and positivity of
the left Perron window; no finite graph row is involved. -/
theorem zero_label_mem_exactGammaStates
    {B : Type*} [Fintype B] [DecidableEq B]
    (R : ExactPowerBasisRing) (σ : Substitution B)
    (AT : AlphabetTable B) (weight : B → ZVector)
    (P : PerronData σ)
    (E : QNativeExpandingRealization R P AT weight)
    (b : B) :
    ((0 : QCoordinateState R.rank), b) ∈
      exactGammaStates R σ AT weight P E := by
  refine ⟨zero_mem_betaLocalizedReturnCarrier R σ AT weight, ?_, ?_⟩
  · simpa using le_rfl
  · simpa using P.omega_dual_pos b

/-! ### Dumont-Thomas box-splitting: the *correct* window-preserving map

`qAct`/`.succ` forward substitution scales `E.value` by `P.lam` unconditionally
(via `E.beta`) -- that map cannot preserve a bounded window by itself (values
would grow geometrically). The map that actually preserves the window is the
*contracting* one: given a sub-box value `y` at position `j` in `σ b`, find
`x` with `rationalBetaMul R x = digit(b,j) + y` (`x` is a preimage of
`digit + y` under `β`, so `x`'s value is `(digit + y)`'s value divided by
`lam`). `box_splitting` below is the exact, unconditional algebraic fact
making this land back in the box for `b` -- no extra hypothesis beyond what
`PerronData.eigen_omega_dual` and `QNativeExpandingRealization` already
supply. -/

/-- `E.value` of the rationalized accumulated weight of a word is the sum of
`P.omega_dual` over its letters. Proved by induction on the word, generalizing
the fold accumulator. -/
theorem value_rationalize_wordPowerBasisVector_sum
    {B : Type*} [Fintype B] [DecidableEq B]
    (R : ExactPowerBasisRing) {σ : Substitution B}
    (P : PerronData σ) (AT : AlphabetTable B) (weight : B → ZVector)
    (E : QNativeExpandingRealization R P AT weight) :
    ∀ w : List B,
      E.value (rationalizeZVector R.rank (wordPowerBasisVector R.rank weight w)) =
        (w.map P.omega_dual).sum := by
  intro w
  unfold wordPowerBasisVector
  suffices h : ∀ (l : List B) (acc : ZVector),
      E.value (rationalizeZVector R.rank
          (l.foldl (fun acc a => zadd R.rank acc (weight a)) acc)) =
        E.value (rationalizeZVector R.rank acc) + (l.map P.omega_dual).sum by
    have hh := h w (zzero R.rank)
    have hz : E.value (rationalizeZVector R.rank (zzero R.rank)) = 0 := by
      have hz0 : rationalizeZVector R.rank (zzero R.rank) = 0 := by
        funext i; simp [rationalizeZVector, zcoeff, zzero]
      rw [hz0, map_zero]
    rw [hz, zero_add] at hh
    exact hh
  intro l
  induction l with
  | nil => intro acc; simp
  | cons a t ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      have hstep : E.value (rationalizeZVector R.rank (zadd R.rank acc (weight a))) =
          E.value (rationalizeZVector R.rank acc) + P.omega_dual a := by
        rw [← E.letter a,
          show rationalizeZVector R.rank (zadd R.rank acc (weight a)) =
            rationalizeZVector R.rank acc + rationalizeZVector R.rank (weight a) by
            funext i
            simp only [rationalizeZVector, Pi.add_apply]
            rw [zcoeff_zadd_of_lt R.rank i.1 acc (weight a) i.isLt]
            push_cast; ring,
          map_add]
      rw [hstep]; ring

/-- **Dumont-Thomas box-splitting.** If `x` maps forward under `β` to
`digit(b,j) + y` (the accumulated weight of the first `j` letters of `σ b`,
plus `y`), and `y`'s value lies in the sub-box for `(σ b)[j]`, then `x`'s
value lies in the *whole* box for `b`. This is the exact algebraic content of
`eigen_omega_dual`, applied to the specific prefix/suffix split at `j`. -/
theorem box_splitting
    {B : Type*} [Fintype B] [DecidableEq B]
    (R : ExactPowerBasisRing) {σ : Substitution B}
    (P : PerronData σ) (AT : AlphabetTable B) (weight : B → ZVector)
    (E : QNativeExpandingRealization R P AT weight)
    (b : B) (j : ℕ) (hj : j < (σ b).length)
    (x y : QCoordinateState R.rank)
    (hxy : rationalBetaMul R x =
      rationalizeZVector R.rank (wordPowerBasisVector R.rank weight ((σ b).take j)) + y)
    (hy0 : 0 ≤ E.value y) (hy1 : E.value y < P.omega_dual ((σ b).get ⟨j, hj⟩)) :
    0 ≤ E.value x ∧ E.value x < P.omega_dual b := by
  have hlam : 0 < P.lam := lt_trans zero_lt_one P.lam_gt_one
  have hlamne : P.lam ≠ 0 := ne_of_gt hlam
  have hEbx : E.value (rationalBetaMul R x) = P.lam * E.value x := E.beta x
  have hEbx2 : E.value (rationalBetaMul R x) =
      ((((σ b).take j).map P.omega_dual).sum : ℝ) + E.value y := by
    rw [hxy, map_add,
      value_rationalize_wordPowerBasisVector_sum R P AT weight E ((σ b).take j)]
  have hEx : E.value x =
      (((((σ b).take j).map P.omega_dual).sum : ℝ) + E.value y) / P.lam := by
    rw [← hEbx2, hEbx, eq_div_iff hlamne]
    ring
  have heigen : ((σ b).map P.omega_dual).sum = P.lam * P.omega_dual b := by
    rw [sum_map_eq_sum_count P.omega_dual]
    exact P.eigen_omega_dual b
  have hSj_nonneg : (0:ℝ) ≤ (((σ b).take j).map P.omega_dual).sum := by
    apply List.sum_nonneg
    intro a ha
    obtain ⟨a', -, rfl⟩ := List.mem_map.mp ha
    exact le_of_lt (P.omega_dual_pos a')
  have hSjsucc : (((σ b).take (j + 1)).map P.omega_dual).sum =
      (((σ b).take j).map P.omega_dual).sum + P.omega_dual ((σ b).get ⟨j, hj⟩) := by
    have hdec : (σ b).take (j + 1) = (σ b).take j ++ [(σ b).get ⟨j, hj⟩] := by
      rw [List.take_add_one]
      congr 1
      rw [List.getElem?_eq_getElem hj]
      rfl
    rw [hdec, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      List.map_nil, List.sum_nil, add_zero]
  have hSj1_le : (((σ b).take (j + 1)).map P.omega_dual).sum ≤ ((σ b).map P.omega_dual).sum := by
    have hsplit : σ b = (σ b).take (j + 1) ++ (σ b).drop (j + 1) :=
      (List.take_append_drop (j + 1) (σ b)).symm
    conv_rhs => rw [hsplit]
    rw [List.map_append, List.sum_append]
    have hdrop_nonneg : (0:ℝ) ≤ (((σ b).drop (j + 1)).map P.omega_dual).sum := by
      apply List.sum_nonneg
      intro a ha
      obtain ⟨a', -, rfl⟩ := List.mem_map.mp ha
      exact le_of_lt (P.omega_dual_pos a')
    linarith
  constructor
  · rw [hEx]
    exact div_nonneg (by linarith) (le_of_lt hlam)
  · rw [hEx, div_lt_iff₀ hlam]
    have hbound : (((σ b).take j).map P.omega_dual).sum + P.omega_dual ((σ b).get ⟨j, hj⟩) ≤
        P.lam * P.omega_dual b := by
      rw [← hSjsucc, ← heigen]
      exact hSj1_le
    linarith

/-- The eigenvector recursion, restated as a sum over the letters of `σ b`
(rather than over the incidence-weighted alphabet). Standalone, reusable. -/
theorem sigma_letters_omega_dual_sum
    {B : Type*} [Fintype B] [DecidableEq B]
    (σ : Substitution B) (P : PerronData σ) (b : B) :
    ((σ b).map P.omega_dual).sum = P.lam * P.omega_dual b := by
  rw [sum_map_eq_sum_count P.omega_dual]
  exact P.eigen_omega_dual b

/-- **The greedy digit always exists.** For any list of positive reals and
any `z` in `[0, l.sum)`, some position's partial-sum window contains `z`.
Pure combinatorics -- no dominant-contracting property, no per-instance search: this holds
for *any* list of positive reals, hence for *any* `σ b` (`omega_dual` is
always positive). -/
theorem exists_partition_index :
    ∀ (l : List ℝ), (∀ x ∈ l, 0 < x) → ∀ z : ℝ, 0 ≤ z → z < l.sum →
      ∃ j : ℕ, ∃ _hj : j < l.length,
        (l.take j).sum ≤ z ∧ z < (l.take (j + 1)).sum
  | [], _, z, hz0, hzk => absurd hzk (by simp; linarith)
  | a :: t, hpos, z, hz0, hzk => by
      by_cases hza : z < a
      · exact ⟨0, by simp, by simpa using hz0, by simpa using hza⟩
      · push_neg at hza
        have ht_pos : ∀ x ∈ t, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem a hx)
        have hz' : (0:ℝ) ≤ z - a := by linarith
        have hzk' : z - a < t.sum := by
          simp only [List.sum_cons] at hzk
          linarith
        obtain ⟨j, hj, hle, hlt⟩ := exists_partition_index t ht_pos (z - a) hz' hzk'
        refine ⟨j + 1, by simpa using hj, ?_, ?_⟩
        · rw [show (a :: t).take (j + 1) = a :: t.take j from rfl, List.sum_cons]
          linarith
        · rw [show (a :: t).take (j + 1 + 1) = a :: t.take (j + 1) from rfl, List.sum_cons]
          linarith

/-- **Every coarse box state has a genuine, correctly-placed child.**
Given `x` in the box for `b`, the greedy digit `j` (found by
`exists_partition_index`) produces `y := β·x − digit(b,j)` landing exactly
in the box for `(σ b)[j]`. This is the converse of `box_splitting`, and
together they give the two-way correctness of the contracting Dumont-Thomas
map: if the dominant-contracting data is genuine (a real `PerronData` with a positive
`omega_dual`), this can never fail to find a child, for any `b`. -/
theorem exists_child_of_box
    {B : Type*} [Fintype B] [DecidableEq B]
    (R : ExactPowerBasisRing) {σ : Substitution B}
    (P : PerronData σ) (AT : AlphabetTable B) (weight : B → ZVector)
    (E : QNativeExpandingRealization R P AT weight)
    (b : B) (hlen : 0 < (σ b).length)
    (x : QCoordinateState R.rank)
    (hx0 : 0 ≤ E.value x) (hx1 : E.value x < P.omega_dual b) :
    ∃ j : ℕ, ∃ hj : j < (σ b).length,
      0 ≤ E.value (rationalBetaMul R x -
        rationalizeZVector R.rank (wordPowerBasisVector R.rank weight ((σ b).take j))) ∧
      E.value (rationalBetaMul R x -
        rationalizeZVector R.rank (wordPowerBasisVector R.rank weight ((σ b).take j))) <
        P.omega_dual ((σ b).get ⟨j, hj⟩) := by
  have hlam : 0 < P.lam := lt_trans zero_lt_one P.lam_gt_one
  set z := P.lam * E.value x with hz_def
  have hz0 : 0 ≤ z := mul_nonneg (le_of_lt hlam) hx0
  have hzk : z < ((σ b).map P.omega_dual).sum := by
    rw [sigma_letters_omega_dual_sum]
    exact mul_lt_mul_of_pos_left hx1 hlam
  have hpos : ∀ w ∈ (σ b).map P.omega_dual, 0 < w := by
    intro w hw
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hw
    exact P.omega_dual_pos a
  obtain ⟨j, hj, hSle, hSlt⟩ := exists_partition_index ((σ b).map P.omega_dual) hpos z hz0 hzk
  have hjlen : j < (σ b).length := by simpa using hj
  refine ⟨j, hjlen, ?_, ?_⟩
  · have hEy : E.value (rationalBetaMul R x -
        rationalizeZVector R.rank (wordPowerBasisVector R.rank weight ((σ b).take j))) =
        z - (((σ b).take j).map P.omega_dual).sum := by
      rw [map_sub, E.beta,
        value_rationalize_wordPowerBasisVector_sum R P AT weight E ((σ b).take j)]
    rw [hEy]
    have hSle' : (((σ b).take j).map P.omega_dual).sum ≤ z := by
      rw [List.map_take]; exact hSle
    linarith
  · have hEy : E.value (rationalBetaMul R x -
        rationalizeZVector R.rank (wordPowerBasisVector R.rank weight ((σ b).take j))) =
        z - (((σ b).take j).map P.omega_dual).sum := by
      rw [map_sub, E.beta,
        value_rationalize_wordPowerBasisVector_sum R P AT weight E ((σ b).take j)]
    rw [hEy]
    have hSlt' : z < (((σ b).take (j + 1)).map P.omega_dual).sum := by
      rw [List.map_take]; exact hSlt
    have hSjsucc : (((σ b).take (j + 1)).map P.omega_dual).sum =
        (((σ b).take j).map P.omega_dual).sum + P.omega_dual ((σ b).get ⟨j, hjlen⟩) := by
      have hdec : (σ b).take (j + 1) = (σ b).take j ++ [(σ b).get ⟨j, hjlen⟩] := by
        rw [List.take_add_one]
        congr 1
        rw [List.getElem?_eq_getElem hjlen]
        rfl
      rw [hdec, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        List.map_nil, List.sum_nil, add_zero]
    linarith [hSjsucc ▸ hSlt']

/-- Every exact legal return gives a localized return point at denominator
power zero. -/
theorem rationalizedReturn_mem_betaLocalizedReturnCarrier
    {B : Type*} [Fintype B] [DecidableEq B]
    (R : ExactPowerBasisRing) (σ : Substitution B)
    (AT : AlphabetTable B) (weight : B → ZVector)
    {v : StrandLattice B}
    (hv : v ∈ SubstitutionRecurrence.returnLattice σ) :
    rationalizeZVector R.rank
        (latticePowerBasisVector R.rank AT weight v) ∈
      betaLocalizedReturnCarrier R σ AT weight := by
  refine ⟨0, v, hv, ?_⟩
  simp [rationalBetaPowMul]

/-- `Γ` is not the finite `Q(b)` carrier.  This projection theorem records the
load-bearing distinction in the API: a Gamma point exposes exact localization
and its Perron window, not a finite prefix-suffix address. -/
theorem mem_exactGammaStates_iff
    {B : Type*} [Fintype B] [DecidableEq B]
    (R : ExactPowerBasisRing) (σ : Substitution B)
    (AT : AlphabetTable B) (weight : B → ZVector)
    (P : PerronData σ)
    (E : QNativeExpandingRealization R P AT weight)
    (q : QCoordinateState R.rank) (b : B) :
    (q, b) ∈ exactGammaStates R σ AT weight P E ↔
      q ∈ betaLocalizedReturnCarrier R σ AT weight ∧
        0 ≤ E.value q ∧ E.value q < P.omega_dual b := Iff.rfl

/-- Reversing one exact return/contact transition produces exactly the
inverse-`β` arithmetic used by the MT anchored-descent graph.  The reverse edge
digit is the negative of the forward defect digit. -/
theorem exactReturnCarrier_reverseGammaEquation
    {Phase Contact : Type*}
    (R : ExactPowerBasisRing)
    (e : ExactReturnCarrierEdge Phase Contact R)
    (s : ExactReturnCarrierState Phase Contact R) :
    rationalBetaMul R s.qDefect =
      (exactReturnCarrierAdvance R e s).qDefect + (-e.qDefectDigit) := by
  rw [qDefect_exactReturnCarrierAdvance R e s]
  simp [rationalBetaAffineStep]

/-! ### Structural anchored-descent descent on `Γ`

Finite graph enumerations are useful diagnostics, but they are not part of the
promoted semantics.  The mathematical certificate is the existing
`ConditionFDescent.AnchoredCertificate`: a rank on the whole exact `Γ` carrier,
closure of the dual action, finite addresses at rank zero, and a strictly
rank-decreasing predecessor for every positive-rank state.  Any executable
finite graph must be discharged into this structure before it reaches the
BK--MT endpoint. -/

abbrev ExactGammaDescent
    {B : Type*} [Fintype B] [DecidableEq B]
    (R : ExactPowerBasisRing) (σ : Substitution B)
    (AT : AlphabetTable B) (weight : B → ZVector)
    (P : PerronData σ)
    (E : QNativeExpandingRealization R P AT weight)
    (dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B))
    (lowerFaces : Set (QCoordinateState R.rank × B)) :=
  Foundations.ConditionFDescent.AnchoredCertificate
    (QCoordinateState R.rank × B) dual lowerFaces
    (exactGammaStates R σ AT weight P E)


/-! ### Direct finite `Γ` witness promotion

Some external anchored-descent checkers discover the exact finite `Γ` graph
directly, rather than a return/contact presentation carrying the same graph.
The structure below is the serialization boundary for that case: the witness
dump supplies the finite rows, a rank, base addresses, and a strictly descending
parent row.  All theorem-facing semantics are promoted immediately to
`ExactGammaDescent`; no executable graph remains in the conclusion. -/

structure FiniteGammaTable
    {B : Type*} [Fintype B] [DecidableEq B]
    (R : ExactPowerBasisRing) (σ : Substitution B)
    (AT : AlphabetTable B) (weight : B → ZVector)
    (P : PerronData σ)
    (E : QNativeExpandingRealization R P AT weight)
    (dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B))
    (lowerFaces : Set (QCoordinateState R.rank × B)) where
  rows : List (QCoordinateState R.rank × B)
  stateRank : (QCoordinateState R.rank × B) → ℕ
  cover_gamma : ∀ q,
    q ∈ exactGammaStates R σ AT weight P E → q ∈ rows
  rows_mem_gamma : ∀ q,
    q ∈ rows → q ∈ exactGammaStates R σ AT weight P E
  rank_zero_address : ∀ q,
    q ∈ rows → stateRank q = 0 →
      ∃ n : ℕ, q ∈ dual^[n] lowerFaces
  predecessor_row : ∀ q,
    q ∈ rows → 0 < stateRank q →
      ∃ p, p ∈ rows ∧ stateRank p < stateRank q ∧
        q ∈ dual ({p} : Set (QCoordinateState R.rank × B))

namespace FiniteGammaTable

/-- The serialized row list is extensionally the exact `Γ` carrier. -/
theorem mem_rows_iff_mem_gamma
    {B : Type*} [Fintype B] [DecidableEq B]
    {R : ExactPowerBasisRing} {σ : Substitution B}
    {AT : AlphabetTable B} {weight : B → ZVector}
    {P : PerronData σ}
    {E : QNativeExpandingRealization R P AT weight}
    {dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B)}
    {lowerFaces : Set (QCoordinateState R.rank × B)}
    (T : FiniteGammaTable R σ AT weight P E dual lowerFaces)
    (q : QCoordinateState R.rank × B) :
    q ∈ T.rows ↔ q ∈ exactGammaStates R σ AT weight P E := by
  constructor
  · exact T.rows_mem_gamma q
  · exact T.cover_gamma q

/-- The finite `Γ` rows give a theorem-facing structural descent directly. -/
def toExactGammaDescent
    {B : Type*} [Fintype B] [DecidableEq B]
    {R : ExactPowerBasisRing} {σ : Substitution B}
    {AT : AlphabetTable B} {weight : B → ZVector}
    {P : PerronData σ}
    {E : QNativeExpandingRealization R P AT weight}
    {dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B)}
    {lowerFaces : Set (QCoordinateState R.rank × B)}
    (T : FiniteGammaTable R σ AT weight P E dual lowerFaces)
    (dual_mono : Monotone dual)
    (lower_subset_gamma : lowerFaces ⊆ exactGammaStates R σ AT weight P E)
    (dual_gamma_subset :
      dual (exactGammaStates R σ AT weight P E) ⊆
        exactGammaStates R σ AT weight P E) :
    ExactGammaDescent R σ AT weight P E dual lowerFaces where
  rank := T.stateRank
  dual_mono := dual_mono
  lower_subset_target := lower_subset_gamma
  dual_target_subset := dual_gamma_subset
  rank_zero_address := by
    intro q hq hzero
    exact T.rank_zero_address q (T.cover_gamma q hq) hzero
  predecessor := by
    intro q hq hpos
    rcases T.predecessor_row q (T.cover_gamma q hq) hpos with
      ⟨p, hp, hrank, hdual⟩
    exact ⟨p, T.rows_mem_gamma p hp, hrank, hdual⟩

/-- A checked direct finite `Γ` dump proves anchored descent with no intermediate
constructor-state interpretation. -/
theorem anchoredDescentCoverage
    {B : Type*} [Fintype B] [DecidableEq B]
    {R : ExactPowerBasisRing} {σ : Substitution B}
    {AT : AlphabetTable B} {weight : B → ZVector}
    {P : PerronData σ}
    {E : QNativeExpandingRealization R P AT weight}
    {dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B)}
    {lowerFaces : Set (QCoordinateState R.rank × B)}
    (T : FiniteGammaTable R σ AT weight P E dual lowerFaces)
    (dual_mono : Monotone dual)
    (lower_subset_gamma : lowerFaces ⊆ exactGammaStates R σ AT weight P E)
    (dual_gamma_subset :
      dual (exactGammaStates R σ AT weight P E) ⊆
        exactGammaStates R σ AT weight P E) :
    Foundations.RauzySubstitutionCombinatorics.anchoredDescentCoverage
      dual lowerFaces (exactGammaStates R σ AT weight P E) := by
  exact (T.toExactGammaDescent dual_mono lower_subset_gamma
    dual_gamma_subset).anchoredDescentCoverage

/-- Every exact `Γ` state receives a finite dual address from the serialized
finite graph. -/
theorem exists_finite_dual_address
    {B : Type*} [Fintype B] [DecidableEq B]
    {R : ExactPowerBasisRing} {σ : Substitution B}
    {AT : AlphabetTable B} {weight : B → ZVector}
    {P : PerronData σ}
    {E : QNativeExpandingRealization R P AT weight}
    {dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B)}
    {lowerFaces : Set (QCoordinateState R.rank × B)}
    (T : FiniteGammaTable R σ AT weight P E dual lowerFaces)
    (dual_mono : Monotone dual)
    (lower_subset_gamma : lowerFaces ⊆ exactGammaStates R σ AT weight P E)
    (dual_gamma_subset :
      dual (exactGammaStates R σ AT weight P E) ⊆
        exactGammaStates R σ AT weight P E)
    {q : QCoordinateState R.rank × B}
    (hq : q ∈ exactGammaStates R σ AT weight P E) :
    ∃ n : ℕ, q ∈ dual^[n] lowerFaces := by
  exact (T.toExactGammaDescent dual_mono lower_subset_gamma
    dual_gamma_subset).exists_finite_dual_address hq

end FiniteGammaTable

/-! ### Finite control presentations for an infinite exact `Γ` carrier

A finite anchored-descent checker normally closes on finitely many *control states*,
not on finitely many exact points of `Γ`.  This distinction matters for non-unit
systems: `β`-localization supplies arbitrarily deep exact denominators even
inside a bounded Perron window.  The finite object should therefore classify
exact `Γ` points into finitely many descent modes while the predecessor itself
remains an exact `Γ` point.

`FiniteGammaControlTable` is the theorem-facing serialization boundary for such
checkers.  Its rows are finite control labels; `controlOf` assigns a label to
each exact point, and the checked row data supplies either a finite dual address
or a genuinely rank-decreasing exact predecessor. -/

structure FiniteGammaControlTable
    {B S : Type*} [Fintype B] [DecidableEq B] [DecidableEq S]
    (R : ExactPowerBasisRing) (σ : Substitution B)
    (AT : AlphabetTable B) (weight : B → ZVector)
    (P : PerronData σ)
    (E : QNativeExpandingRealization R P AT weight)
    (dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B))
    (lowerFaces : Set (QCoordinateState R.rank × B)) where
  rows : List S
  controlOf : (QCoordinateState R.rank × B) → S
  controlRank : S → ℕ
  cover_control : ∀ q,
    q ∈ exactGammaStates R σ AT weight P E → controlOf q ∈ rows
  rank_zero_address : ∀ q,
    q ∈ exactGammaStates R σ AT weight P E →
      controlRank (controlOf q) = 0 →
      ∃ n : ℕ, q ∈ dual^[n] lowerFaces
  predecessor_control : ∀ q,
    q ∈ exactGammaStates R σ AT weight P E →
      0 < controlRank (controlOf q) →
      ∃ p,
        p ∈ exactGammaStates R σ AT weight P E ∧
        controlOf p ∈ rows ∧
        controlRank (controlOf p) < controlRank (controlOf q) ∧
        q ∈ dual ({p} : Set (QCoordinateState R.rank × B))

namespace FiniteGammaControlTable

/-- A finite control graph induces the structural rank required by the exact
`Γ` descent certificate. -/
def gammaRank
    {B S : Type*} [Fintype B] [DecidableEq B] [DecidableEq S]
    {R : ExactPowerBasisRing} {σ : Substitution B}
    {AT : AlphabetTable B} {weight : B → ZVector}
    {P : PerronData σ}
    {E : QNativeExpandingRealization R P AT weight}
    {dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B)}
    {lowerFaces : Set (QCoordinateState R.rank × B)}
    (T : FiniteGammaControlTable (S := S) R σ AT weight P E dual lowerFaces) :
    (QCoordinateState R.rank × B) → ℕ :=
  fun q => T.controlRank (T.controlOf q)

@[simp] theorem gammaRank_eq
    {B S : Type*} [Fintype B] [DecidableEq B] [DecidableEq S]
    {R : ExactPowerBasisRing} {σ : Substitution B}
    {AT : AlphabetTable B} {weight : B → ZVector}
    {P : PerronData σ}
    {E : QNativeExpandingRealization R P AT weight}
    {dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B)}
    {lowerFaces : Set (QCoordinateState R.rank × B)}
    (T : FiniteGammaControlTable (S := S) R σ AT weight P E dual lowerFaces)
    (q : QCoordinateState R.rank × B) :
    T.gammaRank q = T.controlRank (T.controlOf q) := rfl

/-- Promote the finite control graph all the way to the structural exact
anchored-descent descent certificate. -/
def toExactGammaDescent
    {B S : Type*} [Fintype B] [DecidableEq B] [DecidableEq S]
    {R : ExactPowerBasisRing} {σ : Substitution B}
    {AT : AlphabetTable B} {weight : B → ZVector}
    {P : PerronData σ}
    {E : QNativeExpandingRealization R P AT weight}
    {dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B)}
    {lowerFaces : Set (QCoordinateState R.rank × B)}
    (T : FiniteGammaControlTable (S := S) R σ AT weight P E dual lowerFaces)
    (dual_mono : Monotone dual)
    (lower_subset_gamma : lowerFaces ⊆ exactGammaStates R σ AT weight P E)
    (dual_gamma_subset :
      dual (exactGammaStates R σ AT weight P E) ⊆
        exactGammaStates R σ AT weight P E) :
    ExactGammaDescent R σ AT weight P E dual lowerFaces where
  rank := T.gammaRank
  dual_mono := dual_mono
  lower_subset_target := lower_subset_gamma
  dual_target_subset := dual_gamma_subset
  rank_zero_address := by
    intro q hq hzero
    exact T.rank_zero_address q hq hzero
  predecessor := by
    intro q hq hpos
    rcases T.predecessor_control q hq hpos with
      ⟨p, hpGamma, hpRow, hrank, hdual⟩
    exact ⟨p, hpGamma, hrank, hdual⟩

/-- The finite control presentation proves geometric anchored descent. -/
theorem anchoredDescentCoverage
    {B S : Type*} [Fintype B] [DecidableEq B] [DecidableEq S]
    {R : ExactPowerBasisRing} {σ : Substitution B}
    {AT : AlphabetTable B} {weight : B → ZVector}
    {P : PerronData σ}
    {E : QNativeExpandingRealization R P AT weight}
    {dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B)}
    {lowerFaces : Set (QCoordinateState R.rank × B)}
    (T : FiniteGammaControlTable (S := S) R σ AT weight P E dual lowerFaces)
    (dual_mono : Monotone dual)
    (lower_subset_gamma : lowerFaces ⊆ exactGammaStates R σ AT weight P E)
    (dual_gamma_subset :
      dual (exactGammaStates R σ AT weight P E) ⊆
        exactGammaStates R σ AT weight P E) :
    Foundations.RauzySubstitutionCombinatorics.anchoredDescentCoverage
      dual lowerFaces (exactGammaStates R σ AT weight P E) := by
  exact (T.toExactGammaDescent dual_mono lower_subset_gamma
    dual_gamma_subset).anchoredDescentCoverage

/-- Every exact `Γ` point receives a finite dual address from the finite control
graph, without asserting that `Γ` itself is finite. -/
theorem exists_finite_dual_address
    {B S : Type*} [Fintype B] [DecidableEq B] [DecidableEq S]
    {R : ExactPowerBasisRing} {σ : Substitution B}
    {AT : AlphabetTable B} {weight : B → ZVector}
    {P : PerronData σ}
    {E : QNativeExpandingRealization R P AT weight}
    {dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B)}
    {lowerFaces : Set (QCoordinateState R.rank × B)}
    (T : FiniteGammaControlTable (S := S) R σ AT weight P E dual lowerFaces)
    (dual_mono : Monotone dual)
    (lower_subset_gamma : lowerFaces ⊆ exactGammaStates R σ AT weight P E)
    (dual_gamma_subset :
      dual (exactGammaStates R σ AT weight P E) ⊆
        exactGammaStates R σ AT weight P E)
    {q : QCoordinateState R.rank × B}
    (hq : q ∈ exactGammaStates R σ AT weight P E) :
    ∃ n : ℕ, q ∈ dual^[n] lowerFaces := by
  exact (T.toExactGammaDescent dual_mono lower_subset_gamma
    dual_gamma_subset).exists_finite_dual_address hq

end FiniteGammaControlTable

/-! ### Row-wise finite control rules

`FiniteGammaControlTable` is convenient after the control classifier has already
been proved correct, but a checker normally verifies the hard obligations one
finite control row at a time.  The following structure makes that serialization
shape explicit.  The only quantification over the infinite exact `Γ` carrier is
inside a rule guarded by one of the finitely listed rows; promotion back to the
pointwise control table is mechanical.
-/

structure FiniteGammaControlRuleTable
    {B S : Type*} [Fintype B] [DecidableEq B] [DecidableEq S]
    (R : ExactPowerBasisRing) (σ : Substitution B)
    (AT : AlphabetTable B) (weight : B → ZVector)
    (P : PerronData σ)
    (E : QNativeExpandingRealization R P AT weight)
    (dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B))
    (lowerFaces : Set (QCoordinateState R.rank × B)) where
  rows : List S
  controlOf : (QCoordinateState R.rank × B) → S
  controlRank : S → ℕ
  cover_control : ∀ q,
    q ∈ exactGammaStates R σ AT weight P E → controlOf q ∈ rows
  rank_zero_rule : ∀ s,
    s ∈ rows → controlRank s = 0 →
      ∀ q,
        q ∈ exactGammaStates R σ AT weight P E →
        controlOf q = s →
        ∃ n : ℕ, q ∈ dual^[n] lowerFaces
  predecessor_rule : ∀ s,
    s ∈ rows → 0 < controlRank s →
      ∀ q,
        q ∈ exactGammaStates R σ AT weight P E →
        controlOf q = s →
        ∃ p,
          p ∈ exactGammaStates R σ AT weight P E ∧
          controlOf p ∈ rows ∧
          controlRank (controlOf p) < controlRank s ∧
          q ∈ dual ({p} : Set (QCoordinateState R.rank × B))

namespace FiniteGammaControlRuleTable

/-- Collapse the finitely checked row rules to the pointwise control interface. -/
def toControlTable
    {B S : Type*} [Fintype B] [DecidableEq B] [DecidableEq S]
    {R : ExactPowerBasisRing} {σ : Substitution B}
    {AT : AlphabetTable B} {weight : B → ZVector}
    {P : PerronData σ}
    {E : QNativeExpandingRealization R P AT weight}
    {dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B)}
    {lowerFaces : Set (QCoordinateState R.rank × B)}
    (T : FiniteGammaControlRuleTable (S := S) R σ AT weight P E dual lowerFaces) :
    FiniteGammaControlTable (S := S) R σ AT weight P E dual lowerFaces where
  rows := T.rows
  controlOf := T.controlOf
  controlRank := T.controlRank
  cover_control := T.cover_control
  rank_zero_address := by
    intro q hq hzero
    exact T.rank_zero_rule (T.controlOf q) (T.cover_control q hq) hzero q hq rfl
  predecessor_control := by
    intro q hq hpos
    exact T.predecessor_rule (T.controlOf q) (T.cover_control q hq) hpos q hq rfl

/-- Row-wise finite checker data promotes directly to structural exact `Γ`
descent. -/
def toExactGammaDescent
    {B S : Type*} [Fintype B] [DecidableEq B] [DecidableEq S]
    {R : ExactPowerBasisRing} {σ : Substitution B}
    {AT : AlphabetTable B} {weight : B → ZVector}
    {P : PerronData σ}
    {E : QNativeExpandingRealization R P AT weight}
    {dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B)}
    {lowerFaces : Set (QCoordinateState R.rank × B)}
    (T : FiniteGammaControlRuleTable (S := S) R σ AT weight P E dual lowerFaces)
    (dual_mono : Monotone dual)
    (lower_subset_gamma : lowerFaces ⊆ exactGammaStates R σ AT weight P E)
    (dual_gamma_subset :
      dual (exactGammaStates R σ AT weight P E) ⊆
        exactGammaStates R σ AT weight P E) :
    ExactGammaDescent R σ AT weight P E dual lowerFaces :=
  T.toControlTable.toExactGammaDescent dual_mono lower_subset_gamma dual_gamma_subset

/-- The row-wise finite checker proves geometric anchored descent without any
additional pointwise assembly layer. -/
theorem anchoredDescentCoverage
    {B S : Type*} [Fintype B] [DecidableEq B] [DecidableEq S]
    {R : ExactPowerBasisRing} {σ : Substitution B}
    {AT : AlphabetTable B} {weight : B → ZVector}
    {P : PerronData σ}
    {E : QNativeExpandingRealization R P AT weight}
    {dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B)}
    {lowerFaces : Set (QCoordinateState R.rank × B)}
    (T : FiniteGammaControlRuleTable (S := S) R σ AT weight P E dual lowerFaces)
    (dual_mono : Monotone dual)
    (lower_subset_gamma : lowerFaces ⊆ exactGammaStates R σ AT weight P E)
    (dual_gamma_subset :
      dual (exactGammaStates R σ AT weight P E) ⊆
        exactGammaStates R σ AT weight P E) :
    Foundations.RauzySubstitutionCombinatorics.anchoredDescentCoverage
      dual lowerFaces (exactGammaStates R σ AT weight P E) := by
  exact (T.toExactGammaDescent dual_mono lower_subset_gamma
    dual_gamma_subset).anchoredDescentCoverage

/-- Every exact `Γ` point receives a finite dual address from the same finite
row-rule witness. -/
theorem exists_finite_dual_address
    {B S : Type*} [Fintype B] [DecidableEq B] [DecidableEq S]
    {R : ExactPowerBasisRing} {σ : Substitution B}
    {AT : AlphabetTable B} {weight : B → ZVector}
    {P : PerronData σ}
    {E : QNativeExpandingRealization R P AT weight}
    {dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B)}
    {lowerFaces : Set (QCoordinateState R.rank × B)}
    (T : FiniteGammaControlRuleTable (S := S) R σ AT weight P E dual lowerFaces)
    (dual_mono : Monotone dual)
    (lower_subset_gamma : lowerFaces ⊆ exactGammaStates R σ AT weight P E)
    (dual_gamma_subset :
      dual (exactGammaStates R σ AT weight P E) ⊆
        exactGammaStates R σ AT weight P E)
    {q : QCoordinateState R.rank × B}
    (hq : q ∈ exactGammaStates R σ AT weight P E) :
    ∃ n : ℕ, q ∈ dual^[n] lowerFaces := by
  exact (T.toExactGammaDescent dual_mono lower_subset_gamma
    dual_gamma_subset).exists_finite_dual_address hq

end FiniteGammaControlRuleTable

/-! ### Quantitative finite control rules

A checker that has already found a finite ranked control graph normally knows
one more piece of data than bare anchored descent requires: every rank-zero row has
a displayed dual-address depth.  Retaining that depth gives a quantitative
certificate.  Strict rank descent then bounds the address length of every exact
`Γ` point by the row rank plus one global base-depth bound.

This is still a finite serialization boundary: the infinite carrier appears
only under row-guarded rules, while the numerical data (`controlRank`,
`baseDepth`, `baseDepthBound`) live entirely on the finite row set. -/

structure FiniteGammaAddressRuleTable
    {B S : Type*} [Fintype B] [DecidableEq B] [DecidableEq S]
    (R : ExactPowerBasisRing) (σ : Substitution B)
    (AT : AlphabetTable B) (weight : B → ZVector)
    (P : PerronData σ)
    (E : QNativeExpandingRealization R P AT weight)
    (dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B))
    (lowerFaces : Set (QCoordinateState R.rank × B)) where
  rows : List S
  controlOf : (QCoordinateState R.rank × B) → S
  controlRank : S → ℕ
  baseDepth : S → ℕ
  baseDepthBound : ℕ
  cover_control : ∀ q,
    q ∈ exactGammaStates R σ AT weight P E → controlOf q ∈ rows
  base_depth_le : ∀ s, s ∈ rows → baseDepth s ≤ baseDepthBound
  rank_zero_rule : ∀ s,
    s ∈ rows → controlRank s = 0 →
      ∀ q,
        q ∈ exactGammaStates R σ AT weight P E →
        controlOf q = s →
        q ∈ dual^[baseDepth s] lowerFaces
  predecessor_rule : ∀ s,
    s ∈ rows → 0 < controlRank s →
      ∀ q,
        q ∈ exactGammaStates R σ AT weight P E →
        controlOf q = s →
        ∃ p,
          p ∈ exactGammaStates R σ AT weight P E ∧
          controlOf p ∈ rows ∧
          controlRank (controlOf p) < controlRank s ∧
          q ∈ dual ({p} : Set (QCoordinateState R.rank × B))

namespace FiniteGammaAddressRuleTable

/-- Forget quantitative base depths and recover the row-wise anchored-descent
interface. -/
def toControlRuleTable
    {B S : Type*} [Fintype B] [DecidableEq B] [DecidableEq S]
    {R : ExactPowerBasisRing} {σ : Substitution B}
    {AT : AlphabetTable B} {weight : B → ZVector}
    {P : PerronData σ}
    {E : QNativeExpandingRealization R P AT weight}
    {dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B)}
    {lowerFaces : Set (QCoordinateState R.rank × B)}
    (T : FiniteGammaAddressRuleTable (S := S) R σ AT weight P E dual lowerFaces) :
    FiniteGammaControlRuleTable (S := S) R σ AT weight P E dual lowerFaces where
  rows := T.rows
  controlOf := T.controlOf
  controlRank := T.controlRank
  cover_control := T.cover_control
  rank_zero_rule := by
    intro s hs hz q hq hcontrol
    exact ⟨T.baseDepth s, T.rank_zero_rule s hs hz q hq hcontrol⟩
  predecessor_rule := T.predecessor_rule

/-- Quantitative row data promotes to the structural exact `Γ` descent
certificate without exposing the executable classifier downstream. -/
def toExactGammaDescent
    {B S : Type*} [Fintype B] [DecidableEq B] [DecidableEq S]
    {R : ExactPowerBasisRing} {σ : Substitution B}
    {AT : AlphabetTable B} {weight : B → ZVector}
    {P : PerronData σ}
    {E : QNativeExpandingRealization R P AT weight}
    {dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B)}
    {lowerFaces : Set (QCoordinateState R.rank × B)}
    (T : FiniteGammaAddressRuleTable (S := S) R σ AT weight P E dual lowerFaces)
    (dual_mono : Monotone dual)
    (lower_subset_gamma : lowerFaces ⊆ exactGammaStates R σ AT weight P E)
    (dual_gamma_subset :
      dual (exactGammaStates R σ AT weight P E) ⊆
        exactGammaStates R σ AT weight P E) :
    ExactGammaDescent R σ AT weight P E dual lowerFaces :=
  T.toControlRuleTable.toExactGammaDescent dual_mono lower_subset_gamma dual_gamma_subset

/-- A finite ranked control checker proves geometric anchored descent directly. -/
theorem anchoredDescentCoverage
    {B S : Type*} [Fintype B] [DecidableEq B] [DecidableEq S]
    {R : ExactPowerBasisRing} {σ : Substitution B}
    {AT : AlphabetTable B} {weight : B → ZVector}
    {P : PerronData σ}
    {E : QNativeExpandingRealization R P AT weight}
    {dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B)}
    {lowerFaces : Set (QCoordinateState R.rank × B)}
    (T : FiniteGammaAddressRuleTable (S := S) R σ AT weight P E dual lowerFaces)
    (dual_mono : Monotone dual)
    (lower_subset_gamma : lowerFaces ⊆ exactGammaStates R σ AT weight P E)
    (dual_gamma_subset :
      dual (exactGammaStates R σ AT weight P E) ⊆
        exactGammaStates R σ AT weight P E) :
    Foundations.RauzySubstitutionCombinatorics.anchoredDescentCoverage
      dual lowerFaces (exactGammaStates R σ AT weight P E) := by
  exact (T.toExactGammaDescent dual_mono lower_subset_gamma
    dual_gamma_subset).anchoredDescentCoverage

/-- The row rank plus the global rank-zero depth bounds the length of a dual
address.  This is the quantitative payoff of retaining the finite checker's
base-depth column instead of immediately forgetting it. -/
theorem exists_finite_dual_address_bounded
    {B S : Type*} [Fintype B] [DecidableEq B] [DecidableEq S]
    {R : ExactPowerBasisRing} {σ : Substitution B}
    {AT : AlphabetTable B} {weight : B → ZVector}
    {P : PerronData σ}
    {E : QNativeExpandingRealization R P AT weight}
    {dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B)}
    {lowerFaces : Set (QCoordinateState R.rank × B)}
    (T : FiniteGammaAddressRuleTable (S := S) R σ AT weight P E dual lowerFaces)
    (dual_mono : Monotone dual)
    (q : QCoordinateState R.rank × B)
    (hq : q ∈ exactGammaStates R σ AT weight P E) :
    ∃ n : ℕ,
      n ≤ T.baseDepthBound + T.controlRank (T.controlOf q) ∧
      q ∈ dual^[n] lowerFaces := by
  let r := T.controlRank (T.controlOf q)
  have main : ∀ r : ℕ, ∀ q : QCoordinateState R.rank × B,
      q ∈ exactGammaStates R σ AT weight P E →
      T.controlRank (T.controlOf q) = r →
      ∃ n : ℕ, n ≤ T.baseDepthBound + r ∧ q ∈ dual^[n] lowerFaces := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
        intro q hq hr
        have hrow : T.controlOf q ∈ T.rows := T.cover_control q hq
        by_cases hz : r = 0
        · have hzero : T.controlRank (T.controlOf q) = 0 := hz ▸ hr
          refine ⟨T.baseDepth (T.controlOf q), ?_, ?_⟩
          · simpa [hz] using T.base_depth_le (T.controlOf q) hrow
          · exact T.rank_zero_rule (T.controlOf q) hrow hzero q hq rfl
        · have hpos : 0 < T.controlRank (T.controlOf q) := by
            rw [hr]
            omega
          rcases T.predecessor_rule (T.controlOf q) hrow hpos q hq rfl with
            ⟨p, hpGamma, hpRow, hpRank, hdual⟩
          have hpLt : T.controlRank (T.controlOf p) < r := by simpa [hr] using hpRank
          rcases ih (T.controlRank (T.controlOf p)) hpLt p hpGamma rfl with
            ⟨n, hnBound, hpAddr⟩
          refine ⟨n + 1, ?_, ?_⟩
          · omega
          · rw [Function.iterate_succ_apply']
            apply dual_mono
              (show ({p} : Set (QCoordinateState R.rank × B)) ⊆
                dual^[n] lowerFaces by
                  intro x hx
                  have hxEq : x = p := by simpa only [Set.mem_singleton_iff] using hx
                  simpa [hxEq] using hpAddr)
            exact hdual
  exact main r q hq rfl

end FiniteGammaAddressRuleTable

/-! ### Exact return/contact saturation to structural Gamma descent

The executable constructor may discover a finite closed return/contact carrier,
but the theorem-facing endpoint must be structural: the least seed-reachable
carrier, its interpretation in exact `Γ`, and a descending-rank proof on the
whole exact `Γ` target.  This chain is generic and stops exactly at the point
where a concrete construction must supply stabilized states, the `Γ` labeling,
and rank/predecessor witnesses. -/

namespace ConstructionCensus

/-! ### Uncapped cumulative saturation certificates

The bounded frontier reports above are diagnostics.  The definitions below are
proof-facing: they retain every state already reached, add every exact
successor, and expose stabilization as a finite certificate of closure.  A
successful executable run can therefore be serialized by its stabilized state
list without turning a depth cap into a theorem hypothesis.
-/

def cumulativeReachable
    {Phase Contact : Type*} [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    (P : ExactReturnCarrierPresentation Phase Contact R)
    (seeds : List (ExactReturnCarrierState Phase Contact R)) :
    Nat → List (ExactReturnCarrierState Phase Contact R)
  | 0 => seeds.eraseDups
  | n + 1 =>
      let current := cumulativeReachable P seeds n
      (current ++ current.flatMap P.successors).eraseDups

/-- Every state retained at one cumulative depth is retained at the next. -/
theorem cumulativeReachable_mono_step
    {Phase Contact : Type*} [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    (P : ExactReturnCarrierPresentation Phase Contact R)
    (seeds : List (ExactReturnCarrierState Phase Contact R))
    (n : Nat) :
    ∀ {s}, s ∈ cumulativeReachable P seeds n →
      s ∈ cumulativeReachable P seeds (n + 1) := by
  intro s hs
  change s ∈ ((cumulativeReachable P seeds n) ++
    (cumulativeReachable P seeds n).flatMap P.successors).eraseDups
  rw [List.mem_eraseDups]
  exact List.mem_append_left _ hs

/-- Exact reachability from the displayed seed pool. -/
def ReachableFromSeeds
    {Phase Contact : Type*} [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    (P : ExactReturnCarrierPresentation Phase Contact R)
    (seeds : List (ExactReturnCarrierState Phase Contact R))
    (s : ExactReturnCarrierState Phase Contact R) : Prop :=
  ∃ n, s ∈ cumulativeReachable P seeds n

/-- A finite state list is saturated when it contains every exact successor of
all of its states. -/
def PresentationClosed
    {Phase Contact : Type*} [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    (P : ExactReturnCarrierPresentation Phase Contact R)
    (states : List (ExactReturnCarrierState Phase Contact R)) : Prop :=
  ∀ s, s ∈ states → ∀ t, t ∈ P.successors s → t ∈ states

/-- Equality of two consecutive cumulative frontiers is a kernel-checkable
proof that the displayed finite state universe is closed under every exact
constructor transition. -/
theorem presentationClosed_of_cumulative_stable
    {Phase Contact : Type*} [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    (P : ExactReturnCarrierPresentation Phase Contact R)
    (seeds : List (ExactReturnCarrierState Phase Contact R))
    (n : Nat)
    (hstable : cumulativeReachable P seeds (n + 1) =
      cumulativeReachable P seeds n) :
    PresentationClosed P (cumulativeReachable P seeds n) := by
  intro s hs t ht
  have hflat : t ∈ (cumulativeReachable P seeds n).flatMap P.successors := by
    rw [List.mem_flatMap]
    exact ⟨s, hs, ht⟩
  have hnext : t ∈ cumulativeReachable P seeds (n + 1) := by
    change t ∈ ((cumulativeReachable P seeds n) ++
      (cumulativeReachable P seeds n).flatMap P.successors).eraseDups
    rw [List.mem_eraseDups]
    exact List.mem_append_right _ hflat
  rw [hstable] at hnext
  exact hnext

/-- Proof-relevant finite saturation of the exact return/contact machine.
Unlike `ConstructionCensus.Report`, this object contains no cap semantics: all
states are seed-reachable and the state list is genuinely transition closed. -/
structure FiniteSaturationCertificate
    (Phase Contact : Type*) [DecidableEq Phase] [DecidableEq Contact]
    (R : ExactPowerBasisRing)
    (P : ExactReturnCarrierPresentation Phase Contact R) where
  seeds : List (ExactReturnCarrierState Phase Contact R)
  states : List (ExactReturnCarrierState Phase Contact R)
  seed_mem : ∀ s, s ∈ seeds → s ∈ states
  closed : PresentationClosed P states
  reachable : ∀ s, s ∈ states → ReachableFromSeeds P seeds s

/-- A stabilized cumulative constructor run canonically yields a finite
saturation certificate. -/
def FiniteSaturationCertificate.ofStable
    {Phase Contact : Type*} [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    (P : ExactReturnCarrierPresentation Phase Contact R)
    (seeds : List (ExactReturnCarrierState Phase Contact R))
    (n : Nat)
    (hstable : cumulativeReachable P seeds (n + 1) =
      cumulativeReachable P seeds n) :
    FiniteSaturationCertificate Phase Contact R P where
  seeds := seeds
  states := cumulativeReachable P seeds n
  seed_mem := by
    intro s hs
    have h0 : s ∈ cumulativeReachable P seeds 0 := by
      change s ∈ seeds.eraseDups
      rwa [List.mem_eraseDups]
    clear hstable
    induction n with
    | zero => exact h0
    | succ n ih => exact cumulativeReachable_mono_step P seeds n ih
  closed := presentationClosed_of_cumulative_stable P seeds n hstable
  reachable := by
    intro s hs
    exact ⟨n, hs⟩

/-- Every state reached from the seed pool belongs to a saturated certified
carrier.  This is the converse of the stored `reachable` field and closes the
finite presentation to the actual least transition-closed seed carrier. -/
theorem FiniteSaturationCertificate.reachable_mem
    {Phase Contact : Type*} [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    {P : ExactReturnCarrierPresentation Phase Contact R}
    (C : FiniteSaturationCertificate Phase Contact R P)
    {s : ExactReturnCarrierState Phase Contact R}
    (hs : ReachableFromSeeds P C.seeds s) :
    s ∈ C.states := by
  rcases hs with ⟨n, hn⟩
  induction n generalizing s with
  | zero =>
      change s ∈ C.seeds.eraseDups at hn
      rw [List.mem_eraseDups] at hn
      exact C.seed_mem s hn
  | succ n ih =>
      change s ∈ ((cumulativeReachable P C.seeds n) ++
        (cumulativeReachable P C.seeds n).flatMap P.successors).eraseDups at hn
      rw [List.mem_eraseDups, List.mem_append] at hn
      rcases hn with hprev | hnew
      · exact ih hprev
      · rw [List.mem_flatMap] at hnew
        rcases hnew with ⟨q, hq, hsuc⟩
        exact C.closed q (ih hq) s hsuc

/-- A saturated certificate presents exactly the seed-reachable exact carrier;
its finite `states` field is only one executable presentation of this structural
set equality. -/
theorem FiniteSaturationCertificate.mem_iff_reachable
    {Phase Contact : Type*} [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    {P : ExactReturnCarrierPresentation Phase Contact R}
    (C : FiniteSaturationCertificate Phase Contact R P)
    (s : ExactReturnCarrierState Phase Contact R) :
    s ∈ C.states ↔ ReachableFromSeeds P C.seeds s := by
  constructor
  · exact C.reachable s
  · exact C.reachable_mem

/-- Set-valued exact carrier presented by a saturation certificate. -/
def FiniteSaturationCertificate.carrier
    {Phase Contact : Type*} [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    {P : ExactReturnCarrierPresentation Phase Contact R}
    (C : FiniteSaturationCertificate Phase Contact R P) :
    Set (ExactReturnCarrierState Phase Contact R) :=
  {s | ReachableFromSeeds P C.seeds s}

/-- The structural carrier is transition closed. -/
theorem FiniteSaturationCertificate.carrier_closed
    {Phase Contact : Type*} [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    {P : ExactReturnCarrierPresentation Phase Contact R}
    (C : FiniteSaturationCertificate Phase Contact R P)
    {s t : ExactReturnCarrierState Phase Contact R}
    (hs : s ∈ C.carrier) (ht : t ∈ P.successors s) :
    t ∈ C.carrier := by
  simp only [FiniteSaturationCertificate.carrier, Set.mem_setOf_eq,
    ← C.mem_iff_reachable] at hs ⊢
  exact C.closed s hs t ht

theorem FiniteSaturationCertificate.outgoing_target_mem
    {Phase Contact : Type*} [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    {P : ExactReturnCarrierPresentation Phase Contact R}
    (C : FiniteSaturationCertificate Phase Contact R P)
    {s : ExactReturnCarrierState Phase Contact R} (hs : s ∈ C.states)
    {e : ExactReturnCarrierEdge Phase Contact R}
    (he : e ∈ P.outgoing s.phase s.contact) :
    exactReturnCarrierAdvance R e s ∈ C.states := by
  apply C.closed s hs
  unfold ExactReturnCarrierPresentation.successors
  rw [List.mem_map]
  exact ⟨e, he, rfl⟩

/-- A proof-facing interpretation of a saturated exact return/contact graph in
MT's exact translation carrier `Γ`.  No second transition graph is introduced:
labels are attached to the constructor states, while the exact reverse-edge
arithmetic is inherited from `ExactReturnCarrierEdge` itself. -/
structure FiniteSaturationGammaInterpretation
    {B Phase Contact : Type*}
    [Fintype B] [DecidableEq B] [DecidableEq Phase] [DecidableEq Contact]
    (R : ExactPowerBasisRing)
    (σ : Substitution B) (AT : AlphabetTable B) (weight : B → ZVector)
    (PF : PerronData σ)
    (E : QNativeExpandingRealization R PF AT weight)
    (P : ExactReturnCarrierPresentation Phase Contact R)
    (C : FiniteSaturationCertificate Phase Contact R P) where
  label : ExactReturnCarrierState Phase Contact R → B
  state_mem_gamma : ∀ s, s ∈ C.states →
    (s.qDefect, label s) ∈ exactGammaStates R σ AT weight PF E

/-- Both endpoints of every certified constructor edge remain in the exact
`Γ` carrier under a `FiniteSaturationGammaInterpretation`. -/
theorem FiniteSaturationGammaInterpretation.edge_endpoints_mem_gamma
    {B Phase Contact : Type*}
    [Fintype B] [DecidableEq B] [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    {σ : Substitution B} {AT : AlphabetTable B} {weight : B → ZVector}
    {PF : PerronData σ}
    {E : QNativeExpandingRealization R PF AT weight}
    {P : ExactReturnCarrierPresentation Phase Contact R}
    {C : FiniteSaturationCertificate Phase Contact R P}
    (I : FiniteSaturationGammaInterpretation R σ AT weight PF E P C)
    {s : ExactReturnCarrierState Phase Contact R} (hs : s ∈ C.states)
    {e : ExactReturnCarrierEdge Phase Contact R}
    (he : e ∈ P.outgoing s.phase s.contact) :
    (s.qDefect, I.label s) ∈ exactGammaStates R σ AT weight PF E ∧
      ((exactReturnCarrierAdvance R e s).qDefect,
        I.label (exactReturnCarrierAdvance R e s)) ∈
          exactGammaStates R σ AT weight PF E := by
  refine ⟨I.state_mem_gamma s hs, ?_⟩
  exact I.state_mem_gamma _ (C.outgoing_target_mem hs he)

/-- Reversing a certified construction edge gives exactly the inverse-`β`
recurrence used by the MT anchored-descent graph.  This theorem is purely inherited
from the exact constructor; the Gamma interpretation adds no arithmetic axiom. -/
theorem FiniteSaturationGammaInterpretation.reverse_edge_equation
    {B Phase Contact : Type*}
    [Fintype B] [DecidableEq B] [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    {σ : Substitution B} {AT : AlphabetTable B} {weight : B → ZVector}
    {PF : PerronData σ}
    {E : QNativeExpandingRealization R PF AT weight}
    {P : ExactReturnCarrierPresentation Phase Contact R}
    {C : FiniteSaturationCertificate Phase Contact R P}
    (I : FiniteSaturationGammaInterpretation R σ AT weight PF E P C)
    {s : ExactReturnCarrierState Phase Contact R} (hs : s ∈ C.states)
    {e : ExactReturnCarrierEdge Phase Contact R}
    (he : e ∈ P.outgoing s.phase s.contact) :
    rationalBetaMul R s.qDefect =
      (exactReturnCarrierAdvance R e s).qDefect + (-e.qDefectDigit) := by
  exact exactReturnCarrier_reverseGammaEquation R e s


/-- Structural descent extracted from one saturated exact return/contact
construction.  The finite constructor universe is used only to witness the
predecessor edges.  The promoted object is a rank/descent theorem on the whole
exact `Γ` carrier, not a table of graph rows. -/
structure FiniteSaturationGammaDescent
    {B Phase Contact : Type*}
    [Fintype B] [DecidableEq B] [DecidableEq Phase] [DecidableEq Contact]
    (R : ExactPowerBasisRing)
    (σ : Substitution B) (AT : AlphabetTable B) (weight : B → ZVector)
    (PF : PerronData σ)
    (E : QNativeExpandingRealization R PF AT weight)
    (P : ExactReturnCarrierPresentation Phase Contact R)
    (C : FiniteSaturationCertificate Phase Contact R P)
    (I : FiniteSaturationGammaInterpretation R σ AT weight PF E P C)
    (dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B))
    (lowerFaces : Set (QCoordinateState R.rank × B)) where
  rank : (QCoordinateState R.rank × B) → ℕ
  dual_mono : Monotone dual
  lower_subset_gamma : lowerFaces ⊆ exactGammaStates R σ AT weight PF E
  dual_gamma_subset :
    dual (exactGammaStates R σ AT weight PF E) ⊆
      exactGammaStates R σ AT weight PF E
  rank_zero_address : ∀ q,
    q ∈ exactGammaStates R σ AT weight PF E → rank q = 0 →
      ∃ n : ℕ, q ∈ dual^[n] lowerFaces
  /-- Every positive-rank Gamma state is reached by reversing an actual exact
  constructor edge inside the saturated return/contact carrier. -/
  predecessor_edge : ∀ q,
    q ∈ exactGammaStates R σ AT weight PF E → 0 < rank q →
      ∃ (s : ExactReturnCarrierState Phase Contact R)
        (e : ExactReturnCarrierEdge Phase Contact R),
        s ∈ C.states ∧ e ∈ P.outgoing s.phase s.contact ∧
        q = ((exactReturnCarrierAdvance R e s).qDefect,
          I.label (exactReturnCarrierAdvance R e s)) ∧
        rank (s.qDefect, I.label s) < rank q ∧
        q ∈ dual ({(s.qDefect, I.label s)} :
          Set (QCoordinateState R.rank × B))

/-- A finite-table form of the hard `Γ` descent witness.  The rank is stored on
constructor states rather than on arbitrary `Γ` points.  `cover_gamma` says that
the saturated constructor supplies a row for every `Γ` state, while
`rank_coherent` makes the row rank independent of the chosen representative.
The remaining two fields are precisely the base rows and positive-rank parent
rows that a concrete witness dump must certify. -/
structure FiniteSaturationGammaTable
    {B Phase Contact : Type*}
    [Fintype B] [DecidableEq B] [DecidableEq Phase] [DecidableEq Contact]
    (R : ExactPowerBasisRing)
    (σ : Substitution B) (AT : AlphabetTable B) (weight : B → ZVector)
    (PF : PerronData σ)
    (E : QNativeExpandingRealization R PF AT weight)
    (P : ExactReturnCarrierPresentation Phase Contact R)
    (C : FiniteSaturationCertificate Phase Contact R P)
    (I : FiniteSaturationGammaInterpretation R σ AT weight PF E P C)
    (dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B))
    (lowerFaces : Set (QCoordinateState R.rank × B)) where
  stateRank : ExactReturnCarrierState Phase Contact R → ℕ
  cover_gamma : ∀ q,
    q ∈ exactGammaStates R σ AT weight PF E →
      ∃ s, s ∈ C.states ∧ q = (s.qDefect, I.label s)
  rank_coherent : ∀ s t,
    s ∈ C.states → t ∈ C.states →
      (s.qDefect, I.label s) = (t.qDefect, I.label t) →
      stateRank s = stateRank t
  rank_zero_address : ∀ s,
    s ∈ C.states → stateRank s = 0 →
      ∃ n : ℕ, (s.qDefect, I.label s) ∈ dual^[n] lowerFaces
  predecessor_row : ∀ t,
    t ∈ C.states → 0 < stateRank t →
      ∃ (s : ExactReturnCarrierState Phase Contact R)
        (e : ExactReturnCarrierEdge Phase Contact R),
        s ∈ C.states ∧ e ∈ P.outgoing s.phase s.contact ∧
        t = exactReturnCarrierAdvance R e s ∧
        stateRank s < stateRank t ∧
        (t.qDefect, I.label t) ∈
          dual ({(s.qDefect, I.label s)} :
            Set (QCoordinateState R.rank × B))

namespace FiniteSaturationGammaTable

/-- The first serialized row matching both the exact coordinates and label.
The coverage proof justifies totality; the returned row is selected by code. -/
def representative
    {B Phase Contact : Type*}
    [Fintype B] [DecidableEq B] [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    {σ : Substitution B} {AT : AlphabetTable B} {weight : B → ZVector}
    {PF : PerronData σ}
    {E : QNativeExpandingRealization R PF AT weight}
    {P : ExactReturnCarrierPresentation Phase Contact R}
    {C : FiniteSaturationCertificate Phase Contact R P}
    {I : FiniteSaturationGammaInterpretation R σ AT weight PF E P C}
    {dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B)}
    {lowerFaces : Set (QCoordinateState R.rank × B)}
    (T : FiniteSaturationGammaTable R σ AT weight PF E P C I dual lowerFaces)
    (q : QCoordinateState R.rank × B)
    (hq : q ∈ exactGammaStates R σ AT weight PF E) :
    ExactReturnCarrierState Phase Contact R :=
  coordinateRow I.label C.states q (T.cover_gamma q hq)

theorem representative_mem
    {B Phase Contact : Type*}
    [Fintype B] [DecidableEq B] [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    {σ : Substitution B} {AT : AlphabetTable B} {weight : B → ZVector}
    {PF : PerronData σ}
    {E : QNativeExpandingRealization R PF AT weight}
    {P : ExactReturnCarrierPresentation Phase Contact R}
    {C : FiniteSaturationCertificate Phase Contact R P}
    {I : FiniteSaturationGammaInterpretation R σ AT weight PF E P C}
    {dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B)}
    {lowerFaces : Set (QCoordinateState R.rank × B)}
    (T : FiniteSaturationGammaTable R σ AT weight PF E P C I dual lowerFaces)
    (q : QCoordinateState R.rank × B)
    (hq : q ∈ exactGammaStates R σ AT weight PF E) :
    T.representative q hq ∈ C.states :=
  (coordinateRow_correct I.label C.states q (T.cover_gamma q hq)).1

theorem representative_eq
    {B Phase Contact : Type*}
    [Fintype B] [DecidableEq B] [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    {σ : Substitution B} {AT : AlphabetTable B} {weight : B → ZVector}
    {PF : PerronData σ}
    {E : QNativeExpandingRealization R PF AT weight}
    {P : ExactReturnCarrierPresentation Phase Contact R}
    {C : FiniteSaturationCertificate Phase Contact R P}
    {I : FiniteSaturationGammaInterpretation R σ AT weight PF E P C}
    {dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B)}
    {lowerFaces : Set (QCoordinateState R.rank × B)}
    (T : FiniteSaturationGammaTable R σ AT weight PF E P C I dual lowerFaces)
    (q : QCoordinateState R.rank × B)
    (hq : q ∈ exactGammaStates R σ AT weight PF E) :
    q = ((T.representative q hq).qDefect,
      I.label (T.representative q hq)) :=
  (coordinateRow_correct I.label C.states q (T.cover_gamma q hq)).2

open scoped Classical in
/-- Extend the finite row rank to the ambient pair type.  Outside `Γ` its value
is irrelevant; on `Γ` it is the rank of the chosen constructor row. -/
noncomputable def gammaRank
    {B Phase Contact : Type*}
    [Fintype B] [DecidableEq B] [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    {σ : Substitution B} {AT : AlphabetTable B} {weight : B → ZVector}
    {PF : PerronData σ}
    {E : QNativeExpandingRealization R PF AT weight}
    {P : ExactReturnCarrierPresentation Phase Contact R}
    {C : FiniteSaturationCertificate Phase Contact R P}
    {I : FiniteSaturationGammaInterpretation R σ AT weight PF E P C}
    {dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B)}
    {lowerFaces : Set (QCoordinateState R.rank × B)}
    (T : FiniteSaturationGammaTable R σ AT weight PF E P C I dual lowerFaces)
    (q : QCoordinateState R.rank × B) : ℕ :=
  if hq : q ∈ exactGammaStates R σ AT weight PF E then
    T.stateRank (T.representative q hq)
  else 0

/-- On a certified constructor row, the ambient `Γ` rank is exactly the dumped
row rank.  Coherence is what makes this independent of the representative
chosen by `cover_gamma`. -/
theorem gammaRank_interpreted
    {B Phase Contact : Type*}
    [Fintype B] [DecidableEq B] [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    {σ : Substitution B} {AT : AlphabetTable B} {weight : B → ZVector}
    {PF : PerronData σ}
    {E : QNativeExpandingRealization R PF AT weight}
    {P : ExactReturnCarrierPresentation Phase Contact R}
    {C : FiniteSaturationCertificate Phase Contact R P}
    {I : FiniteSaturationGammaInterpretation R σ AT weight PF E P C}
    {dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B)}
    {lowerFaces : Set (QCoordinateState R.rank × B)}
    (T : FiniteSaturationGammaTable R σ AT weight PF E P C I dual lowerFaces)
    (s : ExactReturnCarrierState Phase Contact R)
    (hs : s ∈ C.states) :
    T.gammaRank (s.qDefect, I.label s) = T.stateRank s := by
  have hgamma : (s.qDefect, I.label s) ∈
      exactGammaStates R σ AT weight PF E := I.state_mem_gamma s hs
  rw [gammaRank, dif_pos hgamma]
  apply T.rank_coherent (T.representative (s.qDefect, I.label s) hgamma) s
  · exact T.representative_mem _ hgamma
  · exact hs
  · exact (T.representative_eq _ hgamma).symm

/-- Promote a finite rank/parent table to the structural descent object.  After
this theorem, no table-specific argument is needed by the anchored-descent chain. -/
noncomputable def toFiniteSaturationGammaDescent
    {B Phase Contact : Type*}
    [Fintype B] [DecidableEq B] [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    {σ : Substitution B} {AT : AlphabetTable B} {weight : B → ZVector}
    {PF : PerronData σ}
    {E : QNativeExpandingRealization R PF AT weight}
    {P : ExactReturnCarrierPresentation Phase Contact R}
    {C : FiniteSaturationCertificate Phase Contact R P}
    {I : FiniteSaturationGammaInterpretation R σ AT weight PF E P C}
    {dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B)}
    {lowerFaces : Set (QCoordinateState R.rank × B)}
    (T : FiniteSaturationGammaTable R σ AT weight PF E P C I dual lowerFaces)
    (dual_mono : Monotone dual)
    (lower_subset_gamma : lowerFaces ⊆ exactGammaStates R σ AT weight PF E)
    (dual_gamma_subset :
      dual (exactGammaStates R σ AT weight PF E) ⊆
        exactGammaStates R σ AT weight PF E) :
    FiniteSaturationGammaDescent R σ AT weight PF E P C I dual lowerFaces where
  rank := T.gammaRank
  dual_mono := dual_mono
  lower_subset_gamma := lower_subset_gamma
  dual_gamma_subset := dual_gamma_subset
  rank_zero_address := by
    intro q hq hzero
    let t := T.representative q hq
    have ht : t ∈ C.states := T.representative_mem q hq
    have hrank : T.stateRank t = 0 := by
      have hqrank : T.gammaRank q = T.stateRank t := by
        rw [gammaRank, dif_pos hq]
      exact hqrank ▸ hzero
    rcases T.rank_zero_address t ht hrank with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [T.representative_eq q hq]
    exact hn
  predecessor_edge := by
    intro q hq hpos
    let t := T.representative q hq
    have ht : t ∈ C.states := T.representative_mem q hq
    have htrank : 0 < T.stateRank t := by
      have hqrank : T.gammaRank q = T.stateRank t := by
        rw [gammaRank, dif_pos hq]
      rwa [hqrank] at hpos
    rcases T.predecessor_row t ht htrank with
      ⟨s, e, hs, he, hteq, hrank, hdual⟩
    refine ⟨s, e, hs, he, ?_, ?_, ?_⟩
    · rw [T.representative_eq q hq]
      exact congrArg (fun x => (x.qDefect, I.label x)) hteq
    · rw [T.gammaRank_interpreted s hs]
      have hqrank : T.gammaRank q = T.stateRank t := by
        rw [gammaRank, dif_pos hq]
      rwa [hqrank]
    · rw [T.representative_eq q hq]
      exact hdual

end FiniteSaturationGammaTable

/-- The saturated exact constructor closes to the structural anchored-descent
descent object consumed by the proper BK--MT endpoint. -/
def FiniteSaturationGammaDescent.toExactGammaDescent
    {B Phase Contact : Type*}
    [Fintype B] [DecidableEq B] [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    {σ : Substitution B} {AT : AlphabetTable B} {weight : B → ZVector}
    {PF : PerronData σ}
    {E : QNativeExpandingRealization R PF AT weight}
    {P : ExactReturnCarrierPresentation Phase Contact R}
    {C : FiniteSaturationCertificate Phase Contact R P}
    {I : FiniteSaturationGammaInterpretation R σ AT weight PF E P C}
    {dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B)}
    {lowerFaces : Set (QCoordinateState R.rank × B)}
    (D : FiniteSaturationGammaDescent R σ AT weight PF E P C I dual lowerFaces) :
    ExactGammaDescent R σ AT weight PF E dual lowerFaces where
  rank := D.rank
  dual_mono := D.dual_mono
  lower_subset_target := D.lower_subset_gamma
  dual_target_subset := D.dual_gamma_subset
  rank_zero_address := D.rank_zero_address
  predecessor := by
    intro q hq hpos
    rcases D.predecessor_edge q hq hpos with
      ⟨s, e, hs, he, hqeq, hrank, hdual⟩
    refine ⟨(s.qDefect, I.label s), ?_, hrank, hdual⟩
    exact I.state_mem_gamma s hs

/-- The reverse inverse-beta identity used by MT is automatic for every
constructor predecessor exposed by a structural Gamma descent. -/
theorem FiniteSaturationGammaDescent.predecessor_inverseBeta
    {B Phase Contact : Type*}
    [Fintype B] [DecidableEq B] [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    {σ : Substitution B} {AT : AlphabetTable B} {weight : B → ZVector}
    {PF : PerronData σ}
    {E : QNativeExpandingRealization R PF AT weight}
    {P : ExactReturnCarrierPresentation Phase Contact R}
    {C : FiniteSaturationCertificate Phase Contact R P}
    {I : FiniteSaturationGammaInterpretation R σ AT weight PF E P C}
    {dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B)}
    {lowerFaces : Set (QCoordinateState R.rank × B)}
    (D : FiniteSaturationGammaDescent R σ AT weight PF E P C I dual lowerFaces)
    (q : QCoordinateState R.rank × B)
    (hq : q ∈ exactGammaStates R σ AT weight PF E)
    (hpos : 0 < D.rank q) :
    ∃ (s : ExactReturnCarrierState Phase Contact R)
      (e : ExactReturnCarrierEdge Phase Contact R),
      s ∈ C.states ∧ e ∈ P.outgoing s.phase s.contact ∧
      q = ((exactReturnCarrierAdvance R e s).qDefect,
        I.label (exactReturnCarrierAdvance R e s)) ∧
      rationalBetaMul R s.qDefect =
        (exactReturnCarrierAdvance R e s).qDefect + (-e.qDefectDigit) := by
  rcases D.predecessor_edge q hq hpos with
    ⟨s, e, hs, he, hqeq, _hrank, _hdual⟩
  exact ⟨s, e, hs, he, hqeq,
    exactReturnCarrier_reverseGammaEquation R e s⟩


/-- A structural descent extracted from a finite saturated constructor proves
anchored descent on the full exact `Γ` carrier.  The finite state list has
completely disappeared from the conclusion. -/
theorem FiniteSaturationGammaDescent.anchoredDescentCoverage
    {B Phase Contact : Type*}
    [Fintype B] [DecidableEq B] [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    {σ : Substitution B} {AT : AlphabetTable B} {weight : B → ZVector}
    {PF : PerronData σ}
    {E : QNativeExpandingRealization R PF AT weight}
    {P : ExactReturnCarrierPresentation Phase Contact R}
    {C : FiniteSaturationCertificate Phase Contact R P}
    {I : FiniteSaturationGammaInterpretation R σ AT weight PF E P C}
    {dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B)}
    {lowerFaces : Set (QCoordinateState R.rank × B)}
    (D : FiniteSaturationGammaDescent R σ AT weight PF E P C I dual lowerFaces) :
    Foundations.RauzySubstitutionCombinatorics.anchoredDescentCoverage
      dual lowerFaces (exactGammaStates R σ AT weight PF E) := by
  exact D.toExactGammaDescent.anchoredDescentCoverage

/-- Every exact `Γ` state receives a finite dual address directly from a
saturated-constructor descent.  Concrete developments normally reach this
through `FiniteSaturationGammaTable.exists_finite_dual_address` below. -/
theorem FiniteSaturationGammaDescent.exists_finite_dual_address
    {B Phase Contact : Type*}
    [Fintype B] [DecidableEq B] [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    {σ : Substitution B} {AT : AlphabetTable B} {weight : B → ZVector}
    {PF : PerronData σ}
    {E : QNativeExpandingRealization R PF AT weight}
    {P : ExactReturnCarrierPresentation Phase Contact R}
    {C : FiniteSaturationCertificate Phase Contact R P}
    {I : FiniteSaturationGammaInterpretation R σ AT weight PF E P C}
    {dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B)}
    {lowerFaces : Set (QCoordinateState R.rank × B)}
    (D : FiniteSaturationGammaDescent R σ AT weight PF E P C I dual lowerFaces)
    {q : QCoordinateState R.rank × B}
    (hq : q ∈ exactGammaStates R σ AT weight PF E) :
    ∃ n : ℕ, q ∈ dual^[n] lowerFaces := by
  exact D.toExactGammaDescent.exists_finite_dual_address hq


/-- Direct promotion of a finite rank/parent table to the theorem-facing
`ExactGammaDescent`. -/
noncomputable def FiniteSaturationGammaTable.toExactGammaDescent
    {B Phase Contact : Type*}
    [Fintype B] [DecidableEq B] [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    {σ : Substitution B} {AT : AlphabetTable B} {weight : B → ZVector}
    {PF : PerronData σ}
    {E : QNativeExpandingRealization R PF AT weight}
    {P : ExactReturnCarrierPresentation Phase Contact R}
    {C : FiniteSaturationCertificate Phase Contact R P}
    {I : FiniteSaturationGammaInterpretation R σ AT weight PF E P C}
    {dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B)}
    {lowerFaces : Set (QCoordinateState R.rank × B)}
    (T : FiniteSaturationGammaTable R σ AT weight PF E P C I dual lowerFaces)
    (dual_mono : Monotone dual)
    (lower_subset_gamma : lowerFaces ⊆ exactGammaStates R σ AT weight PF E)
    (dual_gamma_subset :
      dual (exactGammaStates R σ AT weight PF E) ⊆
        exactGammaStates R σ AT weight PF E) :
    ExactGammaDescent R σ AT weight PF E dual lowerFaces :=
  (T.toFiniteSaturationGammaDescent dual_mono lower_subset_gamma
    dual_gamma_subset).toExactGammaDescent

/-- The reverse inverse-`β` equation is already forced by each positive-rank
row of the finite table. -/
theorem FiniteSaturationGammaTable.predecessor_inverseBeta
    {B Phase Contact : Type*}
    [Fintype B] [DecidableEq B] [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    {σ : Substitution B} {AT : AlphabetTable B} {weight : B → ZVector}
    {PF : PerronData σ}
    {E : QNativeExpandingRealization R PF AT weight}
    {P : ExactReturnCarrierPresentation Phase Contact R}
    {C : FiniteSaturationCertificate Phase Contact R P}
    {I : FiniteSaturationGammaInterpretation R σ AT weight PF E P C}
    {dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B)}
    {lowerFaces : Set (QCoordinateState R.rank × B)}
    (T : FiniteSaturationGammaTable R σ AT weight PF E P C I dual lowerFaces)
    (dual_mono : Monotone dual)
    (lower_subset_gamma : lowerFaces ⊆ exactGammaStates R σ AT weight PF E)
    (dual_gamma_subset :
      dual (exactGammaStates R σ AT weight PF E) ⊆
        exactGammaStates R σ AT weight PF E)
    (q : QCoordinateState R.rank × B)
    (hq : q ∈ exactGammaStates R σ AT weight PF E)
    (hpos : 0 < T.gammaRank q) :
    ∃ (s : ExactReturnCarrierState Phase Contact R)
      (e : ExactReturnCarrierEdge Phase Contact R),
      s ∈ C.states ∧ e ∈ P.outgoing s.phase s.contact ∧
      q = ((exactReturnCarrierAdvance R e s).qDefect,
        I.label (exactReturnCarrierAdvance R e s)) ∧
      rationalBetaMul R s.qDefect =
        (exactReturnCarrierAdvance R e s).qDefect + (-e.qDefectDigit) := by
  exact (T.toFiniteSaturationGammaDescent dual_mono lower_subset_gamma
    dual_gamma_subset).predecessor_inverseBeta q hq hpos

/-- A checked finite rank/parent table proves anchored descent on the full exact
`Γ` carrier; there is no additional concrete graph theorem to assemble. -/
theorem FiniteSaturationGammaTable.anchoredDescentCoverage
    {B Phase Contact : Type*}
    [Fintype B] [DecidableEq B] [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    {σ : Substitution B} {AT : AlphabetTable B} {weight : B → ZVector}
    {PF : PerronData σ}
    {E : QNativeExpandingRealization R PF AT weight}
    {P : ExactReturnCarrierPresentation Phase Contact R}
    {C : FiniteSaturationCertificate Phase Contact R P}
    {I : FiniteSaturationGammaInterpretation R σ AT weight PF E P C}
    {dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B)}
    {lowerFaces : Set (QCoordinateState R.rank × B)}
    (T : FiniteSaturationGammaTable R σ AT weight PF E P C I dual lowerFaces)
    (dual_mono : Monotone dual)
    (lower_subset_gamma : lowerFaces ⊆ exactGammaStates R σ AT weight PF E)
    (dual_gamma_subset :
      dual (exactGammaStates R σ AT weight PF E) ⊆
        exactGammaStates R σ AT weight PF E) :
    Foundations.RauzySubstitutionCombinatorics.anchoredDescentCoverage
      dual lowerFaces (exactGammaStates R σ AT weight PF E) := by
  exact (T.toExactGammaDescent dual_mono lower_subset_gamma
    dual_gamma_subset).anchoredDescentCoverage

/-- Terminal address theorem for a checked finite rank/parent table. -/
theorem FiniteSaturationGammaTable.exists_finite_dual_address
    {B Phase Contact : Type*}
    [Fintype B] [DecidableEq B] [DecidableEq Phase] [DecidableEq Contact]
    {R : ExactPowerBasisRing}
    {σ : Substitution B} {AT : AlphabetTable B} {weight : B → ZVector}
    {PF : PerronData σ}
    {E : QNativeExpandingRealization R PF AT weight}
    {P : ExactReturnCarrierPresentation Phase Contact R}
    {C : FiniteSaturationCertificate Phase Contact R P}
    {I : FiniteSaturationGammaInterpretation R σ AT weight PF E P C}
    {dual : Set (QCoordinateState R.rank × B) →
      Set (QCoordinateState R.rank × B)}
    {lowerFaces : Set (QCoordinateState R.rank × B)}
    (T : FiniteSaturationGammaTable R σ AT weight PF E P C I dual lowerFaces)
    (dual_mono : Monotone dual)
    (lower_subset_gamma : lowerFaces ⊆ exactGammaStates R σ AT weight PF E)
    (dual_gamma_subset :
      dual (exactGammaStates R σ AT weight PF E) ⊆
        exactGammaStates R σ AT weight PF E)
    {q : QCoordinateState R.rank × B}
    (hq : q ∈ exactGammaStates R σ AT weight PF E) :
    ∃ n : ℕ, q ∈ dual^[n] lowerFaces := by
  exact (T.toExactGammaDescent dual_mono lower_subset_gamma
    dual_gamma_subset).exists_finite_dual_address hq

end ConstructionCensus

end Foundations.Substitutions.Geometry.ExactGamma
