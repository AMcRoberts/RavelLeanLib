import Foundations.Substitutions.ParameterizedSubstitutionConstructor
import Foundations.RauzyAdelic
import Foundations.Spectral.VandermondeFiniteness
import Foundations.Spectral.PerronData
import Foundations.Substitutions.Geometry.ExactGamma

/-! Promoted uniform bounds for legal weighted substitution segments.
The proof is the retained Kitchen Sink block decomposition, unchanged;
it is generic in the substitution and shrinking companion-root data. -/
namespace Foundations.Substitutions.Geometry.LegalWordBounds
open Foundations.Substitutions Foundations.Substitutions.Dynamics
open Foundations.Substitutions.Dynamics.ExactQCarrier
open Foundations.FiniteAdelicCarrier Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.Geometry.AdelicExtension
open Foundations.Substitutions.Geometry.ExactGamma
open Foundations.WordSubstitution Foundations.RootIsolation Foundations.Spectral

/-- Pointwise real-to-complex cast of a rational power-basis state. -/
noncomputable def toC {n : ℕ} (x : QCoordinateState n) : Foundations.Spectral.CCoordinateState n :=
  fun i => (x i : ℂ)

theorem ccoeff_toC {n : ℕ} (x : QCoordinateState n) (k : ℕ) :
    Foundations.Spectral.ccoeff (toC x) k = (qcoeff x k : ℂ) := by
  unfold Foundations.Spectral.ccoeff qcoeff toC
  by_cases h : k < n <;> simp [h]

theorem toC_add {n : ℕ} (x y : QCoordinateState n) :
    toC (x + y) = toC x + toC y := by
  funext i; simp [toC]

theorem toC_zero {n : ℕ} : toC (0 : QCoordinateState n) = 0 := by
  funext i; simp [toC]

/-- Casting a rational state to `ℂ` commutes with `rationalBetaMul`/`cBetaMul`:
these are literally the same shift-and-subtract formula, just over different
fields. -/
theorem toC_rationalBetaMul (R : ExactPowerBasisRing) (x : QCoordinateState R.rank) :
    toC (rationalBetaMul R x) =
      Foundations.Spectral.cBetaMul (fun i : Fin R.rank => zcoeff R.relation i.1) (toC x) := by
  funext i
  show ((rationalBetaMul R x i : ℚ) : ℂ) = _
  unfold rationalBetaMul Foundations.Spectral.cBetaMul
  rw [ccoeff_toC, ccoeff_toC]
  push_cast
  by_cases hi0 : i.1 = 0 <;> simp [hi0]

theorem qEvalC_add {n : ℕ} (x y : Foundations.Spectral.CCoordinateState n) (γ : ℂ) :
    Foundations.Spectral.qEvalC (x + y) γ = Foundations.Spectral.qEvalC x γ +
      Foundations.Spectral.qEvalC y γ := by
  unfold Foundations.Spectral.qEvalC
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  show (if h : (i:ℕ) < n then (x + y) ⟨i, h⟩ else 0) * γ ^ (i:ℕ) =
    (if h : (i:ℕ) < n then x ⟨i,h⟩ else 0) * γ ^ (i:ℕ) +
      (if h : (i:ℕ) < n then y ⟨i,h⟩ else 0) * γ ^ (i:ℕ)
  simp [i.isLt]; ring

theorem qEvalC_zero {n : ℕ} (γ : ℂ) : Foundations.Spectral.qEvalC (0 : Foundations.Spectral.CCoordinateState n) γ = 0 := by
  unfold Foundations.Spectral.qEvalC Foundations.Spectral.ccoeff
  simp

/-- Complex-valued Horner evaluation of `rationalizeZVector`, as a plain
abbreviation for the composite `qEvalC ∘ toC ∘ rationalizeZVector`. -/
noncomputable def qEvalCZ (R : ExactPowerBasisRing) (γ : ℂ) (x : ZVector) : ℂ :=
  Foundations.Spectral.qEvalC (toC (rationalizeZVector R.rank x)) γ

theorem qEvalCZ_add (R : ExactPowerBasisRing) (γ : ℂ) (x y : ZVector) :
    qEvalCZ R γ (zadd R.rank x y) = qEvalCZ R γ x + qEvalCZ R γ y := by
  unfold qEvalCZ
  rw [← qEvalC_add]
  congr 1
  funext i
  show ((rationalizeZVector R.rank (zadd R.rank x y) i : ℚ) : ℂ) = _
  rw [rationalizeZVector_apply, zcoeff_zadd_of_lt _ _ _ _ i.2]
  show ((zcoeff x i.1 + zcoeff y i.1 : ℤ) : ℂ) = _
  simp [toC, rationalizeZVector]

theorem qEvalCZ_zzero (R : ExactPowerBasisRing) (γ : ℂ) : qEvalCZ R γ (zzero R.rank) = 0 := by
  unfold qEvalCZ
  rw [show toC (rationalizeZVector R.rank (zzero R.rank)) = 0 from by
    funext i; show ((rationalizeZVector R.rank (zzero R.rank) i : ℚ) : ℂ) = 0
    rw [rationalizeZVector_apply, zcoeff_zzero_of_lt _ _ i.2]; simp]
  exact qEvalC_zero γ

theorem qEvalCZ_znormalize (R : ExactPowerBasisRing) (γ : ℂ) (v : ZVector) :
    qEvalCZ R γ (znormalize R.rank v) = qEvalCZ R γ v := by
  unfold qEvalCZ Foundations.Spectral.qEvalC
  apply Finset.sum_congr rfl
  intro i _
  rw [Foundations.Spectral.ccoeff_inRange, Foundations.Spectral.ccoeff_inRange]
  show ((rationalizeZVector R.rank (znormalize R.rank v) i : ℚ) : ℂ) * γ ^ (i:ℕ) =
    ((rationalizeZVector R.rank v i : ℚ) : ℂ) * γ ^ (i:ℕ)
  rw [rationalizeZVector_apply, rationalizeZVector_apply, zcoeff_znormalize_of_lt _ _ _ i.2]

theorem qEvalCZ_wordPowerBasisVector {A : Type*} [Fintype A] [DecidableEq A]
    (R : ExactPowerBasisRing) (γ : ℂ) (weight : A → ZVector) (word : List A) :
    qEvalCZ R γ (wordPowerBasisVector R.rank weight word) =
      (word.map (fun a => qEvalCZ R γ (weight a))).sum := by
  unfold wordPowerBasisVector
  suffices h : ∀ init : ZVector,
      qEvalCZ R γ (word.foldl (fun acc a => zadd R.rank acc (weight a)) init) =
        qEvalCZ R γ init + (word.map (fun a => qEvalCZ R γ (weight a))).sum by
    rw [h, qEvalCZ_zzero, zero_add]
  intro init
  induction word generalizing init with
  | nil => simp
  | cons a w ih =>
      rw [List.foldl_cons, List.map_cons, List.sum_cons, ih, qEvalCZ_add]
      ring

/-- Complex analogue of `Foundations.WordSubstitution.weightedParikh`. -/
def weightedParikhC {A : Type*} [DecidableEq A] [Fintype A]
    (weight : A → ℂ) (w : List A) : ℂ :=
  ∑ a, (Foundations.WordSubstitution.parikh w a : ℂ) * weight a

theorem weightedParikhC_substitution_letter {A : Type*} [DecidableEq A] [Fintype A]
    (σ : Substitution A) (weight : A → ℂ) (b : A) :
    weightedParikhC weight (σ b) =
      ∑ a, (Foundations.WordSubstitution.incidenceMatrix σ a b : ℂ) * weight a := rfl

theorem list_map_sum_eq_weightedParikhC {A : Type*} [DecidableEq A] [Fintype A]
    (f : A → ℂ) (word : List A) :
    (word.map f).sum = weightedParikhC f word := by
  unfold weightedParikhC Foundations.WordSubstitution.parikh
  induction word with
  | nil => simp
  | cons a w ih =>
      rw [List.map_cons, List.sum_cons, ih]
      have hcount : ∀ b : A, ((a :: w).count b : ℂ) = (if b = a then 1 else 0) + (w.count b : ℂ) := by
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

/-- **The eigenvector equation at any root, real or not.** The complex
analogue of `ExactWeightTransportValid.eigen`, needed to track the incidence
recursion at the shrinking (non-`β`) companion roots. -/
theorem ExactWeightTransportValid.eigenC
    {A : Type*} [Fintype A] [DecidableEq A]
    (R : ExactPowerBasisRing) (σ : Substitution A) (weight : A → ZVector)
    (hvalid : ExactWeightTransportValid R σ weight)
    (γ : ℂ) (hn : 0 < R.rank)
    (hroot : γ ^ R.rank = -∑ i : Fin R.rank, (zcoeff R.relation i : ℂ) * γ ^ (i : ℕ))
    (a : A) :
    γ * qEvalCZ R γ (weight a) =
      ∑ b, (Foundations.WordSubstitution.incidenceMatrix σ b a : ℂ) * qEvalCZ R γ (weight b) := by
  have hval := hvalid a
  have hlhs : qEvalCZ R γ (R.betaMul (znormalize R.rank (weight a))) =
      γ * qEvalCZ R γ (weight a) := by
    unfold qEvalCZ
    rw [← rationalBetaMul_rationalizeZVector, toC_rationalBetaMul,
      Foundations.Spectral.qEvalC_cBetaMul hn (fun i => zcoeff R.relation i.1) γ hroot]
    congr 1
    exact qEvalCZ_znormalize R γ (weight a)
  rw [← hlhs, hval, qEvalCZ_wordPowerBasisVector, list_map_sum_eq_weightedParikhC,
    weightedParikhC_substitution_letter]

theorem qEvalCZ_zscale (R : ExactPowerBasisRing) (γ : ℂ) (z : ℤ) (x : ZVector) :
    qEvalCZ R γ (zscale R.rank z x) = (z : ℂ) * qEvalCZ R γ x := by
  unfold qEvalCZ Foundations.Spectral.qEvalC
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Foundations.Spectral.ccoeff_inRange, Foundations.Spectral.ccoeff_inRange]
  simp [toC, rationalizeZVector, zcoeff_zscale_of_lt _ _ _ _ i.2]
  ring_nf

/-- `latticePowerBasisVector`'s fold, evaluated via `qEvalCZ`, collapses to a
plain `Finset.sum` over the whole (finite) alphabet -- `T.nodup`/`T.complete`
identify `T.letters` with `Finset.univ`. -/
theorem qEvalCZ_latticePowerBasisVector
    {A : Type*} [Fintype A] [DecidableEq A]
    (R : ExactPowerBasisRing) (γ : ℂ) (T : AlphabetTable A) (weight : A → ZVector)
    (x : StrandLattice A) :
    qEvalCZ R γ (latticePowerBasisVector R.rank T weight x) =
      ∑ a : A, (x a : ℂ) * qEvalCZ R γ (weight a) := by
  unfold latticePowerBasisVector
  suffices h : ∀ (l : List A), l.Nodup → ∀ init : ZVector,
      qEvalCZ R γ (l.foldl (fun acc a => zadd R.rank acc (zscale R.rank (x a) (weight a))) init) =
        qEvalCZ R γ init + ∑ a ∈ l.toFinset, (x a : ℂ) * qEvalCZ R γ (weight a) by
    rw [h T.letters T.nodup (zzero R.rank), qEvalCZ_zzero, zero_add]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext a; simp [T.complete a]
  intro l
  induction l with
  | nil => intro _ init; simp
  | cons a t ih =>
      intro hnodup init
      rw [List.nodup_cons] at hnodup
      rw [List.foldl_cons, ih hnodup.2, qEvalCZ_add, qEvalCZ_zscale,
        List.toFinset_cons, Finset.sum_insert (by simpa using hnodup.1)]
      ring

/-- **The eigen equation lifted from one letter to a whole `StrandLattice`
address.** One incidence-matrix step scales `qEvalCZ ∘ latticePowerBasisVector`
by `γ`, exactly as `qEvalC_cBetaMul` does for the raw shift recursion --
just derived from `eigenC` applied letter-by-letter and re-summed. -/
theorem qEvalCZ_latticePowerBasisVector_mulVec
    {A : Type*} [Fintype A] [DecidableEq A]
    (R : ExactPowerBasisRing) (σ : Substitution A) (weight : A → ZVector)
    (hvalid : ExactWeightTransportValid R σ weight)
    (γ : ℂ) (hn : 0 < R.rank)
    (hroot : γ ^ R.rank = -∑ i : Fin R.rank, (zcoeff R.relation i : ℂ) * γ ^ (i : ℕ))
    (T : AlphabetTable A) (x : StrandLattice A) :
    qEvalCZ R γ (latticePowerBasisVector R.rank T weight ((incidenceMatrixInt σ).mulVec x)) =
      γ * qEvalCZ R γ (latticePowerBasisVector R.rank T weight x) := by
  rw [qEvalCZ_latticePowerBasisVector, qEvalCZ_latticePowerBasisVector, Finset.mul_sum]
  have hstep : ∀ a : A, ((Matrix.mulVec (incidenceMatrixInt σ) x a : ℤ) : ℂ) =
      ∑ b : A, (incidenceMatrixInt σ a b : ℂ) * (x b : ℂ) := by
    intro a
    unfold Matrix.mulVec dotProduct
    push_cast; ring_nf
  simp_rw [hstep, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  have heig := ExactWeightTransportValid.eigenC R σ weight hvalid γ hn hroot b
  have hswap : (∑ a : A, (incidenceMatrixInt σ a b : ℂ) * qEvalCZ R γ (weight a)) =
      γ * qEvalCZ R γ (weight b) := by
    rw [heig]
    apply Finset.sum_congr rfl
    intro a _
    show (incidenceMatrixInt σ a b : ℂ) * qEvalCZ R γ (weight a) =
      (Foundations.WordSubstitution.incidenceMatrix σ a b : ℂ) * qEvalCZ R γ (weight a)
    simp [incidenceMatrixInt]
  calc (∑ a : A, (incidenceMatrixInt σ a b : ℂ) * (x b:ℂ) * qEvalCZ R γ (weight a)) =
      (x b : ℂ) * ∑ a : A, (incidenceMatrixInt σ a b : ℂ) * qEvalCZ R γ (weight a) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
    _ = (x b : ℂ) * (γ * qEvalCZ R γ (weight b)) := by rw [hswap]
    _ = γ * ((x b : ℂ) * qEvalCZ R γ (weight b)) := by ring

/-! ### The uniform digit bound `D`, obtained for free from a single finite `d`

`pathLatticeAddress`'s per-step digit is `e.powerBasisDigit rank weight =
wordPowerBasisVector rank weight e.pre`, a sum over the whole prefix `e.pre`,
not a single letter -- so the needed bound `D` is not "max over the finite
alphabet" directly. But it doesn't need to be constructed by enumerating
every possible step either: a single finite quantity `d`, the substitution's
own maximum block length, gives `D` for free via one triangle-inequality/
list-length estimate. Both `d` and the per-letter bound below exist purely
because the alphabet is a `Fintype` -- *nothing* here is supplied by the
law; the law only enters afterward, in the contraction factor `‖γ‖ < 1`
this `D` gets multiplied against. -/

/-- A bounded-norm list sum is bounded by its length times the per-entry
bound -- the elementary fact that turns "the substitution has bounded block
length" into "the digit at every step is uniformly bounded", with no
enumeration of steps needed. -/
theorem norm_list_sum_le_length_mul {A : Type*} (l : List A) (f : A → ℂ) (M : ℝ)
    (hM : 0 ≤ M) (hf : ∀ a ∈ l, ‖f a‖ ≤ M) :
    ‖(l.map f).sum‖ ≤ (l.length : ℝ) * M := by
  revert hf
  induction l with
  | nil =>
      intro hf
      simpa using by positivity
  | cons a t ih =>
      intro hf
      rw [List.map_cons, List.sum_cons, List.length_cons]
      calc ‖f a + (t.map f).sum‖ ≤ ‖f a‖ + ‖(t.map f).sum‖ := norm_add_le _ _
        _ ≤ M + (t.length : ℝ) * M :=
              add_le_add (hf a (by simp))
                (ih (fun b hb => hf b (List.mem_cons_of_mem a hb)))
        _ = ((t.length + 1 : ℕ) : ℝ) * M := by push_cast; ring

/-- **`d`: the substitution's own maximum block length**, a plain finite
number existing purely because the alphabet is a `Fintype` -- not a law-level
fact at all. -/
noncomputable def maxBlockLength {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Substitution A) : ℕ :=
  Finset.univ.sup (fun a => (σ a).length)

theorem block_length_le_maxBlockLength {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Substitution A) (a : A) : (σ a).length ≤ maxBlockLength σ :=
  by
    unfold maxBlockLength
    exact Finset.le_sup (s := (Finset.univ : Finset A))
      (f := fun b : A => (σ b).length) (Finset.mem_univ a)

/-- **`maxWeightEval`: the per-letter evaluation bound**, again a plain
finite maximum over the (finite) alphabet, existing for free. -/
noncomputable def maxWeightEval {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (R : ExactPowerBasisRing) (weight : A → ZVector) (γ : ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a => ‖qEvalCZ R γ (weight a)‖)

theorem weightEval_le_maxWeightEval {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (R : ExactPowerBasisRing) (weight : A → ZVector) (γ : ℂ) (a : A) :
    ‖qEvalCZ R γ (weight a)‖ ≤ maxWeightEval R weight γ :=
  by
    change ‖qEvalCZ R γ (weight a)‖ ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun b : A => ‖qEvalCZ R γ (weight b)‖)
    exact Finset.le_sup' (fun b : A => ‖qEvalCZ R γ (weight b)‖)
      (Finset.mem_univ a)

/-- **`D`, for free**: every step's digit evaluation is bounded by `d` times
the per-letter bound -- one estimate, no enumeration of the substitution's
possible prefixes. -/
theorem norm_qEvalCZ_stepDigit_le {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (R : ExactPowerBasisRing) (σ : Substitution A) (weight : A → ZVector) (γ : ℂ)
    (e : PrefixSuffixStep A) (he : e.Valid σ) :
    ‖qEvalCZ R γ (e.powerBasisDigit R.rank weight)‖ ≤
      (maxBlockLength σ : ℝ) * maxWeightEval R weight γ := by
  unfold PrefixSuffixStep.powerBasisDigit
  rw [qEvalCZ_wordPowerBasisVector]
  have hprelen : e.pre.length ≤ maxBlockLength σ := by
    have hval : σ e.parent = e.pre ++ [e.letter] ++ e.suffix := he
    have hlen : (σ e.parent).length = e.pre.length + 1 + e.suffix.length := by
      rw [hval]
      simp [List.length_append, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    have := block_length_le_maxBlockLength σ e.parent
    omega
  have hMnn : 0 ≤ maxWeightEval R weight γ :=
    le_trans (norm_nonneg _) (weightEval_le_maxWeightEval R weight γ (Classical.arbitrary A))
  calc ‖(e.pre.map (fun a => qEvalCZ R γ (weight a))).sum‖ ≤
      (e.pre.length : ℝ) * maxWeightEval R weight γ :=
        norm_list_sum_le_length_mul e.pre _ _ hMnn
          (fun a _ => weightEval_le_maxWeightEval R weight γ a)
    _ ≤ (maxBlockLength σ : ℝ) * maxWeightEval R weight γ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hprelen) hMnn

theorem qEvalCZ_latticePowerBasisVector_digit_eq
    {A : Type*} [Fintype A] [DecidableEq A]
    (R : ExactPowerBasisRing) (T : AlphabetTable A) (weight : A → ZVector)
    (e : PrefixSuffixStep A) (γ : ℂ) :
    qEvalCZ R γ (latticePowerBasisVector R.rank T weight e.digit) =
      qEvalCZ R γ (e.powerBasisDigit R.rank weight) := by
  rw [qEvalCZ_latticePowerBasisVector, PrefixSuffixStep.powerBasisDigit, qEvalCZ_wordPowerBasisVector,
    list_map_sum_eq_weightedParikhC]
  unfold weightedParikhC PrefixSuffixStep.digit wordVector
  apply Finset.sum_congr rfl
  intro a _
  norm_cast

/-! ### Dumont--Thomas boundedness for `ReturnWitness`: block-index bookkeeping

`substitutedCut σ w` is monotone in the cut index purely because taking a
longer prefix and substituting can only ever append more letters -- "the
image of a growing prefix only grows" -- no properties of `σ` beyond it
being a function are needed for monotonicity; `NonErasing` is only needed to
make it strict. -/

theorem substitutedCut_mono {A : Type*} (σ : Substitution A) (w : List A)
    {k k' : ℕ} (h : k ≤ k') : substitutedCut σ w k ≤ substitutedCut σ w k' := by
  unfold substitutedCut substituteWord
  have hsplit : w.take k' = w.take k ++ (w.drop k).take (k' - k) := by
    rw [← List.take_add]; congr 1; omega
  rw [hsplit, List.flatMap_append, List.length_append]
  omega

theorem substitutedCut_strictMono {A : Type*} [DecidableEq A] (σ : Substitution A)
    (hne : NonErasing σ) (w : List A) {k k' : ℕ} (hk : k < k') (hk'w : k' ≤ w.length) :
    substitutedCut σ w k < substitutedCut σ w k' := by
  unfold substitutedCut substituteWord
  have hsplit : w.take k' = w.take k ++ (w.drop k).take (k' - k) := by
    rw [← List.take_add]; congr 1; omega
  have hnonempty : (w.drop k).take (k' - k) ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, List.length_take, List.length_drop]
    omega
  rw [hsplit, List.flatMap_append, List.length_append]
  obtain ⟨b, rest, hb⟩ := List.exists_cons_of_ne_nil hnonempty
  rw [hb, List.flatMap_cons, List.length_append]
  have : 0 < (σ b).length :=
    List.length_pos_iff_ne_nil.mpr (hne.image_ne_nil b)
  omega

theorem substitutedCut_zero {A : Type*} (σ : Substitution A) (w : List A) :
    substitutedCut σ w 0 = 0 := by simp [substitutedCut, substituteWord]

theorem substitutedCut_self {A : Type*} (σ : Substitution A) (w : List A) :
    substitutedCut σ w w.length = (substituteWord σ w).length := by
  unfold substitutedCut; rw [List.take_length]

/-- The block index containing position `pos` in the substituted word: the
largest cut index whose image starts at or before `pos`. -/
noncomputable def blockIndexOf {A : Type*} [DecidableEq A]
    (σ : Substitution A) (w : List A) (pos : ℕ) : ℕ :=
  Nat.findGreatest (fun i => substitutedCut σ w i ≤ pos) w.length

theorem blockIndexOf_le {A : Type*} [DecidableEq A] (σ : Substitution A) (w : List A) (pos : ℕ) :
    blockIndexOf σ w pos ≤ w.length :=
  Nat.findGreatest_le _

theorem substitutedCut_blockIndexOf_le {A : Type*} [DecidableEq A]
    (σ : Substitution A) (w : List A) (pos : ℕ) :
    substitutedCut σ w (blockIndexOf σ w pos) ≤ pos := by
  unfold blockIndexOf
  exact Nat.findGreatest_spec
    (P := fun i => substitutedCut σ w i ≤ pos) (n := w.length)
    (Nat.zero_le w.length) (by
      rw [substitutedCut_zero]
      omega)

theorem pos_lt_substitutedCut_blockIndexOf_succ {A : Type*} [DecidableEq A]
    (σ : Substitution A) (hne : NonErasing σ) (w : List A) (pos : ℕ)
    (hblt : blockIndexOf σ w pos < w.length) :
    pos < substitutedCut σ w (blockIndexOf σ w pos + 1) := by
  by_contra hle
  push_neg at hle
  have hk : blockIndexOf σ w pos < blockIndexOf σ w pos + 1 :=
    Nat.lt_succ_self _
  have hkn : blockIndexOf σ w pos + 1 ≤ w.length := by omega
  have hnot := Nat.findGreatest_is_greatest
    (P := fun i => substitutedCut σ w i ≤ pos) (n := w.length)
    (k := blockIndexOf σ w pos + 1) hk hkn
  exact hnot hle

/-- The evaluation of one segment `[l, l+m)` of a word, via the constructor's
own weight/Horner recursion. -/
noncomputable def segEval {A : Type*} [Fintype A] [DecidableEq A]
    (R : ExactPowerBasisRing) (γ : ℂ) (weight : A → ZVector) (w : List A) (l m : ℕ) : ℂ :=
  qEvalCZ R γ (wordPowerBasisVector R.rank weight ((w.drop l).take m))

theorem qEvalCZ_wordPowerBasisVector_append {A : Type*} [Fintype A] [DecidableEq A]
    (R : ExactPowerBasisRing) (γ : ℂ) (weight : A → ZVector) (u v : List A) :
    qEvalCZ R γ (wordPowerBasisVector R.rank weight (u ++ v)) =
      qEvalCZ R γ (wordPowerBasisVector R.rank weight u) +
        qEvalCZ R γ (wordPowerBasisVector R.rank weight v) := by
  rw [qEvalCZ_wordPowerBasisVector, qEvalCZ_wordPowerBasisVector, qEvalCZ_wordPowerBasisVector,
    List.map_append, List.sum_append]

theorem segEval_split {A : Type*} [Fintype A] [DecidableEq A]
    (R : ExactPowerBasisRing) (γ : ℂ) (weight : A → ZVector) (w : List A)
    (l m m0 : ℕ) (hm0 : m0 ≤ m) :
    segEval R γ weight w l m = segEval R γ weight w l m0 + segEval R γ weight w (l + m0) (m - m0) := by
  unfold segEval
  have hsplit : (w.drop l).take m = (w.drop l).take m0 ++ (w.drop (l + m0)).take (m - m0) := by
    rw [← List.drop_drop, ← List.take_add]
    congr 1
    omega
  rw [hsplit, qEvalCZ_wordPowerBasisVector_append]

/-- A segment entirely inside one substitution image (`(w.drop l).take m` for
`l+m ≤ (σ b).length`) is bounded by the ordinary digit bound. -/
theorem norm_segEval_singleBlock_le {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (R : ExactPowerBasisRing) (σ : Substitution A) (weight : A → ZVector) (γ : ℂ)
    (b : A) (l m : ℕ) (hlm : l + m ≤ (σ b).length) :
    ‖segEval R γ weight (σ b) l m‖ ≤ (maxBlockLength σ : ℝ) * maxWeightEval R weight γ := by
  unfold segEval
  rw [qEvalCZ_wordPowerBasisVector]
  have hMnn : 0 ≤ maxWeightEval R weight γ :=
    le_trans (norm_nonneg _) (weightEval_le_maxWeightEval R weight γ (Classical.arbitrary A))
  have hseglen : (((σ b).drop l).take m).length ≤ maxBlockLength σ := by
    rw [List.length_take, List.length_drop]
    exact le_trans (by omega) (block_length_le_maxBlockLength σ b)
  calc ‖(((σ b).drop l).take m).map (fun a => qEvalCZ R γ (weight a)) |>.sum‖ ≤
      ((((σ b).drop l).take m).length : ℝ) * maxWeightEval R weight γ :=
        norm_list_sum_le_length_mul _ _ _ hMnn (fun a _ => weightEval_le_maxWeightEval R weight γ a)
    _ ≤ (maxBlockLength σ : ℝ) * maxWeightEval R weight γ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hseglen) hMnn

theorem qEvalCZ_wordPowerBasisVector_cons {A : Type*} [Fintype A] [DecidableEq A]
    (R : ExactPowerBasisRing) (γ : ℂ) (weight : A → ZVector) (a : A) (t : List A) :
    qEvalCZ R γ (wordPowerBasisVector R.rank weight (a :: t)) =
      qEvalCZ R γ (weight a) + qEvalCZ R γ (wordPowerBasisVector R.rank weight t) := by
  rw [qEvalCZ_wordPowerBasisVector, qEvalCZ_wordPowerBasisVector, List.map_cons, List.sum_cons]

/-- **The eigen equation lifted from one letter to a whole word.** Substituting
an *entire word* and evaluating scales by `γ` exactly as substituting one
letter does -- the induction is immediate from `eigenC` per letter plus
`wordPowerBasisVector`'s additivity over `::`. -/
theorem qEvalCZ_wordPowerBasisVector_substituteWord
    {A : Type*} [Fintype A] [DecidableEq A]
    (R : ExactPowerBasisRing) (σ : Substitution A) (weight : A → ZVector)
    (hvalid : ExactWeightTransportValid R σ weight)
    (γ : ℂ) (hn : 0 < R.rank)
    (hroot : γ ^ R.rank = -∑ i : Fin R.rank, (zcoeff R.relation i : ℂ) * γ ^ (i : ℕ))
    (u : List A) :
    qEvalCZ R γ (wordPowerBasisVector R.rank weight (substituteWord σ u)) =
      γ * qEvalCZ R γ (wordPowerBasisVector R.rank weight u) := by
  induction u with
  | nil =>
      show qEvalCZ R γ (wordPowerBasisVector R.rank weight []) = γ * qEvalCZ R γ (wordPowerBasisVector R.rank weight [])
      simp [wordPowerBasisVector, qEvalCZ_zzero]
  | cons a t ih =>
      rw [show substituteWord σ (a :: t) = σ a ++ substituteWord σ t from rfl,
        qEvalCZ_wordPowerBasisVector_append, qEvalCZ_wordPowerBasisVector_cons]
      have hlink : qEvalCZ R γ (wordPowerBasisVector R.rank weight (σ a)) = γ * qEvalCZ R γ (weight a) := by
        rw [qEvalCZ_wordPowerBasisVector, list_map_sum_eq_weightedParikhC,
          weightedParikhC_substitution_letter]
        exact (ExactWeightTransportValid.eigenC R σ weight hvalid γ hn hroot a).symm
      rw [hlink, ih]
      ring

/-- **A full block-aligned segment of the depth-`d` word scales by `γ`
under substitution** -- the algebraic core of the Dumont--Thomas
decomposition: the cut-aligned image of a whole segment is literally the
substituted segment, so `qEvalCZ_wordPowerBasisVector_substituteWord` applies
directly. -/
theorem segEval_substituteWord_scaling
    {A : Type*} [Fintype A] [DecidableEq A]
    (R : ExactPowerBasisRing) (σ : Substitution A) (weight : A → ZVector)
    (hvalid : ExactWeightTransportValid R σ weight)
    (γ : ℂ) (hn : 0 < R.rank)
    (hroot : γ ^ R.rank = -∑ i : Fin R.rank, (zcoeff R.relation i : ℂ) * γ ^ (i : ℕ))
    (w' : List A) (l m : ℕ) :
    segEval R γ weight (substituteWord σ w') (substitutedCut σ w' l)
        (substitutedCut σ w' (l + m) - substitutedCut σ w' l) =
      γ * segEval R γ weight w' l m := by
  unfold segEval
  have hseg : ((substituteWord σ w').drop (substitutedCut σ w' l)).take
      (substitutedCut σ w' (l + m) - substitutedCut σ w' l) =
      substituteWord σ ((w'.drop l).take m) := by
    unfold substitutedCut
    have hsw : substituteWord σ (w'.take (l + m)) =
        substituteWord σ (w'.take l) ++ substituteWord σ ((w'.drop l).take m) := by
      rw [List.take_add, Foundations.Substitutions.substituteWord_append]
    have hsw2 : substituteWord σ w' =
        substituteWord σ (w'.take l) ++ substituteWord σ (w'.drop l) := by
      conv_lhs => rw [← List.take_append_drop l w']
      rw [Foundations.Substitutions.substituteWord_append]
    rw [hsw2, List.drop_left, hsw, List.length_append, Nat.add_sub_cancel_left]
    set X := (w'.drop l).take m with hXdef
    set Y := (w'.drop l).drop m with hYdef
    have hxy : w'.drop l = X ++ Y := (List.take_append_drop m _).symm
    rw [hxy, Foundations.Substitutions.substituteWord_append, List.take_left' rfl]
  rw [hseg, qEvalCZ_wordPowerBasisVector_substituteWord R σ weight hvalid γ hn hroot]

/-- A segment lying entirely within one block's image (`w'.get i`'s
substituted image, inside the depth-`d+1` word) is literally a segment of
that one image directly -- the partial-block piece the boundary-case bound
needs. -/
theorem segEval_extract_singleBlock
    {A : Type*} [Fintype A] [DecidableEq A]
    (R : ExactPowerBasisRing) (γ : ℂ) (weight : A → ZVector) (σ : Substitution A)
    (w' : List A) (i : ℕ) (hi : i < w'.length) (l' m : ℕ)
    (hlm : l' + m ≤ (σ (w'.get ⟨i, hi⟩)).length) :
    segEval R γ weight (substituteWord σ w') (substitutedCut σ w' i + l') m =
      segEval R γ weight (σ (w'.get ⟨i, hi⟩)) l' m := by
  unfold segEval
  rw [← List.drop_drop]
  have hdrop : (substituteWord σ w').drop (substitutedCut σ w' i) =
      σ (w'.get ⟨i, hi⟩) ++ substituteWord σ (w'.drop (i + 1)) := by
    have h1 : w'.take (i + 1) = w'.take i ++ [w'.get ⟨i, hi⟩] := by
      rw [List.take_add_one, List.get_eq_getElem, List.getElem?_eq_getElem hi]; simp
    have h2 : w' = w'.take (i + 1) ++ w'.drop (i + 1) := (List.take_append_drop (i + 1) w').symm
    have h3 : substituteWord σ w' = substituteWord σ (w'.take i) ++ σ (w'.get ⟨i, hi⟩) ++
        substituteWord σ (w'.drop (i + 1)) := by
      conv_lhs => rw [h2, h1]
      rw [Foundations.Substitutions.substituteWord_append,
        Foundations.Substitutions.substituteWord_append,
        Foundations.WordSubstitution.substituteWord_singleton]
    show (substituteWord σ w').drop (substituteWord σ (w'.take i)).length = _
    rw [h3, List.append_assoc, List.drop_left]
  rw [hdrop]
  have hdropIndex : l' ≤ (σ (w'.get ⟨i, hi⟩)).length := by omega
  have htakeIndex : m ≤ ((σ (w'.get ⟨i, hi⟩)).drop l').length := by
    simp only [List.length_drop]
    omega
  rw [List.drop_append_of_le_length hdropIndex,
    List.take_append_of_le_length htakeIndex]

theorem substitutedCut_block_length {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Substitution A) (w' : List A) (i : ℕ) (hi : i < w'.length) :
    substitutedCut σ w' (i + 1) - substitutedCut σ w' i = (σ (w'.get ⟨i, hi⟩)).length := by
  have h1 : w'.take (i + 1) = w'.take i ++ [w'.get ⟨i, hi⟩] := by
    rw [List.take_add_one, List.get_eq_getElem, List.getElem?_eq_getElem hi]; simp
  unfold substitutedCut
  rw [h1, Foundations.Substitutions.substituteWord_append,
    Foundations.WordSubstitution.substituteWord_singleton, List.length_append]
  omega

/-- **The Dumont--Thomas boundedness theorem for `ReturnWitness`-style
segments, over any depth.** Every segment of any iterate of the substitution,
evaluated at a shrinking companion root, is bounded uniformly -- independent
of depth, position, or length. This is the actual mechanism that makes
`returnLattice`'s beta-localized elements finite: the block decomposition
contracts by `γ` at each recursion level, and the two boundary pieces are
bounded for free by `maxBlockLength`/`maxWeightEval`. -/
theorem norm_segEval_le
    {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (R : ExactPowerBasisRing) (σ : Substitution A) (weight : A → ZVector)
    (hvalid : ExactWeightTransportValid R σ weight) (hne : NonErasing σ)
    (γ : ℂ) (hn : 0 < R.rank)
    (hroot : γ ^ R.rank = -∑ i : Fin R.rank, (zcoeff R.relation i : ℂ) * γ ^ (i : ℕ))
    (hγ : ‖γ‖ < 1) :
    ∀ depth root l m, l + m ≤ (substituteIterate σ depth root).length →
      ‖segEval R γ weight (substituteIterate σ depth root) l m‖ ≤
        2 * (maxBlockLength σ : ℝ) * maxWeightEval R weight γ / (1 - ‖γ‖) := by
  have hone : (0:ℝ) < 1 - ‖γ‖ := by linarith
  have hMnn : 0 ≤ maxWeightEval R weight γ :=
    le_trans (norm_nonneg _) (weightEval_le_maxWeightEval R weight γ (Classical.arbitrary A))
  have hDnn : (0:ℝ) ≤ (maxBlockLength σ : ℝ) * maxWeightEval R weight γ := by positivity
  set D : ℝ := (maxBlockLength σ : ℝ) * maxWeightEval R weight γ with hDdef
  set K : ℝ := 2 * D / (1 - ‖γ‖) with hKdef
  have hKtarget :
      2 * (maxBlockLength σ : ℝ) * maxWeightEval R weight γ / (1 - ‖γ‖) = K := by
    calc
      2 * (maxBlockLength σ : ℝ) * maxWeightEval R weight γ / (1 - ‖γ‖) =
          2 * D / (1 - ‖γ‖) := by rw [hDdef]; ring
      _ = K := hKdef.symm
  have hKfix : K = 2 * D + ‖γ‖ * K := by
    rw [hKdef]; field_simp; ring
  have hKnn_global : 0 ≤ K := by
    rw [hKdef]
    positivity
  have hDK_global : D ≤ K := by
    calc
      D ≤ 2 * D + ‖γ‖ * K := by
        nlinarith [hDnn, mul_nonneg (norm_nonneg γ) hKnn_global]
      _ = K := hKfix.symm
  intro depth
  induction depth with
  | zero =>
      intro root l m hlm
      rw [hKtarget]
      simp only [substituteIterate_zero, List.length_cons, List.length_nil] at hlm
      have hl : l ≤ 1 := by omega
      have hm : m ≤ 1 := by omega
      have hrootlen : 1 ≤ (σ root).length := by
        exact List.length_pos_iff_ne_nil.mpr (hne.image_ne_nil root)
      have hmax1 : 1 ≤ maxBlockLength σ :=
        le_trans hrootlen (block_length_le_maxBlockLength σ root)
      have hmax1R : (1 : ℝ) ≤ maxBlockLength σ := by exact_mod_cast hmax1
      have hrootbound : ‖qEvalCZ R γ (weight root)‖ ≤ D := by
        rw [hDdef]
        have hw := weightEval_le_maxWeightEval R weight γ root
        exact hw.trans (by
          simpa using (mul_le_mul_of_nonneg_right hmax1R hMnn))
      interval_cases l <;> interval_cases m <;>
        simp [segEval, wordPowerBasisVector, qEvalCZ_zzero, qEvalCZ_znormalize] <;>
        nlinarith [hrootbound, hDK_global, hMnn, hDnn, hone]
  | succ d ih =>
      intro root l m hlm
      rw [hKtarget]
      set w' := substituteIterate σ d root with hw'def
      have hwd : substituteIterate σ (d+1) root = substituteWord σ w' := rfl
      rw [hwd] at hlm ⊢
      set i := blockIndexOf σ w' l with hidef
      set j := blockIndexOf σ w' (l + m) with hjdef
      have hi_le : i ≤ w'.length := blockIndexOf_le σ w' l
      have hj_le : j ≤ w'.length := blockIndexOf_le σ w' (l + m)
      have hcuti_le : substitutedCut σ w' i ≤ l := substitutedCut_blockIndexOf_le σ w' l
      have hcutj_le : substitutedCut σ w' j ≤ l + m := substitutedCut_blockIndexOf_le σ w' (l + m)
      have hij : i ≤ j := Nat.le_findGreatest hi_le (by omega)
      rcases eq_or_lt_of_le hij with hijeq | hijlt
      · -- same block (or the trailing edge case)
        by_cases hiw' : i < w'.length
        · have hlt1 := pos_lt_substitutedCut_blockIndexOf_succ σ hne w' l hiw'
          have hiw'j : j < w'.length := hijeq ▸ hiw'
          have hlt2raw := pos_lt_substitutedCut_blockIndexOf_succ σ hne w' (l + m) hiw'j
          change l + m < substitutedCut σ w' (j + 1) at hlt2raw
          have hlt2 : l + m < substitutedCut σ w' (i + 1) := by
            simpa [hijeq] using hlt2raw
          have hblk := substitutedCut_block_length σ w' i hiw'
          set l' := l - substitutedCut σ w' i with hl'def
          have heq : substitutedCut σ w' i + l' = l := by omega
          have hbound : l' + m ≤ (σ (w'.get ⟨i, hiw'⟩)).length := by omega
          rw [← heq, segEval_extract_singleBlock R γ weight σ w' i hiw' l' m hbound]
          calc ‖segEval R γ weight (σ (w'.get ⟨i, hiw'⟩)) l' m‖ ≤ D :=
                norm_segEval_singleBlock_le R σ weight γ (w'.get ⟨i, hiw'⟩) l' m hbound
            _ ≤ K := hDK_global
        · have hiw'2 : i = w'.length := by omega
          have hself : substitutedCut σ w' w'.length = (substituteWord σ w').length :=
            substitutedCut_self σ w'
          rw [hiw'2] at hcuti_le
          rw [hself] at hcuti_le
          have hl_eq : l = (substituteWord σ w').length := by
            omega
          have : l = (substituteWord σ w').length := hl_eq
          have hm0 : m = 0 := by omega
          rw [hm0]
          show ‖qEvalCZ R γ (wordPowerBasisVector R.rank weight (((substituteWord σ w').drop l).take 0))‖ ≤ K
          simp [wordPowerBasisVector, qEvalCZ_zzero]
          positivity
      · -- i < j: boundary + middle + boundary
        have hiw' : i < w'.length := by omega
        have hlt1 := pos_lt_substitutedCut_blockIndexOf_succ σ hne w' l hiw'
        have hcuti1_le : substitutedCut σ w' (i+1) ≤ substitutedCut σ w' j :=
          substitutedCut_mono σ w' (by omega)
        have hm0len : substitutedCut σ w' (i+1) - l ≤ m := by omega
        have hcuti1_lm : substitutedCut σ w' (i+1) ≤ l + m :=
          le_trans hcuti1_le hcutj_le
        rw [segEval_split R γ weight (substituteWord σ w') l m
          (substitutedCut σ w' (i+1) - l) hm0len]
        have hm1len : substitutedCut σ w' j - substitutedCut σ w' (i+1) ≤
            m - (substitutedCut σ w' (i+1) - l) := by
          have hlt1' : l < substitutedCut σ w' (i+1) := by
            simpa [i] using hlt1
          have hxl : l ≤ substitutedCut σ w' (i+1) := hlt1'.le
          have hxm : substitutedCut σ w' (i+1) - l ≤ m := by
            apply Nat.sub_le_iff_le_add.mpr
            simpa [Nat.add_comm] using hcuti1_lm
          apply Nat.le_sub_iff_add_le hxm |>.mpr
          rw [Nat.sub_add_sub_cancel hcuti1_le hxl]
          apply Nat.sub_le_iff_le_add.mpr
          simpa [Nat.add_comm] using hcutj_le
        rw [segEval_split R γ weight (substituteWord σ w') (l + (substitutedCut σ w' (i+1) - l))
          (m - (substitutedCut σ w' (i+1) - l)) (substitutedCut σ w' j - substitutedCut σ w' (i+1))
          hm1len]
        have heqmid1 : l + (substitutedCut σ w' (i+1) - l) = substitutedCut σ w' (i+1) :=
          Nat.add_sub_of_le (by
            have hlt1' : l < substitutedCut σ w' (i+1) := by simpa [i] using hlt1
            exact hlt1'.le)
        rw [heqmid1]
        have heqmid2 : substitutedCut σ w' (i+1) +
            (substitutedCut σ w' j - substitutedCut σ w' (i+1)) = substitutedCut σ w' j :=
          Nat.add_sub_of_le hcuti1_le
        have heqlen3 : m - (substitutedCut σ w' (i+1) - l) -
            (substitutedCut σ w' j - substitutedCut σ w' (i+1)) = l + m - substitutedCut σ w' j := by
          have hxl : l ≤ substitutedCut σ w' (i+1) := by omega
          rw [Nat.sub_sub, add_comm (substitutedCut σ w' (i+1) - l)
              (substitutedCut σ w' j - substitutedCut σ w' (i+1)),
            Nat.sub_add_sub_cancel hcuti1_le hxl]
          omega
        rw [heqmid2, heqlen3]
        -- piece 1: partial suffix of block i
        set l' := l - substitutedCut σ w' i with hl'def
        have heq1 : substitutedCut σ w' i + l' = l := by omega
        have hblk1 := substitutedCut_block_length σ w' i hiw'
        have hbound1 : l' + (substitutedCut σ w' (i+1) - l) ≤ (σ (w'.get ⟨i, hiw'⟩)).length := by
          have hlen : l' + (substitutedCut σ w' (i+1) - l) =
              substitutedCut σ w' (i+1) - substitutedCut σ w' i := by omega
          rw [hlen, hblk1]
        have hpiece1 : segEval R γ weight (substituteWord σ w') l (substitutedCut σ w' (i+1) - l) =
            segEval R γ weight (σ (w'.get ⟨i, hiw'⟩)) l' (substitutedCut σ w' (i+1) - l) := by
          simpa only [heq1] using
            (segEval_extract_singleBlock R γ weight σ w' i hiw' l'
              (substitutedCut σ w' (i+1) - l) hbound1)
        rw [hpiece1]
        -- piece 3: partial prefix of block j (or trailing edge)
        by_cases hjw' : j < w'.length
        · have hlt3 := pos_lt_substitutedCut_blockIndexOf_succ σ hne w' (l+m) hjw'
          have hbound3 : (l + m - substitutedCut σ w' j) ≤ (σ (w'.get ⟨j, hjw'⟩)).length := by
            have hblk3 := substitutedCut_block_length σ w' j hjw'
            have hlt3' : l + m < substitutedCut σ w' (j + 1) := by
              simpa [j] using hlt3
            omega
          have hpiece3 : segEval R γ weight (substituteWord σ w') (substitutedCut σ w' j)
              (l + m - substitutedCut σ w' j) =
              segEval R γ weight (σ (w'.get ⟨j, hjw'⟩)) 0 (l + m - substitutedCut σ w' j) := by
            have heq3 : substitutedCut σ w' j + 0 = substitutedCut σ w' j := by omega
            simpa only [heq3] using
              (segEval_extract_singleBlock R γ weight σ w' j hjw' 0
                (l + m - substitutedCut σ w' j) (by omega))
          rw [hpiece3]
          have hp1 : ‖segEval R γ weight (σ (w'.get ⟨i, hiw'⟩)) l' (substitutedCut σ w' (i+1) - l)‖ ≤ D :=
            norm_segEval_singleBlock_le R σ weight γ (w'.get ⟨i, hiw'⟩) l'
              (substitutedCut σ w' (i+1) - l) hbound1
          have hp3 : ‖segEval R γ weight (σ (w'.get ⟨j, hjw'⟩)) 0 (l + m - substitutedCut σ w' j)‖ ≤ D :=
            norm_segEval_singleBlock_le R σ weight γ (w'.get ⟨j, hjw'⟩) 0
              (l + m - substitutedCut σ w' j) (by omega)
          have hmidlen : i + 1 + (j - (i+1)) = j := by omega
          have hmid : segEval R γ weight (substituteWord σ w') (substitutedCut σ w' (i+1))
              (substitutedCut σ w' j - substitutedCut σ w' (i+1)) =
              γ * segEval R γ weight w' (i+1) (j - (i+1)) := by
            have := segEval_substituteWord_scaling R σ weight hvalid γ hn hroot w' (i+1) (j-(i+1))
            rwa [hmidlen] at this
          rw [hmid]
          have hp2 : ‖γ * segEval R γ weight w' (i+1) (j-(i+1))‖ ≤ ‖γ‖ * K := by
            rw [norm_mul]
            have hmidbound : (i + 1) + (j - (i + 1)) ≤ w'.length := by omega
            have hih : ‖segEval R γ weight w' (i+1) (j-(i+1))‖ ≤ K := by
              rw [← hKtarget]
              simpa [w'] using
                (ih root (i+1) (j-(i+1)) (by simpa [w'] using hmidbound))
            exact mul_le_mul_of_nonneg_left hih
              (norm_nonneg γ)
          calc ‖segEval R γ weight (σ (w'.get ⟨i, hiw'⟩)) l' (substitutedCut σ w' (i+1) - l) +
              (γ * segEval R γ weight w' (i+1) (j-(i+1)) +
                segEval R γ weight (σ (w'.get ⟨j, hjw'⟩)) 0 (l + m - substitutedCut σ w' j))‖
              ≤ ‖segEval R γ weight (σ (w'.get ⟨i, hiw'⟩)) l' (substitutedCut σ w' (i+1) - l)‖ +
                ‖γ * segEval R γ weight w' (i+1) (j-(i+1)) +
                  segEval R γ weight (σ (w'.get ⟨j, hjw'⟩)) 0 (l + m - substitutedCut σ w' j)‖ :=
                norm_add_le _ _
            _ ≤ ‖segEval R γ weight (σ (w'.get ⟨i, hiw'⟩)) l' (substitutedCut σ w' (i+1) - l)‖ +
                (‖γ * segEval R γ weight w' (i+1) (j-(i+1))‖ + D) :=
                by
                  have hbc0 :
                      ‖γ * segEval R γ weight w' (i+1) (j-(i+1)) +
                        segEval R γ weight (σ (w'.get ⟨j, hjw'⟩)) 0
                          (l + m - substitutedCut σ w' j)‖ ≤
                        ‖γ * segEval R γ weight w' (i+1) (j-(i+1))‖ +
                          ‖segEval R γ weight (σ (w'.get ⟨j, hjw'⟩)) 0
                            (l + m - substitutedCut σ w' j)‖ :=
                    norm_add_le _ _
                  have hbc :
                      ‖γ * segEval R γ weight w' (i+1) (j-(i+1)) +
                        segEval R γ weight (σ (w'.get ⟨j, hjw'⟩)) 0
                          (l + m - substitutedCut σ w' j)‖ ≤
                        ‖γ * segEval R γ weight w' (i+1) (j-(i+1))‖ + D :=
                    hbc0.trans (by
                      simpa [add_comm] using
                        (add_le_add_left hp3
                          ‖γ * segEval R γ weight w' (i+1) (j-(i+1))‖))
                  simpa [add_assoc, add_comm, add_left_comm] using
                    (add_le_add_left hbc
                      ‖segEval R γ weight (σ (w'.get ⟨i, hiw'⟩)) l'
                        (substitutedCut σ w' (i+1) - l)‖)
            _ ≤ (‖segEval R γ weight (σ (w'.get ⟨i, hiw'⟩)) l' (substitutedCut σ w' (i+1) - l)‖ +
                  ‖γ * segEval R γ weight w' (i+1) (j-(i+1))‖) + D := by
              simpa [add_assoc]
            _ ≤ (D + ‖γ‖ * K) + D := add_le_add (add_le_add hp1 hp2) (le_refl D)
            _ = K := by
              calc
                (D + ‖γ‖ * K) + D = 2 * D + ‖γ‖ * K := by ring
                _ = K := hKfix.symm
        · have hjw'2 : j = w'.length := by omega
          have hjend : substitutedCut σ w' j = (substituteWord σ w').length := by
            rw [hjw'2]; exact substitutedCut_self σ w'
          have hlmend : l + m = (substituteWord σ w').length := by omega
          have hpiece3zero : l + m - substitutedCut σ w' j = 0 := by omega
          rw [hpiece3zero]
          have hzero3 : segEval R γ weight (substituteWord σ w') (substitutedCut σ w' j) 0 = 0 := by
            unfold segEval
            simp [wordPowerBasisVector, qEvalCZ_zzero]
          rw [hzero3, add_zero]
          have hp1 : ‖segEval R γ weight (σ (w'.get ⟨i, hiw'⟩)) l' (substitutedCut σ w' (i+1) - l)‖ ≤ D :=
            norm_segEval_singleBlock_le R σ weight γ (w'.get ⟨i, hiw'⟩) l'
              (substitutedCut σ w' (i+1) - l) hbound1
          have hmidlen : i + 1 + (j - (i+1)) = j := by omega
          have hmid : segEval R γ weight (substituteWord σ w') (substitutedCut σ w' (i+1))
              (substitutedCut σ w' j - substitutedCut σ w' (i+1)) =
              γ * segEval R γ weight w' (i+1) (j - (i+1)) := by
            have := segEval_substituteWord_scaling R σ weight hvalid γ hn hroot w' (i+1) (j-(i+1))
            rwa [hmidlen] at this
          have hp2 : ‖γ * segEval R γ weight w' (i+1) (j-(i+1))‖ ≤ ‖γ‖ * K := by
            rw [norm_mul]
            have hmidbound : (i + 1) + (j - (i + 1)) ≤ w'.length := by omega
            have hih : ‖segEval R γ weight w' (i+1) (j-(i+1))‖ ≤ K := by
              rw [← hKtarget]
              simpa [w'] using
                (ih root (i+1) (j-(i+1)) (by simpa [w'] using hmidbound))
            exact mul_le_mul_of_nonneg_left hih (norm_nonneg γ)
          rw [hmid]
          calc ‖segEval R γ weight (σ (w'.get ⟨i, hiw'⟩)) l' (substitutedCut σ w' (i+1) - l) +
              γ * segEval R γ weight w' (i+1) (j-(i+1))‖
              ≤ ‖segEval R γ weight (σ (w'.get ⟨i, hiw'⟩)) l'
                    (substitutedCut σ w' (i+1) - l)‖ +
                  ‖γ * segEval R γ weight w' (i+1) (j-(i+1))‖ := norm_add_le _ _
            _ ≤ D + ‖γ‖ * K := add_le_add hp1 hp2
            _ ≤ K := by rw [hKfix]; nlinarith [hDnn]


theorem norm_infix_word_eval_le
    {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (R : ExactPowerBasisRing) (σ : Substitution A) (weight : A → ZVector)
    (hvalid : ExactWeightTransportValid R σ weight) (hne : NonErasing σ)
    (γ : ℂ) (hn : 0 < R.rank)
    (hroot : γ ^ R.rank = -∑ i : Fin R.rank, (zcoeff R.relation i : ℂ) * γ ^ i.val)
    (hγ : ‖γ‖ < 1) (w : List A)
    (hw : ∃ depth root, w.IsInfix (substituteIterate σ depth root)) :
    ‖qEvalCZ R γ (wordPowerBasisVector R.rank weight w)‖ ≤
      2 * (maxBlockLength σ : ℝ) * maxWeightEval R weight γ / (1 - ‖γ‖) := by
  obtain ⟨d,b,u,v,he⟩ := hw
  have hlen : u.length+w.length ≤ (substituteIterate σ d b).length := by
    rw [← he]
    simp only [List.length_append]
    omega
  have hs := norm_segEval_le R σ weight hvalid hne γ hn hroot hγ d b u.length w.length hlen
  rw [← he] at hs
  simpa [segEval,List.append_assoc,List.drop_append,List.take_append] using hs

end Foundations.Substitutions.Geometry.LegalWordBounds
