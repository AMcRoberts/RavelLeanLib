import Foundations.FiniteAdelicCarrier.GeometricCharacterIdentity
import Foundations.FiniteAdelicCarrier.ReturnCarrier

/-!
# The paired return carrier: two full-lattice histories over the exact return carrier

The exact return carrier (`ReturnCarrier.lean`) stores a phase, a contact and one power-basis defect; its edge
labels are already Perron (power-basis) coordinates, so coupling between the Perron factor and the other factors of
`χ_M` is invisible there. The paired carrier keeps, through every transition,

* the phase and the contact (the finite base),
* the two indexed histories `leftHist, rightHist ∈ ℤⁿ` (full Parikh lattice, any `n`, `M` any integer matrix, so
  nonunits are included), advanced by `H ↦ M H + prefix`,
* their cocycles (`coc`) along edge words, together with the defect and return cocycles.

`toExact_advance` / `toExact_run`: for an integer `Φ : ℤⁿ → ℤ^{rank}` with `Φ M = C_R Φ` (`C_R` the companion
matrix of the power basis, `betaMul_ofFn`), projecting the paired state gives exactly the existing
`exactReturnCarrierAdvance` / `exactReturnCarrierRun`. The existing carrier is the Perron image of the paired one.

**Windowed sum** (`wsum`): over carrier paths (the overlap coupling of the two words lives in the base), the
character of the defect cocycle. `wsum_succ'`: transfer rule, the step at depth `m` twisted by `e((Mᵀ)ᵐκ · δ_e)`.
`paths_length_lower`: with a `β`-harmonic weight (the overlap length, `sum_olen_childAt`) the main term is at least
`βᵐ w / max w` (the paired main term is `βᵐ`, not `β^{2m}`).

**Fixed modulus** (`window_projection`, `window_term`, `window_cancellation`, `window_residual_lower`): a detector
`Ξ D + ξ(base)` that stays in `(−N, N)` along the carrier allows one modulus `N` for every level; each character
term is a seed phase times a windowed sum at `Ξᵀk/N`; if no path end is detected, the nontrivial characters sum to
exactly minus the number of carrier paths, so their modulus is `≥ βᵐ w / max w`.

**Splitting** (`perron_fibre_determines`, `glue`, `GP`, `integralSplit_iff_independent`, `class_of_perron`,
`class_of_passenger`, `coincidence_class`, `class_advance`, `split_character`): the moves depend on the base only and
the Perron fibre after any word depends only on the Perron fibre before it, so the retained passenger coordinates
never change a coincidence outcome move by move. The only coordinate shared by the two factors is the class in
`GP = ℤⁿ/(L_P + L_rest)`; it is a function of the Perron fibre and of the passenger, moves act on it affinely, and a
coincidence has class `0`. Integral Perron splitting (`GP = 0`) ⇔ the Perron and passenger coordinates of a history
are independently assignable ⇔ (with `L_P ∩ L_rest = 0`) every history character factors as (Perron-fibre part) ×
(passenger part).
-/

namespace Foundations.FiniteAdelicCarrier.Paired

open Matrix Foundations.FiniteAdelicCarrier.Fourier

variable {n : ℕ} {Phase Contact : Type*}

/-- An edge of the paired carrier: the base transition with the full-lattice prefixes of the two sheets and the
return label. -/
structure PairedEdge (n : ℕ) (Phase Contact : Type*) where
  sourcePhase : Phase
  sourceContact : Contact
  targetPhase : Phase
  targetContact : Contact
  leftParikh : Fin n → ℤ
  rightParikh : Fin n → ℤ
  returnParikh : Fin n → ℤ

/-- A paired state: the finite base and the two indexed histories. -/
structure PairedState (n : ℕ) (Phase Contact : Type*) where
  phase : Phase
  contact : Contact
  leftHist : Fin n → ℤ
  rightHist : Fin n → ℤ

/-- The defect digit (same orientation as `ExactReturnCarrierEdge.defectDigit`). -/
def PairedEdge.digit (e : PairedEdge n Phase Contact) : Fin n → ℤ := e.leftParikh - e.rightParikh

/-- The defect: difference of the two histories. -/
def PairedState.defect (s : PairedState n Phase Contact) : Fin n → ℤ := s.leftHist - s.rightHist

def PairedEdge.src (e : PairedEdge n Phase Contact) : Phase × Contact := (e.sourcePhase, e.sourceContact)

def PairedEdge.tgt (e : PairedEdge n Phase Contact) : Phase × Contact := (e.targetPhase, e.targetContact)

def PairedState.base (s : PairedState n Phase Contact) : Phase × Contact := (s.phase, s.contact)

variable (M : Matrix (Fin n) (Fin n) ℤ)

/-- One transition: both histories advance by the same incidence action. -/
def advance (e : PairedEdge n Phase Contact) (s : PairedState n Phase Contact) : PairedState n Phase Contact where
  phase := e.targetPhase
  contact := e.targetContact
  leftHist := M *ᵥ s.leftHist + e.leftParikh
  rightHist := M *ᵥ s.rightHist + e.rightParikh

theorem defect_advance (e : PairedEdge n Phase Contact) (s : PairedState n Phase Contact) :
    (advance M e s).defect = M *ᵥ s.defect + e.digit := by
  simp only [PairedState.defect, advance, PairedEdge.digit, mulVec_sub]
  abel

/-- Run an edge word. -/
def run : List (PairedEdge n Phase Contact) → PairedState n Phase Contact → PairedState n Phase Contact
  | [], s => s
  | e :: es, s => run es (advance M e s)

/-- The affine cocycle of a label along an edge word: `Σ_t A^{m−1−t} f(e_t)` (any rank `k`). -/
def coc {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) (f : PairedEdge n Phase Contact → (Fin k → ℤ)) :
    List (PairedEdge n Phase Contact) → (Fin k → ℤ)
  | [] => 0
  | e :: es => (A ^ es.length) *ᵥ f e + coc A f es

theorem coc_append {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) (f : PairedEdge n Phase Contact → (Fin k → ℤ))
    (xs ys : List (PairedEdge n Phase Contact)) :
    coc A f (xs ++ ys) = (A ^ ys.length) *ᵥ coc A f xs + coc A f ys := by
  induction xs with
  | nil => simp [coc]
  | cons e xs ih =>
    simp only [List.cons_append, coc, ih, List.length_append, mulVec_add, mulVec_mulVec, ← pow_add]
    rw [add_comm xs.length ys.length]; abel

/-- **Left history through a run.** -/
theorem run_leftHist (es : List (PairedEdge n Phase Contact)) (s : PairedState n Phase Contact) :
    (run M es s).leftHist = (M ^ es.length) *ᵥ s.leftHist + coc M PairedEdge.leftParikh es := by
  induction es generalizing s with
  | nil => simp [run, coc]
  | cons e es ih =>
    simp only [run, ih, advance, coc, List.length_cons, mulVec_add, mulVec_mulVec, ← pow_succ]
    abel

/-- **Right history through a run.** -/
theorem run_rightHist (es : List (PairedEdge n Phase Contact)) (s : PairedState n Phase Contact) :
    (run M es s).rightHist = (M ^ es.length) *ᵥ s.rightHist + coc M PairedEdge.rightParikh es := by
  induction es generalizing s with
  | nil => simp [run, coc]
  | cons e es ih =>
    simp only [run, ih, advance, coc, List.length_cons, mulVec_add, mulVec_mulVec, ← pow_succ]
    abel

/-- **Defect through a run.** -/
theorem run_defect (es : List (PairedEdge n Phase Contact)) (s : PairedState n Phase Contact) :
    (run M es s).defect = (M ^ es.length) *ᵥ s.defect + coc M PairedEdge.digit es := by
  induction es generalizing s with
  | nil => simp [run, coc]
  | cons e es ih =>
    simp only [run, ih, defect_advance, coc, List.length_cons, mulVec_add, mulVec_mulVec, ← pow_succ]
    abel

theorem coc_digit (es : List (PairedEdge n Phase Contact)) :
    coc M PairedEdge.digit es = coc M PairedEdge.leftParikh es - coc M PairedEdge.rightParikh es := by
  induction es with
  | nil => simp [coc]
  | cons e es ih => simp only [coc, ih, PairedEdge.digit, mulVec_sub]; abel

/-- The base reached by an edge word (independent of the fibre). -/
def endBase : List (PairedEdge n Phase Contact) → Phase × Contact → Phase × Contact
  | [], b => b
  | e :: es, _ => endBase es e.tgt

theorem run_base (es : List (PairedEdge n Phase Contact)) (s : PairedState n Phase Contact) :
    (run M es s).base = endBase es s.base := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => simp only [run, endBase, ih]; rfl

/-! ## The Perron image -/

variable {d : ℕ}

theorem perron_pow {Φ : Matrix (Fin d) (Fin n) ℤ} {C : Matrix (Fin d) (Fin d) ℤ} (hΦ : Φ * M = C * Φ) (k : ℕ) :
    Φ * M ^ k = C ^ k * Φ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← Matrix.mul_assoc, hΦ, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, ← pow_succ']

/-- The Perron image of a cocycle is the cocycle of the Perron images, under the Perron action. -/
theorem perron_coc {Φ : Matrix (Fin d) (Fin n) ℤ} {C : Matrix (Fin d) (Fin d) ℤ} (hΦ : Φ * M = C * Φ)
    (f : PairedEdge n Phase Contact → (Fin n → ℤ)) (es : List (PairedEdge n Phase Contact)) :
    Φ *ᵥ coc M f es = coc C (fun e => Φ *ᵥ f e) es := by
  induction es with
  | nil => simp [coc]
  | cons e es ih =>
    simp only [coc, mulVec_add, ih, mulVec_mulVec, perron_pow M hΦ]

/-- **The Perron fibre of a run depends only on the Perron digits.** -/
theorem perron_run_defect {Φ : Matrix (Fin d) (Fin n) ℤ} {C : Matrix (Fin d) (Fin d) ℤ} (hΦ : Φ * M = C * Φ)
    (es : List (PairedEdge n Phase Contact)) (s : PairedState n Phase Contact) :
    Φ *ᵥ (run M es s).defect = (C ^ es.length) *ᵥ (Φ *ᵥ s.defect) + coc C (fun e => Φ *ᵥ e.digit) es := by
  rw [run_defect, mulVec_add, mulVec_mulVec, perron_pow M hΦ, ← mulVec_mulVec, perron_coc M hΦ]

/-! ## The existing exact return carrier is the Perron image -/

section Bridge

open Foundations.FiniteAdelicCarrier.Executable

theorem zcoeff_ofFn {k : ℕ} (v : Fin k → ℤ) (i : ℕ) (hi : i < k) : zcoeff (List.ofFn v) i = v ⟨i, hi⟩ := by
  unfold zcoeff
  rw [List.getD_eq_getElem _ 0 (by simpa using hi)]
  simp

theorem zadd_ofFn {k : ℕ} (a b : Fin k → ℤ) : zadd k (List.ofFn a) (List.ofFn b) = List.ofFn (a + b) := by
  apply zvector_ext_of_length_of_coeff (n := k) (by simp) (by simp)
  intro i hi
  rw [zcoeff_zadd_of_lt _ _ _ _ hi, zcoeff_ofFn _ _ hi, zcoeff_ofFn _ _ hi, zcoeff_ofFn _ _ hi]
  rfl

theorem zsub_ofFn {k : ℕ} (a b : Fin k → ℤ) : zsub k (List.ofFn a) (List.ofFn b) = List.ofFn (a - b) := by
  apply zvector_ext_of_length_of_coeff (n := k) (by simp [zsub]) (by simp)
  intro i hi
  have : zcoeff (zsub k (List.ofFn a) (List.ofFn b)) i = zcoeff (List.ofFn a) i - zcoeff (List.ofFn b) i := by
    change ((List.range k).map (fun j => zcoeff (List.ofFn a) j - zcoeff (List.ofFn b) j)).getD i 0 = _
    rw [List.getD_eq_getElem _ 0 (by simp [hi])]
    simp
  rw [this, zcoeff_ofFn _ _ hi, zcoeff_ofFn _ _ hi, zcoeff_ofFn _ _ hi]
  rfl

/-- The companion matrix of the displayed power basis: `betaMul` in matrix form. -/
def companion (R : ExactPowerBasisRing) : Matrix (Fin R.rank) (Fin R.rank) ℤ := fun i j =>
  (if (i : ℕ) = (j : ℕ) + 1 then 1 else 0) - (if (j : ℕ) + 1 = R.rank then zcoeff R.relation i else 0)

theorem companion_mulVec (R : ExactPowerBasisRing) (v : Fin R.rank → ℤ) (i : Fin R.rank) :
    (companion R *ᵥ v) i = (if (i : ℕ) = 0 then 0 else zcoeff (List.ofFn v) ((i : ℕ) - 1)) -
      zcoeff (List.ofFn v) (R.rank - 1) * zcoeff R.relation i := by
  have hr : 0 < R.rank := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  simp only [mulVec, dotProduct, companion, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · by_cases h0 : (i : ℕ) = 0
    · rw [if_pos h0]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg (by omega), zero_mul]
    · rw [if_neg h0, Finset.sum_eq_single (⟨(i : ℕ) - 1, by omega⟩ : Fin R.rank)]
      · rw [if_pos (by simp; omega), one_mul, zcoeff_ofFn _ _ (by omega)]
      · intro j _ hj
        rw [if_neg, zero_mul]
        intro h; apply hj; ext; simp; omega
      · simp
  · rw [Finset.sum_eq_single (⟨R.rank - 1, by omega⟩ : Fin R.rank)]
    · rw [if_pos (by simp; omega), zcoeff_ofFn _ _ (by omega)]; ring
    · intro j _ hj
      rw [if_neg, zero_mul]
      intro h; apply hj; ext; simp; omega
    · simp

/-- **`betaMul` is the companion action.** -/
theorem betaMul_ofFn (R : ExactPowerBasisRing) (v : Fin R.rank → ℤ) :
    R.betaMul (List.ofFn v) = List.ofFn (companion R *ᵥ v) := by
  apply zvector_ext_of_length_of_coeff (n := R.rank) (by simp) (by simp)
  intro i hi
  rw [ExactPowerBasisRing.zcoeff_betaMul_of_lt _ _ _ hi, zcoeff_ofFn _ _ hi, companion_mulVec]

variable {M}

/-- The Perron image of a paired edge: an edge of the existing exact carrier. -/
def toExactEdge (R : ExactPowerBasisRing) (Φ : Matrix (Fin R.rank) (Fin n) ℤ) (e : PairedEdge n Phase Contact) :
    ExactReturnCarrierEdge Phase Contact R where
  sourcePhase := e.sourcePhase
  sourceContact := e.sourceContact
  targetPhase := e.targetPhase
  targetContact := e.targetContact
  leftPrefix := List.ofFn (Φ *ᵥ e.leftParikh)
  rightPrefix := List.ofFn (Φ *ᵥ e.rightParikh)
  returnVector := List.ofFn (Φ *ᵥ e.returnParikh)

/-- The Perron image of a paired state: a state of the existing exact carrier. -/
def toExactState (R : ExactPowerBasisRing) (Φ : Matrix (Fin R.rank) (Fin n) ℤ) (s : PairedState n Phase Contact) :
    ExactReturnCarrierState Phase Contact R :=
  ⟨s.phase, s.contact, List.ofFn (Φ *ᵥ s.defect)⟩

/-- **The existing carrier advance is the Perron image of the paired advance.** -/
theorem toExact_advance (R : ExactPowerBasisRing) (Φ : Matrix (Fin R.rank) (Fin n) ℤ)
    (hΦ : Φ * M = companion R * Φ) (e : PairedEdge n Phase Contact) (s : PairedState n Phase Contact) :
    exactReturnCarrierAdvance R (toExactEdge R Φ e) (toExactState R Φ s) = toExactState R Φ (advance M e s) := by
  simp only [exactReturnCarrierAdvance, toExactState, toExactEdge, ExactReturnCarrierEdge.defectDigit,
    betaMul_ofFn, zsub_ofFn, zadd_ofFn, defect_advance, mulVec_add, mulVec_mulVec, ← hΦ, PairedEdge.digit,
    mulVec_sub]
  rfl

/-- **The existing carrier run is the Perron image of the paired run.** -/
theorem toExact_run (R : ExactPowerBasisRing) (Φ : Matrix (Fin R.rank) (Fin n) ℤ)
    (hΦ : Φ * M = companion R * Φ) (es : List (PairedEdge n Phase Contact)) (s : PairedState n Phase Contact) :
    exactReturnCarrierRun R (es.map (toExactEdge R Φ)) (toExactState R Φ s) = toExactState R Φ (run M es s) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, exactReturnCarrierRun_cons, toExact_advance R Φ hΦ, run]
    exact ih _

end Bridge

/-! ## Carrier paths and the windowed sum -/

section Windowed

variable [DecidableEq Phase] [DecidableEq Contact] (E : List (PairedEdge n Phase Contact))

/-- Edges leaving a base point (the moves available there; they depend on the base only). -/
def outgoing (b : Phase × Contact) : List (PairedEdge n Phase Contact) := E.filter (fun e => decide (e.src = b))

/-- All admissible edge words of length `m` from a base point (parallel channels kept). -/
def paths : ℕ → Phase × Contact → List (List (PairedEdge n Phase Contact))
  | 0, _ => [[]]
  | m + 1, b => (outgoing E b).flatMap (fun e => (paths m e.tgt).map (e :: ·))

theorem mem_paths_succ {m : ℕ} {b : Phase × Contact} {p : List (PairedEdge n Phase Contact)} :
    p ∈ paths E (m + 1) b ↔ ∃ e ∈ outgoing E b, ∃ q ∈ paths E m e.tgt, p = e :: q := by
  simp only [paths, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨e, he, q, hq, rfl⟩; exact ⟨e, he, q, hq, rfl⟩
  · rintro ⟨e, he, q, hq, rfl⟩; exact ⟨e, he, q, hq, rfl⟩

theorem length_of_mem_paths : ∀ {m : ℕ} {b : Phase × Contact} {p : List (PairedEdge n Phase Contact)},
    p ∈ paths E m b → p.length = m
  | 0, b, p, h => by simp [paths] at h; simp [h]
  | m + 1, b, p, h => by
    obtain ⟨e, -, q, hq, rfl⟩ := (mem_paths_succ E).1 h
    simp [length_of_mem_paths hq]

theorem sum_flatMap' {α γ : Type*} [AddCommMonoid γ] (l : List α) (f : α → List γ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem sum_paths_succ {α : Type*} [AddCommMonoid α] (h : List (PairedEdge n Phase Contact) → α) (m : ℕ)
    (b : Phase × Contact) :
    ((paths E (m + 1) b).map h).sum = ((outgoing E b).map fun e => ((paths E m e.tgt).map fun q => h (e :: q)).sum).sum := by
  simp only [paths, List.map_flatMap, List.map_map]
  rw [sum_flatMap']
  rfl

/-- **The windowed sum**: over the carrier paths of length `m` from `b`, the character of the defect cocycle,
weighted by a function of the end base. -/
noncomputable def wsum (κ : Fin n → ℝ) (g : Phase × Contact → ℂ) (m : ℕ) (b : Phase × Contact) : ℂ :=
  ((paths E m b).map fun p => g (endBase p b) * ex (pair κ (coc M PairedEdge.digit p))).sum

/-- **Transfer rule of the paired carrier.** The step at depth `m` is twisted by `e(κ · Mᵐ δ_e)`; the overlap
coupling of the two words is carried by the base, so the sum factors through the finite carrier. -/
theorem wsum_succ (κ : Fin n → ℝ) (g : Phase × Contact → ℂ) (m : ℕ) (b : Phase × Contact) :
    wsum M E κ g (m + 1) b =
      ((outgoing E b).map fun e => ex (pair κ ((M ^ m) *ᵥ e.digit)) * wsum M E κ g m e.tgt).sum := by
  unfold wsum
  rw [sum_paths_succ]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun q hq => ?_
  simp only [endBase, coc, length_of_mem_paths E hq, pair_add, ex_add]
  ring

/-- The frequency transported by the incidence action: `pair κ (A v) = pair (Aᵀ κ) v`. -/
def trf (A : Matrix (Fin n) (Fin n) ℤ) (κ : Fin n → ℝ) : Fin n → ℝ := fun c => ∑ a, κ a * (A a c : ℝ)

theorem pair_mulVec (A : Matrix (Fin n) (Fin n) ℤ) (κ : Fin n → ℝ) (v : Fin n → ℤ) :
    pair κ (A *ᵥ v) = pair (trf A κ) v := by
  simp only [pair, trf, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring

/-- Transfer rule in cocycle form: the twist at depth `m` is the frequency `(Mᵀ)ᵐ κ`. -/
theorem wsum_succ' (κ : Fin n → ℝ) (g : Phase × Contact → ℂ) (m : ℕ) (b : Phase × Contact) :
    wsum M E κ g (m + 1) b =
      ((outgoing E b).map fun e => ex (pair (trf (M ^ m) κ) e.digit) * wsum M E κ g m e.tgt).sum := by
  rw [wsum_succ]; simp only [pair_mulVec]

/-- At the trivial character the windowed sum counts the carrier paths (the main term). -/
theorem wsum_zero (m : ℕ) (b : Phase × Contact) : wsum M E 0 (fun _ => 1) m b = (paths E m b).length := by
  unfold wsum
  simp only [pair, Pi.zero_apply, zero_mul, Finset.sum_const_zero, ex_zero, mul_one]
  simp

/-- A positive weight on bases that is `β`-harmonic for the moves (for the overlap carrier: the overlap length,
`sum_olen_childAt`). -/
theorem harmonic_sum (w : Phase × Contact → ℝ) (β : ℝ)
    (hw : ∀ b, ((outgoing E b).map fun e => w e.tgt).sum = β * w b) :
    ∀ m b, ((paths E m b).map fun p => w (endBase p b)).sum = β ^ m * w b
  | 0, b => by simp [paths, endBase]
  | m + 1, b => by
    rw [sum_paths_succ]
    simp only [endBase]
    have : ∀ e ∈ outgoing E b, ((paths E m e.tgt).map fun q => w (endBase q e.tgt)).sum = β ^ m * w e.tgt :=
      fun e _ => harmonic_sum w β hw m e.tgt
    rw [List.map_congr_left this, List.sum_map_mul_left, hw, pow_succ]; ring

/-- **Lower bound for the windowed main term**: at least `βᵐ w(b) / max w` carrier paths. -/
theorem paths_length_lower (w : Phase × Contact → ℝ) (β : ℝ)
    (hw : ∀ b, ((outgoing E b).map fun e => w e.tgt).sum = β * w b) (W : ℝ) (hW : ∀ b, w b ≤ W)
    (m : ℕ) (b : Phase × Contact) : β ^ m * w b ≤ W * (paths E m b).length := by
  rw [← harmonic_sum E w β hw m b, mul_comm]
  have := List.sum_le_card_nsmul ((paths E m b).map fun p => w (endBase p b)) W
    (fun x hx => by obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; exact hW _)
  simpa [nsmul_eq_mul] using this

end Windowed

/-! ## Fixed-modulus coincidence projection on carrier paths -/

section Window

variable [DecidableEq Phase] [DecidableEq Contact] (E : List (PairedEdge n Phase Contact))
variable {r : ℕ} (Ξ : Matrix (Fin r) (Fin n) ℤ) (ξ : Phase × Contact → (Fin r → ℤ))

/-- The detector at the end of a path from `s`: an integer projection of the defect plus a base offset (e.g.
`Ξ = Φ`, or the two cuts `(Φ D, Φ (D + e_x − e_y))`). -/
def detect (s : PairedState n Phase Contact) (p : List (PairedEdge n Phase Contact)) : Fin r → ℤ :=
  Ξ *ᵥ (run M p s).defect + ξ (run M p s).base

theorem detect_eq (s : PairedState n Phase Contact) (p : List (PairedEdge n Phase Contact)) :
    detect M Ξ ξ s p = Ξ *ᵥ ((M ^ p.length) *ᵥ s.defect) + Ξ *ᵥ coc M PairedEdge.digit p + ξ (endBase p s.base) := by
  rw [detect, run_defect, run_base, mulVec_add]

theorem list_finset_sum_comm {ι β α : Type*} [Fintype ι] [AddCommMonoid α] (l : List β) (f : ι → β → α) :
    ∑ i, (l.map (f i)).sum = (l.map fun x => ∑ i, f i x).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [Finset.sum_add_distrib, ih]

theorem sum_ite_count {β : Type*} (l : List β) (Q : β → Prop) [DecidablePred Q] (c : ℂ) :
    (l.map fun x => if Q x then c else 0).sum = c * ((l.filter (fun x => decide (Q x))).length : ℂ) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases h : Q x
    · simp [List.filter_cons, h, ih]; ring
    · simp [List.filter_cons, h, ih]

/-- **Coincidence projection on the paired carrier.** `Nʳ` times the number of carrier paths ending in a base
with property `P` whose detector is `≡ 0 (mod N)` equals the character sum over `(ℤ/N)ʳ`. -/
theorem window_projection (N : ℕ) (hN : 0 < N) (P : Phase × Contact → Prop) [DecidablePred P] (s : PairedState n Phase Contact)
    (m : ℕ) :
    (N : ℂ) ^ r * (((paths E m s.base).filter fun p =>
        decide (P (endBase p s.base) ∧ ∀ i, (N : ℤ) ∣ detect M Ξ ξ s p i)).length : ℂ) =
      ∑ k : Fin r → Fin N, ((paths E m s.base).map fun p =>
        if P (endBase p s.base) then ex (pair (freq N k) (detect M Ξ ξ s p)) else 0).sum := by
  rw [list_finset_sum_comm]
  have : ∀ p : List (PairedEdge n Phase Contact),
      (∑ k : Fin r → Fin N, if P (endBase p s.base) then ex (pair (freq N k) (detect M Ξ ξ s p)) else 0) =
        if P (endBase p s.base) ∧ ∀ i, (N : ℤ) ∣ detect M Ξ ξ s p i then (N : ℂ) ^ r else 0 := by
    intro p
    by_cases hP : P (endBase p s.base)
    · simp only [hP, if_true, true_and]
      exact orth N hN _
    · simp [hP]
  simp_rw [this]
  rw [sum_ite_count, mul_comm]

/-- **Each character term is a seed phase times a windowed sum** at the Perron-dual frequency `Ξᵀk/N`. -/
theorem window_term (N : ℕ) (P : Phase × Contact → Prop) [DecidablePred P] (s : PairedState n Phase Contact)
    (m : ℕ) (k : Fin r → Fin N) :
    ((paths E m s.base).map fun p => if P (endBase p s.base) then ex (pair (freq N k) (detect M Ξ ξ s p)) else 0).sum =
      ex (pair (freq N k) (Ξ *ᵥ ((M ^ m) *ᵥ s.defect))) *
        wsum M E (freqΦ Ξ N k) (fun b => if P b then ex (pair (freq N k) (ξ b)) else 0) m s.base := by
  unfold wsum
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  rw [detect_eq, length_of_mem_paths E hp, pair_add, pair_add, ex_add, ex_add, pair_freqΦ]
  by_cases hP : P (endBase p s.base)
  · simp only [hP, if_true]; ring
  · simp only [hP, if_false, zero_mul, mul_zero]

/-- **Exact cancellation forced by a trap.** If the detectors stay in the window `(−N, N)` and no `P`-ending path
has detector `0`, the nontrivial characters cancel the main term exactly: their sum is minus the number of
`P`-ending carrier paths. -/
theorem window_cancellation (N : ℕ) [NeZero N] (P : Phase × Contact → Prop) [DecidablePred P] (s : PairedState n Phase Contact)
    (m : ℕ) (hwin : ∀ p ∈ paths E m s.base, ∀ i, |detect M Ξ ξ s p i| < N)
    (hnone : ∀ p ∈ paths E m s.base, P (endBase p s.base) → detect M Ξ ξ s p ≠ 0) :
    ∑ k ∈ (Finset.univ : Finset (Fin r → Fin N)).erase 0, ((paths E m s.base).map fun p =>
        if P (endBase p s.base) then ex (pair (freq N k) (detect M Ξ ξ s p)) else 0).sum =
      -(((paths E m s.base).filter fun p => decide (P (endBase p s.base))).length : ℂ) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have htot := window_projection M E Ξ ξ N hN P s m
  have hempty : ((paths E m s.base).filter fun p =>
      decide (P (endBase p s.base) ∧ ∀ i, (N : ℤ) ∣ detect M Ξ ξ s p i)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp hdec
    simp only [decide_eq_true_eq] at hdec
    apply hnone p hp hdec.1
    funext i
    obtain ⟨q, hq⟩ := hdec.2 i
    have hb := hwin p hp i
    rw [hq] at hb ⊢
    have hN' : (0 : ℤ) < N := by exact_mod_cast hN
    rw [abs_mul, abs_of_pos hN'] at hb
    have : |q| < 1 := by
      by_contra h
      push Not at h
      nlinarith [abs_nonneg q]
    have : q = 0 := abs_lt.mp this |>.elim (fun h1 h2 => by omega)
    simp [this]
  rw [hempty, List.length_nil, Nat.cast_zero, mul_zero] at htot
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)] at htot
  have h0 : ((paths E m s.base).map fun p =>
      if P (endBase p s.base) then ex (pair (freq N (0 : Fin r → Fin N)) (detect M Ξ ξ s p)) else 0).sum =
      (((paths E m s.base).filter fun p => decide (P (endBase p s.base))).length : ℂ) := by
    have hf : ∀ v : Fin r → ℤ, pair (freq N (0 : Fin r → Fin N)) v = 0 := by
      intro v; simp [pair, freq]
    simp_rw [hf, ex_zero]
    rw [sum_ite_count, one_mul]
  rw [h0] at htot
  linear_combination -htot

/-- With `P` trivial and a `β`-harmonic weight, the nontrivial characters must carry at least `βᵐ w / max w`. -/
theorem window_residual_lower (N : ℕ) [NeZero N] (s : PairedState n Phase Contact) (m : ℕ)
    (hwin : ∀ p ∈ paths E m s.base, ∀ i, |detect M Ξ ξ s p i| < N)
    (hnone : ∀ p ∈ paths E m s.base, detect M Ξ ξ s p ≠ 0)
    (w : Phase × Contact → ℝ) (β : ℝ) (hw : ∀ b, ((outgoing E b).map fun e => w e.tgt).sum = β * w b)
    (W : ℝ) (hWpos : 0 < W) (hW : ∀ b, w b ≤ W) :
    β ^ m * w s.base / W ≤ ‖∑ k ∈ (Finset.univ : Finset (Fin r → Fin N)).erase 0,
      ((paths E m s.base).map fun p => ex (pair (freq N k) (detect M Ξ ξ s p))).sum‖ := by
  have h := window_cancellation M E Ξ ξ N (fun _ => True) s m hwin (fun p hp _ => hnone p hp)
  simp only [if_true, decide_true, List.filter_true] at h
  rw [h, norm_neg, Complex.norm_natCast, div_le_iff₀ hWpos, mul_comm ((paths E m s.base).length : ℝ)]
  exact paths_length_lower E w β hw W hW m s.base

/-! ### On a geometric carrier the window identity is the endpoint distribution

In the overlap carrier the Perron fibre of a state is fixed by its geometric offset: there is a base function `Δ`
with `Φ δ_e = Δ(tgt e) − C Δ(src e)` for every move. Then the detector at the end of every carrier path is a
function of the end base alone (`detect_eq_of_geometric`), so every character term is a function of the endpoint
multiset (`window_term_of_geometric`): the projection identity contains nothing beyond the finite transfer `Aᵐ`.
A residual estimate cannot be obtained on the trap carrier itself; it needs input from outside it. -/

theorem coc_of_geometric {d : ℕ} {Φ : Matrix (Fin d) (Fin n) ℤ} {C : Matrix (Fin d) (Fin d) ℤ}
    (Δ : Phase × Contact → (Fin d → ℤ)) (hcob : ∀ e ∈ E, Φ *ᵥ e.digit = Δ e.tgt - C *ᵥ Δ e.src) :
    ∀ (m : ℕ) (b : Phase × Contact), ∀ p ∈ paths E m b,
      coc C (fun e => Φ *ᵥ e.digit) p = Δ (endBase p b) - (C ^ m) *ᵥ Δ b
  | 0, b, p, hp => by simp [paths] at hp; subst hp; simp [coc, endBase]
  | m + 1, b, p, hp => by
    obtain ⟨e, he, q, hq, rfl⟩ := (mem_paths_succ E).1 hp
    have hsrc : e.src = b := by simpa [outgoing] using (List.mem_filter.1 he).2
    have heE : e ∈ E := (List.mem_filter.1 he).1
    rw [coc, coc_of_geometric Δ hcob m e.tgt q hq, length_of_mem_paths E hq, hcob e heE, hsrc, endBase,
      mulVec_sub, mulVec_mulVec, ← pow_succ]
    abel

/-- **On a geometric carrier the detector is a function of the end base.** -/
theorem detect_eq_of_geometric {d : ℕ} {Φ : Matrix (Fin d) (Fin n) ℤ} {C : Matrix (Fin d) (Fin d) ℤ}
    (hΦ : Φ * M = C * Φ) (ξ' : Phase × Contact → (Fin d → ℤ)) (Δ : Phase × Contact → (Fin d → ℤ))
    (hcob : ∀ e ∈ E, Φ *ᵥ e.digit = Δ e.tgt - C *ᵥ Δ e.src) (s : PairedState n Phase Contact)
    (hseed : Φ *ᵥ s.defect = Δ s.base) (m : ℕ) :
    ∀ p ∈ paths E m s.base, detect M Φ ξ' s p = Δ (endBase p s.base) + ξ' (endBase p s.base) := by
  intro p hp
  rw [detect, perron_run_defect M hΦ, coc_of_geometric E Δ hcob m s.base p hp, hseed, run_base,
    length_of_mem_paths E hp]
  abel

/-- **Each character term is a function of the endpoint multiset.** -/
theorem window_term_of_geometric {d : ℕ} {Φ : Matrix (Fin d) (Fin n) ℤ} {C : Matrix (Fin d) (Fin d) ℤ}
    (hΦ : Φ * M = C * Φ) (ξ' : Phase × Contact → (Fin d → ℤ)) (Δ : Phase × Contact → (Fin d → ℤ))
    (hcob : ∀ e ∈ E, Φ *ᵥ e.digit = Δ e.tgt - C *ᵥ Δ e.src) (s : PairedState n Phase Contact)
    (hseed : Φ *ᵥ s.defect = Δ s.base) (N m : ℕ) (P : Phase × Contact → Prop) [DecidablePred P]
    (k : Fin d → Fin N) :
    ((paths E m s.base).map fun p => if P (endBase p s.base) then ex (pair (freq N k) (detect M Φ ξ' s p)) else 0).sum =
      ((paths E m s.base).map fun p => if P (endBase p s.base) then
        ex (pair (freq N k) (Δ (endBase p s.base) + ξ' (endBase p s.base))) else 0).sum := by
  congr 1
  refine List.map_congr_left fun p hp => ?_
  rw [detect_eq_of_geometric M E hΦ ξ' Δ hcob s hseed m p hp]

end Window

/-! ## Where integral Perron splitting enters

`Φ` (Perron) and `Ψ` (all other factors) are integer intertwiners, `Φ M = C Φ`, `Ψ M = C' Ψ`. The Perron lattice is
`L_P = ker Ψ`, the other factors' lattice is `L_rest = ker Φ`, and `GP = ℤⁿ/(L_P + L_rest)`. -/

section Splitting

variable {d r : ℕ} (Φ : Matrix (Fin d) (Fin n) ℤ) (Ψ : Matrix (Fin r) (Fin n) ℤ)

/-- **The retained histories cannot change a coincidence outcome.** Two paired states with the same Perron fibre
have the same Perron fibre after every edge word: the passenger coordinates never feed back into the coincidence
detector, and the available moves depend on the base only (`outgoing`). -/
theorem perron_fibre_determines {C : Matrix (Fin d) (Fin d) ℤ} (hΦ : Φ * M = C * Φ)
    (es : List (PairedEdge n Phase Contact)) (s s' : PairedState n Phase Contact)
    (h : Φ *ᵥ s.defect = Φ *ᵥ s'.defect) :
    Φ *ᵥ (run M es s).defect = Φ *ᵥ (run M es s').defect := by
  rw [perron_run_defect M hΦ, perron_run_defect M hΦ, h]

/-- The gluing lattice `L_P + L_rest`. -/
def glue : AddSubgroup (Fin n → ℤ) where
  carrier := {v | ∃ p q : Fin n → ℤ, v = p + q ∧ Ψ *ᵥ p = 0 ∧ Φ *ᵥ q = 0}
  zero_mem' := ⟨0, 0, by simp, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨p, q, rfl, hp, hq⟩ ⟨p', q', rfl, hp', hq'⟩
    exact ⟨p + p', q + q', by abel, by simp [mulVec_add, hp, hp'], by simp [mulVec_add, hq, hq']⟩
  neg_mem' := by
    rintro a ⟨p, q, rfl, hp, hq⟩
    exact ⟨-p, -q, by abel, by simp [mulVec_neg, hp], by simp [mulVec_neg, hq]⟩

/-- The gluing group `GP = ℤⁿ/(L_P + L_rest)`. -/
abbrev GP := (Fin n → ℤ) ⧸ glue Φ Ψ

/-- Integral Perron splitting: `L_P + L_rest = ℤⁿ`. -/
def IntegralSplit : Prop := ∀ v : Fin n → ℤ, v ∈ glue Φ Ψ

theorem integralSplit_iff_trivial : IntegralSplit Φ Ψ ↔ ∀ D : Fin n → ℤ, (D : GP Φ Ψ) = 0 := by
  simp only [IntegralSplit, QuotientAddGroup.eq_zero_iff]

/-- **Splitting ⇔ the two factor coordinates of a history are independently assignable.** -/
theorem integralSplit_iff_independent :
    IntegralSplit Φ Ψ ↔ ∀ D₁ D₂ : Fin n → ℤ, ∃ D, Φ *ᵥ D = Φ *ᵥ D₁ ∧ Ψ *ᵥ D = Ψ *ᵥ D₂ := by
  constructor
  · intro h D₁ D₂
    obtain ⟨p, q, hpq, hp, hq⟩ := h (D₁ - D₂)
    refine ⟨D₁ - q, by simp [mulVec_sub, hq], ?_⟩
    have : D₁ - q = D₂ + p := by linear_combination hpq
    rw [this, mulVec_add, hp, add_zero]
  · intro h v
    obtain ⟨D, hD1, hD2⟩ := h v 0
    refine ⟨D, v - D, by abel, by simpa using hD2, by simp [mulVec_sub, hD1]⟩

/-- The gluing class is a function of the Perron fibre … -/
theorem class_of_perron {D D' : Fin n → ℤ} (h : Φ *ᵥ D = Φ *ᵥ D') : (D : GP Φ Ψ) = D' := by
  rw [QuotientAddGroup.eq]
  exact ⟨0, -D + D', by simp, by simp, by simp [mulVec_add, mulVec_neg, h]⟩

/-- … and also a function of the passenger: it is the one channel shared by the two factors. -/
theorem class_of_passenger {D D' : Fin n → ℤ} (h : Ψ *ᵥ D = Ψ *ᵥ D') : (D : GP Φ Ψ) = D' := by
  rw [QuotientAddGroup.eq]
  exact ⟨-D + D', 0, by simp, by simp [mulVec_add, mulVec_neg, h], by simp⟩

/-- A coincidence (Perron fibre `0`) has gluing class `0`. -/
theorem coincidence_class {D : Fin n → ℤ} (h : Φ *ᵥ D = 0) : (D : GP Φ Ψ) = 0 := by
  have := class_of_perron Φ Ψ (D := D) (D' := 0) (by simp [h])
  simpa using this

/-- A nonzero gluing class blocks coincidence. -/
theorem gluing_blocks {D : Fin n → ℤ} (h : (D : GP Φ Ψ) ≠ 0) : Φ *ᵥ D ≠ 0 :=
  fun h' => h (coincidence_class Φ Ψ h')

theorem glue_mulVec {C : Matrix (Fin d) (Fin d) ℤ} {C' : Matrix (Fin r) (Fin r) ℤ} (hΦ : Φ * M = C * Φ)
    (hΨ : Ψ * M = C' * Ψ) {v : Fin n → ℤ} (hv : v ∈ glue Φ Ψ) : M *ᵥ v ∈ glue Φ Ψ := by
  obtain ⟨p, q, rfl, hp, hq⟩ := hv
  refine ⟨M *ᵥ p, M *ᵥ q, mulVec_add _ _ _, ?_, ?_⟩
  · rw [mulVec_mulVec, hΨ, ← mulVec_mulVec, hp, mulVec_zero]
  · rw [mulVec_mulVec, hΦ, ← mulVec_mulVec, hq, mulVec_zero]

/-- **Moves act on the gluing class affinely**: the class after a move depends only on the class before it and
the move's digit. With integral splitting this action is on the zero group. -/
theorem class_advance {C : Matrix (Fin d) (Fin d) ℤ} {C' : Matrix (Fin r) (Fin r) ℤ} (hΦ : Φ * M = C * Φ)
    (hΨ : Ψ * M = C' * Ψ) (e : PairedEdge n Phase Contact) {s s' : PairedState n Phase Contact}
    (h : (s.defect : GP Φ Ψ) = s'.defect) :
    ((advance M e s).defect : GP Φ Ψ) = (advance M e s').defect := by
  rw [QuotientAddGroup.eq] at h ⊢
  rw [defect_advance, defect_advance]
  have : -(M *ᵥ s.defect + e.digit) + (M *ᵥ s'.defect + e.digit) = M *ᵥ (-s.defect + s'.defect) := by
    rw [mulVec_add, mulVec_neg]; abel
  rw [this]
  exact glue_mulVec M Φ Ψ hΦ hΨ h

/-- **Under integral splitting every history character factors** into a function of the Perron fibre times a
function of the passenger (given that the two factors meet only in `0`). -/
theorem split_character (hsplit : IntegralSplit Φ Ψ) (hinj : ∀ v, Φ *ᵥ v = 0 → Ψ *ᵥ v = 0 → v = 0) :
    ∃ πP πR : (Fin n → ℤ) → (Fin n → ℤ),
      (∀ D D', Φ *ᵥ D = Φ *ᵥ D' → πP D = πP D') ∧ (∀ D D', Ψ *ᵥ D = Ψ *ᵥ D' → πR D = πR D') ∧
      (∀ D, Ψ *ᵥ πP D = 0 ∧ Φ *ᵥ πR D = 0) ∧
      ∀ (κ : Fin n → ℝ) D, ex (pair κ D) = ex (pair κ (πP D)) * ex (pair κ (πR D)) := by
  choose πP πR hdec hP hR using hsplit
  refine ⟨πP, πR, ?_, ?_, fun D => ⟨hP D, hR D⟩, fun κ D => ?_⟩
  · intro D D' h
    have h1 : πP D = D - πR D := eq_sub_of_add_eq (hdec D).symm
    have h2 : πP D' = D' - πR D' := eq_sub_of_add_eq (hdec D').symm
    have hx : πP D - πP D' = (D - D') - (πR D - πR D') := by rw [h1, h2]; abel
    have := hinj (πP D - πP D')
      (by rw [hx, mulVec_sub, mulVec_sub, mulVec_sub, h, hR, hR]; simp)
      (by rw [mulVec_sub, hP, hP, sub_zero])
    exact sub_eq_zero.1 this
  · intro D D' h
    have h1 : πR D = D - πP D := eq_sub_of_add_eq' (hdec D).symm
    have h2 : πR D' = D' - πP D' := eq_sub_of_add_eq' (hdec D').symm
    have hx : πR D - πR D' = (D - D') - (πP D - πP D') := by rw [h1, h2]; abel
    have := hinj (πR D - πR D')
      (by rw [mulVec_sub, hR, hR, sub_zero])
      (by rw [hx, mulVec_sub, mulVec_sub, mulVec_sub, h, hP, hP]; simp)
    exact sub_eq_zero.1 this
  · conv_lhs => rw [hdec D]
    rw [pair_add, ex_add]

/-- **Under integral splitting the Perron component is an integral sub-carrier carrying all geometry.**
There is a map `π` on `ℤⁿ`, additive, commuting with `M`, landing in the Perron lattice `L_P = ker Ψ`, and preserving
the Perron fibre (`Φ (π D) = Φ D`). Hence the defect run projects to an integral run on `L_P` with digits `π δ_e`,
and the coincidence detector reads only that run. For irreducible `σ` (`L_P = ℤⁿ`) `π = id`; integral splitting is
exactly the condition that the geometric carrier is an integral digit system on the Perron lattice. -/
theorem perron_component (hsplit : IntegralSplit Φ Ψ) (hinj : ∀ v, Φ *ᵥ v = 0 → Ψ *ᵥ v = 0 → v = 0)
    {C : Matrix (Fin d) (Fin d) ℤ} {C' : Matrix (Fin r) (Fin r) ℤ} (hΦ : Φ * M = C * Φ) (hΨ : Ψ * M = C' * Ψ) :
    ∃ π : (Fin n → ℤ) →+ (Fin n → ℤ),
      (∀ D, Ψ *ᵥ π D = 0) ∧ (∀ D, Φ *ᵥ π D = Φ *ᵥ D) ∧ (∀ D, π (M *ᵥ D) = M *ᵥ π D) ∧
      ∀ (es : List (PairedEdge n Phase Contact)) (s : PairedState n Phase Contact),
        π (run M es s).defect = (M ^ es.length) *ᵥ π s.defect + coc M (fun e => π e.digit) es := by
  choose πP πR hdec hP hR using hsplit
  -- uniqueness of the decomposition
  have huniq : ∀ D p q, D = p + q → Ψ *ᵥ p = 0 → Φ *ᵥ q = 0 → πP D = p := by
    intro D p q hD hp hq
    have h1 : πP D - p = q - πR D := by
      have := hdec D
      rw [eq_sub_iff_add_eq, sub_add_eq_add_sub, sub_eq_iff_eq_add]
      rw [← this, hD]; abel
    have := hinj (πP D - p)
      (by rw [h1, mulVec_sub, hq, hR, sub_zero])
      (by rw [mulVec_sub, hP, hp, sub_zero])
    exact sub_eq_zero.1 this
  let π : (Fin n → ℤ) →+ (Fin n → ℤ) :=
    { toFun := πP
      map_zero' := huniq 0 0 0 (by simp) (by simp) (by simp)
      map_add' := fun D D' => huniq (D + D') (πP D + πP D') (πR D + πR D')
        (by rw [add_add_add_comm, ← hdec D, ← hdec D']) (by rw [mulVec_add, hP, hP, add_zero])
        (by rw [mulVec_add, hR, hR, add_zero]) }
  have hπΦ : ∀ D, Φ *ᵥ π D = Φ *ᵥ D := by
    intro D
    show Φ *ᵥ πP D = Φ *ᵥ D
    conv_rhs => rw [hdec D]
    rw [mulVec_add, hR, add_zero]
  have hπM : ∀ D, π (M *ᵥ D) = M *ᵥ π D := by
    intro D
    show πP (M *ᵥ D) = M *ᵥ πP D
    refine huniq (M *ᵥ D) (M *ᵥ πP D) (M *ᵥ πR D) (by conv_lhs => rw [hdec D]; rw [mulVec_add]) ?_ ?_
    · rw [mulVec_mulVec, hΨ, ← mulVec_mulVec, hP, mulVec_zero]
    · rw [mulVec_mulVec, hΦ, ← mulVec_mulVec, hR, mulVec_zero]
  have hπpow : ∀ k D, π ((M ^ k) *ᵥ D) = (M ^ k) *ᵥ π D := by
    intro k
    induction k with
    | zero => intro D; simp
    | succ k ih => intro D; rw [pow_succ', ← mulVec_mulVec, hπM, ih, mulVec_mulVec, ← pow_succ']
  have hπcoc : ∀ es : List (PairedEdge n Phase Contact),
      π (coc M PairedEdge.digit es) = coc M (fun e => π e.digit) es := by
    intro es
    induction es with
    | nil => simp [coc]
    | cons e es ih => simp only [coc, map_add, hπpow, ih]
  refine ⟨π, fun D => hP D, hπΦ, hπM, fun es s => ?_⟩
  rw [run_defect, map_add, hπpow, hπcoc]

end Splitting

/-! ## Backward from an observed endpoint, keeping both ancestries

The last move into an endpoint `t` along `e` has a two-history parent iff each sheet's parent history is integral:
`M L' + e.leftParikh = t.leftHist` and `M R' + e.rightParikh = t.rightHist` (`parent_iff`). These finite-place
conditions are per sheet. Consequently a crossed pairing — left parent through one move, right parent through
another — is never excluded at the finite places (`crossed_parent`); only the archimedean overlap of the crossed
parent and the seed layer can exclude it. The single-defect carrier sees only `L − R` and its condition is strictly
weaker (`defect_of_parents`, `defect_weaker`). For unimodular `M` the per-sheet conditions are vacuous. -/

section Backward

/-- `e` can be the last step of the left sheet's ancestry of `t`. -/
def LeftParent (t : PairedState n Phase Contact) (e : PairedEdge n Phase Contact) : Prop :=
  ∃ L : Fin n → ℤ, M *ᵥ L + e.leftParikh = t.leftHist

/-- `e` can be the last step of the right sheet's ancestry of `t`. -/
def RightParent (t : PairedState n Phase Contact) (e : PairedEdge n Phase Contact) : Prop :=
  ∃ R : Fin n → ℤ, M *ᵥ R + e.rightParikh = t.rightHist

/-- **The two-history parent exists iff each sheet's parent is integral.** -/
theorem parent_iff (t : PairedState n Phase Contact) (e : PairedEdge n Phase Contact) (he : e.tgt = t.base) :
    (∃ s : PairedState n Phase Contact, s.base = e.src ∧ advance M e s = t) ↔
      LeftParent M t e ∧ RightParent M t e := by
  constructor
  · rintro ⟨s, -, rfl⟩
    exact ⟨⟨s.leftHist, rfl⟩, ⟨s.rightHist, rfl⟩⟩
  · rintro ⟨⟨L, hL⟩, ⟨R, hR⟩⟩
    refine ⟨⟨e.sourcePhase, e.sourceContact, L, R⟩, rfl, ?_⟩
    obtain ⟨tp, tc, tl, tr⟩ := t
    simp only [PairedEdge.tgt, PairedState.base, Prod.mk.injEq] at he
    simp only [advance, he.1, he.2, hL, hR]

/-- **Crossed pairings pass the finite places.** If the left sheet has a parent through `e₁` and the right sheet
through `e₂`, then any move carrying `e₁`'s left prefix and `e₂`'s right prefix into the same base yields a
two-history parent. -/
theorem crossed_parent (t : PairedState n Phase Contact) (e₁ e₂ e : PairedEdge n Phase Contact)
    (hL : LeftParent M t e₁) (hR : RightParent M t e₂) (hl : e.leftParikh = e₁.leftParikh)
    (hr : e.rightParikh = e₂.rightParikh) (he : e.tgt = t.base) :
    ∃ s : PairedState n Phase Contact, s.base = e.src ∧ advance M e s = t := by
  rw [parent_iff M t e he]
  obtain ⟨L, hL⟩ := hL
  obtain ⟨R, hR⟩ := hR
  exact ⟨⟨L, by rw [hl, hL]⟩, ⟨R, by rw [hr, hR]⟩⟩

/-- Per-sheet parents imply the single-defect condition … -/
theorem defect_of_parents (t : PairedState n Phase Contact) (e : PairedEdge n Phase Contact)
    (hL : LeftParent M t e) (hR : RightParent M t e) : ∃ D, M *ᵥ D + e.digit = t.defect := by
  obtain ⟨L, hL⟩ := hL
  obtain ⟨R, hR⟩ := hR
  refine ⟨L - R, ?_⟩
  rw [PairedState.defect, ← hL, ← hR, PairedEdge.digit, mulVec_sub]
  abel

/-- … but not conversely (a nonunit example: `M = (2)`). The retained histories are strictly finer at the finite
places. -/
theorem defect_weaker : ∃ (t : PairedState 1 Unit Unit) (e : PairedEdge 1 Unit Unit),
    (∃ D, (!![2] : Matrix (Fin 1) (Fin 1) ℤ) *ᵥ D + e.digit = t.defect) ∧
      ¬ LeftParent (!![2] : Matrix (Fin 1) (Fin 1) ℤ) t e := by
  refine ⟨⟨(), (), fun _ => 1, fun _ => 1⟩, ⟨(), (), (), (), 0, 0, 0⟩, ⟨0, ?_⟩, ?_⟩
  · funext i; simp [PairedEdge.digit, PairedState.defect]
  · rintro ⟨L, hL⟩
    have := congrFun hL 0
    simp [mulVec, dotProduct] at this
    omega

end Backward

/-! ## Realised weights: ancestry counts from actual seeds

No stationary weight is assumed. For seeds at a base `b`, the weight of an endpoint at depth `m` is the number of
carrier paths reaching it; weighted by the future weight `w` (overlap length) the non-coincident mass obeys an exact
balance: it grows by `β` and loses exactly the flux into coincidences (`ncMass_succ`). Normalised by `βᵐ` it is
non-increasing (`ncMass_antitone`); its limit is the realised trap mass. -/

section Realised

variable [DecidableEq Phase] [DecidableEq Contact] (E : List (PairedEdge n Phase Contact))
variable (C : Set (Phase × Contact)) [DecidablePred (· ∈ C)]

/-- Non-coincident realised mass at depth `m` from base `b`. -/
noncomputable def ncMass (w : Phase × Contact → ℝ) (m : ℕ) (b : Phase × Contact) : ℝ :=
  ((paths E m b).map fun p => if endBase p b ∈ C then 0 else w (endBase p b)).sum

/-- Flux of future weight into the coincidences from one base. -/
noncomputable def flux (w : Phase × Contact → ℝ) (b : Phase × Contact) : ℝ :=
  ((outgoing E b).map fun e => if e.tgt ∈ C then w e.tgt else 0).sum

/-- Accumulated flux from the non-coincident endpoints at depth `m`. -/
noncomputable def ncFlux (w : Phase × Contact → ℝ) (m : ℕ) (b : Phase × Contact) : ℝ :=
  ((paths E m b).map fun p => if endBase p b ∈ C then 0 else flux E C w (endBase p b)).sum

theorem sum_map_sub' {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem ncMass_step (w : Phase × Contact → ℝ) (m : ℕ) (b : Phase × Contact) :
    ncMass E C w (m + 1) b = ((outgoing E b).map fun e => ncMass E C w m e.tgt).sum := by
  unfold ncMass; rw [sum_paths_succ]; rfl

theorem ncFlux_step (w : Phase × Contact → ℝ) (m : ℕ) (b : Phase × Contact) :
    ncFlux E C w (m + 1) b = ((outgoing E b).map fun e => ncFlux E C w m e.tgt).sum := by
  unfold ncFlux; rw [sum_paths_succ]; rfl

theorem ncMass_zero (w : Phase × Contact → ℝ) (b : Phase × Contact) :
    ncMass E C w 0 b = if b ∈ C then 0 else w b := by
  simp only [ncMass, paths, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; rfl

theorem ncFlux_zero (w : Phase × Contact → ℝ) (b : Phase × Contact) :
    ncFlux E C w 0 b = if b ∈ C then 0 else flux E C w b := by
  simp only [ncFlux, paths, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; rfl

/-- **Exact balance of the realised non-coincident mass.** -/
theorem ncMass_succ (w : Phase × Contact → ℝ) (β : ℝ)
    (hw : ∀ b, ((outgoing E b).map fun e => w e.tgt).sum = β * w b)
    (hC : ∀ e ∈ E, e.src ∈ C → e.tgt ∈ C) :
    ∀ m b, ncMass E C w (m + 1) b = β * ncMass E C w m b - ncFlux E C w m b
  | 0, b => by
    rw [ncMass_step, ncMass_zero, ncFlux_zero]
    simp_rw [ncMass_zero]
    by_cases hb : b ∈ C
    · rw [if_pos hb, if_pos hb, mul_zero, sub_zero]
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      have hsrc : e.src = b := by simpa [outgoing] using (List.mem_filter.1 he).2
      rw [if_pos (hC e (List.mem_filter.1 he).1 (hsrc ▸ hb))]
    · rw [if_neg hb, if_neg hb, ← hw b, flux, ← sum_map_sub']
      congr 1
      refine List.map_congr_left fun e _ => ?_
      by_cases h : e.tgt ∈ C <;> simp [h]
  | m + 1, b => by
    rw [ncMass_step, ncMass_step E C w m b, ncFlux_step, ← List.sum_map_mul_left, ← sum_map_sub']
    congr 1
    exact List.map_congr_left fun e _ => ncMass_succ w β hw hC m e.tgt

theorem ncFlux_nonneg (w : Phase × Contact → ℝ) (hw0 : ∀ b, 0 ≤ w b) (m : ℕ) (b : Phase × Contact) :
    0 ≤ ncFlux E C w m b := by
  unfold ncFlux flux
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
  split_ifs
  · exact le_rfl
  · refine List.sum_nonneg fun y hy => ?_
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hy
    split_ifs
    · exact hw0 _
    · exact le_rfl

/-- **Normalised realised non-coincident mass is non-increasing.** -/
theorem ncMass_antitone (w : Phase × Contact → ℝ) (hw0 : ∀ b, 0 ≤ w b) (β : ℝ) (hβ : 0 < β)
    (hw : ∀ b, ((outgoing E b).map fun e => w e.tgt).sum = β * w b)
    (hC : ∀ e ∈ E, e.src ∈ C → e.tgt ∈ C) (m : ℕ) (b : Phase × Contact) :
    ncMass E C w (m + 1) b / β ^ (m + 1) ≤ ncMass E C w m b / β ^ m := by
  rw [ncMass_succ E C w β hw hC m b, div_le_div_iff₀ (pow_pos hβ _) (pow_pos hβ _), pow_succ]
  have := ncFlux_nonneg E C w hw0 m b
  nlinarith [pow_pos hβ m]

end Realised

/-! ## Integral splitting on the backward conditions -/

section BackwardSplit

variable {d r : ℕ} (Φ : Matrix (Fin d) (Fin n) ℤ) (Ψ : Matrix (Fin r) (Fin n) ℤ)

/-- **Under integral splitting each sheet's backward condition splits.** For `v = t.leftHist − e.leftParikh` (or
the right-sheet analogue), `v ∈ M ℤⁿ` iff its Perron component `π v` lies in `M ℤⁿ` and its passenger component
`v − π v` does; `π v` depends only on the Perron fibre `Φ v`; and whenever the Perron condition holds, some history
with the same Perron fibre (namely `π v`) passes the whole condition. So the passenger can veto a parent, but it
cannot make the backward compatibility of the Perron data depend on hidden coordinates. -/
theorem parent_split (hsplit : IntegralSplit Φ Ψ) (hinj : ∀ v, Φ *ᵥ v = 0 → Ψ *ᵥ v = 0 → v = 0)
    {C : Matrix (Fin d) (Fin d) ℤ} {C' : Matrix (Fin r) (Fin r) ℤ} (hΦ : Φ * M = C * Φ) (hΨ : Ψ * M = C' * Ψ) :
    ∃ π : (Fin n → ℤ) →+ (Fin n → ℤ),
      (∀ v v', Φ *ᵥ v = Φ *ᵥ v' → π v = π v') ∧ (∀ v, Ψ *ᵥ π v = 0) ∧ (∀ v, Φ *ᵥ π v = Φ *ᵥ v) ∧
      (∀ v : Fin n → ℤ, (∃ w, M *ᵥ w = v) ↔ ((∃ a, M *ᵥ a = π v) ∧ (∃ b, M *ᵥ b = v - π v))) ∧
      (∀ v : Fin n → ℤ, (∃ a, M *ᵥ a = π v) → ∃ v', Φ *ᵥ v' = Φ *ᵥ v ∧ ∃ w, M *ᵥ w = v') := by
  obtain ⟨π, hΨπ, hΦπ, hMπ, -⟩ := perron_component (Phase := Unit) (Contact := Unit) M Φ Ψ hsplit hinj hΦ hΨ
  have hdep : ∀ v v', Φ *ᵥ v = Φ *ᵥ v' → π v = π v' := by
    intro v v' h
    have := hinj (π v - π v') (by rw [mulVec_sub, hΦπ, hΦπ, h, sub_self])
      (by rw [mulVec_sub, hΨπ, hΨπ, sub_self])
    exact sub_eq_zero.1 this
  refine ⟨π, hdep, hΨπ, hΦπ, fun v => ⟨?_, ?_⟩, fun v ⟨a, ha⟩ => ⟨π v, hΦπ v, a, ha⟩⟩
  · rintro ⟨w, rfl⟩
    exact ⟨⟨π w, (hMπ w).symm⟩, ⟨w - π w, by rw [mulVec_sub, hMπ]⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨a + b, by rw [mulVec_add, ha, hb]; abel⟩

end BackwardSplit

end Foundations.FiniteAdelicCarrier.Paired
