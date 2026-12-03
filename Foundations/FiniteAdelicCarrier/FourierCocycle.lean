import Foundations.Substitutions.Dynamics.TrapSegmentBalance
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The Fourier matrix cocycle on the lifted lattice (power control)

For a substitution `σ` on `n` letters (any `n`, no unit or irreducibility assumption) and a frequency
`κ ∈ ℝⁿ`, the letter-resolved exponential sum of a word over its lifted lattice vertices is

  `ftr κ w a = Σ_{j : w_j = a} e(κ · ab(w[<j]))`,  `e(t) = exp(2πi t)`.

* `ftr_append`: `ftr κ (u ++ v) = ftr κ u + e(κ · ab u) • ftr κ v`.
* `ftr_image` (the cocycle): `ftr κ σ(w) = B(κ) ·ᵥ ftr (Mᵀ κ) w`, with `B(κ)_{ac} = ftr κ σ(c) a`.
* `ftr_iter`: `ftr κ σᵐ(b) = B(κ) B(Mᵀκ) ⋯ B(M^{T(m-1)}κ) e_b` — the powers of the substitution are carried exactly by
  the cocycle over the toral map `κ ↦ Mᵀ κ` (finite-place frequencies `(Mᵀ)⁻ᵐ ℤⁿ` for nonunits, stable directions
  for the conjugates).
-/

namespace Foundations.FiniteAdelicCarrier.Fourier

open PisotSpec PisotSpec.Subst Complex Matrix

variable {n : ℕ}

/-- `e(t) = exp(2πi t)`. -/
noncomputable def ex (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * I * t)

theorem ex_zero : ex 0 = 1 := by simp [ex]

theorem ex_add (s t : ℝ) : ex (s + t) = ex s * ex t := by
  simp only [ex, ofReal_add, mul_add, Complex.exp_add]

/-- The pairing of a frequency with a lattice vector. -/
def pair (κ : Fin n → ℝ) (v : Fin n → ℤ) : ℝ := ∑ a, κ a * (v a : ℝ)

theorem pair_add (κ : Fin n → ℝ) (u v : Fin n → ℤ) : pair κ (u + v) = pair κ u + pair κ v := by
  simp [pair, mul_add, Finset.sum_add_distrib]

theorem pair_zero (κ : Fin n → ℝ) : pair κ 0 = 0 := by simp [pair]

/-- Letter-resolved exponential sum of a word over its lifted vertices. -/
noncomputable def ftr (κ : Fin n → ℝ) : List (Fin n) → (Fin n → ℂ)
  | [] => 0
  | c :: w => Pi.single c 1 + ex (pair κ (Pi.single c 1)) • ftr κ w

theorem ab_cons' (c : Fin n) (w : List (Fin n)) : ab (c :: w) = Pi.single c 1 + ab w := by
  funext a
  simp only [ab, List.count_cons, Pi.add_apply, Pi.single_apply]
  by_cases h : a = c
  · subst h; simp; ring
  · have : (c == a) = false := by simpa [beq_iff_eq] using Ne.symm h
    simp [this, h]

theorem ab_append' (u v : List (Fin n)) : ab (u ++ v) = ab u + ab v := by
  funext a; simp [ab, List.count_append]

/-- **Concatenation.** -/
theorem ftr_append (κ : Fin n → ℝ) (u v : List (Fin n)) :
    ftr κ (u ++ v) = ftr κ u + ex (pair κ (ab u)) • ftr κ v := by
  induction u with
  | nil => simp [ftr, ab, pair, ex_zero]
  | cons c u ih =>
    simp only [List.cons_append, ftr, ih, ab_cons', pair_add, ex_add, smul_add, smul_smul]
    abel

variable (σ : Subst n)

/-- The Fourier matrix: `B(κ)_{ac} = ftr κ σ(c) a`. -/
noncomputable def fmat (κ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ := fun a c => ftr κ (σ.img c) a

/-- The transposed incidence action on frequencies: `(Mᵀ κ)_c = Σ_a κ_a M_{ac}`. -/
def tact (κ : Fin n → ℝ) : Fin n → ℝ := fun c => ∑ a, κ a * (σ.mat a c : ℝ)

theorem pair_tact (κ : Fin n → ℝ) (v : Fin n → ℤ) : pair (tact σ κ) v = pair κ (σ.mat *ᵥ v) := by
  simp only [pair, tact, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring

theorem ab_img (c : Fin n) : ab (σ.img c) = σ.mat *ᵥ Pi.single c 1 := by
  funext a; simp [ab, mat, mulVec, dotProduct, Pi.single_apply]

theorem ab_flatMap (w : List (Fin n)) : ab (w.flatMap σ.img) = σ.mat *ᵥ ab w := by
  induction w with
  | nil => funext a; simp [ab, mulVec, dotProduct]
  | cons c w ih => rw [List.flatMap_cons, ab_append', ih, ab_img, ab_cons', mulVec_add]

/-- **The Fourier matrix cocycle.** -/
theorem ftr_image (κ : Fin n → ℝ) (w : List (Fin n)) :
    ftr κ (w.flatMap σ.img) = fmat σ κ *ᵥ ftr (tact σ κ) w := by
  induction w with
  | nil => funext a; simp [ftr, mulVec]
  | cons c w ih =>
    rw [List.flatMap_cons, ftr_append, ih, ab_img, ← pair_tact]
    simp only [ftr, mulVec_add, mulVec_smul]
    congr 1
    funext a
    simp [fmat, mulVec, dotProduct, Pi.single_apply]

/-- The Fourier readout of the difference between two directed word
chains, translated by the original relative count vector. -/
noncomputable def translatedChainFourier (κ : Fin n → ℝ) (d : Fin n → ℤ)
    (x y : List (Fin n)) : Fin n → ℂ :=
  ftr κ x - ex (pair κ d) • ftr κ y

/-- Changing only the relative count lift isolates the action of that
change on the already present word chain. -/
theorem translatedChainFourier_shift_defect (κ : Fin n → ℝ) (d k : Fin n → ℤ)
    (x y : List (Fin n)) :
    translatedChainFourier κ (d + k) x y - translatedChainFourier κ d x y =
      (ex (pair κ d) * (1 - ex (pair κ k))) • ftr κ y := by
  funext a
  simp only [translatedChainFourier, pair_add, ex_add, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- A phase factor acts on this readout exactly when it is nontrivial
on the shift and the second word has a signal at that phase. -/
theorem translatedChainFourier_shift_inactive_iff (κ : Fin n → ℝ) (d k : Fin n → ℤ)
    (x y : List (Fin n)) :
    translatedChainFourier κ (d + k) x y = translatedChainFourier κ d x y ↔
      ex (pair κ k) = 1 ∨ ftr κ y = 0 := by
  rw [← sub_eq_zero, translatedChainFourier_shift_defect, smul_eq_zero,
    mul_eq_zero]
  have hne : ex (pair κ d) ≠ 0 := by simp [ex]
  simp only [hne, false_or, sub_eq_zero]
  exact or_congr eq_comm Iff.rfl

/-- The native count action moves the phase, while the indexed
occurrences supply the Fourier matrix on the chain difference. -/
theorem translatedChainFourier_image (κ : Fin n → ℝ) (d : Fin n → ℤ)
    (x y : List (Fin n)) :
    translatedChainFourier κ (σ.mat *ᵥ d) (x.flatMap σ.img) (y.flatMap σ.img) =
      fmat σ κ *ᵥ translatedChainFourier (tact σ κ) d x y := by
  unfold translatedChainFourier
  rw [ftr_image, ftr_image, ← pair_tact, mulVec_sub, mulVec_smul]

/-- Moving both cuts inside their literal period words changes the
translated witness by one known phase. The shifts are retained. -/
theorem translatedChainFourier_cyclic_change (κ : Fin n → ℝ)
    (d d' : Fin n → ℤ) (c e x y x' y' : List (Fin n))
    (hx : c ++ x' = x ++ c) (hy : e ++ y' = y ++ e)
    (hperiod : ab x = ab y) (hχ : ex (pair κ (ab x)) = 1)
    (hd : ab c + d' = d + ab e) :
    ex (pair κ (ab c)) • translatedChainFourier κ d' x' y' =
      translatedChainFourier κ d x y := by
  have hrot (p q q' : List (Fin n)) (h : p ++ q' = q ++ p)
      (hq : ex (pair κ (ab q)) = 1) :
      ex (pair κ (ab p)) • ftr κ q' = ftr κ q := by
    have hp := congrArg (ftr κ) h
    rw [ftr_append, ftr_append, hq, one_smul] at hp
    exact add_left_cancel (hp.trans (add_comm _ _))
  have hp : ex (pair κ (ab c)) * ex (pair κ d') =
      ex (pair κ d) * ex (pair κ (ab e)) := by
    simpa only [pair_add, ex_add] using congrArg (fun v => ex (pair κ v)) hd
  unfold translatedChainFourier
  rw [smul_sub, hrot c x x' hx hχ, smul_smul, hp, ← smul_smul,
    hrot e y y' hy (hperiod ▸ hχ)]

theorem ftr_zero_counts (w : List (Fin n)) :
    ftr (0 : Fin n → ℝ) w = fun a => (ab w a : ℂ) := by
  induction w with
  | nil => ext a; simp [ftr, ab]
  | cons c w ih =>
    simp only [ftr, ih, show pair (0 : Fin n → ℝ) (Pi.single c 1) = 0 by simp [pair],
      ex_zero, one_smul, ab_cons', Pi.add_apply, Int.cast_add]
    funext a
    simp [Pi.single_apply]

/-- The unweighted character vanishes for equal period counts. -/
theorem translatedChainFourier_zero_of_balanced (d : Fin n → ℤ) (x y : List (Fin n))
    (h : ab x = ab y) :
    translatedChainFourier 0 d x y = 0 := by
  simp [translatedChainFourier, ftr_zero_counts, pair, ex_zero, h]

/-- Summing the boundary of all directed edges telescopes to the two
ends of the word. This holds at every phase. -/
theorem ftr_edge_boundary (κ : Fin n → ℝ) (w : List (Fin n)) :
    (∑ a, (ex (pair κ (Pi.single a 1)) - 1) * ftr κ w a) =
      ex (pair κ (ab w)) - 1 := by
  induction w with
  | nil => simp [ftr, ab, pair, ex_zero]
  | cons c w ih =>
    let D (a : Fin n) := ex (pair κ (Pi.single a 1)) - 1
    change (∑ a, D a * ftr κ (c :: w) a) = _
    have hsingle : (∑ a, D a * (Pi.single c (1 : ℂ) : Fin n → ℂ) a) = D c := by
      simp [Pi.single_apply]
    simp only [ftr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib]
    rw [hsingle]
    have hsum : (∑ a, D a * (ex (pair κ (Pi.single c 1)) * ftr κ w a)) =
        ex (pair κ (Pi.single c 1)) * ∑ a, D a * ftr κ w a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [hsum, show (∑ a, D a * ftr κ w a) = _ from ih, ab_cons', pair_add, ex_add]
    unfold D
    ring

/-- A translated difference of equal-period cycles has zero boundary
at the period characters, including nontrivial characters. -/
theorem translatedChainFourier_edge_boundary (κ : Fin n → ℝ) (d : Fin n → ℤ)
    (x y : List (Fin n)) (hperiod : ab x = ab y) (hχ : ex (pair κ (ab x)) = 1) :
    (∑ a, (ex (pair κ (Pi.single a 1)) - 1) * translatedChainFourier κ d x y a) = 0 := by
  let D (a : Fin n) := ex (pair κ (Pi.single a 1)) - 1
  change (∑ a, D a * translatedChainFourier κ d x y a) = 0
  have hs (w : List (Fin n)) :
      (∑ a, D a * (ex (pair κ d) * ftr κ w a)) =
        ex (pair κ d) * ∑ a, D a * ftr κ w a := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [translatedChainFourier, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    mul_sub, Finset.sum_sub_distrib]
  rw [hs y, show (∑ a, D a * ftr κ x a) = _ from ftr_edge_boundary κ x,
    show (∑ a, D a * ftr κ y a) = _ from ftr_edge_boundary κ y,
    ← hperiod, hχ]
  simp

/-- Iterated transposed action. -/
def tactN (κ : Fin n → ℝ) : ℕ → (Fin n → ℝ)
  | 0 => κ
  | m + 1 => tactN (tact σ κ) m

/-- The cocycle product `B(κ) B(Mᵀκ) ⋯ B(M^{T(m-1)}κ)`. -/
noncomputable def fprod (κ : Fin n → ℝ) : ℕ → Matrix (Fin n) (Fin n) ℂ
  | 0 => 1
  | m + 1 => fmat σ κ * fprod (tact σ κ) m

theorem ftr_single (κ : Fin n → ℝ) (b : Fin n) : ftr κ [b] = Pi.single b 1 := by
  simp [ftr]

/-- **Powers through the cocycle.** `ftr κ σᵐ(b) = B(κ) B(Mᵀκ) ⋯ B(M^{T(m−1)}κ) e_b`. -/
theorem ftr_iter (m : ℕ) : ∀ (κ : Fin n → ℝ) (b : Fin n),
    ftr κ (σ.iter m b) = fprod σ κ m *ᵥ Pi.single b 1 := by
  induction m with
  | zero =>
    intro κ b
    show ftr κ [b] = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ Pi.single b 1
    rw [one_mulVec, ftr_single]
  | succ m ih =>
    intro κ b
    have e : σ.iter (m + 1) b = (σ.iter m b).flatMap σ.img := rfl
    rw [e, ftr_image, ih, mulVec_mulVec]
    rfl

end Foundations.FiniteAdelicCarrier.Fourier
