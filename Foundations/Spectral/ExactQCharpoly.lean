import Mathlib
import Foundations.FaddeevLeVerrierQ

namespace Foundations.Spectral


def qMatrixTrace (n : ℕ)
    (M : Matrix (Fin n) (Fin n) ℚ) : ℚ :=
  (List.finRange n).foldl (fun z i => z + M i i) 0

def qMatrixMul (n : ℕ)
    (M N : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => (List.finRange n).foldl
    (fun z k => z + M i k * N k j) 0

def qMatrixAddScalar (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) (c : ℚ) :
    Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => M i j + (if i = j then c else 0)

def qCharpoly (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) : Array ℚ := Id.run do
  if n = 0 then
    return #[1]
  let mut Mk : Matrix (Fin n) (Fin n) ℚ := M
  let mut ck : ℚ := -qMatrixTrace n Mk
  let mut coeffs : Array ℚ := #[ck]
  for k in [2:n+1] do
    Mk := qMatrixMul n M (qMatrixAddScalar n Mk ck)
    ck := (-qMatrixTrace n Mk) / (k : ℚ)
    coeffs := coeffs.push ck
  return coeffs.reverse.push 1

/-! ### `qCharpoly` correctness

`qCharpoly` is the executable, Q-native Faddeev–LeVerrier characteristic
polynomial. This section proves it actually computes `Matrix.charpoly`,
closing the coupling law without leaving it as an assumed hypothesis. -/

theorem list_foldl_add_gen {α : Type*} (l : List α) (f : α → ℚ) :
    ∀ z : ℚ, l.foldl (fun z i => z + f i) z = z + (l.map f).sum := by
  induction l with
  | nil => intro z; simp
  | cons a l ih =>
      intro z
      rw [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      ring

theorem list_foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℚ) :
    l.foldl (fun z i => z + f i) 0 = (l.map f).sum := by
  rw [list_foldl_add_gen]; ring

theorem qMatrixTrace_eq_trace {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) :
    qMatrixTrace n M = Matrix.trace M := by
  unfold qMatrixTrace Matrix.trace Matrix.diag
  rw [list_foldl_add_eq_sum]
  rw [Finset.sum_eq_multiset_sum]
  congr 1

theorem qMatrixMul_eq_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℚ) :
    qMatrixMul n M N = M * N := by
  funext i j
  unfold qMatrixMul
  simp only [Matrix.of_apply, Matrix.mul_apply]
  rw [list_foldl_add_eq_sum]
  rw [Finset.sum_eq_multiset_sum]
  congr 1

theorem qMatrixAddScalar_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (c : ℚ) :
    qMatrixAddScalar n M c = M + c • (1 : Matrix (Fin n) (Fin n) ℚ) := by
  funext i j
  simp only [qMatrixAddScalar, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- `flvState n M j = (M_{j+1}, c_{j+1})` in the paper/FLV indexing. -/
def flvState (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) : ℕ → Matrix (Fin n) (Fin n) ℚ × ℚ
  | 0 => (M, -qMatrixTrace n M)
  | j + 1 =>
      let s := flvState n M j
      let Mnew := qMatrixMul n M (qMatrixAddScalar n s.1 s.2)
      (Mnew, -qMatrixTrace n Mnew / ((j + 2 : ℕ) : ℚ))

theorem list_forIn_yield_eq_foldl {α β : Type*} (l : List α) (g : α → β → β) (init : β) :
    forIn (m := Id) l init (fun a b => .yield (g a b)) = l.foldl (fun b a => g a b) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih => simp only [List.forIn_cons]; exact ih (g a init)

theorem qCharpoly_loop_state (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) (m : ℕ) :
    (List.range' 2 m 1).foldl
      (fun s (k : ℕ) => (qMatrixMul n M (qMatrixAddScalar n s.1 s.2.1),
        -qMatrixTrace n (qMatrixMul n M (qMatrixAddScalar n s.1 s.2.1)) / (k : ℚ),
        s.2.2.push (-qMatrixTrace n (qMatrixMul n M (qMatrixAddScalar n s.1 s.2.1)) / (k : ℚ))))
      (M, -qMatrixTrace n M, (#[-qMatrixTrace n M] : Array ℚ))
    = ((flvState n M m).1, (flvState n M m).2,
        ((List.range (m + 1)).map (fun j => (flvState n M j).2)).toArray) := by
  induction m with
  | zero => simp [flvState]
  | succ m ih =>
      have hstep : List.range' 2 (m + 1) 1 = List.range' 2 m 1 ++ [2 + m] := by
        rw [← List.range'_append_1 (s := 2) (m := m) (n := 1)]
        simp
      rw [hstep, List.foldl_append, ih]
      simp only [List.foldl_cons, List.foldl_nil, flvState]
      have hcast : ((2 + m : ℕ) : ℚ) = ((m + 2 : ℕ) : ℚ) := by push_cast; ring
      rw [hcast]
      simp only [Prod.mk.injEq, true_and, and_true]
      rw [← Array.toList_inj]
      simp [Array.push, List.range_succ, flvState]

theorem qCharpoly_eq_fold (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) (hn : n ≠ 0) :
    qCharpoly n M =
      (((List.range' 2 (n - 1) 1).foldl
        (fun s (k : ℕ) => (qMatrixMul n M (qMatrixAddScalar n s.1 s.2.1),
          -qMatrixTrace n (qMatrixMul n M (qMatrixAddScalar n s.1 s.2.1)) / (k : ℚ),
          s.2.2.push (-qMatrixTrace n (qMatrixMul n M (qMatrixAddScalar n s.1 s.2.1)) / (k : ℚ))))
        (M, -qMatrixTrace n M, (#[-qMatrixTrace n M] : Array ℚ))).2.2).reverse.push 1 := by
  unfold qCharpoly
  simp only [hn, if_neg, not_false_iff, Id.run, bind, pure]
  simp
  rw [list_forIn_yield_eq_foldl]

theorem qCharpoly_loop_state_full (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) (hn : n ≠ 0) :
    qCharpoly n M =
      (((List.range n).map (fun j => (flvState n M j).2)).toArray).reverse.push 1 := by
  rw [qCharpoly_eq_fold n M hn]
  have hn1 : n - 1 + 1 = n := by omega
  have key := qCharpoly_loop_state n M (n - 1)
  rw [hn1] at key
  rw [key]

def flvMseq (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  (flvState n M (k - 1)).1

def flvC (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) : ℚ :=
  (flvState n M (k - 1)).2

theorem flvC_eq_charpoly_coeff (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) (hn : 0 < n) :
    ∀ k, 1 ≤ k → k ≤ n →
      flvC n M k = (Matrix.charpoly M).coeff (n - k) ∧
      flvMseq n M k = Foundations.FaddeevLeVerrierQ.adjCoeff M (n - k) * M := by
  apply Foundations.FaddeevLeVerrierQ.flv_abstract_correctness M hn (flvMseq n M) (flvC n M)
  · show (flvState n M 0).1 = M
    simp [flvState]
  · show (flvState n M 0).2 = -Matrix.trace ((flvState n M 0).1)
    simp only [flvState, ← qMatrixTrace_eq_trace]
  · intro k hk
    show (flvState n M (k+1-1)).1 = M * ((flvState n M (k-1)).1 + (flvState n M (k-1)).2 • 1)
    rw [show k + 1 - 1 = (k - 1) + 1 from by omega, flvState]
    simp only
    rw [qMatrixMul_eq_mul, qMatrixAddScalar_eq]
  · intro k hk
    show (flvState n M (k-1)).2 = -Matrix.trace ((flvState n M (k-1)).1) / (k:ℚ)
    rw [show k - 1 = (k - 2) + 1 from by omega, flvState]
    simp only
    have hcast : ((k - 2 : ℕ) + 2 : ℕ) = k := by omega
    rw [show ((((k-2:ℕ):ℕ) + 2 : ℕ) : ℚ) = (k:ℚ) from by rw [hcast]]
    rw [qMatrixMul_eq_mul, qMatrixAddScalar_eq, qMatrixTrace_eq_trace]

/-- The core correctness theorem: `qCharpoly` reproduces `Matrix.charpoly`'s
coefficients exactly, index by index. This closes only the executable
characteristic-polynomial calculation. It does not assert that an arbitrary
schema's independently supplied power basis has those coefficients; that
coupling belongs to a constructor whose basis is derived from its emitted
incidence law. -/
theorem qCharpoly_getD_eq_charpoly_coeff (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) (hn : 0 < n)
    (i : ℕ) (hi : i ≤ n) :
    (qCharpoly n M).getD i 0 = (Matrix.charpoly M).coeff i := by
  rw [qCharpoly_loop_state_full n M hn.ne']
  rcases eq_or_lt_of_le hi with hin | hin
  · have hcoeff1 : (Matrix.charpoly M).coeff i = 1 := by
      have hdeg : (Matrix.charpoly M).natDegree = n := by
        rw [Matrix.charpoly_natDegree_eq_dim]; exact Fintype.card_fin n
      have heq : (Matrix.charpoly M).natDegree = i := hdeg.trans hin.symm
      have h1 := (Matrix.charpoly_monic M).coeff_natDegree
      rwa [heq] at h1
    rw [hcoeff1]
    simp [Array.getD, Array.push, List.getD_eq_getElem?_getD, hin]
  · have hkey := flvC_eq_charpoly_coeff n M hn (n - i) (by omega) (by omega)
    have hidx : n - (n - i) = i := by omega
    rw [hidx] at hkey
    have hval : (flvState n M (n - i - 1)).2 = (Matrix.charpoly M).coeff i := by
      have : flvC n M (n - i) = (flvState n M (n - i - 1)).2 := rfl
      rw [← this]; exact hkey.1
    have hlen : ((List.range n).map (fun j => (flvState n M j).2)).reverse.length = n := by
      simp
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_push]
    have hsize : ((List.map (fun j => (flvState n M j).2) (List.range n)).toArray.reverse.size)
        = n := by simp
    rw [if_neg (by omega)]
    simp only [List.reverse_toArray, List.getElem?_toArray]
    rw [List.getElem?_reverse (by simpa using hin)]
    simp only [List.length_map, List.length_range]
    rw [List.getElem?_map, List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.getD_some]
    rw [show n - 1 - i = n - i - 1 from by omega]
    exact hval



end Foundations.Spectral
