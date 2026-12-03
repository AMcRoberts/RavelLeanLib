import Foundations.Substitutions.Dynamics.TwoLetterLoopArea

/-!
# The strip identity and the area lower bound

For two step sequences `s, t` started at `p, q`, the loop `L_N` = (the first `N` plus steps) · (connector
`Q_N − P_N`) · (the first `N` minus steps, reversed and negated) · (connector `p − q`) has Lévy area
`Σ_{i<N} (sᵢ × cᵢ + sᵢ × tᵢ + tᵢ × cᵢ)`, `cᵢ = Q_i − P_i` (`larea_loop`): the shoelace sum over level strips.
When the connectors are antidiagonal (vertices on a common level), `sᵢ × cᵢ = tᵢ × cᵢ = −dᵢ/2` with
`dᵢ = hgt Pᵢ − hgt Qᵢ`, so `larea L_N = Σ (−dᵢ + sᵢ × tᵢ)`; with planarity, `|larea L_N| ≥ N`
(`larea_loop_lower`).
-/

namespace PisotSpec

namespace TwoLetter

variable (s t : ℕ → ℤ × ℤ) (p q : ℤ × ℤ)

def stepsUpTo (f : ℕ → ℤ × ℤ) (N : ℕ) : List (ℤ × ℤ) := (List.range N).map f

def P (N : ℕ) : ℤ × ℤ := p + vsum (stepsUpTo s N)

def Q (N : ℕ) : ℤ × ℤ := q + vsum (stepsUpTo t N)

/-- The loop of the first `N` levels. -/
def loop (N : ℕ) : List (ℤ × ℤ) :=
  stepsUpTo s N ++ [Q t q N - P s p N] ++ ((stepsUpTo t N).map Neg.neg).reverse ++ [p - q]

theorem stepsUpTo_succ (f : ℕ → ℤ × ℤ) (N : ℕ) : stepsUpTo f (N + 1) = stepsUpTo f N ++ [f N] := by
  simp [stepsUpTo, List.range_succ]

theorem vsum_stepsUpTo_succ (f : ℕ → ℤ × ℤ) (N : ℕ) :
    vsum (stepsUpTo f (N + 1)) = vsum (stepsUpTo f N) + f N := by
  rw [stepsUpTo_succ, vsum_append]; simp [vsum]

theorem larea_stepsUpTo_succ (f : ℕ → ℤ × ℤ) (N : ℕ) :
    larea (stepsUpTo f (N + 1)) = larea (stepsUpTo f N) + cross (vsum (stepsUpTo f N)) (f N) := by
  rw [stepsUpTo_succ, larea_append, larea_single]; simp [vsum]

/-- Closed form of the loop area. -/
theorem larea_loop_closed (N : ℕ) :
    larea (loop s t p q N) =
      larea (stepsUpTo s N) - larea (stepsUpTo t N)
      + cross (vsum (stepsUpTo s N)) (Q t q N - P s p N)
      - cross (vsum (stepsUpTo s N)) (vsum (stepsUpTo t N))
      + cross (vsum (stepsUpTo s N)) (p - q)
      - cross (Q t q N - P s p N) (vsum (stepsUpTo t N))
      + cross (Q t q N - P s p N) (p - q)
      - cross (vsum (stepsUpTo t N)) (p - q) := by
  simp only [loop, larea_append, larea_single, larea_revneg, vsum_append, vsum_reverse, vsum_map_neg, vsum,
    add_zero, cross_add_left, cross_neg_left, cross_neg_right]
  ring

/-- **Strip identity.** -/
theorem larea_loop (N : ℕ) :
    larea (loop s t p q N) = ∑ i ∈ Finset.range N,
      (cross (s i) (Q t q i - P s p i) + cross (s i) (t i) + cross (t i) (Q t q i - P s p i)) := by
  induction N with
  | zero =>
    rw [larea_loop_closed]
    simp [stepsUpTo, larea, vsum, P, Q, cross]; ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih, larea_loop_closed, larea_loop_closed]
    simp only [P, Q, larea_stepsUpTo_succ, vsum_stepsUpTo_succ]
    simp only [cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    ring

/-- On an antidiagonal connector, a unit step crosses to minus half the height difference. -/
theorem cross_step_antidiag (a : Fin 2) (c : ℤ × ℤ) (hc : c.1 + c.2 = 0) : cross (step a) c = -c.1 := by
  fin_cases a <;> simp [step, cross] <;> linarith


/-- The step sequence of a word (zero past its end). -/
def wordStep (w : List (Fin 2)) (i : ℕ) : ℤ × ℤ := if h : i < w.length then step w[i] else 0

theorem vert_eq_P (w : List (Fin 2)) (p : ℤ × ℤ) (i : ℕ) : vert p w i = P (wordStep w) p i := by
  induction i with
  | zero => simp [vert, P, stepsUpTo, vsum]
  | succ i ih =>
    simp only [vert, ih, P, vsum_stepsUpTo_succ, wordStep]
    abel

theorem cross_step_step (a b : Fin 2) : cross (step a) (step b) ≤ 1 ∧ -1 ≤ cross (step a) (step b) := by
  fin_cases a <;> fin_cases b <;> simp [step, cross]

/-- **Area lower bound.** Two paths of length `≥ N` started on a common level and sharing no vertex on the
first `N + 1` levels bound a loop of Lévy area at least `N` in absolute value. -/
theorem larea_loop_lower (w w' : List (Fin 2)) (p q : ℤ × ℤ) (N : ℕ) (hN : N ≤ w.length)
    (hN' : N ≤ w'.length) (hpq : lvl p = lvl q) (hdis : ∀ i ≤ N, vert p w i ≠ vert q w' i) :
    (N : ℤ) ≤ |larea (loop (wordStep w) (wordStep w') p q N)| := by
  set s := wordStep w
  set t := wordStep w'
  rw [larea_loop]
  -- per-level terms
  have hterm : ∀ i < N, cross (s i) (Q t q i - P s p i) + cross (s i) (t i) + cross (t i) (Q t q i - P s p i)
      = -(hgt (vert p w i) - hgt (vert q w' i)) + cross (s i) (t i) := by
    intro i hi
    have hwi : i < w.length := by omega
    have hwi' : i < w'.length := by omega
    have hlv : lvl (vert p w i) = lvl (vert q w' i) := by
      rw [lvl_vert p w i (by omega), lvl_vert q w' i (by omega), hpq]
    have hP : P s p i = vert p w i := (vert_eq_P w p i).symm
    have hQ : Q t q i = vert q w' i := by rw [vert_eq_P]; rfl
    rw [hP, hQ]
    set c := vert q w' i - vert p w i with hc
    have hanti : c.1 + c.2 = 0 := by
      simp only [lvl] at hlv
      simp only [hc, Prod.fst_sub, Prod.snd_sub]; linarith
    have hs : s i = step w[i] := by simp [s, wordStep, hwi]
    have ht : t i = step w'[i] := by simp [t, wordStep, hwi']
    rw [hs, ht, cross_step_antidiag _ c hanti, cross_step_antidiag _ c hanti]
    simp only [hgt, hc, Prod.fst_sub, Prod.snd_sub] at hanti ⊢
    linarith
  rw [Finset.sum_congr rfl (fun i hi => hterm i (Finset.mem_range.1 hi))]
  have hbd : ∀ i < N, cross (s i) (t i) ≤ 1 ∧ -1 ≤ cross (s i) (t i) := by
    intro i hi
    have hwi : i < w.length := by omega
    have hwi' : i < w'.length := by omega
    have hs : s i = step w[i] := by simp [s, wordStep, hwi]
    have ht : t i = step w'[i] := by simp [t, wordStep, hwi']
    rw [hs, ht]; exact cross_step_step _ _
  rcases height_gap_sign p q w w' N hN hN' hpq hdis with hg | hg
  · have : ∑ i ∈ Finset.range N, (-(hgt (vert p w i) - hgt (vert q w' i)) + cross (s i) (t i)) ≤ -(N : ℤ) := by
      have := Finset.sum_le_sum (s := Finset.range N) (g := fun _ => (-1 : ℤ))
        (f := fun i => -(hgt (vert p w i) - hgt (vert q w' i)) + cross (s i) (t i))
        (fun i hi => by
          have h1 := hg i (by simp at hi; omega)
          have h2 := (hbd i (by simpa using hi)).1
          linarith)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
      push_cast at this; linarith
    have habs := neg_le_abs (∑ i ∈ Finset.range N, (-(hgt (vert p w i) - hgt (vert q w' i)) + cross (s i) (t i)))
    linarith
  · have : (N : ℤ) ≤ ∑ i ∈ Finset.range N, (-(hgt (vert p w i) - hgt (vert q w' i)) + cross (s i) (t i)) := by
      have := Finset.sum_le_sum (s := Finset.range N) (f := fun _ => (1 : ℤ))
        (g := fun i => -(hgt (vert p w i) - hgt (vert q w' i)) + cross (s i) (t i))
        (fun i hi => by
          have h1 := hg i (by simp at hi; omega)
          have h2 := (hbd i (by simpa using hi)).2
          linarith)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
      push_cast at this; linarith
    exact this.trans (le_abs_self _)

end TwoLetter

end PisotSpec
