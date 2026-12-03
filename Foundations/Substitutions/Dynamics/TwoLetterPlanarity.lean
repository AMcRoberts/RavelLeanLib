import Mathlib

/-!
# Planarity of two-letter lattice paths

The step of the two-letter seam argument that uses integrality: two monotone lattice paths in `ℤ²` (steps
`e₀ = (1,0)`, `e₁ = (0,1)`) on the same grid can only change sides at a shared vertex.

Index both paths by antidiagonal level (coordinate sum). On a common level the heights `h = v₂ − v₁` of the
two vertices differ by an even number, and one step changes the difference by `0` or `±2`. So if the paths
share no vertex, the height difference never vanishes, keeps one sign, and has absolute value `≥ 2` at every
level (`height_gap_sign`); its sum over `N + 1` levels has absolute value `≥ 2 (N + 1)` (`height_gap_sum`).
Paths on shifted grids (the virtual traps) have no such constraint: the parity argument is exactly where the
lattice property of the offsets enters.
-/

namespace PisotSpec

namespace TwoLetter

/-- Unit step of a letter. -/
def step (a : Fin 2) : ℤ × ℤ := if a = 0 then (1, 0) else (0, 1)

/-- The `i`-th vertex of the path of `w` started at `p`. -/
def vert (p : ℤ × ℤ) (w : List (Fin 2)) : ℕ → ℤ × ℤ
  | 0 => p
  | i + 1 => vert p w i + (if h : i < w.length then step w[i] else 0)

def lvl (v : ℤ × ℤ) : ℤ := v.1 + v.2

def hgt (v : ℤ × ℤ) : ℤ := v.2 - v.1

theorem lvl_step (a : Fin 2) : lvl (step a) = 1 := by
  fin_cases a <;> simp [step, lvl]

theorem hgt_step (a : Fin 2) : hgt (step a) = 1 ∨ hgt (step a) = -1 := by
  fin_cases a <;> simp [step, hgt]

theorem lvl_add (u v : ℤ × ℤ) : lvl (u + v) = lvl u + lvl v := by
  simp [lvl, Prod.fst_add, Prod.snd_add]; ring

theorem hgt_add (u v : ℤ × ℤ) : hgt (u + v) = hgt u + hgt v := by
  simp [hgt, Prod.fst_add, Prod.snd_add]; ring

theorem lvl_vert (p : ℤ × ℤ) (w : List (Fin 2)) (i : ℕ) (hi : i ≤ w.length) :
    lvl (vert p w i) = lvl p + i := by
  induction i with
  | zero => simp [vert]
  | succ i ih =>
    have hi' : i < w.length := by omega
    simp only [vert, dif_pos hi', lvl_add, lvl_step, ih (by omega)]
    push_cast; ring

/-- Height differences on a common level are even. -/
theorem hgt_parity (u v : ℤ × ℤ) (h : lvl u = lvl v) : Even (hgt u - hgt v) := by
  simp only [lvl, hgt] at *
  exact ⟨v.1 - u.1, by omega⟩

/-- Two vertices on a common level with the same height coincide. -/
theorem eq_of_hgt (u v : ℤ × ℤ) (hl : lvl u = lvl v) (hh : hgt u = hgt v) : u = v := by
  simp only [lvl, hgt] at hl hh
  ext <;> omega

/-- **Planarity.** Two paths of equal length started on a common level that share no vertex keep their
height difference on one side, at least `2` away from `0`. -/
theorem height_gap_sign (p q : ℤ × ℤ) (w w' : List (Fin 2)) (N : ℕ) (hN : N ≤ w.length)
    (hN' : N ≤ w'.length) (hpq : lvl p = lvl q)
    (hdis : ∀ i ≤ N, vert p w i ≠ vert q w' i) :
    (∀ i ≤ N, 2 ≤ hgt (vert p w i) - hgt (vert q w' i)) ∨
      (∀ i ≤ N, hgt (vert p w i) - hgt (vert q w' i) ≤ -2) := by
  set d : ℕ → ℤ := fun i => hgt (vert p w i) - hgt (vert q w' i) with hd
  have hlv : ∀ i ≤ N, lvl (vert p w i) = lvl (vert q w' i) := fun i hi => by
    rw [lvl_vert p w i (by omega), lvl_vert q w' i (by omega), hpq]
  have heven : ∀ i ≤ N, Even (d i) := fun i hi => hgt_parity _ _ (hlv i hi)
  have hne : ∀ i ≤ N, d i ≠ 0 := fun i hi h0 =>
    hdis i hi (eq_of_hgt _ _ (hlv i hi) (by simp only [hd] at h0; omega))
  have hbig : ∀ i ≤ N, 2 ≤ d i ∨ d i ≤ -2 := fun i hi => by
    obtain ⟨r, hr⟩ := heven i hi
    have := hne i hi
    omega
  have hstep : ∀ i < N, d (i + 1) - d i ≤ 2 ∧ -2 ≤ d (i + 1) - d i := fun i hi => by
    have h1 : i < w.length := by omega
    have h2 : i < w'.length := by omega
    simp only [hd, vert, dif_pos h1, dif_pos h2, hgt_add]
    rcases hgt_step w[i] with a | a <;> rcases hgt_step w'[i] with b | b <;> rw [a, b] <;> omega
  -- the sign is constant
  show (∀ i ≤ N, 2 ≤ d i) ∨ (∀ i ≤ N, d i ≤ -2)
  rcases hbig 0 (Nat.zero_le _) with h0 | h0
  · left
    intro i hi
    induction i with
    | zero => exact h0
    | succ i ih =>
      have ihi := ih (by omega)
      have hs := hstep i (by omega)
      rcases hbig (i + 1) hi with h | h
      · exact h
      · omega
  · right
    intro i hi
    induction i with
    | zero => exact h0
    | succ i ih =>
      have ihi := ih (by omega)
      have hs := hstep i (by omega)
      rcases hbig (i + 1) hi with h | h
      · omega
      · exact h

/-- **Area lower bound.** Under the hypotheses of `height_gap_sign`, the summed height difference over the
`N + 1` common levels has absolute value at least `2 (N + 1)`. -/
theorem height_gap_sum (p q : ℤ × ℤ) (w w' : List (Fin 2)) (N : ℕ) (hN : N ≤ w.length)
    (hN' : N ≤ w'.length) (hpq : lvl p = lvl q)
    (hdis : ∀ i ≤ N, vert p w i ≠ vert q w' i) :
    2 * ((N : ℤ) + 1) ≤ |∑ i ∈ Finset.range (N + 1), (hgt (vert p w i) - hgt (vert q w' i))| := by
  rcases height_gap_sign p q w w' N hN hN' hpq hdis with h | h
  · have hs : 2 * ((N : ℤ) + 1) ≤ ∑ i ∈ Finset.range (N + 1), (hgt (vert p w i) - hgt (vert q w' i)) := by
      have := Finset.sum_le_sum (s := Finset.range (N + 1)) (f := fun _ => (2 : ℤ))
        (g := fun i => hgt (vert p w i) - hgt (vert q w' i))
        (fun i hi => h i (by simp at hi; omega))
      simpa [mul_comm] using this
    exact hs.trans (le_abs_self _)
  · have hs : ∑ i ∈ Finset.range (N + 1), (hgt (vert p w i) - hgt (vert q w' i)) ≤ -(2 * ((N : ℤ) + 1)) := by
      have := Finset.sum_le_sum (s := Finset.range (N + 1)) (g := fun _ => (-2 : ℤ))
        (f := fun i => hgt (vert p w i) - hgt (vert q w' i))
        (fun i hi => h i (by simp at hi; omega))
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
      push_cast at this
      linarith
    rw [abs_of_neg (by linarith)]
    linarith

end TwoLetter

end PisotSpec
