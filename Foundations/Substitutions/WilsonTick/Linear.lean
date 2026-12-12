import Foundations.Substitutions.WilsonTick.Plaquette

/-! Signed first variation of the conditional center at the flat background.

One color of Lie-algebra link variables `A : links → ℝ` (at first order the three SU(2) colors
decouple). The oriented plaquette coboundary is `d₁ A p = ∑ₖ sₖ A(link p k)`, with `sₖ = -1` on
backward steps. The quadratic action is `Q A = ∑_p (d₁ A p)²`.

* `Q_update`: exact expansion in one link,
  `Q (A with A_e := t) = Q A + 2 (t - A_e) (d₁ᵀ d₁ A)_e + (t - A_e)² D_e`,
  with `D_e = ∑_p (∑_{k : link p k = e} sₖ)²` (the incident-face diagonal).
* `center_min`: when `D_e > 0`, the conditional center (minimizer in `A_e` with everything else
  fixed) is `c(A)_e = A_e - (d₁ᵀ d₁ A)_e / D_e`. This is the signed formula `c = A - D⁻¹ d₁ᵀ d₁ A`;
  the influence of a neighbor `e'` is `-(d₁ᵀ d₁)_{e e'} / D_e`, with its sign.
* `d1_gauge`: pure gauge directions `A = d₀ λ` have `d₁ A = 0`, so `c` fixes them (`center_fixed`).
* `d1_const`: constant fields `A(x, μ) = a_μ` also have `d₁ A = 0` and are fixed. On the torus these
  are not pure gauge. Together with the long-wavelength transverse modes (where `d₁ᵀ d₁` is small),
  these are the directions the quadratic part leaves undamped.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open Finset YM YM.Lattice YM.Wilson

noncomputable section

set_option autoImplicit false

variable {n : Side}

/-- Orientation sign of step `k` of face `p`. -/
def sgn (p : Face (Per n)) (k : Fin 4) : ℝ := if (fsteps p k).neg then -1 else 1

/-- The oriented plaquette coboundary. -/
def d1 (A : Edge (Site n) → ℝ) (p : Face (Per n)) : ℝ := ∑ k, sgn p k * A (flink p k)

/-- Incidence coefficient of link `e` in face `p`. -/
def inc (p : Face (Per n)) (e : Edge (Site n)) : ℝ := ∑ k, if flink p k = e then sgn p k else 0

/-- `d₁ᵀ d₁ A` at link `e`. -/
def L (A : Edge (Site n) → ℝ) (e : Edge (Site n)) : ℝ := ∑ p, inc p e * d1 A p

/-- The incident-face diagonal. -/
def D (e : Edge (Site n)) : ℝ := ∑ p : Face (Per n), inc p e ^ 2

/-- The quadratic action. -/
def Q (A : Edge (Site n) → ℝ) : ℝ := ∑ p, d1 A p ^ 2

/-- The signed conditional center. -/
def center (A : Edge (Site n) → ℝ) (e : Edge (Site n)) : ℝ := A e - L A e / D e

lemma d1_update (A : Edge (Site n) → ℝ) (e : Edge (Site n)) (t : ℝ) (p : Face (Per n)) :
    d1 (Function.update A e t) p = d1 A p + (t - A e) * inc p e := by
  unfold d1 inc
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : flink p k = e
  · simp [h, Function.update]; ring
  · simp [h, Function.update_of_ne h]

/-- **Exact one-link expansion** of the quadratic action. -/
theorem Q_update (A : Edge (Site n) → ℝ) (e : Edge (Site n)) (t : ℝ) :
    Q (Function.update A e t) = Q A + 2 * (t - A e) * L A e + (t - A e) ^ 2 * D e := by
  unfold Q L D
  simp_rw [d1_update]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- **Signed conditional center**: the minimizer of the quadratic action in one link. -/
theorem center_min (A : Edge (Site n) → ℝ) (e : Edge (Site n)) (hD : 0 < D e) (t : ℝ) :
    Q (Function.update A e (center A e)) ≤ Q (Function.update A e t) := by
  rw [Q_update, Q_update]
  unfold center
  have : (t - A e) ^ 2 * D e + 2 * (t - A e) * L A e + L A e ^ 2 / D e =
      D e * (t - A e + L A e / D e) ^ 2 := by field_simp; ring
  have h2 : 0 ≤ D e * (t - A e + L A e / D e) ^ 2 := by positivity
  have e2 : (A e - L A e / D e - A e) = -(L A e / D e) := by ring
  rw [e2]
  have e3 : 2 * -(L A e / D e) * L A e + (-(L A e / D e)) ^ 2 * D e = -(L A e ^ 2 / D e) := by
    field_simp; ring
  nlinarith [e3, this, h2]

/-- Pure gauge fields. -/
def d0 (lam : Site n → ℝ) (l : Edge (Site n)) : ℝ := lam (l.1 + step l.2) - lam l.1

lemma step_term (lam : Site n → ℝ) (d : Step) (x : Site n) :
    (if d.neg then (-1 : ℝ) else 1) * d0 lam (d.used x) = lam (x + d.vec) - lam x := by
  rcases d with ⟨i, _ | _⟩ <;> simp [d0, Step.used, Step.vec, sub_add_cancel, sub_eq_add_neg]

/-- Pure gauge directions are flat: `d₁ (d₀ λ) = 0`. -/
theorem d1_gauge (lam : Site n → ℝ) (p : Face (Per n)) : d1 (d0 lam) p = 0 := by
  unfold d1 sgn flink
  rw [Fin.sum_univ_four]
  simp only [step_term]
  simp only [fsteps, fpos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have h : p.1 + (posDir p.2.val.1).vec + (posDir p.2.val.2).vec + (negDir p.2.val.1).vec +
      (negDir p.2.val.2).vec = p.1 := by
    simp [Step.vec, posDir, negDir]; abel
  rw [h]; ring

/-- Constant fields are flat. -/
theorem d1_const (a : Axis → ℝ) (p : Face (Per n)) : d1 (fun l => a l.2) p = 0 := by
  unfold d1 sgn flink
  rw [Fin.sum_univ_four]
  simp [fsteps, Step.used, posDir, negDir]
  try ring

/-- Flat directions are fixed by the signed center map. -/
theorem center_fixed (A : Edge (Site n) → ℝ) (hA : ∀ p, d1 A p = 0) (e : Edge (Site n)) :
    center A e = A e := by
  simp [center, L, hA]

/-! ### Dirichlet principle / Schur complement on a block

Split the links into an interior set `I` (free) and the rest (boundary data, fixed). `A` is
*harmonic on `I`* when `(d₁ᵀ d₁ A)_e = 0` for `e ∈ I`. Then for every perturbation `h` supported in
`I`, `Q (A + h) = Q A + Q h` (`dirichlet`): `A` minimizes the quadratic action among all fields with
its boundary data, any two harmonic extensions differ by a flat field and have the same action
(`harmonic_unique`), so `Q A` is a function of the boundary data alone: the Schur complement form.
Conversely a minimizer is harmonic (`min_harmonic`). Interior pure-gauge directions `d₀ λ` cost
nothing (`Q_gauge`). -/

lemma d1_eq (A : Edge (Site n) → ℝ) (p : Face (Per n)) : d1 A p = ∑ e, inc p e * A e := by
  unfold d1 inc
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp

lemma d1_add (A h : Edge (Site n) → ℝ) (p : Face (Per n)) : d1 (A + h) p = d1 A p + d1 h p := by
  simp [d1, mul_add, Finset.sum_add_distrib]

lemma cross_term (A h : Edge (Site n) → ℝ) :
    ∑ p, d1 A p * d1 h p = ∑ e, h e * L A e := by
  unfold L
  simp_rw [d1_eq h, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun p _ => ?_
  ring

/-- **Exact splitting** of the quadratic action. -/
theorem Q_add (A h : Edge (Site n) → ℝ) :
    Q (A + h) = Q A + 2 * ∑ e, h e * L A e + Q h := by
  unfold Q
  simp_rw [d1_add, add_sq]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← cross_term, Finset.mul_sum]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun p _ => ?_; ring

/-- **Dirichlet principle**: perturbations supported where `A` is harmonic add their own action. -/
theorem dirichlet (A h : Edge (Site n) → ℝ) (hL : ∀ e, h e ≠ 0 → L A e = 0) :
    Q (A + h) = Q A + Q h := by
  rw [Q_add]
  have : ∑ e, h e * L A e = 0 := Finset.sum_eq_zero fun e _ => by
    by_cases he : h e = 0
    · simp [he]
    · simp [hL e he]
  rw [this]; ring

lemma Q_nonneg (A : Edge (Site n) → ℝ) : 0 ≤ Q A := Finset.sum_nonneg fun p _ => sq_nonneg _

lemma Q_eq_zero (A : Edge (Site n) → ℝ) : Q A = 0 ↔ ∀ p, d1 A p = 0 := by
  unfold Q
  rw [Finset.sum_eq_zero_iff_of_nonneg fun p _ => sq_nonneg _]
  simp

/-- A harmonic field minimizes the action among fields with the same boundary data. -/
theorem harmonic_min (A h : Edge (Site n) → ℝ) (hL : ∀ e, h e ≠ 0 → L A e = 0) :
    Q A ≤ Q (A + h) := by
  rw [dirichlet A h hL]; linarith [Q_nonneg h]

/-- **Uniqueness of the Schur form**: two fields harmonic on `I` with the same data off `I` have the
same action and differ by a flat field. -/
theorem harmonic_unique (I : Set (Edge (Site n))) (A A' : Edge (Site n) → ℝ)
    (hA : ∀ e ∈ I, L A e = 0) (hA' : ∀ e ∈ I, L A' e = 0) (hb : ∀ e, e ∉ I → A e = A' e) :
    Q A = Q A' ∧ ∀ p, d1 (A' - A) p = 0 := by
  have supp : ∀ e, (A' - A) e ≠ 0 → e ∈ I := fun e he => by
    by_contra hI; exact he (by simp [hb e hI])
  have supp' : ∀ e, (A - A') e ≠ 0 → e ∈ I := fun e he => by
    by_contra hI; exact he (by simp [hb e hI])
  have h1 := dirichlet A (A' - A) fun e he => hA e (supp e he)
  have h2 := dirichlet A' (A - A') fun e he => hA' e (supp' e he)
  rw [add_sub_cancel] at h1
  rw [add_sub_cancel] at h2
  have q1 := Q_nonneg (A' - A); have q2 := Q_nonneg (A - A')
  have hz : Q (A' - A) = 0 := by linarith
  exact ⟨by linarith, (Q_eq_zero _).mp hz⟩

/-- A minimizer over perturbations of one link is harmonic at that link. -/
theorem min_harmonic (A : Edge (Site n) → ℝ) (e : Edge (Site n)) (hD : 0 < D e)
    (hmin : ∀ t, Q A ≤ Q (Function.update A e t)) : L A e = 0 := by
  have h := hmin (A e - L A e / D e)
  rw [Q_update] at h
  have e1 : 2 * (A e - L A e / D e - A e) * L A e + (A e - L A e / D e - A e) ^ 2 * D e =
      -(L A e ^ 2 / D e) := by field_simp; ring
  rw [add_assoc, e1] at h
  have : L A e ^ 2 / D e ≤ 0 := by linarith
  have h0 : L A e ^ 2 / D e = 0 := le_antisymm this (by positivity)
  rcases div_eq_zero_iff.mp h0 with h' | h'
  · exact pow_eq_zero_iff (by norm_num) |>.mp h'
  · linarith

/-- Pure gauge directions cost nothing. -/
theorem Q_gauge (A : Edge (Site n) → ℝ) (lam : Site n → ℝ) : Q (A + d0 lam) = Q A := by
  unfold Q; simp [d1_add, d1_gauge]

end

end Foundations.Substitutions.WilsonTick.Orient
