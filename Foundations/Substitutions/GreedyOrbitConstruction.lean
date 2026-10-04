import Foundations.Substitutions.GreedyOrbitFinite

/-!
# The greedy integer orbit, constructed from the relation

`GreedyOrbitFinite` proves periodicity from structural hypotheses on an orbit
(`hprincipal`, `hd`, `hinit`, `hstep`, `htransition`). This file constructs
the orbit from the relation alone and proves each of those hypotheses, so the
only inputs left are the law's own: `β > 1`, an injective root enumeration
`f` with `f principal = β`, and contraction of the other roots.
-/

namespace Foundations.Substitutions

/-- Multiplication by `X` on integer power-basis vectors modulo
`X^n = Σ rel_j X^j`, followed by subtracting the digit `d` from the constant
coordinate. -/
def greedyStep (rel : List ℤ) (hn : 0 < rel.length) (d : ℤ)
    (v : Fin rel.length → ℤ) : Fin rel.length → ℤ :=
  fun i =>
    (if i.1 = 0 then 0 else v ⟨i.1 - 1, by have := i.2; omega⟩) +
      v ⟨rel.length - 1, by omega⟩ * rel.getD i.1 0 - (if i.1 = 0 then d else 0)

private theorem sum_shift_eq_C (n : ℕ) (hn : 0 < n) (f : ℕ → ℂ) (z : ℂ) :
    (∑ i : Fin n, (if i.1 = 0 then (0 : ℂ) else f (i.1 - 1)) * z ^ (i : ℕ)) =
      z * ∑ k ∈ Finset.range (n - 1), f k * z ^ k := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (if k = 0 then (0 : ℂ) else f (k - 1)) * z ^ k)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Finset.sum_range_succ']
  simp only [Nat.succ_sub_one, Nat.add_eq_zero, one_ne_zero, and_false, if_false,
    if_true, zero_mul, add_zero]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem sum_range_pred_eq_C (n : ℕ) (hn : 0 < n) (f : ℕ → ℂ) (z : ℂ) :
    (∑ k ∈ Finset.range (n - 1), f k * z ^ k) =
      (∑ i : Fin n, f i.1 * z ^ (i : ℕ)) - f (n - 1) * z ^ (n - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => f k * z ^ k)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Finset.sum_range_succ]
  simp only [Nat.succ_sub_one]
  ring

/-- Evaluating the integer step at any root of the relation: multiplication by
that root, minus the digit. Holds at every embedding, real or complex. -/
theorem greedyEmbedding_greedyStep (rel : List ℤ) (hn : 0 < rel.length) (d : ℤ)
    (v : Fin rel.length → ℤ) (z : ℂ)
    (hz : z ^ rel.length = ∑ i : Fin rel.length, (rel.getD i.1 0 : ℂ) * z ^ (i : ℕ)) :
    greedyEmbedding (greedyStep rel hn d v) z = z * greedyEmbedding v z - d := by
  let f : ℕ → ℂ := fun k => if h : k < rel.length then (v ⟨k, h⟩ : ℂ) else 0
  have hf : ∀ i : Fin rel.length, f i.1 = (v i : ℂ) := fun i => by simp [f, i.2]
  have hterm : ∀ i : Fin rel.length, (greedyStep rel hn d v i : ℂ) * z ^ (i : ℕ) =
      (if i.1 = 0 then (0 : ℂ) else f (i.1 - 1)) * z ^ (i : ℕ) +
        (f (rel.length - 1) * ((rel.getD i.1 0 : ℂ) * z ^ (i : ℕ))) -
        (if i.1 = 0 then (d : ℂ) else 0) * z ^ (i : ℕ) := by
    intro i
    have h1 : f (rel.length - 1) = (v ⟨rel.length - 1, by omega⟩ : ℂ) := by
      simp [f, show rel.length - 1 < rel.length by omega]
    have h2 : (if i.1 = 0 then (0 : ℂ) else f (i.1 - 1)) =
        ((if i.1 = 0 then 0 else v ⟨i.1 - 1, by have := i.2; omega⟩ : ℤ) : ℂ) := by
      by_cases h0 : i.1 = 0
      · simp [h0]
      · simp [h0, f, show i.1 - 1 < rel.length by have := i.2; omega]
    rw [h1, h2]
    simp only [greedyStep]
    push_cast
    by_cases h0 : i.1 = 0 <;> simp [h0] <;> ring
  unfold greedyEmbedding
  have hsum : (∑ i : Fin rel.length, (greedyStep rel hn d v i : ℂ) * z ^ (i : ℕ)) =
      (∑ i : Fin rel.length, (if i.1 = 0 then (0 : ℂ) else f (i.1 - 1)) * z ^ (i : ℕ)) +
        f (rel.length - 1) * (∑ i : Fin rel.length, (rel.getD i.1 0 : ℂ) * z ^ (i : ℕ)) -
        (∑ i : Fin rel.length, (if i.1 = 0 then (d : ℂ) else 0) * z ^ (i : ℕ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => hterm i
  have hd0 : (∑ i : Fin rel.length, (if i.1 = 0 then (d : ℂ) else 0) * z ^ (i : ℕ)) = d := by
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin rel.length)]
    · simp
    · intro i _ hi
      have : i.1 ≠ 0 := fun h => hi (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hfull : (∑ i : Fin rel.length, f i.1 * z ^ (i : ℕ)) =
      ∑ i : Fin rel.length, (v i : ℂ) * z ^ (i : ℕ) :=
    Finset.sum_congr rfl fun i _ => by rw [hf i]
  rw [hsum, hd0, sum_shift_eq_C rel.length hn f z, sum_range_pred_eq_C rel.length hn f z, hfull, ← hz]
  have hpow : z * z ^ (rel.length - 1) = z ^ rel.length := by
    rw [← pow_succ']; congr 1; omega
  rw [← hpow]
  ring

/-- Real value of an integer power-basis vector at `β`. -/
noncomputable def greedyRealEval {n : ℕ} (v : Fin n → ℤ) (β : ℝ) : ℝ :=
  ∑ i, (v i : ℝ) * β ^ (i : ℕ)

theorem greedyRealEval_cast {n : ℕ} (v : Fin n → ℤ) (β : ℝ) :
    ((greedyRealEval v β : ℝ) : ℂ) = greedyEmbedding v (β : ℂ) := by
  unfold greedyRealEval greedyEmbedding
  push_cast
  rfl

/-- The deterministic integer transition: the digit is the floor of `β` times
the current real value; the state update is the exact integer step. -/
noncomputable def greedyT (rel : List ℤ) (hn : 0 < rel.length) (β : ℝ)
    (v : Fin rel.length → ℤ) : Fin rel.length → ℤ :=
  greedyStep rel hn ⌊β * greedyRealEval v β⌋ v

/-- Greedy digit expansion of `1` as an integer-vector orbit. -/
noncomputable def greedyOrbit (rel : List ℤ) (hn : 0 < rel.length) (β : ℝ) :
    ℕ → Fin rel.length → ℤ
  | 0 => fun i => if i.1 = 0 then 1 else 0
  | k + 1 => greedyT rel hn β (greedyOrbit rel hn β k)

theorem greedyEmbedding_unit (rel : List ℤ) (hn : 0 < rel.length) (β : ℝ) (z : ℂ) :
    greedyEmbedding (greedyOrbit rel hn β 0) z = 1 := by
  unfold greedyEmbedding greedyOrbit
  rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin rel.length)]
  · simp
  · intro i _ hi
    have : i.1 ≠ 0 := fun h => hi (Fin.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem greedyRealEval_unit (rel : List ℤ) (hn : 0 < rel.length) (β : ℝ) :
    greedyRealEval (greedyOrbit rel hn β 0) β = 1 := by
  apply Complex.ofReal_injective
  rw [greedyRealEval_cast]
  simpa using greedyEmbedding_unit rel hn β (β : ℂ)

/-- Real step: the integer step multiplies the real value by `β` and
subtracts the digit. -/
theorem greedyRealEval_step (rel : List ℤ) (hn : 0 < rel.length) (β : ℝ) (d : ℤ)
    (v : Fin rel.length → ℤ)
    (hβ : β ^ rel.length = ∑ i : Fin rel.length, (rel.getD i.1 0 : ℝ) * β ^ (i : ℕ)) :
    greedyRealEval (greedyStep rel hn d v) β = β * greedyRealEval v β - d := by
  apply Complex.ofReal_injective
  rw [greedyRealEval_cast]
  have hz : (β : ℂ) ^ rel.length =
      ∑ i : Fin rel.length, (rel.getD i.1 0 : ℂ) * (β : ℂ) ^ (i : ℕ) := by
    exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) hβ
  rw [greedyEmbedding_greedyStep rel hn d v (β : ℂ) hz, ← greedyRealEval_cast]
  push_cast
  ring

/-- The real value of the orbit stays in `[0, 1]`: it is the fractional part
of the previous `β`-multiple, starting from `1`. -/
theorem greedyRealEval_orbit_mem (rel : List ℤ) (hn : 0 < rel.length) (β : ℝ)
    (hβ : β ^ rel.length = ∑ i : Fin rel.length, (rel.getD i.1 0 : ℝ) * β ^ (i : ℕ)) :
    ∀ k, 0 ≤ greedyRealEval (greedyOrbit rel hn β k) β ∧
      greedyRealEval (greedyOrbit rel hn β k) β ≤ 1 := by
  intro k
  induction k with
  | zero => rw [greedyRealEval_unit]; exact ⟨zero_le_one, le_rfl⟩
  | succ k ih =>
      have hstep : greedyRealEval (greedyOrbit rel hn β (k + 1)) β =
          Int.fract (β * greedyRealEval (greedyOrbit rel hn β k) β) := by
        show greedyRealEval (greedyStep rel hn _ _) β = _
        rw [greedyRealEval_step rel hn β _ _ hβ, Int.fract]
      rw [hstep]
      exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

/-- Every hypothesis of `greedy_coordinate_bound_from_conjugates` is discharged by
the construction: the transition is `greedyT` by definition, the principal
value is the real orbit value in `[0,1]`, the digit bound is `β`, the initial
vector evaluates to `1` at every root, and the step identity is
`greedyEmbedding_greedyStep` at each root. The only inputs are the root data:
`β > 1` a root of the relation, an injective enumeration `f` of roots with
`f principal = β`, and contraction of every other root. -/
theorem greedyOrbit_coordinate_bound
    (rel : List ℤ) (hn : 0 < rel.length) (β : ℝ) (hβ1 : 1 < β)
    (hβ : β ^ rel.length = ∑ i : Fin rel.length, (rel.getD i.1 0 : ℝ) * β ^ (i : ℕ))
    (f : Fin rel.length → ℂ) (hf : Function.Injective f) (principal : Fin rel.length)
    (hprin : f principal = (β : ℂ))
    (hcontract : ∀ j, j ≠ principal → ‖f j‖ < 1)
    (hroots : ∀ j, (f j) ^ rel.length =
      ∑ i : Fin rel.length, (rel.getD i.1 0 : ℂ) * (f j) ^ (i : ℕ)) :
    let M : Fin rel.length → ℝ := fun j =>
      if j = principal then 1 else 1 + β / (1 - ‖f j‖)
    let C : Fin rel.length → ℤ := fun i =>
      ⌈∑ j, ‖(Matrix.vandermonde f)⁻¹ i j‖ * M j⌉
    ∀ k i, |greedyOrbit rel hn β k i| ≤ C i := by
  have hrange := greedyRealEval_orbit_mem rel hn β hβ
  have hdig : ∀ k, 0 ≤ ⌊β * greedyRealEval (greedyOrbit rel hn β k) β⌋ ∧
      ((⌊β * greedyRealEval (greedyOrbit rel hn β k) β⌋ : ℤ) : ℝ) ≤ β := by
    intro k
    obtain ⟨h0, h1⟩ := hrange k
    refine ⟨Int.floor_nonneg.mpr (mul_nonneg (by linarith) h0), ?_⟩
    calc ((⌊β * greedyRealEval (greedyOrbit rel hn β k) β⌋ : ℤ) : ℝ)
        ≤ β * greedyRealEval (greedyOrbit rel hn β k) β := Int.floor_le _
      _ ≤ β * 1 := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = β := mul_one β
  exact greedy_coordinate_bound_from_conjugates f hf principal β (by linarith)
    (greedyOrbit rel hn β)
    (fun k => ⌊β * greedyRealEval (greedyOrbit rel hn β k) β⌋)
    (fun k => by
      rw [hprin, ← greedyRealEval_cast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hrange k).1]
      exact (hrange k).2)
    hcontract
    (fun j => by
      rw [greedyEmbedding_unit]; simp)
    (fun k => by
      rw [Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast (hdig k).1)]
      exact (hdig k).2)
    (fun j k => by
      show greedyEmbedding (greedyStep rel hn _ _) (f j) = _
      exact greedyEmbedding_greedyStep rel hn _ _ (f j) (hroots j))

/-- The method's own domain: exactly the root data it consumes. It names no
law; a law may or may not supply such data. -/
structure GreedyMethodDomain (rel : List ℤ) where
  pos : 0 < rel.length
  β : ℝ
  one_lt : 1 < β
  root : β ^ rel.length =
    ∑ i : Fin rel.length, (rel.getD i.1 0 : ℝ) * β ^ (i : ℕ)
  embedding : Fin rel.length → ℂ
  injective : Function.Injective embedding
  principal : Fin rel.length
  principal_eq : embedding principal = (β : ℂ)
  contract : ∀ j, j ≠ principal → ‖embedding j‖ < 1
  roots : ∀ j, (embedding j) ^ rel.length =
    ∑ i : Fin rel.length, (rel.getD i.1 0 : ℂ) * (embedding j) ^ (i : ℕ)

/-- The explicit coordinate box of the domain. -/
noncomputable def GreedyMethodDomain.box {rel : List ℤ} (D : GreedyMethodDomain rel) :
    Fin rel.length → ℤ := fun i =>
  ⌈∑ j, ‖(Matrix.vandermonde D.embedding)⁻¹ i j‖ *
    (if j = D.principal then 1 else 1 + D.β / (1 - ‖D.embedding j‖))⌉

theorem GreedyMethodDomain.coordinate_bound {rel : List ℤ} (D : GreedyMethodDomain rel) :
    ∀ k i, |greedyOrbit rel D.pos D.β k i| ≤ D.box i :=
  greedyOrbit_coordinate_bound rel D.pos D.β D.one_lt D.root D.embedding
    D.injective D.principal D.principal_eq D.contract D.roots

/-- The computed result of the method on a supported relation: the box, and
the first repeat of the greedy integer orbit inside it with equal futures. -/
structure GreedyPeriodicityWitness {rel : List ℤ} (D : GreedyMethodDomain rel) where
  certificate : GreedyPeriodicCertificate (greedyOrbit rel D.pos D.β)
    (greedyCoordinateBox D.box).card

/-- The method itself: from a supported relation's root data it computes the
periodicity witness. No law is mentioned. -/
noncomputable def GreedyMethodDomain.witness {rel : List ℤ} (D : GreedyMethodDomain rel) :
    GreedyPeriodicityWitness D :=
  ⟨greedyPeriodicCertificate D.box (greedyT rel D.pos D.β) (greedyOrbit rel D.pos D.β)
    (fun _ => rfl) D.coordinate_bound⟩

end Foundations.Substitutions
