import Foundations.Spectral.VandermondeFiniteness
import Foundations.Substitutions.GreedyWord

namespace Foundations.Substitutions

/-- Embedding constraints used by the finite-carrier method. This is an
admissibility predicate; it contains no orbit, repeat, or output witness. -/
def GreedyEmbeddingAdmissible {n : ℕ} (f : Fin n → ℂ) (principal : Fin n) : Prop :=
  Function.Injective f ∧ ∀ j, j ≠ principal → ‖f j‖ < 1

/-- Interpret raw irreducibility and the distinguished-root contraction
constraint as the embedding admissibility required by the carrier method. -/
theorem greedy_embedding_admissibility_of_root_constraints
    {n : ℕ} (hn : 0 < n) (p : Polynomial ℚ)
    (hmonic : p.Monic) (hdegree : p.natDegree = n) (hirr : Irreducible p)
    (beta : ℝ) (hroot : p.eval₂ (algebraMap ℚ ℝ) beta = 0)
    (hgap : ∀ z : ℂ, p.eval₂ (algebraMap ℚ ℂ) z = 0 →
      z ≠ (beta : ℂ) → ‖z‖ < 1) :
    ∃ f : Fin n → ℂ, f ⟨0, hn⟩ = (beta : ℂ) ∧
      GreedyEmbeddingAdmissible f ⟨0, hn⟩ ∧
      ∀ j, p.eval₂ (algebraMap ℚ ℂ) (f j) = 0 := by
  have hcomplex : (p.map (algebraMap ℚ ℂ)).IsRoot (beta : ℂ) := by
    rw [Polynomial.IsRoot, ← Polynomial.eval₂_eq_eval_map]
    have hr := hroot
    rw [Polynomial.eval₂_eq_eval_map] at hr
    have hc := congrArg (algebraMap ℝ ℂ) hr
    rw [← Polynomial.eval₂_hom, Polynomial.eval₂_map] at hc
    simpa only [← IsScalarTower.algebraMap_eq ℚ ℝ ℂ, map_zero,
      Complex.coe_algebraMap] using hc
  obtain ⟨f, hf, hfirst, hroots⟩ :=
    Foundations.Spectral.exists_injective_root_enum_of_separable_with_first
      hn p hmonic hdegree (PerfectField.separable_of_irreducible hirr)
      (beta : ℂ) hcomplex
  have hroots' : ∀ j, p.eval₂ (algebraMap ℚ ℂ) (f j) = 0 := by
    intro j
    simpa only [Polynomial.IsRoot, Polynomial.eval₂_eq_eval_map] using hroots j
  refine ⟨f, hfirst, ⟨hf, ?_⟩, hroots'⟩
  intro j hj
  apply hgap (f j) (hroots' j)
  intro heq
  exact hj (hf (heq.trans hfirst.symm))

/-- Evaluation of an integer power-basis state at an embedding. -/
def greedyEmbedding {n : ℕ} (v : Fin n → ℤ) (z : ℂ) : ℂ :=
  ∑ i, (v i : ℂ) * z ^ (i : ℕ)

/-- A contracting embedding of the digit recurrence stays in a fixed disk. -/
theorem greedy_contracting_embedding_bound
    (z : ℂ) (hz : ‖z‖ < 1) (B : ℝ) (hB : 0 ≤ B)
    (y : ℕ → ℂ) (d : ℕ → ℤ)
    (hinit : ‖y 0‖ ≤ 1) (hd : ∀ k, ‖(d k : ℂ)‖ ≤ B)
    (hstep : ∀ k, y (k + 1) = z * y k - (d k : ℂ)) :
    ∀ k, ‖y k‖ ≤ 1 + B / (1 - ‖z‖) := by
  have hden : 0 < 1 - ‖z‖ := by linarith
  have hquot : 0 ≤ B / (1 - ‖z‖) := div_nonneg hB hden.le
  have hcancel : B / (1 - ‖z‖) * (1 - ‖z‖) = B :=
    div_mul_cancel₀ B (ne_of_gt hden)
  intro k
  induction k with
  | zero => linarith
  | succ k ih =>
      calc
        ‖y (k + 1)‖ = ‖z * y k - (d k : ℂ)‖ := by rw [hstep]
        _ ≤ ‖z‖ * ‖y k‖ + ‖(d k : ℂ)‖ := by
          simpa only [norm_mul] using norm_sub_le (z * y k) (d k : ℂ)
        _ ≤ ‖z‖ * (1 + B / (1 - ‖z‖)) + B :=
          add_le_add (mul_le_mul_of_nonneg_left ih (norm_nonneg z)) (hd k)
        _ ≤ 1 + B / (1 - ‖z‖) := by nlinarith [norm_nonneg z]

/-- Bounded greedy evaluation at the distinguished embedding and contracting
digit recurrences at all other distinct embeddings give a finite integer
orbit. The embedding recurrence and greedy interval are structural properties
of the orbit, not an assumed periodicity or assumed finite carrier. -/
theorem greedy_integer_orbit_finite
    {n : ℕ} (f : Fin n → ℂ) (hf : Function.Injective f) (principal : Fin n)
    (B : ℝ) (hB : 0 ≤ B) (v : ℕ → Fin n → ℤ) (d : ℕ → ℤ)
    (hprincipal : ∀ k, ‖greedyEmbedding (v k) (f principal)‖ ≤ 1)
    (hcontract : ∀ j, j ≠ principal → ‖f j‖ < 1)
    (hinit : ∀ j, ‖greedyEmbedding (v 0) (f j)‖ ≤ 1)
    (hd : ∀ k, ‖(d k : ℂ)‖ ≤ B)
    (hstep : ∀ j k, greedyEmbedding (v (k + 1)) (f j) =
      f j * greedyEmbedding (v k) (f j) - (d k : ℂ)) :
    (Set.range v).Finite := by
  let M : Fin n → ℝ := fun j =>
    if j = principal then 1 else 1 + B / (1 - ‖f j‖)
  have hbounded : ∀ k j, ‖greedyEmbedding (v k) (f j)‖ ≤ M j := by
    intro k j
    by_cases hj : j = principal
    · subst j
      simpa [M] using hprincipal k
    · simpa [M, hj] using greedy_contracting_embedding_bound (f j)
        (hcontract j hj) B hB (fun k => greedyEmbedding (v k) (f j)) d
        (hinit j) hd (hstep j) k
  apply (Foundations.Spectral.finite_of_injective_eval_bounded f hf M).subset
  rintro _ ⟨k, rfl⟩
  exact hbounded k

/-- Executable enumeration of the integers from `-c` to `c`. Negative bounds
produce the empty list. -/
def greedyCoordinateValues (c : ℤ) : List ℤ :=
  (List.range (2 * c + 1).toNat).map (fun (k : ℕ) => (k : ℤ) - c)

theorem mem_greedyCoordinateValues (c x : ℤ) :
    x ∈ greedyCoordinateValues c ↔ |x| ≤ c := by
  simp only [greedyCoordinateValues, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [abs_le]
    omega
  · intro hx
    have hx' := abs_le.mp hx
    refine ⟨(x + c).toNat, ?_, ?_⟩ <;> omega

/-- Explicit, executable integer-coordinate carrier. -/
def greedyCoordinateBox {n : ℕ} (C : Fin n → ℤ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun i => (greedyCoordinateValues (C i)).toFinset)

/-- Pigeonhole certificate with a numerical horizon: the carrier cardinality
transitions suffice to expose two equal states. -/
theorem greedy_repeat_within_coordinate_box
    {n : ℕ} (C : Fin n → ℤ) (v : ℕ → Fin n → ℤ)
    (hbound : ∀ k i, |v k i| ≤ C i) :
    ∃ a b : ℕ, a < b ∧ b ≤ (greedyCoordinateBox C).card ∧ v a = v b := by
  let s := greedyCoordinateBox C
  have hmaps : ∀ k ∈ Finset.range (s.card + 1), v k ∈ s := by
    intro k _
    exact Fintype.mem_piFinset.mpr (fun i =>
      List.mem_toFinset.mpr ((mem_greedyCoordinateValues (C i) (v k i)).mpr (hbound k i)))
  obtain ⟨a, ha, b, hb, hab, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (show s.card < (Finset.range (s.card + 1)).card by simp) hmaps
  have ha' := Finset.mem_range.mp ha
  have hb' := Finset.mem_range.mp hb
  change a < (greedyCoordinateBox C).card + 1 at ha'
  change b < (greedyCoordinateBox C).card + 1 at hb'
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a, b, h, by omega, heq⟩
  · exact ⟨b, a, h, by omega, heq.symm⟩

/-- A repeated state of a deterministic transition repeats all its future. -/
def greedyRepeatPairs (horizon : ℕ) : List (ℕ × ℕ) :=
  (List.range (horizon + 1)).flatMap fun b =>
    (List.range b).map fun a => (a, b)

theorem mem_greedyRepeatPairs (horizon a b : ℕ) :
    (a, b) ∈ greedyRepeatPairs horizon ↔ a < b ∧ b ≤ horizon := by
  simp [greedyRepeatPairs, List.mem_flatMap]
  omega

/-- Finite ordered search for an actual repeated state, with no witness
selected from an existential proposition. -/
def greedyRepeatSearch {n : ℕ} (v : ℕ → Fin n → ℤ) (horizon : ℕ) :
    Option (ℕ × ℕ) :=
  (greedyRepeatPairs horizon).find? (fun ab => decide (v ab.1 = v ab.2))

theorem greedyRepeatSearch_sound {n : ℕ} (v : ℕ → Fin n → ℤ)
    (horizon a b : ℕ) (h : greedyRepeatSearch v horizon = some (a, b)) :
    a < b ∧ b ≤ horizon ∧ v a = v b := by
  have hmem := List.mem_of_find?_eq_some h
  have heq := List.find?_some h
  exact ⟨((mem_greedyRepeatPairs horizon a b).mp hmem).1,
    ((mem_greedyRepeatPairs horizon a b).mp hmem).2, of_decide_eq_true heq⟩

/-- The executable search succeeds at the carrier cardinality. -/
theorem greedyRepeatSearch_succeeds {n : ℕ} (C : Fin n → ℤ)
    (v : ℕ → Fin n → ℤ) (hbound : ∀ k i, |v k i| ≤ C i) :
    (greedyRepeatSearch v (greedyCoordinateBox C).card).isSome := by
  apply List.find?_isSome.mpr
  obtain ⟨a, b, hab, hb, heq⟩ := greedy_repeat_within_coordinate_box C v hbound
  exact ⟨(a, b), (mem_greedyRepeatPairs _ a b).mpr ⟨hab, hb⟩,
    decide_eq_true heq⟩

/-- A repeated state of a deterministic transition repeats all its future. -/
theorem greedy_periodic_tail_of_repeat
    {A : Type*} (T : A → A) (v : ℕ → A)
    (hstep : ∀ k, v (k + 1) = T (v k))
    (a b : ℕ) (hv : v a = v b) :
    ∀ k, v (a + k) = v (b + k) := by
  intro k
  induction k with
  | zero => simpa using hv
  | succ k ih => simpa only [Nat.add_succ, hstep, ih]

/-- Exact finite orbit carrier selected by a successful repeat search. The
states retain their power-basis coordinates; the final transition wraps to
the selected repeat index. -/
structure GreedyChosenCarrier {n : ℕ} (v : ℕ → Fin n → ℤ) (horizon : ℕ) where
  repeatStart : ℕ
  stateCount : ℕ
  start_lt_count : repeatStart < stateCount
  count_le_horizon : stateCount ≤ horizon
  repeat_eq : v stateCount = v repeatStart

def GreedyChosenCarrier.states {n : ℕ} {v : ℕ → Fin n → ℤ} {horizon : ℕ}
    (C : GreedyChosenCarrier v horizon) : List (Fin n → ℤ) :=
  (List.range C.stateCount).map v

def GreedyChosenCarrier.next {n : ℕ} {v : ℕ → Fin n → ℤ} {horizon : ℕ}
    (C : GreedyChosenCarrier v horizon) (i : Fin C.stateCount) : Fin C.stateCount :=
  if h : i.val + 1 < C.stateCount then ⟨i.val + 1, h⟩
  else ⟨C.repeatStart, C.start_lt_count⟩

theorem GreedyChosenCarrier.next_correct
    {n : ℕ} {v : ℕ → Fin n → ℤ} {horizon : ℕ}
    (C : GreedyChosenCarrier v horizon)
    (T : (Fin n → ℤ) → (Fin n → ℤ)) (hstep : ∀ k, v (k + 1) = T (v k))
    (i : Fin C.stateCount) : v (C.next i).val = T (v i.val) := by
  unfold GreedyChosenCarrier.next
  split
  · exact hstep i.val
  · have hi : i.val + 1 = C.stateCount := by omega
    change v C.repeatStart = T (v i.val)
    exact C.repeat_eq.symm.trans ((congrArg v hi).symm.trans (hstep i.val))

/-- The method's carrier-choice function. A finite observation without a
repeat returns `none`; that is not a law rejection or a nonexistence claim. -/
def chooseGreedyCarrier {n : ℕ} (v : ℕ → Fin n → ℤ) (horizon : ℕ) :
    Option (GreedyChosenCarrier v horizon) :=
  match h : greedyRepeatSearch v horizon with
  | none => none
  | some (a, b) =>
      let valid := greedyRepeatSearch_sound v horizon a b h
      some
        { repeatStart := a
          stateCount := b
          start_lt_count := valid.1
          count_le_horizon := valid.2.1
          repeat_eq := valid.2.2.symm }

theorem chooseGreedyCarrier_succeeds {n : ℕ} (C : Fin n → ℤ)
    (v : ℕ → Fin n → ℤ) (hbound : ∀ k i, |v k i| ≤ C i) :
    (chooseGreedyCarrier v (greedyCoordinateBox C).card).isSome := by
  have hs := greedyRepeatSearch_succeeds C v hbound
  unfold chooseGreedyCarrier
  split <;> simp_all

/-- The concrete repeated pair returned by finite search. The proof supplies
only the guarantee that `Option.get` is defined; it does not select the pair. -/
def greedyRepeatWitness {n : ℕ} (C : Fin n → ℤ) (v : ℕ → Fin n → ℤ)
    (hbound : ∀ k i, |v k i| ≤ C i) : ℕ × ℕ :=
  (greedyRepeatSearch v (greedyCoordinateBox C).card).get
    (greedyRepeatSearch_succeeds C v hbound)

theorem greedyRepeatWitness_valid {n : ℕ} (C : Fin n → ℤ)
    (v : ℕ → Fin n → ℤ) (hbound : ∀ k i, |v k i| ≤ C i) :
    let ab := greedyRepeatWitness C v hbound
    ab.1 < ab.2 ∧ ab.2 ≤ (greedyCoordinateBox C).card ∧ v ab.1 = v ab.2 := by
  apply greedyRepeatSearch_sound
  exact (Option.some_get (greedyRepeatSearch_succeeds C v hbound)).symm

structure GreedyPeriodicCertificate {n : ℕ} (v : ℕ → Fin n → ℤ)
    (horizon : ℕ) where
  start : ℕ
  finish : ℕ
  start_lt_finish : start < finish
  finish_le_horizon : finish ≤ horizon
  same_future : ∀ k, v (start + k) = v (finish + k)

/-- Executable production of the periodicity certificate from the bounded
integer orbit and its deterministic transition. -/
def greedyPeriodicCertificate {n : ℕ} (C : Fin n → ℤ)
    (T : (Fin n → ℤ) → (Fin n → ℤ)) (v : ℕ → Fin n → ℤ)
    (hstep : ∀ k, v (k + 1) = T (v k))
    (hbound : ∀ k i, |v k i| ≤ C i) :
    GreedyPeriodicCertificate v (greedyCoordinateBox C).card :=
  let ab := greedyRepeatWitness C v hbound
  let valid := greedyRepeatWitness_valid C v hbound
  { start := ab.1
    finish := ab.2
    start_lt_finish := valid.1
    finish_le_horizon := valid.2.1
    same_future := greedy_periodic_tail_of_repeat T v hstep ab.1 ab.2 valid.2.2 }

/-- Explicit bounded-coordinate deterministic orbits are eventually periodic,
with the first repeat bounded by the enumerated carrier cardinality. -/
theorem greedy_eventually_periodic_of_coordinate_bound
    {n : ℕ} (C : Fin n → ℤ) (T : (Fin n → ℤ) → (Fin n → ℤ))
    (v : ℕ → Fin n → ℤ) (hstep : ∀ k, v (k + 1) = T (v k))
    (hbound : ∀ k i, |v k i| ≤ C i) :
    ∃ a b : ℕ, a < b ∧ b ≤ (greedyCoordinateBox C).card ∧
      ∀ k, v (a + k) = v (b + k) := by
  obtain ⟨a, b, hab, hb, heq⟩ := greedy_repeat_within_coordinate_box C v hbound
  exact ⟨a, b, hab, hb, greedy_periodic_tail_of_repeat T v hstep a b heq⟩

/-- Coordinate bound: contracting conjugates and a bounded digit recurrence
bound every integer coordinate by an explicit Vandermonde-inverse box. -/
theorem greedy_coordinate_bound_from_conjugates
    {n : ℕ} (f : Fin n → ℂ) (hf : Function.Injective f) (principal : Fin n)
    (B : ℝ) (hB : 0 ≤ B) (v : ℕ → Fin n → ℤ) (d : ℕ → ℤ)
    (hprincipal : ∀ k, ‖greedyEmbedding (v k) (f principal)‖ ≤ 1)
    (hcontract : ∀ j, j ≠ principal → ‖f j‖ < 1)
    (hinit : ∀ j, ‖greedyEmbedding (v 0) (f j)‖ ≤ 1)
    (hd : ∀ k, ‖(d k : ℂ)‖ ≤ B)
    (hstep : ∀ j k, greedyEmbedding (v (k + 1)) (f j) =
      f j * greedyEmbedding (v k) (f j) - (d k : ℂ)) :
    let M : Fin n → ℝ := fun j =>
      if j = principal then 1 else 1 + B / (1 - ‖f j‖)
    let C : Fin n → ℤ := fun i =>
      ⌈∑ j, ‖(Matrix.vandermonde f)⁻¹ i j‖ * M j⌉
    ∀ k i, |v k i| ≤ C i := by
  dsimp only
  let M : Fin n → ℝ := fun j =>
    if j = principal then 1 else 1 + B / (1 - ‖f j‖)
  let C : Fin n → ℤ := fun i =>
    ⌈∑ j, ‖(Matrix.vandermonde f)⁻¹ i j‖ * M j⌉
  have hbounded : ∀ k j, ‖greedyEmbedding (v k) (f j)‖ ≤ M j := by
    intro k j
    by_cases hj : j = principal
    · subst j
      simpa [M] using hprincipal k
    · simpa [M, hj] using greedy_contracting_embedding_bound (f j)
        (hcontract j hj) B hB (fun k => greedyEmbedding (v k) (f j)) d
        (hinit j) hd (hstep j) k
  have hcoeff : ∀ k i, |v k i| ≤ C i := by
    intro k i
    have hb := Foundations.Spectral.norm_coeff_le_of_forall_eval_le
      f hf (v k) M (hbounded k) i
    rw [Complex.norm_intCast] at hb
    have hcast : (|v k i| : ℝ) ≤ (C i : ℝ) := by
      calc
        (|v k i| : ℝ) = |(v k i : ℝ)| := by simp
        _ ≤ ∑ j, ‖(Matrix.vandermonde f)⁻¹ i j‖ * M j := hb
        _ ≤ (C i : ℝ) := Int.le_ceil _
    exact_mod_cast hcast
  exact hcoeff

/-- Quantitative conjugate-carrier theorem. The integer bounds are computed
from the Vandermonde inverse and contracting-embedding disk bounds. -/
theorem greedy_periodicity_from_conjugates
    {n : ℕ} (f : Fin n → ℂ) (hf : Function.Injective f) (principal : Fin n)
    (B : ℝ) (hB : 0 ≤ B) (T : (Fin n → ℤ) → (Fin n → ℤ))
    (v : ℕ → Fin n → ℤ) (d : ℕ → ℤ)
    (htransition : ∀ k, v (k + 1) = T (v k))
    (hprincipal : ∀ k, ‖greedyEmbedding (v k) (f principal)‖ ≤ 1)
    (hcontract : ∀ j, j ≠ principal → ‖f j‖ < 1)
    (hinit : ∀ j, ‖greedyEmbedding (v 0) (f j)‖ ≤ 1)
    (hd : ∀ k, ‖(d k : ℂ)‖ ≤ B)
    (hstep : ∀ j k, greedyEmbedding (v (k + 1)) (f j) =
      f j * greedyEmbedding (v k) (f j) - (d k : ℂ)) :
    let M : Fin n → ℝ := fun j =>
      if j = principal then 1 else 1 + B / (1 - ‖f j‖)
    let C : Fin n → ℤ := fun i =>
      ⌈∑ j, ‖(Matrix.vandermonde f)⁻¹ i j‖ * M j⌉
    ∃ a b : ℕ, a < b ∧ b ≤ (greedyCoordinateBox C).card ∧
      ∀ k, v (a + k) = v (b + k) := by
  dsimp only
  exact greedy_eventually_periodic_of_coordinate_bound
    (fun i => ⌈∑ j, ‖(Matrix.vandermonde f)⁻¹ i j‖ *
      (if j = principal then 1 else 1 + B / (1 - ‖f j‖))⌉) T v htransition
    (greedy_coordinate_bound_from_conjugates f hf principal B hB v d
      hprincipal hcontract hinit hd hstep)

end Foundations.Substitutions
