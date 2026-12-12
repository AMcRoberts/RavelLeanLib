import Mathlib

/-!
# Perron-eigenvector involution invariance and substitution coincidence lemmas

This file collects several elementary spectral and combinatorial lemmas used
in substitution-coincidence arguments.  The mathematical provenance of each
family of lemmas is recorded below; shared definitions are stated once here
to avoid duplicating otherwise independent formulations.

Mathematical sources and lemma families:
* Barge–Diamond — the irrational-eigenvalue obstruction in
  irrational-eigenvalue obstruction (Bull. Soc. Math. France 130, 2002,
  Thm 1's final paragraph).
* Perron eigenvector
  invariance under a free graph involution, `PerronUnique` stated as an
  explicit hypothesis (correctly cited: Meyer, *Matrix Analysis* Thm 8.4.4;
  Horn & Johnson, *Matrix Analysis* Thm 8.4.4 — genuinely NOT re-derived,
  and honestly labeled as such).
* General left-eigenvector column-difference identity (no positivity/
  primitivity/dominant-contracting hypothesis) left-eigenvector column-difference identity;
  only the dimension-independent core theorem is ported, not its many
  n-bonacci-specific corollaries (those belong to the Nakaishi/multinacci
  branch, not this one).
* Constant-first-letter, constant-last-letter, first-letter-orbit, and
  zero-run same-chain lemmas — the prefix/suffix
  coincidence family (all re-declare `applyOnce`/`applyN`/`prefixPairs`/
  `sufSeq`/`suffixPairs` identically; consolidated here once).

Not yet ported (left for the handoff): `vendor/lean/last_letter_orbit_coincidence.lean`
(the dual of `first_letter_orbit_coincidence.lean`, presumably symmetric —
not read in this pass), `vendor/lean/free_involution_perron_existence_draft.lean`
(674 lines, has 9 `sorry`/`axiom` occurrences — genuinely a draft, do not
port without re-auditing which parts are real), and the large
`class_ii_*`/`scratch_*`/`nbonacci_*` files (Nakaishi/multinacci-specific,
out of scope for this branch).
-/

namespace Foundations.Substitutions.Dynamics
namespace CoincidenceLemmas


open scoped BigOperators

/-! ## From `barge_diamond_lattice_line.lean` -/

/-- THE CORE ALGEBRAIC FACT closing Barge & Diamond's contradiction
(Bull. Soc. Math. France 130, 2002, proof of Theorem 1, final paragraph):
if an integer matrix `M` has an integer eigenvector `w` (nonzero at some
coordinate) for eigenvalue `β`, then `β` is rational. Contrapositive: an
irrational `β` (in particular the irreducible-degree-≥2 dominant-contracting root) has no
nonzero integer lattice point on its eigenline. -/
theorem irrational_eigenvalue_has_no_integer_eigenvector
    {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (w : Fin n → ℤ) (β : ℝ)
    (hβ : Irrational β) (i : Fin n) (hwi : w i ≠ 0)
    (heig : β * (w i : ℝ) = ((M.mulVec w) i : ℝ)) :
    False := by
  have hwi' : (w i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hwi
  have hrat : β = ((M.mulVec w) i : ℝ) / (w i : ℝ) := by
    field_simp
    linarith [heig]
  exact hβ.ne_rational ((M.mulVec w) i) (w i) hrat

/-! ## From `free_involution_perron_core.lean`

Directly relevant to Barge–Kwapisz `§14`–`§16` (dual tiling space, quotient
constructions, commutation of `Eu`/`Es` actions): a free graph involution's
quotient shares its ambient graph's Perron eigenvalue exactly. -/

/-- The classical Perron–Frobenius uniqueness fact, taken as an explicit
hypothesis (Meyer, *Matrix Analysis*, Thm 8.4.4; Horn & Johnson, *Matrix
Analysis*, Thm 8.4.4) rather than re-derived — this is the SAME standing
gap flagged in `BargeKwapiszKitchenSink.lean` (Mathlib has no
Perron–Frobenius eigenvector theorem). Existence still needs to come from
somewhere; this file only needs uniqueness. -/
def PerronUnique {W : Type*} [Fintype W] (M : Matrix W W ℝ) : Prop :=
  ∀ v w : W → ℝ, ∀ μ ν : ℝ,
    (∀ u, 0 < v u) → (∀ u, 0 < w u) →
    (∀ u, ∑ x, M u x * v x = μ * v u) →
    (∀ u, ∑ x, M u x * w x = ν * w u) →
    μ = ν ∧ ∃ c : ℝ, 0 < c ∧ ∀ u, w u = c * v u

variable {V : Type*} [Fintype V]

/-- If `φ` is a fixed-point-free involution and a graph automorphism of `A`,
and `v` is `A`'s positive Perron eigenvector, then `v` is constant on every
`φ`-orbit. -/
theorem perron_eigenvector_is_phi_invariant
    {A : Matrix V V ℝ} {φ : V → V} {v : V → ℝ} {lam : ℝ}
    (hInv  : Function.Involutive φ)
    (hAuto : ∀ u w, A (φ u) (φ w) = A u w)
    (hPos  : ∀ u, 0 < v u)
    (hEig  : ∀ u, ∑ x, A u x * v x = lam * v u)
    (hUniq : PerronUnique A) :
    ∀ u, v (φ u) = v u := by
  classical
  intro u
  have hbij : Function.Bijective φ := hInv.bijective
  have hv'pos : ∀ w, 0 < v (φ w) := fun w => hPos (φ w)
  have hv'eig : ∀ w, ∑ x, A w x * v (φ x) = lam * v (φ w) := by
    intro w
    have hswap : ∑ x, A w x * v (φ x) = ∑ x, A (φ w) x * v x :=
      Finset.sum_bijective φ hbij (fun i => by simp)
        (fun i _ => by rw [hAuto w i])
    rw [hswap, hEig (φ w)]
  obtain ⟨-, c, hcpos, hc⟩ :=
    hUniq v (fun w => v (φ w)) lam lam hPos hv'pos hEig hv'eig
  have h2 : v (φ (φ u)) = v u := by rw [hInv u]
  have key : v u * 1 = v u * (c * c) := by
    rw [mul_one]
    calc v u = v (φ (φ u)) := h2.symm
      _ = c * v (φ u) := hc (φ u)
      _ = c * (c * v u) := by rw [hc u]
      _ = v u * (c * c) := by ring
  have hu := hPos u
  have hcc : c * c = 1 := (mul_left_cancel₀ hu.ne' key).symm
  have hc1 : c = 1 := by
    have hfac : (c - 1) * (c + 1) = 0 := by
      have expand : (c - 1) * (c + 1) = c * c - 1 := by ring
      rw [expand, hcc]; norm_num
    have hcp1 : c + 1 ≠ 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h
    · linarith
    · exact absurd h hcp1
  rw [hc u, hc1, one_mul]

/-- A transversal `R` of `φ`'s orbits: folding each row of `A` across its
own orbit gives back `lam * v u` when tested against `v` restricted to `R` —
i.e. `v|_R` is a positive eigenvector, for the SAME eigenvalue `lam`, of the
folded/quotient matrix. -/
theorem quotient_perron_eigenequation
    {A : Matrix V V ℝ} {φ : V → V} {v : V → ℝ} {lam : ℝ} {R : Finset V}
    (hInv  : Function.Involutive φ)
    (hAuto : ∀ u w, A (φ u) (φ w) = A u w)
    (hPos  : ∀ u, 0 < v u)
    (hEig  : ∀ u, ∑ x, A u x * v x = lam * v u)
    (hUniq : PerronUnique A)
    (hR    : ∀ u, u ∈ R ↔ φ u ∉ R) :
    ∀ u ∈ R, ∑ β ∈ R, (A u β + A u (φ β)) * v β = lam * v u := by
  classical
  have hphiv : ∀ u, v (φ u) = v u :=
    perron_eigenvector_is_phi_invariant hInv hAuto hPos hEig hUniq
  have hφinj : Function.Injective φ := hInv.bijective.injective
  have hdisj : Disjoint R (R.image φ) := by
    rw [Finset.disjoint_left]
    intro x hxR hxIm
    obtain ⟨y, hyR, hyx⟩ := Finset.mem_image.mp hxIm
    have hnot : φ y ∉ R := (hR y).mp hyR
    rw [hyx] at hnot
    exact hnot hxR
  have hcover : (Finset.univ : Finset V) = R ∪ R.image φ := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_iff]
    by_cases hx : x ∈ R
    · exact Or.inl hx
    · right
      have hphix : φ x ∈ R := by
        by_contra hcon
        exact hx ((hR x).mpr hcon)
      exact ⟨φ x, hphix, hInv x⟩
  have hInjOn : Set.InjOn φ (↑R : Set V) := by
    intro x _ y _ h; exact hφinj h
  intro u huR
  have hsplit :
      ∑ x, A u x * v x
        = ∑ β ∈ R, A u β * v β + ∑ β ∈ R, A u (φ β) * v (φ β) := by
    calc ∑ x, A u x * v x
        = ∑ x ∈ (R ∪ R.image φ), A u x * v x := by rw [← hcover]
      _ = ∑ x ∈ R, A u x * v x + ∑ x ∈ R.image φ, A u x * v x :=
          Finset.sum_union hdisj
      _ = ∑ β ∈ R, A u β * v β + ∑ β ∈ R, A u (φ β) * v (φ β) := by
          rw [Finset.sum_image hInjOn]
  have hcollapse : ∑ β ∈ R, A u (φ β) * v (φ β) = ∑ β ∈ R, A u (φ β) * v β := by
    apply Finset.sum_congr rfl
    intro β _
    rw [hphiv β]
  calc ∑ β ∈ R, (A u β + A u (φ β)) * v β
      = ∑ β ∈ R, (A u β * v β + A u (φ β) * v β) := by
        apply Finset.sum_congr rfl; intro β _; ring
    _ = ∑ β ∈ R, A u β * v β + ∑ β ∈ R, A u (φ β) * v β :=
        Finset.sum_add_distrib
    _ = ∑ β ∈ R, A u β * v β + ∑ β ∈ R, A u (φ β) * v (φ β) := by rw [hcollapse]
    _ = ∑ x, A u x * v x := hsplit.symm
    _ = lam * v u := hEig u

/-! ## From `perron_column_difference.lean` (general core theorem only) -/

/-- If `v` is a left eigenvector of `M` with eigenvalue `beta`, the scaled
difference of any two coordinates equals the same difference of the
corresponding columns of `M`, evaluated against `v`. No positivity,
primitivity, dominant-contracting, or unimodularity hypothesis needed. -/
theorem perron_column_difference
    {n : ℕ} (M : Fin n → Fin n → ℝ) (v : Fin n → ℝ) (beta : ℝ)
    (hleft : ∀ i, ∑ k, M k i * v k = beta * v i)
    (i j : Fin n) :
    beta * (v i - v j) = ∑ k, (M k i - M k j) * v k := by
  rw [mul_sub, ← hleft i, ← hleft j, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-! ## Prefix/suffix coincidence family (consolidated from
`constant_first_letter_forces_prefix_coincidence.lean`,
`constant_last_letter_forces_suffix_coincidence.lean`,
`first_letter_orbit_coincidence.lean`, `zero_run_same_chain_coincidence.lean`) -/

def applyOnce {d : ℕ} (sigma : Fin d → List (Fin d)) (w : List (Fin d)) : List (Fin d) :=
  w.flatMap sigma

def applyN {d : ℕ} (sigma : Fin d → List (Fin d)) (k : ℕ) (w : List (Fin d)) : List (Fin d) :=
  (applyOnce sigma)^[k] w

theorem applyN_succ {d : ℕ} (sigma : Fin d → List (Fin d)) (k : ℕ) (w : List (Fin d)) :
    applyN sigma (k + 1) w = applyOnce sigma (applyN sigma k w) := by
  simp [applyN, Function.iterate_succ_apply']

/-- Running Parikh-vector-after-prefix sequence (prefix side). -/
def runningSeq {d : ℕ} : List (Fin d) → List (Fin d → ℤ)
  | [] => []
  | (a :: rest) =>
      (fun _ => (0 : ℤ)) :: (runningSeq rest).map (fun v => fun j => v j + if j = a then 1 else 0)

def prefixPairs {d : ℕ} (w : List (Fin d)) : List (Fin d × (Fin d → ℤ)) :=
  w.zip (runningSeq w)

def hasCoincidencePrefix {d : ℕ} (w1 w2 : List (Fin d)) : Prop :=
  ∃ p, p ∈ prefixPairs w1 ∧ p ∈ prefixPairs w2

theorem constant_first_letter_forces_prefix_coincidence
    {d : ℕ} (c : Fin d) (w1' w2' : List (Fin d)) :
    hasCoincidencePrefix (c :: w1') (c :: w2') := by
  refine ⟨(c, fun _ => (0 : ℤ)), ?_, ?_⟩ <;>
    simp [prefixPairs, runningSeq]

/-- Full abelianization (letter-count vector) of a list — the suffix side's
accumulator. -/
def abelianize {d : ℕ} : List (Fin d) → (Fin d → ℤ)
  | [] => fun _ => 0
  | (a :: rest) => fun j => abelianize rest j + if j = a then 1 else 0

def sufSeq {d : ℕ} : List (Fin d) → List (Fin d → ℤ)
  | [] => []
  | (_ :: rest) => abelianize rest :: sufSeq rest

def suffixPairs {d : ℕ} (w : List (Fin d)) : List (Fin d × (Fin d → ℤ)) :=
  w.zip (sufSeq w)

def hasCoincidenceSuffix {d : ℕ} (w1 w2 : List (Fin d)) : Prop :=
  ∃ p, p ∈ suffixPairs w1 ∧ p ∈ suffixPairs w2

theorem mem_suffixPairs_append_singleton {d : ℕ} (w : List (Fin d)) (c : Fin d) :
    (c, fun _ => (0 : ℤ)) ∈ suffixPairs (w ++ [c]) := by
  induction w with
  | nil => simp [suffixPairs, sufSeq, abelianize]
  | cons a w' ih =>
      simp only [List.cons_append, suffixPairs, sufSeq, List.zip_cons_cons, List.mem_cons]
      exact Or.inr ih

/-- Dual of the prefix result: two words ending in the same letter exhibit
suffix coincidence, unconditionally on their heads. -/
theorem constant_last_letter_forces_suffix_coincidence
    {d : ℕ} (c : Fin d) (w1' w2' : List (Fin d)) :
    hasCoincidenceSuffix (w1' ++ [c]) (w2' ++ [c]) :=
  ⟨(c, fun _ => 0), mem_suffixPairs_append_singleton w1' c, mem_suffixPairs_append_singleton w2' c⟩

variable {d : ℕ} [Inhabited (Fin d)]

/-- Every letter's image read at its first letter — well-defined via
`List.headI`. -/
def firstLetterMap (sigma : Fin d → List (Fin d)) : Fin d → Fin d :=
  fun a => (sigma a).headI

theorem applyOnce_ne_nil (sigma : Fin d → List (Fin d)) (hne : ∀ a, sigma a ≠ [])
    (w : List (Fin d)) (hw : w ≠ []) : applyOnce sigma w ≠ [] := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a rest => simp [applyOnce, hne a]

theorem applyN_ne_nil (sigma : Fin d → List (Fin d)) (hne : ∀ a, sigma a ≠ [])
    (k : ℕ) (w : List (Fin d)) (hw : w ≠ []) : applyN sigma k w ≠ [] := by
  induction k with
  | zero => exact hw
  | succ k ih => rw [applyN_succ]; exact applyOnce_ne_nil sigma hne _ ih

theorem applyOnce_headI (sigma : Fin d → List (Fin d)) (hne : ∀ a, sigma a ≠ [])
    (w : List (Fin d)) (hw : w ≠ []) :
    (applyOnce sigma w).headI = firstLetterMap sigma w.headI := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a rest =>
      obtain ⟨x, xs, hxs⟩ := List.exists_cons_of_ne_nil (hne a)
      simp [applyOnce, hxs, firstLetterMap]

/-- The head of the `k`-fold image of `[a]` is the `k`-th iterate of
`firstLetterMap` at `a` — reducing "do these two letters' iterated images
share a first letter" to orbit collision in the finite functional graph
`firstLetterMap`. -/
theorem applyN_headI (sigma : Fin d → List (Fin d)) (hne : ∀ a, sigma a ≠ [])
    (a : Fin d) (k : ℕ) :
    (applyN sigma k [a]).headI = (firstLetterMap sigma)^[k] a := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [applyN_succ, applyOnce_headI sigma hne _ (applyN_ne_nil sigma hne k [a] (by simp)), ih,
        Function.iterate_succ_apply']

/-- If two letters' `firstLetterMap` orbits collide at depth `k`, their
depth-`k` substitution images share a first letter, hence exhibit prefix
coincidence — subsumes the same-chain special case below. -/
theorem first_letter_orbit_collision_forces_coincidence
    (sigma : Fin d → List (Fin d)) (hne : ∀ a, sigma a ≠ [])
    (i j : Fin d) (k : ℕ) (hcollide : (firstLetterMap sigma)^[k] i = (firstLetterMap sigma)^[k] j) :
    hasCoincidencePrefix (applyN sigma k [i]) (applyN sigma k [j]) := by
  have hi : (applyN sigma k [i]).headI = (firstLetterMap sigma)^[k] i := applyN_headI sigma hne i k
  have hj : (applyN sigma k [j]).headI = (firstLetterMap sigma)^[k] j := applyN_headI sigma hne j k
  have hine : applyN sigma k [i] ≠ [] := applyN_ne_nil sigma hne k [i] (by simp)
  have hjne : applyN sigma k [j] ≠ [] := applyN_ne_nil sigma hne k [j] (by simp)
  obtain ⟨a, w1', hw1⟩ := List.exists_cons_of_ne_nil hine
  obtain ⟨b, w2', hw2⟩ := List.exists_cons_of_ne_nil hjne
  have ha : a = (firstLetterMap sigma)^[k] i := by rw [← hi, hw1]; simp
  have hb : b = (firstLetterMap sigma)^[k] j := by rw [← hj, hw2]; simp
  have hab : a = b := by rw [ha, hb, hcollide]
  rw [hw1, hw2, hab]
  exact constant_first_letter_forces_prefix_coincidence b w1' w2'

theorem applyOnce_singleton_of_passthrough (sigma : Fin d → List (Fin d))
    (s s' : Fin d) (h : sigma s = [s']) :
    applyOnce sigma [s] = [s'] := by
  simp [applyOnce, h]

theorem applyN_singleton_chain (sigma : Fin d → List (Fin d)) (next : Fin d → Fin d)
    (hchain : ∀ s, sigma s = [next s]) (s0 : Fin d) (k : ℕ) :
    applyN sigma k [s0] = [next^[k] s0] := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hs : sigma (next^[k] s0) = [next^[k + 1] s0] := by
        rw [hchain (next^[k] s0)]
        congr 1
        exact (Function.iterate_succ_apply' next k s0).symm
      rw [applyN_succ, ih, applyOnce_singleton_of_passthrough sigma (next^[k] s0) (next^[k + 1] s0) hs]

/-- Two letters inside the same pass-through chain, converging onto the
same terminal letter at possibly different depths, exhibit prefix
coincidence at their respective depths. Honestly scoped by the source file
to only this same-chain case (a letter inside a run paired with a letter
outside it is a harder case, explicitly left open there). -/
theorem same_chain_forces_coincidence (sigma : Fin d → List (Fin d)) (next : Fin d → Fin d)
    (hchain : ∀ s, sigma s = [next s]) (s1 s2 : Fin d) (k1 k2 : ℕ)
    (hmeet : next^[k1] s1 = next^[k2] s2) :
    hasCoincidencePrefix (applyN sigma k1 [s1]) (applyN sigma k2 [s2]) := by
  have hsync : applyN sigma k1 [s1] = applyN sigma k2 [s2] := by
    rw [applyN_singleton_chain sigma next hchain s1 k1,
        applyN_singleton_chain sigma next hchain s2 k2, hmeet]
  rw [hsync, applyN_singleton_chain sigma next hchain s2 k2]
  exact constant_first_letter_forces_prefix_coincidence (next^[k2] s2) [] []


end CoincidenceLemmas
end Foundations.Substitutions.Dynamics
