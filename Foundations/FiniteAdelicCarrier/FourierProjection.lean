import Foundations.FiniteAdelicCarrier.FourierCocycle
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The exact character projection of coincidence counts (Li–Liu mechanism)

Characters of `ℤⁿ / N ℤⁿ` are `v ↦ e(k · v / N)`, `k ∈ (ℤ/N)ⁿ`.

* `orth`: `Σ_k e(pair (k/N) v) = Nⁿ · [N ∣ v]` (all coordinates).
* `ftr_eq_sum`: `ftr κ w a = Σ_{i < |w|, w_i = a} e(κ · ab(w[<i]))`.
* `projection`: `Nⁿ · #{(i, j) : w_i = w'_j = a, ab(w[<i]) − ab(w'[<j]) ≡ E (mod N)}
  = Σ_k ftr (k/N) w a · conj (ftr (k/N) w' a) · e(−(k/N) · E)`.

The `k = 0` term is the diagonal `#_a(w) · #_a(w')`; the nonzero characters are the residual. With `ftr_iter`,
the word sums at level `m` are cocycle products `B(κ) ⋯ B(M^{T(m−1)}κ)`, so coincidence counts of two sheets are
expressed exactly through the cocycle over `κ ↦ Mᵀ κ`.
-/

namespace Foundations.FiniteAdelicCarrier.Fourier

open PisotSpec PisotSpec.Subst Complex Matrix

variable {n : ℕ}

/-- The frequency `k / N`. -/
noncomputable def freq (N : ℕ) (k : Fin n → Fin N) : Fin n → ℝ := fun a => ((k a : ℕ) : ℝ) / N

theorem ex_int_mul (N : ℕ) (hN : 0 < N) (v : ℤ) (j : ℕ) :
    ex ((j : ℝ) / N * v) = (Complex.exp (2 * Real.pi * I * v / N)) ^ j := by
  rw [ex, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

/-- One-dimensional orthogonality. -/
theorem orth1 (N : ℕ) (hN : 0 < N) (v : ℤ) :
    ∑ j : Fin N, ex (((j : ℕ) : ℝ) / N * v) = if (N : ℤ) ∣ v then (N : ℂ) else 0 := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set ζ := Complex.exp (2 * Real.pi * I * v / N) with hζ
  have hsum : ∑ j : Fin N, ex (((j : ℕ) : ℝ) / N * v) = ∑ j ∈ Finset.range N, ζ ^ j := by
    rw [Fin.sum_univ_eq_sum_range (fun j => ex ((j : ℝ) / N * v))]
    exact Finset.sum_congr rfl fun j _ => ex_int_mul N hN v j
  rw [hsum]
  have hζN : ζ ^ N = 1 := by
    rw [hζ, ← Complex.exp_nat_mul]
    rw [show (N : ℂ) * (2 * Real.pi * I * v / N) = (v : ℂ) * (2 * Real.pi * I) by
      field_simp]
    exact Complex.exp_int_mul_two_pi_mul_I v
  by_cases hd : (N : ℤ) ∣ v
  · rw [if_pos hd]
    obtain ⟨c, hc⟩ := hd
    have : ζ = 1 := by
      rw [hζ, hc]
      rw [show (2 * Real.pi * I * (((N : ℤ) * c : ℤ) : ℂ) / N) = (c : ℂ) * (2 * Real.pi * I) by
        push_cast; field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I c
    simp [this]
  · rw [if_neg hd]
    have hne : ζ ≠ 1 := by
      intro h1
      rw [hζ, Complex.exp_eq_one_iff] at h1
      obtain ⟨c, hc⟩ := h1
      apply hd
      refine ⟨c, ?_⟩
      have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
      have h2 : (v : ℂ) = (N : ℂ) * c := by
        field_simp at hc
        exact hc
      exact_mod_cast h2
    rw [geom_sum_eq hne, hζN, sub_self, zero_div]

/-- **Orthogonality** on `(ℤ/N)ⁿ`. -/
theorem orth (N : ℕ) (hN : 0 < N) (v : Fin n → ℤ) :
    ∑ k : Fin n → Fin N, ex (pair (freq N k) v) = if ∀ a, (N : ℤ) ∣ v a then (N : ℂ) ^ n else 0 := by
  have hprod : ∀ k : Fin n → Fin N, ex (pair (freq N k) v) = ∏ a, ex (((k a : ℕ) : ℝ) / N * v a) := by
    intro k
    simp only [pair, freq]
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp [ex_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ex_add, ih]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun a (j : Fin N) => ex (((j : ℕ) : ℝ) / N * v a))]
  simp_rw [orth1 N hN]
  by_cases h : ∀ a, (N : ℤ) ∣ v a
  · rw [if_pos h]; simp [h]
  · rw [if_neg h]
    push Not at h
    obtain ⟨a, ha⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])

theorem pair_sub (κ : Fin n → ℝ) (u v : Fin n → ℤ) : pair κ (u - v) = pair κ u - pair κ v := by
  simp [pair, mul_sub, Finset.sum_sub_distrib]

theorem conj_ex (t : ℝ) : (starRingEnd ℂ) (ex t) = ex (-t) := by
  simp only [ex, ← Complex.exp_conj, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  congr 1; push_cast; ring

/-- Closed form of the word sum. -/
theorem ftr_eq_sum (κ : Fin n → ℝ) (w : List (Fin n)) (a : Fin n) :
    ftr κ w a = ∑ i : Fin w.length, if w[i] = a then ex (pair κ (ab (w.take i))) else 0 := by
  induction w with
  | nil => simp [ftr]
  | cons c w ih =>
    show ftr κ (c :: w) a = ∑ i : Fin (w.length + 1), if (c :: w)[i] = a then ex (pair κ (ab ((c :: w).take i))) else 0
    rw [Fin.sum_univ_succ]
    simp only [ftr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih, Fin.getElem_fin, Fin.val_zero,
      List.getElem_cons_zero, List.take_zero, Fin.val_succ, List.getElem_cons_succ, List.take_succ_cons, ab_cons',
      pair_add, ex_add, Finset.mul_sum]
    congr 1
    · by_cases h : c = a
      · subst h; simp [ab, pair, ex_zero]
      · simp [Pi.single_apply, Ne.symm h, h]
    · refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp

/-- One character term expanded over pairs of positions. -/
theorem char_term (N : ℕ) (w w' : List (Fin n)) (a : Fin n) (E : Fin n → ℤ) (k : Fin n → Fin N) :
    ftr (freq N k) w a * (starRingEnd ℂ) (ftr (freq N k) w' a) * ex (-pair (freq N k) E) =
      ∑ ij : Fin w.length × Fin w'.length,
        if w[ij.1] = a ∧ w'[ij.2] = a then ex (pair (freq N k) (ab (w.take ij.1) - ab (w'.take ij.2) - E)) else 0 := by
  rw [ftr_eq_sum, ftr_eq_sum, map_sum, Finset.sum_mul_sum, Finset.sum_mul, ← Finset.univ_product_univ,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.getElem_fin]
  by_cases hi : w[(i : ℕ)] = a
  · by_cases hj : w'[(j : ℕ)] = a
    · rw [if_pos hi, if_pos hj, if_pos ⟨hi, hj⟩, conj_ex, ← ex_add, ← ex_add, pair_sub, pair_sub]
      congr 1 <;> ring
    · rw [if_pos hi, if_neg hj, map_zero, mul_zero, zero_mul,
        if_neg (show ¬ (w[(i : ℕ)] = a ∧ w'[(j : ℕ)] = a) from fun h => hj h.2)]
  · rw [if_neg hi, zero_mul, zero_mul,
      if_neg (show ¬ (w[(i : ℕ)] = a ∧ w'[(j : ℕ)] = a) from fun h => hi h.1)]

/-- Summing one pair's term over all characters gives the congruence indicator. -/
theorem char_sum_pair (N : ℕ) (hN : 0 < N) (w w' : List (Fin n)) (a : Fin n) (E : Fin n → ℤ)
    (ij : Fin w.length × Fin w'.length) :
    (∑ k : Fin n → Fin N, if w[ij.1] = a ∧ w'[ij.2] = a then
        ex (pair (freq N k) (ab (w.take ij.1) - ab (w'.take ij.2) - E)) else 0)
      = if w[ij.1] = a ∧ w'[ij.2] = a ∧ ∀ c, (N : ℤ) ∣ (ab (w.take ij.1) - ab (w'.take ij.2) - E) c then
        (N : ℂ) ^ n else 0 := by
  by_cases h : w[ij.1] = a ∧ w'[ij.2] = a
  · rw [Finset.sum_congr rfl (fun k _ => if_pos h), orth N hN]
    by_cases hd : ∀ c, (N : ℤ) ∣ (ab (w.take ij.1) - ab (w'.take ij.2) - E) c
    · rw [if_pos hd, if_pos ⟨h.1, h.2, hd⟩]
    · rw [if_neg hd, if_neg (fun h' => hd h'.2.2)]
  · rw [Finset.sum_congr rfl (fun k _ => if_neg h), Finset.sum_const_zero,
      if_neg (fun h' => h ⟨h'.1, h'.2.1⟩)]

/-- **The exact character projection (Li–Liu mechanism).** For `N ≥ 1`, `Nⁿ` times the number of equal-letter
pairs whose lifted vertices differ by `E` modulo `N` equals the character sum of the two word transforms. -/
theorem projection (N : ℕ) (hN : 0 < N) (w w' : List (Fin n)) (a : Fin n) (E : Fin n → ℤ) :
    ((N : ℂ) ^ n) * (((Finset.univ : Finset (Fin w.length × Fin w'.length)).filter fun ij =>
        w[ij.1] = a ∧ w'[ij.2] = a ∧ ∀ c, (N : ℤ) ∣ (ab (w.take ij.1) - ab (w'.take ij.2) - E) c).card : ℂ)
      = ∑ k : Fin n → Fin N, ftr (freq N k) w a * (starRingEnd ℂ) (ftr (freq N k) w' a) *
          ex (-pair (freq N k) E) := by
  classical
  simp_rw [char_term]
  rw [Finset.sum_comm]
  simp_rw [char_sum_pair N hN w w' a E]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Fourier averaging reads the exact weighted return comparison whenever
the quotient separates the finitely many retained defect vectors from zero.
The weights may include the Haar mass and the retained occurrence mark. -/
theorem weighted_exact_defect_projection {H : Type*} (histories : Finset H)
    (defect : H → Fin n → ℤ) (weight : H → ℂ) (N : ℕ) (hN : 0 < N)
    (hsmall : ∀ h ∈ histories, ∀ i, (defect h i).natAbs < N) :
    ∑ k : Fin n → Fin N, ∑ h ∈ histories, weight h * ex (pair (freq N k) (defect h)) =
      (N : ℂ) ^ n * ∑ h ∈ histories, if defect h = 0 then weight h else 0 := by
  classical
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hd : (∀ i, (N : ℤ) ∣ defect h i) ↔ defect h = 0 := by
    constructor
    · intro hv
      funext i
      exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hv i) (by simpa using hsmall h hh i)
    · intro hv
      simp [hv]
  rw [← Finset.mul_sum, orth N hN _]
  simp only [hd]
  split_ifs <;> ring

/-- Choose two separating moduli once for the finite set of detector states.
At every depth an integer linear combination of the two unnormalized
character sums recovers the same weighted exact period. -/
theorem weighted_period_coprime_twists {I H S : Type*} [Fintype S]
    (histories : I → Finset H) (state : I → H → S)
    (defect : S → Fin n → ℤ) (weight : I → H → ℂ) (avoid : ℕ) (havoid : 0 < avoid) :
    ∃ N : ℕ, 0 < N ∧ N.Coprime avoid ∧ (N + avoid).Coprime avoid ∧ ∃ a b : ℤ,
      a * (N : ℤ) ^ n + b * ((N + avoid : ℕ) : ℤ) ^ n = 1 ∧
      ∀ d : I,
      (a : ℂ) * (∑ k : Fin n → Fin N,
        ∑ h ∈ histories d, weight d h * ex (pair (freq N k) (defect (state d h)))) +
        (b : ℂ) * (∑ k : Fin n → Fin (N + avoid),
          ∑ h ∈ histories d, weight d h * ex (pair (freq (N + avoid) k) (defect (state d h)))) =
        ∑ h ∈ histories d, if defect (state d h) = 0 then weight d h else 0 := by
  classical
  let K := (∑ s : S, ∑ i, (defect s i).natAbs) + 1
  let N := avoid * K + 1
  have hN : 0 < N := Nat.succ_pos _
  have hKN : K ≤ N := by
    have h := Nat.mul_le_mul_right K (Nat.succ_le_of_lt havoid)
    simpa [N] using h.trans (Nat.le_succ (avoid * K))
  have hsmall (s : S) (i : Fin n) : (defect s i).natAbs < N := by
    apply lt_of_lt_of_le _ hKN
    apply Nat.lt_succ_of_le
    calc
      (defect s i).natAbs ≤ ∑ j, (defect s j).natAbs :=
        Finset.single_le_sum (f := fun j => (defect s j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      _ ≤ ∑ s : S, ∑ j, (defect s j).natAbs :=
        Finset.single_le_sum (f := fun s => ∑ j, (defect s j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
  have hc₁ : IsCoprime (N : ℤ) (avoid : ℤ) := by
    refine ⟨1, -(K : ℤ), ?_⟩
    simp only [N, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
    ring
  have hc₂ : IsCoprime ((N + avoid : ℕ) : ℤ) (avoid : ℤ) := by
    refine ⟨1, -((K : ℤ) + 1), ?_⟩
    simp only [N, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
    ring
  have hcop : IsCoprime (N : ℤ) ((N + avoid : ℕ) : ℤ) := by
    refine ⟨(K : ℤ) + 1, -(K : ℤ), ?_⟩
    simp only [N, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
    ring
  obtain ⟨a, b, hab⟩ := (hcop.pow : IsCoprime ((N : ℤ) ^ n) (((N + avoid : ℕ) : ℤ) ^ n))
  refine ⟨N, hN, hc₁.natCoprime, hc₂.natCoprime, a, b, hab, fun d => ?_⟩
  rw [weighted_exact_defect_projection (histories d) (fun h => defect (state d h)) (weight d)
      N hN (fun h _ i => hsmall (state d h) i),
    weighted_exact_defect_projection (histories d) (fun h => defect (state d h)) (weight d)
      (N + avoid) (by omega) (fun h _ i => (hsmall (state d h) i).trans_le (Nat.le_add_right _ _))]
  rw [← mul_assoc, ← mul_assoc, ← add_mul]
  have habC := congrArg (fun x : ℤ => (x : ℂ)) hab
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_one] at habC
  rw [habC, one_mul]

/-- The character phase defined algebraically, so the same indexed sum
can be formed in the ring of integers at a finite place. -/
def integralPhase {A : Type*} [CommRing A] {N : ℕ} (ζ : Aˣ)
    (k : Fin n → Fin N) (v : Fin n → ℤ) : A :=
  ∏ i, (((ζ ^ (v i)) ^ (k i : ℕ) : Aˣ) : A)

/-- Orthogonality over an integral coefficient ring containing the
primitive root, with no division by the character group order. -/
theorem integral_phase_orth {A : Type*} [CommRing A] [IsDomain A]
    {N : ℕ} (ζ : Aˣ) (hζ : IsPrimitiveRoot ζ N) (v : Fin n → ℤ) :
    (∑ k : Fin n → Fin N, integralPhase ζ k v) =
      if ∀ i, (N : ℤ) ∣ v i then (N : A) ^ n else 0 := by
  classical
  have hcoord (a : ℤ) : (∑ j : Fin N, (((ζ ^ a) ^ (j : ℕ) : Aˣ) : A)) =
      if (N : ℤ) ∣ a then (N : A) else 0 := by
    let x : A := ((ζ ^ a : Aˣ) : A)
    change (∑ j : Fin N, x ^ (j : ℕ)) = _
    rw [Fin.sum_univ_eq_sum_range (fun j => x ^ (j : ℕ))]
    by_cases hd : (N : ℤ) ∣ a
    · have hx : x = 1 := congrArg Units.val ((hζ.zpow_eq_one_iff_dvd a).mpr hd)
      simp [hx, hd]
    · have hx : x ≠ 1 := fun h => hd ((hζ.zpow_eq_one_iff_dvd a).mp (Units.ext h))
      have hu : (ζ ^ a) ^ N = 1 := by
        rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast,
          hζ.pow_eq_one, _root_.one_zpow]
      have hxN : x ^ N = 1 := by
        have he := congrArg (fun y : Aˣ => (y : A)) hu
        simpa only [Units.val_pow_eq_pow_val, Units.val_one, x] using he
      have hg := geom_sum_mul x N
      rw [hxN, sub_self] at hg
      rw [if_neg hd]
      exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hx)
  unfold integralPhase
  rw [← Fintype.prod_sum (fun i (j : Fin N) => (((ζ ^ (v i)) ^ (j : ℕ) : Aˣ) : A))]
  simp_rw [hcoord]
  by_cases h : ∀ i, (N : ℤ) ∣ v i
  · simp [h]
  · rw [if_neg h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- The exact integral Fourier identity also holds with kernel-valued
weights. Thus a common linear correction can be applied to every summand
before projection without changing the comparison. -/
theorem weighted_integral_defect_projection {A H V : Type*} [CommRing A] [IsDomain A]
    [AddCommMonoid V] [Module A V]
    (histories : Finset H) (defect : H → Fin n → ℤ) (weight : H → V)
    {N : ℕ} (ζ : Aˣ) (hζ : IsPrimitiveRoot ζ N)
    (hsmall : ∀ h ∈ histories, ∀ i, (defect h i).natAbs < N) :
    ∑ k : Fin n → Fin N, ∑ h ∈ histories, integralPhase ζ k (defect h) • weight h =
      (N : A) ^ n • ∑ h ∈ histories, if defect h = 0 then weight h else 0 := by
  classical
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hd : (∀ i, (N : ℤ) ∣ defect h i) ↔ defect h = 0 := by
    constructor
    · intro hv
      funext i
      exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hv i) (by simpa using hsmall h hh i)
    · intro hv
      simp [hv]
  rw [← Finset.sum_smul, integral_phase_orth ζ hζ]
  simp [hd, ite_smul, smul_ite]

/-- Raising the character phases to a power is exactly changing the
chosen root. If the exponent is coprime to the modulus, the resulting
Fourier projector is the same integral readout. -/
theorem integral_phase_pow {A : Type*} [CommRing A] {N : ℕ} (ζ : Aˣ)
    (k : Fin n → Fin N) (v : Fin n → ℤ) (q : ℕ) :
    integralPhase ζ k v ^ q = integralPhase (ζ ^ q) k v := by
  unfold integralPhase
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [← Units.val_pow_eq_pow_val]
  congr 1
  simp only [← zpow_natCast, ← _root_.zpow_mul]
  congr 1
  ring

/-- The coprime Fourier presentations glue inside any common submodule
of the corrected kernel space, including each level of an ideal filtration. -/
theorem weighted_integral_twists_mem_iff {A H V : Type*} [CommRing A] [IsDomain A]
    [AddCommMonoid V] [Module A V] (J : Submodule A V)
    (histories : Finset H) (defect : H → Fin n → ℤ) (weight : H → V)
    {N M : ℕ} (ζ : Aˣ) (hζ : IsPrimitiveRoot ζ N) (η : Aˣ) (hη : IsPrimitiveRoot η M)
    (hcop : N.Coprime M)
    (hN : ∀ h ∈ histories, ∀ i, (defect h i).natAbs < N)
    (hM : ∀ h ∈ histories, ∀ i, (defect h i).natAbs < M) :
    ((∑ k : Fin n → Fin N, ∑ h ∈ histories, integralPhase ζ k (defect h) • weight h) ∈ J ∧
      (∑ k : Fin n → Fin M, ∑ h ∈ histories, integralPhase η k (defect h) • weight h) ∈ J) ↔
        (∑ h ∈ histories, if defect h = 0 then weight h else 0) ∈ J := by
  classical
  rw [weighted_integral_defect_projection histories defect weight ζ hζ hN,
    weighted_integral_defect_projection histories defect weight η hη hM]
  let x := ∑ h ∈ histories, if defect h = 0 then weight h else 0
  change ((N : A) ^ n • x ∈ J ∧ (M : A) ^ n • x ∈ J) ↔ x ∈ J
  constructor
  · rintro ⟨ha, hb⟩
    have hc : IsCoprime (N : A) (M : A) := hcop.cast
    obtain ⟨a, b, hab⟩ := (hc.pow : IsCoprime ((N : A) ^ n) ((M : A) ^ n))
    have hadd := J.add_mem (J.smul_mem a ha) (J.smul_mem b hb)
    rwa [smul_smul, smul_smul, ← add_smul, hab, one_smul] at hadd
  · exact fun h => ⟨J.smul_mem _ h, J.smul_mem _ h⟩

/-- After retaining the mark, a kernel congruence removes the coordinate
error. The remaining congruence compares two mark evaluations on one
and the same kernel. -/
theorem marked_kernel_comparison {A V : Type*} [CommRing A]
    [AddCommGroup V] [Module A V] (I : Ideal A)
    (plus minus : V →ₗ[A] A) (F G : V)
    (hclose : plus (F - G) ∈ I) :
    plus F - minus G ∈ I ↔ plus G - minus G ∈ I := by
  have hdiff : (plus F - minus G) - (plus G - minus G) ∈ I := by
    simpa only [map_sub, sub_sub_sub_cancel_right] using hclose
  constructor
  · intro hp
    simpa only [sub_sub_cancel] using I.sub_mem hp hdiff
  · intro hp
    simpa only [sub_add_cancel] using I.add_mem hdiff hp

end Foundations.FiniteAdelicCarrier.Fourier
