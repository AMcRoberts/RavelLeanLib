import Foundations.FiniteAdelicCarrier.TrapCharacterIdentity

/-!
# The geometric character identity of a trap (Perron-dual frequencies)

A trap forbids GEOMETRIC coincidences: two tiles with the same letter at the same real position, i.e. lattice
vertices differing by an element of `K = ker ℓ ∩ ℤⁿ`. Take any integer map `Φ : ℤⁿ → ℤᵈ` with
`Φ x = 0 → ℓ · x = 0` (the coarsest choice has kernel exactly `K`; `Φ = id` recovers the lattice identity).
The characters used are `κ = Φᵀ k / N`, `k ∈ (ℤ/N)ᵈ` — the frequencies trivial on `ker Φ`; when `Φ M = M_P Φ` they
are preserved by `Mᵀ`, so the cocycle stays on the `d`-dimensional Perron-dual torus.

* `projectionΦ`: `Nᵈ · #{equal-letter pairs with Φ(vertex difference − E) ≡ 0 (mod N)} =
  Σ_k ftr (Φᵀk/N) w a · conj (ftr (Φᵀk/N) w' a) · e(−(Φᵀk/N) · E)`.
* `trap_geometric_identity`: for any trap state with integral lift `D₀` and `N` above the projected vertex
  differences, the character sum over `(ℤ/N)ᵈ` with phase `e(−(Φᵀk/N) · Mᵐ D₀)` vanishes. Valid for every substitution,
  reducible ones included.
-/

namespace Foundations.FiniteAdelicCarrier.Fourier

open PisotSpec PisotSpec.Subst Matrix

variable {n d : ℕ}

/-- Frequencies `Φᵀ k / N`. -/
noncomputable def freqΦ (Φ : Matrix (Fin d) (Fin n) ℤ) (N : ℕ) (k : Fin d → Fin N) : Fin n → ℝ :=
  fun a => ∑ r, (((k r : ℕ) : ℝ) / N) * (Φ r a : ℝ)

theorem pair_freqΦ (Φ : Matrix (Fin d) (Fin n) ℤ) (N : ℕ) (k : Fin d → Fin N) (v : Fin n → ℤ) :
    pair (freqΦ Φ N k) v = pair (freq N k) (Φ *ᵥ v) := by
  simp only [pair, freqΦ, freq, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => by ring

theorem char_termΦ (Φ : Matrix (Fin d) (Fin n) ℤ) (N : ℕ) (w w' : List (Fin n)) (a : Fin n) (E : Fin n → ℤ)
    (k : Fin d → Fin N) :
    ftr (freqΦ Φ N k) w a * (starRingEnd ℂ) (ftr (freqΦ Φ N k) w' a) * ex (-pair (freqΦ Φ N k) E) =
      ∑ ij : Fin w.length × Fin w'.length, if w[ij.1] = a ∧ w'[ij.2] = a then
        ex (pair (freq N k) (Φ *ᵥ (ab (w.take ij.1) - ab (w'.take ij.2) - E))) else 0 := by
  rw [ftr_eq_sum, ftr_eq_sum, map_sum, Finset.sum_mul_sum, Finset.sum_mul, ← Finset.univ_product_univ,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.getElem_fin]
  by_cases hi : w[(i : ℕ)] = a
  · by_cases hj : w'[(j : ℕ)] = a
    · rw [if_pos hi, if_pos hj, if_pos ⟨hi, hj⟩, conj_ex, ← ex_add, ← ex_add, ← pair_freqΦ, pair_sub, pair_sub]
      congr 1 <;> ring
    · rw [if_pos hi, if_neg hj, map_zero, mul_zero, zero_mul,
        if_neg (show ¬ (w[(i : ℕ)] = a ∧ w'[(j : ℕ)] = a) from fun h => hj h.2)]
  · rw [if_neg hi, zero_mul, zero_mul,
      if_neg (show ¬ (w[(i : ℕ)] = a ∧ w'[(j : ℕ)] = a) from fun h => hi h.1)]

theorem char_sum_pairΦ (Φ : Matrix (Fin d) (Fin n) ℤ) (N : ℕ) (hN : 0 < N) (w w' : List (Fin n)) (a : Fin n)
    (E : Fin n → ℤ) (ij : Fin w.length × Fin w'.length) :
    (∑ k : Fin d → Fin N, if w[ij.1] = a ∧ w'[ij.2] = a then
        ex (pair (freq N k) (Φ *ᵥ (ab (w.take ij.1) - ab (w'.take ij.2) - E))) else 0)
      = if w[ij.1] = a ∧ w'[ij.2] = a ∧ ∀ r, (N : ℤ) ∣ (Φ *ᵥ (ab (w.take ij.1) - ab (w'.take ij.2) - E)) r then
        (N : ℂ) ^ d else 0 := by
  by_cases h : w[ij.1] = a ∧ w'[ij.2] = a
  · rw [Finset.sum_congr rfl (fun k _ => if_pos h), orth N hN]
    by_cases hd : ∀ r, (N : ℤ) ∣ (Φ *ᵥ (ab (w.take ij.1) - ab (w'.take ij.2) - E)) r
    · rw [if_pos hd, if_pos ⟨h.1, h.2, hd⟩]
    · rw [if_neg hd, if_neg (fun h' => hd h'.2.2)]
  · rw [Finset.sum_congr rfl (fun k _ => if_neg h), Finset.sum_const_zero,
      if_neg (fun h' => h ⟨h'.1, h'.2.1⟩)]

/-- **The character projection on the Perron-dual frequencies.** -/
theorem projectionΦ (Φ : Matrix (Fin d) (Fin n) ℤ) (N : ℕ) (hN : 0 < N) (w w' : List (Fin n)) (a : Fin n)
    (E : Fin n → ℤ) :
    ((N : ℂ) ^ d) * (((Finset.univ : Finset (Fin w.length × Fin w'.length)).filter fun ij =>
        w[ij.1] = a ∧ w'[ij.2] = a ∧ ∀ r, (N : ℤ) ∣ (Φ *ᵥ (ab (w.take ij.1) - ab (w'.take ij.2) - E)) r).card : ℂ)
      = ∑ k : Fin d → Fin N, ftr (freqΦ Φ N k) w a * (starRingEnd ℂ) (ftr (freqΦ Φ N k) w' a) *
          ex (-pair (freqΦ Φ N k) E) := by
  classical
  simp_rw [char_termΦ]
  rw [Finset.sum_comm]
  simp_rw [char_sum_pairΦ Φ N hN w w' a E]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

variable (σ : Subst n)

/-- **The geometric character identity of a trap.** -/
theorem trap_geometric_identity {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β)
    (Φ : Matrix (Fin d) (Fin n) ℤ) (hΦ : ∀ x : Fin n → ℤ, Φ *ᵥ x = 0 → ∑ a, ℓ a * (x a : ℝ) = 0)
    (T : Set (Overlap n)) (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T) (hnc : ∀ o ∈ T, ¬ coincident o)
    (o : Overlap n) (ho : o ∈ T) (D₀ : Fin n → ℤ) (hD : o.2.2 = ∑ a, ℓ a * (D₀ a : ℝ))
    (m N : ℕ) (hN : 0 < N)
    (hbig : ∀ (i : Fin (σ.iter m o.1).length) (j : Fin (σ.iter m o.2.1).length) (r : Fin d),
      |(Φ *ᵥ (ab ((σ.iter m o.1).take i) - ab ((σ.iter m o.2.1).take j) - (σ.mat ^ m) *ᵥ D₀)) r| < N)
    (a : Fin n) :
    ∑ k : Fin d → Fin N, ftr (freqΦ Φ N k) (σ.iter m o.1) a *
        (starRingEnd ℂ) (ftr (freqΦ Φ N k) (σ.iter m o.2.1) a) *
        ex (-pair (freqΦ Φ N k) ((σ.mat ^ m) *ᵥ D₀)) = 0 := by
  classical
  rw [← projectionΦ Φ N hN]
  have hempty : ((Finset.univ : Finset (Fin (σ.iter m o.1).length × Fin (σ.iter m o.2.1).length)).filter fun ij =>
      (σ.iter m o.1)[ij.1] = a ∧ (σ.iter m o.2.1)[ij.2] = a ∧
        ∀ r, (N : ℤ) ∣ (Φ *ᵥ (ab ((σ.iter m o.1).take ij.1) - ab ((σ.iter m o.2.1).take ij.2) -
          (σ.mat ^ m) *ᵥ D₀)) r) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro ⟨i, j⟩ - ⟨hi, hj, hdiv⟩
    set v := ab ((σ.iter m o.1).take i) - ab ((σ.iter m o.2.1).take j) - (σ.mat ^ m) *ᵥ D₀ with hv
    have hzero : Φ *ᵥ v = 0 := by
      funext r
      obtain ⟨q, hq⟩ := hdiv r
      have hb := hbig i j r
      rw [hq] at hb ⊢
      have hN' : (0 : ℤ) < N := by exact_mod_cast hN
      rw [abs_mul, abs_of_pos hN'] at hb
      have : |q| < 1 := by
        by_contra h
        push Not at h
        nlinarith [abs_nonneg q]
      have : q = 0 := abs_lt.mp this |>.elim (fun h1 h2 => by omega)
      simp [this]
    have hgeo := hΦ v hzero
    have hoff : β ^ m * o.2.2 + pos ℓ (σ.iter m o.2.1) j - pos ℓ (σ.iter m o.1) i = 0 := by
      rw [pos_eq_ab_sum, pos_eq_ab_sum, hD, ← length_mulVec_pow σ hℓ m D₀]
      simp only [hv, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib] at hgeo
      linarith
    have hov : IsOverlap ℓ ((σ.iter m o.1)[(i : ℕ)], (σ.iter m o.2.1)[(j : ℕ)],
        β ^ m * o.2.2 + pos ℓ (σ.iter m o.2.1) j - pos ℓ (σ.iter m o.1) i) := by
      rw [hoff]; exact ⟨hℓ.1 _, by simpa using hℓ.1 _⟩
    obtain ⟨hmem, -⟩ := σ.descendant hℓ hβ T hT (fun _ => 0) 0 (by intros; simp) o ho m i j i.2 j.2 hov
    apply hnc _ hmem
    refine ⟨?_, hoff⟩
    simp only [Fin.getElem_fin] at hi hj
    exact hi.trans hj.symm
  rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]

end Foundations.FiniteAdelicCarrier.Fourier
