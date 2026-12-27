import Mathlib

/-!
# A Pisot polynomial is irreducible iff its constant term is nonzero

Spec layer of the Pisot halting automaton. For the automaton, "irreducible Pisot
characteristic polynomial" is then checked as `det M ≠ 0` plus the Pisot test, with
no factorisation step.
-/

open Polynomial

namespace PisotSpec

/-- `p` is a Pisot polynomial with dominant root `β`: monic, `β > 1` a simple root,
every other complex root of modulus `< 1`. -/
def IsPisotPoly (p : ℤ[X]) (β : ℝ) : Prop :=
  p.Monic ∧ 1 < β ∧ rootMultiplicity (β : ℂ) (p.map (Int.castRingHom ℂ)) = 1 ∧
    ∀ z ∈ (p.map (Int.castRingHom ℂ)).roots, z ≠ (β : ℂ) → ‖z‖ < 1

lemma norm_prod_le_one (m : Multiset ℂ) (h : ∀ z ∈ m, ‖z‖ < 1) : ‖m.prod‖ ≤ 1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.prod_cons, norm_mul]
    have ha := h a (Multiset.mem_cons_self a m)
    have hm := ih fun z hz => h z (Multiset.mem_cons_of_mem hz)
    calc ‖a‖ * ‖m.prod‖ ≤ 1 * 1 := mul_le_mul ha.le hm (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

lemma norm_prod_lt_one (m : Multiset ℂ) (h : ∀ z ∈ m, ‖z‖ < 1) (hne : m ≠ 0) : ‖m.prod‖ < 1 := by
  obtain ⟨a, ha0⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨m', rfl⟩ := Multiset.exists_cons_of_mem ha0
  rw [Multiset.prod_cons, norm_mul]
  have ha := h a (Multiset.mem_cons_self a m')
  have hm := norm_prod_le_one m' fun z hz => h z (Multiset.mem_cons_of_mem hz)
  calc ‖a‖ * ‖m'.prod‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hm (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact ha

/-- A monic integer factor of positive degree that does not vanish at `β` has zero
constant term: its roots are roots of `p` other than `β`, so their product is an
integer of modulus `< 1`. -/
lemma small_factor_coeff_zero {p s : ℤ[X]} {β : ℝ} (hP : IsPisotPoly p β) (hs : s.Monic)
    (hdvd : s ∣ p) (hβ : ¬ (s.map (Int.castRingHom ℂ)).IsRoot (β : ℂ)) (hdeg : 0 < s.natDegree) :
    s.coeff 0 = 0 := by
  set S := s.map (Int.castRingHom ℂ)
  set P := p.map (Int.castRingHom ℂ)
  have hPne : P ≠ 0 := (hP.1.map _).ne_zero
  have hSm : S.Monic := hs.map _
  have hroots : S.roots ≤ P.roots := roots.le_of_dvd hPne (Polynomial.map_dvd _ hdvd)
  have hspl : S.Splits := IsAlgClosed.splits S
  have hsmall : ∀ z ∈ S.roots, ‖z‖ < 1 := by
    intro z hz
    refine hP.2.2.2 z (Multiset.mem_of_le hroots hz) ?_
    rintro rfl
    exact hβ ((mem_roots hSm.ne_zero).1 hz)
  have hcard : S.roots.card = s.natDegree := by
    rw [splits_iff_card_roots.1 hspl, hs.natDegree_map]
  have hne : S.roots ≠ 0 := by
    intro h0; rw [h0, Multiset.card_zero] at hcard; omega
  have hc : S.coeff 0 = (-1) ^ S.natDegree * S.roots.prod :=
    hspl.coeff_zero_eq_prod_roots_of_monic hSm
  have hlt : ‖((s.coeff 0 : ℤ) : ℂ)‖ < 1 := by
    have : S.coeff 0 = ((s.coeff 0 : ℤ) : ℂ) := by simp [S, coeff_map]
    rw [← this, hc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact norm_prod_lt_one _ hsmall hne
  rw [Complex.norm_intCast] at hlt
  have : |(s.coeff 0 : ℝ)| < 1 := hlt
  have h2 : |s.coeff 0| < 1 := by exact_mod_cast this
  exact Int.abs_lt_one_iff.1 h2

/-- **Pisot ⇒ (irreducible ⇔ nonzero constant term).** The nontrivial direction. -/
theorem irreducible_of_pisot {p : ℤ[X]} {β : ℝ} (hP : IsPisotPoly p β) (h0 : p.coeff 0 ≠ 0) :
    Irreducible p := by
  have hPm := hP.1
  set P := p.map (Int.castRingHom ℂ)
  have hroot : P.IsRoot (β : ℂ) := by
    have := hP.2.2.1
    by_contra hn
    rw [rootMultiplicity_eq_zero hn] at this
    exact absurd this (by norm_num)
  rw [hPm.irreducible_iff_natDegree']
  refine ⟨?_, ?_⟩
  · rintro rfl
    simp [P] at hroot
  · intro f g hf hg hfg hmem
    rw [Finset.mem_Ioc] at hmem
    have hpne : p ≠ 0 := hPm.ne_zero
    set F := f.map (Int.castRingHom ℂ)
    set G := g.map (Int.castRingHom ℂ)
    have hFG : F * G = P := by simp [F, G, P, ← hfg, Polynomial.map_mul]
    have hPne : P ≠ 0 := (hPm.map _).ne_zero
    have hmul := rootMultiplicity_mul (x := (β : ℂ)) (hFG ▸ hPne)
    rw [hFG, hP.2.2.1] at hmul
    have hc0 : p.coeff 0 = f.coeff 0 * g.coeff 0 := by rw [← hfg, mul_coeff_zero]
    by_cases hGβ : G.IsRoot (β : ℂ)
    · -- then F does not vanish at β
      have hFβ : ¬ F.IsRoot (β : ℂ) := by
        intro hF
        have h1 : 0 < rootMultiplicity (β : ℂ) F := (rootMultiplicity_pos (hf.map _).ne_zero).2 hF
        have h2 : 0 < rootMultiplicity (β : ℂ) G := (rootMultiplicity_pos (hg.map _).ne_zero).2 hGβ
        omega
      by_cases hfd : f.natDegree = 0
      · have hf1 : f = 1 := eq_one_of_monic_natDegree_zero hf hfd
        subst hf1
        rw [one_mul] at hfg
        subst hfg
        have : 0 < g.natDegree := hmem.1
        omega
      · have := small_factor_coeff_zero hP hf ⟨g, hfg.symm⟩ hFβ (Nat.pos_of_ne_zero hfd)
        exact h0 (by rw [hc0, this, zero_mul])
    · have := small_factor_coeff_zero hP hg ⟨f, by rw [← hfg, mul_comm]⟩ hGβ hmem.1
      exact h0 (by rw [hc0, this, mul_zero])


/-- **An invertible Pisot matrix has a `ℚ`-irreducible characteristic polynomial**: `det M ≠ 0` is
the nonzero constant term of `irreducible_of_pisot`, and Gauss carries irreducibility to `ℚ`. -/
theorem charpoly_irreducible_of_det {A : Type*} [Fintype A] [DecidableEq A] {M : Matrix A A ℤ} {β : ℝ}
    (hP : IsPisotPoly M.charpoly β) (det : M.det ≠ 0) :
    Irreducible (M.charpoly.map (Int.castRingHom ℚ)) :=
  (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hP.1.isPrimitive).1
    (irreducible_of_pisot hP (fun h0 => det (by rw [Matrix.det_eq_sign_charpoly_coeff, h0, mul_zero])))

end PisotSpec
