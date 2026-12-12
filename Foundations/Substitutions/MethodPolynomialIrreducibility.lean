import Foundations.Substitutions.GreedyCompanionSimplicity

/-! An integer monic polynomial with one simple noncontracting root is
irreducible when its constant coefficient is nonzero. -/
namespace Foundations.Substitutions

open Polynomial

theorem complex_multiset_prod_norm_le_one (s : Multiset ℂ)
    (h : ∀ z ∈ s, ‖z‖ < 1) : ‖s.prod‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have hs := ih (fun z hz => h z (Multiset.mem_cons_of_mem hz))
    rw [Multiset.prod_cons,norm_mul]
    exact (mul_le_mul_of_nonneg_left hs (norm_nonneg a)).trans (by simpa using ha.le)

theorem complex_multiset_prod_norm_lt_one (s : Multiset ℂ) (hne : s ≠ 0)
    (h : ∀ z ∈ s, ‖z‖ < 1) : ‖s.prod‖ < 1 := by
  induction s using Multiset.induction_on with
  | empty => contradiction
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have hs := complex_multiset_prod_norm_le_one s
      (fun z hz => h z (Multiset.mem_cons_of_mem hz))
    rw [Multiset.prod_cons,norm_mul]
    exact (mul_le_mul_of_nonneg_left hs (norm_nonneg a)).trans_lt (by simpa using ha)

theorem int_monic_contracting_constant_zero (f : Polynomial ℤ) (hf : f.Monic)
    (hne : f ≠ 1)
    (hroot : ∀ z : ℂ, (f.map (Int.castRingHom ℂ)).eval z = 0 → ‖z‖ < 1) :
    f.coeff 0 = 0 := by
  classical
  let F := f.map (Int.castRingHom ℂ)
  have hm : F.Monic := hf.map _
  have hs : F.Splits := IsAlgClosed.splits F
  have hd : 0 < F.natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective
      (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective)]
    exact Nat.pos_of_ne_zero (fun h => hne (hf.natDegree_eq_zero.mp h))
  have hnonempty : F.roots ≠ 0 := by
    intro h
    have hc := hs.natDegree_eq_card_roots
    rw [h] at hc
    simp at hc
    omega
  have hp := complex_multiset_prod_norm_lt_one F.roots hnonempty
    (fun z hz => hroot z ((Polynomial.mem_roots hm.ne_zero).mp hz))
  have hc := hs.coeff_zero_eq_prod_roots_of_monic hm
  have hn : ‖F.coeff 0‖ < 1 := by
    rw [hc,norm_mul,norm_pow]
    simpa using hp
  have ha : |f.coeff 0| < 1 := by
    have hx : ‖(f.coeff 0 : ℂ)‖ < 1 := by simpa [F] using hn
    have hr : |(f.coeff 0 : ℝ)| < 1 := by
      simpa only [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs] using hx
    exact_mod_cast hr
  have hh := (abs_lt.mp ha)
  omega

theorem int_monic_irreducible_of_simple_dominant_root (f : Polynomial ℤ) (hf : f.Monic)
    (hconstant : f.coeff 0 ≠ 0) (beta : ℂ)
    (hbeta : (f.map (Int.castRingHom ℂ)).eval beta = 0)
    (hsimple : (f.map (Int.castRingHom ℂ)).derivative.eval beta ≠ 0)
    (hother : ∀ z : ℂ, (f.map (Int.castRingHom ℂ)).eval z = 0 → z ≠ beta → ‖z‖ < 1) :
    Irreducible f := by
  classical
  have hone : f ≠ 1 := by intro h; simp [h] at hbeta
  apply (Polynomial.irreducible_of_monic hf hone).mpr
  intro g h hg hh hmul
  by_contra hunit
  push Not at hunit
  have hproduct : g.map (Int.castRingHom ℂ)*h.map (Int.castRingHom ℂ) =
      f.map (Int.castRingHom ℂ) := by rw [← Polynomial.map_mul,hmul]
  have hb : (g.map (Int.castRingHom ℂ)).eval beta *
      (h.map (Int.castRingHom ℂ)).eval beta = 0 := by
    rw [← Polynomial.eval_mul,hproduct]; exact hbeta
  have hnotboth : ¬ ((g.map (Int.castRingHom ℂ)).eval beta = 0 ∧
      (h.map (Int.castRingHom ℂ)).eval beta = 0) := by
    rintro ⟨hgb,hhb⟩
    apply hsimple
    rw [← hproduct,Polynomial.derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_mul,hgb,hhb]
    ring
  have kill (a b : Polynomial ℤ) (ha : a.Monic) (hb : b.Monic)
      (ham : a*b = f) (hane : a ≠ 1)
      (han : (a.map (Int.castRingHom ℂ)).eval beta ≠ 0) : False := by
    have hzero := int_monic_contracting_constant_zero a ha hane (by
      intro z hz
      apply hother z
      · rw [← ham,Polynomial.map_mul,Polynomial.eval_mul,hz,zero_mul]
      · intro he; subst z; exact han hz)
    apply hconstant
    rw [← ham,Polynomial.mul_coeff_zero,hzero,zero_mul]
  rcases mul_eq_zero.mp hb with hgb | hhb
  · exact kill h g hh hg (by rw [mul_comm,hmul]) hunit.2
      (fun hhb => hnotboth ⟨hgb,hhb⟩)
  · exact kill g h hg hh hmul hunit.1 (fun hgb => hnotboth ⟨hgb,hhb⟩)

end Foundations.Substitutions
