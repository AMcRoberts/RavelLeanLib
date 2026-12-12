import Foundations.Substitutions.GreedySignReplay
import Foundations.Substitutions.GreedyScannerCorrect
import Foundations.Substitutions.GreedyIntegerCut

/-!
# The sign oracle of a certified relation

Bisection on the certificate's checked root bracket gives an exact, executable sign
oracle, correct at the principal root of every relation the internal method law
admits. Combined with the scanner, this is the constructive choice function: the
Parry data of a relation is computed by integer arithmetic alone.
-/

namespace Foundations.Substitutions

open Foundations.RootIsolation

variable {rel : List ℤ}

/-- Under the internal method law the principal root is the only real root above one. -/
theorem PR_of_law (hlaw : GreedyMethod.InternalLaw rel) {β : ℝ} (hβ : 1 < β)
    (hroot : (quotientRelationPolynomial rel).toPolynomial.eval₂ (algebraMap ℚ ℝ) β = 0) :
    PR (quotientRelationPolynomial rel) β := by
  obtain ⟨_, β0, hb0, hroot0, hother0⟩ := hlaw
  have hcx : ∀ x : ℝ, (quotientRelationPolynomial rel).toPolynomial.eval₂ (algebraMap ℚ ℝ) x = 0 →
      (quotientRelationPolynomial rel).toPolynomial.eval₂ (algebraMap ℚ ℂ) (x : ℂ) = 0 := by
    intro x hx
    have hh := congrArg (algebraMap ℝ ℂ) hx
    simp only [Polynomial.eval₂_eq_sum, Polynomial.sum, map_sum, map_mul, map_pow, map_zero] at hh ⊢
    simpa only [IsScalarTower.algebraMap_apply ℚ ℝ ℂ, Complex.coe_algebraMap] using hh
  have huniq : ∀ γ : ℝ, 1 < γ →
      (quotientRelationPolynomial rel).toPolynomial.eval₂ (algebraMap ℚ ℝ) γ = 0 → γ = β0 := by
    intro γ hγ hγr
    by_contra hne
    have hn : (γ : ℂ) ≠ (β0 : ℂ) := by exact_mod_cast hne
    have h := hother0 (γ : ℂ) (hcx γ hγr) hn
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < γ)] at h
    linarith
  have hββ : β = β0 := huniq β hβ hroot
  subst hββ
  refine ⟨?_, hβ, ?_⟩
  · unfold relEval
    rw [← (quotientRelationPolynomial rel).eval_eq_toRealPolynomial_eval]; exact hroot
  · intro γ hγ hγ0
    apply huniq γ hγ
    unfold relEval at hγ0
    rw [← (quotientRelationPolynomial rel).eval_eq_toRealPolynomial_eval] at hγ0; exact hγ0

/-- A nonzero integer vector has a nonzero real value at the principal root. -/
theorem greedyRealEval_ne_zero (hlaw : GreedyMethod.InternalLaw rel) {β : ℝ}
    (hroot : (quotientRelationPolynomial rel).toPolynomial.eval₂ (algebraMap ℚ ℝ) β = 0)
    {v : Fin rel.length → ℤ} (hv : v ≠ 0) : greedyRealEval v β ≠ 0 := by
  intro h
  apply hv
  apply greedyRealEval_injective rel hlaw.1 β hroot
  simpa [greedyRealEval] using h

/-- The bisection invariant holds on the certificate's bracket for every nonzero vector. -/
theorem certHyp (C : GreedyBoundCertificate rel) (hc : C.check = true)
    (hlaw : GreedyMethod.InternalLaw rel) (v : Fin rel.length → ℤ) (hv : v ≠ 0) :
    BisectHyp (quotientRelationPolynomial rel) v C.slab.upper C.slab.lower C.slab.upper := by
  have hs := C.checked hc
  have hends := C.bracket_checked hc
  obtain ⟨_, β, hβ1, hβr, hother⟩ := hlaw
  have hroot' : (quotientRelationPolynomial rel).toPolynomial.eval₂ (algebraMap ℚ ℝ) β = 0 := hβr
  have hlaw' : GreedyMethod.InternalLaw rel := ⟨‹_›, β, hβ1, hβr, hother⟩
  have hbr := C.brackets_principal hc β hother
  refine ⟨?_, ?_, le_rfl, hends.1, hends.2, β, PR_of_law hlaw' hβ1 hroot', hbr.1, hbr.2, ?_⟩
  · exact_mod_cast hs.2.1
  · exact (of_decide_eq_true hs.2.2.2).1
  · exact greedyRealEval_ne_zero hlaw' hroot' hv

/-- Exact interval fast path.  For `x ∈ [lo, hi]` with `0 ≤ lo`, each term `vᵢ xⁱ` lies between
`vᵢ loⁱ` and `vᵢ hiⁱ` (ordered by the sign of `vᵢ`); if the resulting lower bound is positive or
the upper bound negative, the sign at every point of the bracket is decided with no bisection. -/
def intervalSign {n : ℕ} (v : Fin n → ℤ) (lo hi : ℚ) : Option ℤ :=
  let lower : ℚ := ∑ i : Fin n, if 0 < v i then (v i : ℚ) * lo ^ (i : ℕ) else (v i : ℚ) * hi ^ (i : ℕ)
  let upper : ℚ := ∑ i : Fin n, if 0 < v i then (v i : ℚ) * hi ^ (i : ℕ) else (v i : ℚ) * lo ^ (i : ℕ)
  if 0 < lower then some 1 else if upper < 0 then some (-1) else none

theorem intervalSign_term (a : ℤ) (lo hi : ℚ) (i : ℕ) (x : ℝ) (hlo : 0 ≤ lo)
    (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ hi) :
    (((if 0 < a then (a : ℚ) * lo ^ i else (a : ℚ) * hi ^ i : ℚ)) : ℝ) ≤ (a : ℝ) * x ^ i ∧
    (a : ℝ) * x ^ i ≤ (((if 0 < a then (a : ℚ) * hi ^ i else (a : ℚ) * lo ^ i : ℚ)) : ℝ) := by
  have hlo' : (0 : ℝ) ≤ lo := by exact_mod_cast hlo
  have hp1 : (lo : ℝ) ^ i ≤ x ^ i := pow_le_pow_left₀ hlo' h1 i
  have hp2 : x ^ i ≤ (hi : ℝ) ^ i := pow_le_pow_left₀ (le_trans hlo' h1) h2 i
  by_cases ha : 0 < a
  · have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha.le
    simp only [ha, if_true]
    push_cast
    exact ⟨mul_le_mul_of_nonneg_left hp1 ha', mul_le_mul_of_nonneg_left hp2 ha'⟩
  · have ha' : (a : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp ha
    simp only [ha, if_false]
    push_cast
    exact ⟨mul_le_mul_of_nonpos_left hp2 ha', mul_le_mul_of_nonpos_left hp1 ha'⟩

theorem intervalSign_spec {n : ℕ} (v : Fin n → ℤ) (lo hi : ℚ) (hlo : 0 ≤ lo) (s : ℤ)
    (h : intervalSign v lo hi = some s) (β : ℝ) (h1 : (lo : ℝ) ≤ β) (h2 : β ≤ hi) :
    (0 ≤ s ↔ 0 ≤ greedyRealEval v β) := by
  unfold intervalSign at h
  simp only at h
  split_ifs at h with hL hU
  · cases h
    have hb : ((∑ i : Fin n, if 0 < v i then (v i : ℚ) * lo ^ (i : ℕ) else (v i : ℚ) * hi ^ (i : ℕ) : ℚ) : ℝ)
        ≤ greedyRealEval v β := by
      rw [greedyRealEval]
      push_cast
      refine Finset.sum_le_sum fun i _ => ?_
      have := (intervalSign_term (v i) lo hi i β hlo h1 h2).1
      by_cases hv : 0 < v i <;> simpa [hv] using this
    have hpos : (0 : ℝ) < ((∑ i : Fin n, if 0 < v i then (v i : ℚ) * lo ^ (i : ℕ) else (v i : ℚ) * hi ^ (i : ℕ) : ℚ) : ℝ) := by
      exact_mod_cast hL
    exact ⟨fun _ => by linarith, fun _ => by norm_num⟩
  · cases h
    have hb : greedyRealEval v β ≤ ((∑ i : Fin n, if 0 < v i then (v i : ℚ) * hi ^ (i : ℕ) else (v i : ℚ) * lo ^ (i : ℕ) : ℚ) : ℝ) := by
      rw [greedyRealEval]
      push_cast
      refine Finset.sum_le_sum fun i _ => ?_
      have := (intervalSign_term (v i) lo hi i β hlo h1 h2).2
      by_cases hv : 0 < v i <;> simpa [hv] using this
    have hneg : ((∑ i : Fin n, if 0 < v i then (v i : ℚ) * hi ^ (i : ℕ) else (v i : ℚ) * lo ^ (i : ℕ) : ℚ) : ℝ) < 0 := by
      exact_mod_cast hU
    exact ⟨fun h0 => by norm_num at h0, fun h0 => by linarith⟩

/-- **The sign oracle of a certified relation.** -/
def certOracle (C : GreedyBoundCertificate rel) (hc : C.check = true)
    (hlaw : GreedyMethod.InternalLaw rel) : SignOracle rel where
  sign v :=
    if hv : v = 0 then 0
    else match intervalSign v C.slab.lower C.slab.upper with
      | some s => s
      | none => bisectSignFast (quotientRelationPolynomial rel) v C.slab.upper C.slab.lower
          C.slab.upper (certHyp C hc hlaw v hv)

/-- The certified oracle is correct at the domain's principal root. -/
theorem certOracle_correct (C : GreedyBoundCertificate rel) (hc : C.check = true)
    (hlaw : GreedyMethod.InternalLaw rel) (D : GreedyMethodDomain rel) :
    (certOracle C hc hlaw).Correct D := by
  intro v
  by_cases hv : v = 0
  · subst hv
    simp [certOracle, greedyRealEval]
  · have hroot : (quotientRelationPolynomial rel).toPolynomial.eval₂ (algebraMap ℚ ℝ) D.β = 0 :=
      by
        have := quotientRelationPolynomial_eval₂_zero_of_root (K := ℝ) rel D.β D.root
        exact this
    have hPR := PR_of_law hlaw D.one_lt hroot
    have hb := C.law_brackets_domain hc hlaw D
    have hspec := bisectSign_spec (quotientRelationPolynomial rel) v C.slab.upper _ C.slab.lower
      C.slab.upper (certHyp C hc hlaw v hv) rfl D.β hPR hb.1 hb.2
    simp only [certOracle, dif_neg hv]
    cases hi : intervalSign v C.slab.lower C.slab.upper with
    | some s =>
      have hl0 : (0 : ℚ) ≤ C.slab.lower := by
        have := (C.checked hc).2.1
        linarith
      exact intervalSign_spec v C.slab.lower C.slab.upper hl0 s hi D.β hb.1 hb.2
    | none =>
    simp only [bisectSignFast_eq]
    rcases hspec with ⟨h1, hp⟩ | ⟨h1, hn⟩
    · rw [h1]; exact ⟨fun _ => hp.le, fun _ => by norm_num⟩
    · rw [h1]; constructor
      · intro h; norm_num at h
      · intro h; linarith

end Foundations.Substitutions

namespace Foundations.Substitutions

open ParryReturn

variable {rel : List ℤ}

theorem GreedyMethod.length_pos (hlaw : GreedyMethod.InternalLaw rel) : 0 < rel.length := by
  rw [← Foundations.RootIsolation.quotientRelationPolynomial_natDegree]
  exact hlaw.1.natDegree_pos

/-- **The constructive choice function.** The Parry data (digits, cut, wrap) of the
greedy orbit of `1` for a certified relation, computed by exact integer arithmetic
with bisection signs: no reals, no classical choice in the computation. -/
def parryChoice (C : GreedyBoundCertificate rel) (hc : C.check = true)
    (hlaw : GreedyMethod.InternalLaw rel) : Option ScanResult :=
  scan (GreedyMethod.length_pos hlaw) (certOracle C hc hlaw) ⌈C.slab.upper⌉₊
    ((2 * C.radius + 1) ^ rel.length + 1)

/-- **Totality and correctness of the choice function**: on every relation the
internal method law admits with an accepted certificate, `parryChoice` returns
exactly the classical Parry data of the real greedy orbit. -/
theorem parryChoice_eq_classical (C : GreedyBoundCertificate rel) (hc : C.check = true)
    (hlaw : GreedyMethod.InternalLaw rel) (D : GreedyMethodDomain rel) :
    parryChoice C hc hlaw = some ⟨greedyDigits D, greedyCut D, greedyWrap D⟩ := by
  have hb := C.law_brackets_domain hc hlaw D
  have hbound : D.β ≤ ((⌈C.slab.upper⌉₊ : ℕ) : ℝ) := by
    have := Nat.le_ceil C.slab.upper
    exact hb.2.trans (by exact_mod_cast this)
  exact scan_eq_classical C hc hlaw D (certOracle C hc hlaw) (certOracle_correct C hc hlaw D)
    _ hbound _ le_rfl

end Foundations.Substitutions
