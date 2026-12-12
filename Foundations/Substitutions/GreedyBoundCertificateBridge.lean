import Foundations.Substitutions.GreedyBoundCertificate
import Foundations.Substitutions.GreedyOrbitConstruction
import Foundations.Spectral.RationalSlabCoercivityBridge
import Foundations.RootIsolationSignBridge
import Foundations.Substitutions.Laws.Law
import Foundations.RelationPolynomialFacts

/-! # Semantic bridge for checked greedy bound data

These proofs do not construct a certificate or a sign decision. They
connect the checked rational companion and bound to the existing orbit.
-/

namespace Foundations.Substitutions

open Foundations.Spectral Foundations.Spectral.RationalLyapunov
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.RootIsolation
open scoped BigOperators

theorem greedyBoundMatrix_step (rel : List ℤ) (hn : 0 < rel.length)
    (v : Fin rel.length → ℤ) (d : ℤ) :
    (fun i => (greedyStep rel hn d v i : ℚ)) =
      (greedyBoundMatrix rel).mulVec (fun i => (v i : ℚ)) - (d : ℚ) • greedyBoundUnit rel := by
  let R : ExactPowerBasisRing := ⟨rel.length,rel.map Neg.neg⟩
  let x := List.ofFn v
  have hx : ∀ i : Fin rel.length, zcoeff x i.val = v i := by
    intro i
    simp [x,zcoeff,List.getD_eq_getElem?_getD,i.isLt]
  have hrel : ∀ i, zcoeff R.relation i = -(rel.getD i 0) := by
    intro i
    simp [R,zcoeff,List.getD_eq_getElem?_getD,List.getElem?_map]
    cases rel[i]? <;> rfl
  funext i
  have hm := zcoeff_betaMul_eq_companion_mulVec R x i
  have hp := R.zcoeff_betaMul_of_lt x i.val i.isLt
  rw [hp] at hm
  have hvlast := hx ⟨rel.length-1, by omega⟩
  have hshift : (if i.val = 0 then (0 : ℤ) else zcoeff x (i.val-1)) =
      (if i.val = 0 then 0 else v ⟨i.val-1, by have := i.isLt; omega⟩) := by
    split
    · rfl
    · exact hx ⟨i.val-1, by have := i.isLt; omega⟩
  rw [hshift,hvlast,hrel] at hm
  have hmatrix : ((betaCompanionMatrix R).mulVec (fun j => zcoeff x j.val) i : ℚ) =
      (greedyBoundMatrix rel).mulVec (fun j => (v j : ℚ)) i := by
    simp [Matrix.mulVec,dotProduct,greedyBoundMatrix,R,hx]
  have hcast := congrArg (fun a : ℤ => (a : ℚ)) hm
  rw [hmatrix] at hcast
  simp only [greedyStep,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,greedyBoundUnit]
  push_cast at hcast ⊢
  split <;> simp_all

/-- Accepted arithmetic data bound an integer orbit once its digits and
principal slab are supplied by the semantic greedy construction. -/
theorem GreedyBoundCertificate.orbit_in_region {rel : List ℤ}
    (C : GreedyBoundCertificate rel) (hc : C.check = true)
    (v : ℕ → Fin rel.length → ℤ) (d : ℕ → ℚ)
    (hinit : (fun i => (v 0 i : ℚ)) = greedyBoundUnit rel)
    (hd : ∀ k, |d k| ≤ C.digitBound)
    (hstep : ∀ k, (fun i => (v (k+1) i : ℚ)) =
      (greedyBoundMatrix rel).mulVec (fun i => (v k i : ℚ)) - d k • greedyBoundUnit rel)
    (beta : ℝ) (hslab : ∀ k, 0 ≤ realPowerEvaluation beta (v (k+1)) ∧
      realPowerEvaluation beta (v (k+1)) < 1) :
    ∀ k, realSteinRegion C.stein.form C.slab.tau C.cap beta (v (k+1)) := by
  intro k
  have he := C.driven_orbit_bound hc v d hinit hd hstep (k+1)
  have her : (energy C.stein.form (fun i => (v (k+1) i : ℚ)) : ℝ) +
      (C.slab.tau : ℝ) ≤ (C.cap : ℝ) := by exact_mod_cast he
  have ht : 0 ≤ (C.slab.tau : ℝ) := by
    exact_mod_cast (of_decide_eq_true (C.checked hc).2.2.2).2.1
  have hv := hslab k
  refine ⟨hv.1,hv.2,?_⟩
  have hs : (realPowerEvaluation beta (v (k+1)))^2 ≤ 1 := by nlinarith [hv.1,hv.2]
  have hm := mul_le_mul_of_nonneg_left hs ht
  linarith

theorem GreedyBoundCertificate.bounds_actual_region {rel : List ℤ}
    (C : GreedyBoundCertificate rel) (hc : C.check = true)
    (beta : ℝ) (hb : (C.slab.lower : ℝ) ≤ beta ∧ beta ≤ (C.slab.upper : ℝ))
    (v : Fin rel.length → ℤ)
    (hv : realSteinRegion C.stein.form C.slab.tau C.cap beta v) :
    ∀ i, |v i| ≤ (C.radius : ℤ) :=
  realSteinRegion_enumeration_bound C.slab C.stein.form (C.checked hc).2.2.2 beta hb C.cap v hv

/-- Soundness for the existing greedy orbit. All orbit-specific premises
are discharged from the method's root data and the checked root bracket;
there is no coefficient-sign or non-unit restriction. -/
theorem GreedyBoundCertificate.greedy_orbit_in_region {rel : List ℤ}
    (C : GreedyBoundCertificate rel) (hc : C.check = true)
    (D : GreedyMethodDomain rel)
    (hb : (C.slab.lower : ℝ) ≤ D.β ∧ D.β ≤ (C.slab.upper : ℝ)) :
    ∀ k, realSteinRegion C.stein.form C.slab.tau C.cap D.β
      (greedyOrbit rel D.pos D.β (k+1)) := by
  let v := greedyOrbit rel D.pos D.β
  let d : ℕ → ℚ := fun k => (⌊D.β * greedyRealEval (v k) D.β⌋ : ℤ)
  have hinit : (fun i => (v 0 i : ℚ)) = greedyBoundUnit rel := by
    funext i
    simp [v,greedyOrbit,greedyBoundUnit]
  have hceil : (C.slab.upper : ℝ) ≤ (C.digitBound : ℝ) := by
    exact_mod_cast (Nat.le_ceil C.slab.upper)
  have hd : ∀ k, |d k| ≤ C.digitBound := by
    intro k
    obtain ⟨h0,h1⟩ := greedyRealEval_orbit_mem rel D.pos D.β D.root k
    have hnonneg : 0 ≤ ⌊D.β * greedyRealEval (v k) D.β⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg (by linarith [D.one_lt]) h0)
    have hf := Int.floor_le (D.β * greedyRealEval (v k) D.β)
    have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ D.β by linarith [D.one_lt])
    have hupper : ((⌊D.β * greedyRealEval (v k) D.β⌋ : ℤ) : ℝ) ≤ (C.digitBound : ℝ) := by
      linarith [hb.2]
    have hn : 0 ≤ d k := by dsimp [d]; exact_mod_cast hnonneg
    rw [abs_of_nonneg hn]
    dsimp [d]
    exact_mod_cast hupper
  have hstep : ∀ k, (fun i => (v (k+1) i : ℚ)) =
      (greedyBoundMatrix rel).mulVec (fun i => (v k i : ℚ)) - d k • greedyBoundUnit rel := by
    intro k
    exact greedyBoundMatrix_step rel D.pos (v k) _
  apply C.orbit_in_region hc v d hinit hd hstep D.β
  intro k
  change 0 ≤ greedyRealEval (greedyStep rel D.pos _ (v k)) D.β ∧
    greedyRealEval (greedyStep rel D.pos _ (v k)) D.β < 1
  rw [greedyRealEval_step rel D.pos D.β _ _ D.root]
  exact ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩

theorem GreedyBoundCertificate.greedy_orbit_coordinate_bound {rel : List ℤ}
    (C : GreedyBoundCertificate rel) (hc : C.check = true)
    (D : GreedyMethodDomain rel)
    (hb : (C.slab.lower : ℝ) ≤ D.β ∧ D.β ≤ (C.slab.upper : ℝ)) :
    ∀ k i, |greedyOrbit rel D.pos D.β (k+1) i| ≤ (C.radius : ℤ) := by
  intro k
  exact C.bounds_actual_region hc D.β hb _ (C.greedy_orbit_in_region hc D hb k)

/-- The endpoint check brackets the Law's actual principal root, rather
than an arbitrarily chosen positive root. No Sturm observation is used. -/
theorem GreedyBoundCertificate.brackets_principal {rel : List ℤ}
    (C : GreedyBoundCertificate rel) (hc : C.check = true) (beta : ℝ)
    (hother : ∀ z : ℂ,
      (quotientRelationPolynomial rel).toPolynomial.eval₂ (algebraMap ℚ ℂ) z = 0 →
        z ≠ (beta : ℂ) → ‖z‖ < 1) :
    (C.slab.lower : ℝ) ≤ beta ∧ beta ≤ (C.slab.upper : ℝ) := by
  let p := quotientRelationPolynomial rel
  have hs := C.checked hc
  have hends := C.bracket_checked hc
  have hlo : p.toRealPolynomial.eval (C.slab.lower : ℝ) < 0 := by
    rw [← p.eval_rational_cast]
    exact_mod_cast hends.1
  have hhi : 0 < p.toRealPolynomial.eval (C.slab.upper : ℝ) := by
    rw [← p.eval_rational_cast]
    exact_mod_cast hends.2
  have hlu : (C.slab.lower : ℝ) ≤ (C.slab.upper : ℝ) := by
    exact_mod_cast (of_decide_eq_true hs.2.2.2).1
  obtain ⟨x,hx,hzero⟩ := intermediate_value_Icc hlu
    p.toRealPolynomial.continuous.continuousOn (show (0 : ℝ) ∈
      Set.Icc (p.toRealPolynomial.eval (C.slab.lower : ℝ))
        (p.toRealPolynomial.eval (C.slab.upper : ℝ)) from ⟨hlo.le,hhi.le⟩)
  have hxb : 1 < x := by
    have hl : (1 : ℝ) < (C.slab.lower : ℝ) := by exact_mod_cast hs.2.1
    exact hl.trans_le hx.1
  have hreal : p.toPolynomial.eval₂ (algebraMap ℚ ℝ) x = 0 := by
    rwa [p.eval_eq_toRealPolynomial_eval]
  have hcomplex : p.toPolynomial.eval₂ (algebraMap ℚ ℂ) (x : ℂ) = 0 := by
    have hh := congrArg (algebraMap ℝ ℂ) hreal
    simp only [Polynomial.eval₂_eq_sum,Polynomial.sum,map_sum,map_mul,map_pow,map_zero] at hh ⊢
    simpa only [IsScalarTower.algebraMap_apply ℚ ℝ ℂ,Complex.coe_algebraMap] using hh
  have heq : x = beta := by
    by_contra hne
    have hn : (x : ℂ) ≠ (beta : ℂ) := by exact_mod_cast hne
    have hh := hother (x : ℂ) hcomplex hn
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < x)] at hh
    linarith
  simpa [heq] using hx

theorem GreedyBoundCertificate.law_brackets_domain {rel : List ℤ}
    (C : GreedyBoundCertificate rel) (hc : C.check = true)
    (hlaw : GreedyMethod.InternalLaw rel) (D : GreedyMethodDomain rel) :
    (C.slab.lower : ℝ) ≤ D.β ∧ D.β ≤ (C.slab.upper : ℝ) := by
  obtain ⟨_,beta,_,_,hother⟩ := hlaw
  have hroot : (quotientRelationPolynomial rel).toPolynomial.eval₂
      (algebraMap ℚ ℂ) (D.β : ℂ) = 0 := by
    apply quotientRelationPolynomial_eval₂_zero_of_root
    exact_mod_cast D.root
  have heq : D.β = beta := by
    by_contra hne
    have hn : (D.β : ℂ) ≠ (beta : ℂ) := by exact_mod_cast hne
    have h := hother (D.β : ℂ) hroot hn
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [D.one_lt] : 0 < D.β)] at h
    linarith [D.one_lt]
  apply C.brackets_principal hc D.β
  simpa [heq] using hother

/-- Soundness on the requested existence set. Acceptance supplies the
numeric bound; the Law supplies the semantic principal root. Completeness
of the certificate checker is deliberately not claimed by this theorem. -/
theorem GreedyBoundCertificate.bounds_greedy_orbit_of_law {rel : List ℤ}
    (C : GreedyBoundCertificate rel) (hc : C.check = true)
    (hlaw : GreedyMethod.InternalLaw rel) (D : GreedyMethodDomain rel) :
    ∀ k i, |greedyOrbit rel D.pos D.β k i| ≤ (C.radius : ℤ) := by
  have hb := C.law_brackets_domain hc hlaw D
  intro k
  cases k with
  | succ k => exact C.greedy_orbit_coordinate_bound hc D hb k
  | zero =>
    have hs := C.checked hc
    have hco := C.slab.coercivity_at_real C.stein.form hs.2.2.2 D.β hb
      (greedyOrbit rel D.pos D.β 0)
    have hev : realPowerEvaluation D.β (greedyOrbit rel D.pos D.β 0) = 1 :=
      greedyRealEval_unit rel D.pos D.β
    rw [hev] at hco
    have hinit : (fun i => (greedyOrbit rel D.pos D.β 0 i : ℚ)) = greedyBoundUnit rel := by
      funext i
      simp [greedyOrbit,greedyBoundUnit]
    have hi := (C.stein.augmented_cap_rule (greedyBoundMatrix rel) hs.2.2.1
      (greedyBoundUnit rel) (greedyBoundUnit rel) C.digitBound C.slab.tau).2.1
    have hi' : energy C.stein.form (fun i => (greedyOrbit rel D.pos D.β 0 i : ℚ)) +
        C.slab.tau ≤ C.cap := by rw [hinit]; exact hi
    have hir : (energy C.stein.form (fun i => (greedyOrbit rel D.pos D.β 0 i : ℚ)) : ℝ) +
        (C.slab.tau : ℝ) ≤ (C.cap : ℝ) := by exact_mod_cast hi'
    have hbound : C.slab.margin * squareNorm
        (fun i => (greedyOrbit rel D.pos D.β 0 i : ℚ)) ≤ C.cap := by
      have hr : (C.slab.margin : ℝ) * (squareNorm
          (fun i => (greedyOrbit rel D.pos D.β 0 i : ℚ)) : ℝ) ≤ (C.cap : ℝ) := by
        nlinarith
      exact_mod_cast hr
    have hm : 0 < C.slab.margin := (of_decide_eq_true hs.2.2.2).2.2.1
    apply integerNormRadius_bound
    apply (le_div_iff₀ hm).mpr
    nlinarith

end Foundations.Substitutions
