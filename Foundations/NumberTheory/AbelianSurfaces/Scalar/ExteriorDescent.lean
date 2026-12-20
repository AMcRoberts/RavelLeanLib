/- Ravel Project, various models
Finite Euler factors in prop:scalar-two-solvable-descent.
Only the final analytic implication uses germs of complex functions. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.Alternating
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Spin
open Polynomial Filter Topology
variable {K : Type} [Field K] {n : ℕ} {ζ : K}

theorem root_product (p : IsPrimitiveRoot ζ n) (hn : 0 < n) (x : K) :
    ∏ i ∈ Finset.range n, (1 - ζ^i*x) = 1-x^n := by
  have h := X_pow_sub_C_eq_prod p hn (rfl : x^n = x^n)
  simpa only [eval_prod,eval_sub,eval_pow,eval_X,eval_C,one_pow]
    using (congrArg (Polynomial.eval 1) h).symm

def exterior (r : Fin 6 → K) (c t : K) := ∏ i, (1 - c * (r i * t))

theorem exterior_product (p : IsPrimitiveRoot ζ n) (hn : 0 < n)
    (a b c d t : K) (mult : ℕ) :
    (∏ j ∈ Finset.range n, exterior (pairedRoots a b c d) (ζ^j) t)^mult =
    (exterior (pairedRoots (a^n) (b^n) (c^n) (d^n)) 1 (t^n))^mult := by
  apply congrArg (fun u : K => u^mult)
  unfold exterior
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  rw [root_product p hn,mul_pow,one_mul]
  fin_cases i <;> simp [pairedRoots,mul_pow]

/-- Enumeration of the twists can have any order. The index consists
of each residue character repeated [L:M]/f times. -/
theorem exterior_characters {I : Type} [Fintype I] (p : IsPrimitiveRoot ζ n)
    (hn : 0 < n) (m : ℕ) (labels : I ≃ Fin m × Fin n)
    (a b c d t : K) :
    (∏ i, exterior (pairedRoots a b c d) (ζ^((labels i).2.val)) t) =
      (exterior (pairedRoots (a^n) (b^n) (c^n) (d^n)) 1 (t^n))^m := by
  rw [Equiv.prod_comp labels (fun j => exterior (pairedRoots a b c d) (ζ^j.2.val) t),
    Fintype.prod_prod_type]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have e := exterior_product p hn a b c d t m
  rw [← Fin.prod_univ_eq_prod_range] at e
  exact e

theorem exterior_twist (a b c d t u : K) :
    exterior (pairedRoots (a*u) (b*u) (c*u) (d*u)) 1 t =
      exterior (pairedRoots a b c d) (u^2) t := by
  unfold exterior
  apply Finset.prod_congr rfl
  intro i _
  fin_cases i <;> simp [pairedRoots] <;> ring

theorem corrected_exterior (a b c d t θ χ : K) (square : χ = θ^2) :
    exterior (pairedRoots (a*θ⁻¹) (b*θ⁻¹) (c*θ⁻¹) (d*θ⁻¹)) 1 t =
      exterior (pairedRoots a b c d) χ⁻¹ t := by
  rw [exterior_twist,square,inv_pow]

/-- A finite product can have a nonremovable singularity only if one
factor does. Equality is required on a punctured neighborhood, so
arbitrary totalizations at the pole have no effect. -/
def ExtendsAtOne (f : ℂ → ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧ f =ᶠ[𝓝[≠] (1 : ℂ)] g

theorem pole_factor {I : Type} [Fintype I] (L : ℂ → ℂ) (tw : I → ℂ → ℂ)
    (identity : L =ᶠ[𝓝[≠] (1 : ℂ)] (fun s => ∏ i, tw i s))
    (singular : ¬ ExtendsAtOne L) : ∃ i, ¬ ExtendsAtOne (tw i) := by
  classical
  by_contra! h
  apply singular
  have all (S : Finset I) : ExtendsAtOne (fun s => ∏ i ∈ S, tw i s) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 1,analyticAt_const,by simp⟩
    | @insert i S hi ih =>
      obtain ⟨g,hg,eg⟩ := h i
      obtain ⟨f,hf,ef⟩ := ih
      refine ⟨fun z => g z * f z,hg.mul hf,?_⟩
      simp only [Finset.prod_insert hi]
      exact eg.mul ef
  obtain ⟨f,hf,ef⟩ := all Finset.univ
  exact ⟨f,hf,identity.trans ef⟩
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Spin
