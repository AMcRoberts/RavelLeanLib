/- Ravel Project, various models
Apply the Pisot collar to all n cyclic tests on one actual changing strip.
No change of letter pair or readout between tests is needed. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CyclicError
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.TileChains PisotSpec.SlowSpan
open Betti CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
local notation "F" => Module.Dual ℝ (Fin n → ℝ)

theorem iterated_moment (len : sigma.LengthVec beta ell) (X : Fin n → Lau n)
    (cl : bd X = 0) (i : ℕ) :
    moment ell (infl sigma i X) = (inflationOp sigma beta ^ i) (moment ell X) := by
  induction i with
  | zero => rw [inflation_moment len 0 cl]; simp
  | succ i ih =>
    have h : bd (infl sigma i X) = 0 := by rw [bd_infl,cl,map_zero]
    rw [← infl_comp,inflation_moment len 1 h,pow_one,pow_one,ih,pow_succ',Module.End.mul_apply]
    rfl

def inflatedPairing (sigma : Subst n) (ell : Fin n → ℝ) (X : ℕ → Fin n → Lau n)
    (f : F) (i k : ℕ) (c : ℝ) :=
  (f - c • physicalForm ell)
    (moment ell (infl sigma i (infl sigma 1 (X k))) - moment ell (infl sigma i (X (k+1))))

theorem inflated_pairing_eval (len : sigma.LengthVec beta ell) (X : ℕ → Fin n → Lau n)
    (cl : ∀ k, bd (X k) = 0) (f : F) (i k : ℕ) (c : ℝ) :
    inflatedPairing sigma ell X f i k c =
      f ((inflationOp sigma beta ^ i)
        (moment ell (infl sigma 1 (X k)) - moment ell (X (k+1)))) := by
  have ci (j t : ℕ) : bd (infl sigma j (X t)) = 0 := by rw [bd_infl,cl,map_zero]
  have h : bd (infl sigma i (infl sigma 1 (X k))) = 0 := by rw [bd_infl,ci,map_zero]
  rw [inflatedPairing,adjusted_pairing ell _ _ h (ci i (k+1)),
    iterated_moment len _ (ci 1 k),iterated_moment len _ (cl (k+1)),map_sub (inflationOp sigma beta ^ i)]

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
variable {M : ℕ} (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M)
variable (a b : Fin n)

theorem cyclic_strip_alternative (ne : a ≠ b) (hn : 3 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (det : sigma.mat.det ≠ 0)
    (len : sigma.LengthVec beta ell) :
    (uniformFrames A d.basis ∧ ∀ x k, movingArea A d hm x k = 0) ∨
    (¬ uniformFrames A d.basis ∧ ∃ x : Index → Integral A p,
      let X := growingStrip a b A d hm x
      (∀ k, bd (X k) = 0 ∧ Slow sigma beta (X k)) ∧
      (∀ k, moment ell (X k) b = (k:ℝ) * ell a) ∧
      ∀ f : F, f (moment ell (squareAt a b 0)) ≠ 0 →
        ∃ i : ℕ, i < n ∧ ∀ B : ℝ, ∃ q : ℝ, ∀ k : ℕ, q ≤ k → ∀ c : ℝ,
          B < |inflatedPairing sigma ell X f i k c|) := by
  by_cases good : uniformFrames A d.basis
  · exact Or.inl ⟨good,fun x k => returning_cut A d hm (M+k) k le_rfl good _⟩
  obtain ⟨_,x,hx⟩ := changing_discrepancy a b A d hm ne hn pisot det len good
  refine Or.inr ⟨good,x,?_⟩
  intro X
  have cl (k) : bd (X k) = 0 := (hx k).1
  refine ⟨fun k => ⟨cl k,(hx k).2.1⟩,?_,?_⟩
  · intro k
    have h : moment ell (X k) = (k:ℝ) • moment ell (squareAt a b 0) := (hx k).2.2.1
    rw [h,Pi.smul_apply,smul_eq_mul,square_read a b ne]
  · intro f live
    let v := moment ell (squareAt a b 0)
    let L := inflationOp sigma beta
    by_contra! all
    apply live
    apply finite_cyclic_kill L v f (drift_injective hn pisot det)
    intro i hi
    apply collar_linear _ (f ((L^i) v))
    obtain ⟨B,hB⟩ := all i hi
    refine ⟨B,fun q => ?_⟩
    obtain ⟨k,hk,c,t⟩ := hB q
    have h : moment ell (infl sigma 1 (X k)) - moment ell (X (k+1)) =
        (k:ℝ) • (L v - v) - v := (hx k).2.2.2.1
    rw [inflated_pairing_eval len X cl,h,map_sub (inflationOp sigma beta ^ i),
      map_smul,map_sub f,map_smul,smul_eq_mul] at t
    exact ⟨k,hk,t⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
