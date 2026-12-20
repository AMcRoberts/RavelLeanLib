/- Ravel Project, various models
Exact changing-width computation for the actual signed strip.
The outward and inward inflation errors have the same linear term. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.MovingInflation
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Filter Topology PisotSpec PisotSpec.TileChains PisotSpec.SlowSpan
open Betti CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {n : ℕ} (a b : Fin n) {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

theorem square_constant (ne : a ≠ b) (ell : Fin n → ℝ) (v : Fin n → ℤ) :
    moment ell (squareAt a b v) = moment ell (squareAt a b 0) := by
  funext i
  by_cases h : i = b
  · subst i; rw [square_read a b ne,square_read a b ne]
  by_cases g : i = a
  · subst i
    rw [square_flip a b v,square_flip a b 0]
    have t (w : Fin n → ℤ) : moment ell (-squareAt b a w) a = -ell b := by
      rw [moment,Pi.neg_apply,ev_neg]
      exact congrArg Neg.neg (square_read b a ne.symm ell w)
    rw [t,t]
  simp [moment,squareAt,Pi.single_eq_of_ne h,Pi.single_eq_of_ne g]

theorem strip_vector (ne : a ≠ b) (ell : Fin n → ℝ) (read : ℕ → ℝ)
    (bin : ∀ i, read i = 0 ∨ read i = 1) (w : ℕ) :
    moment ell (timeStrip a b read w) =
      (∑ i ∈ Finset.range w, read i) • moment ell (squareAt a b 0) := by
  funext c
  rw [moment,timeStrip,Finset.sum_apply,ev_sum,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases bin i with e|e
  · simp [e,ev_zero]
  · rw [if_pos e,e,one_mul]
    exact congrFun (square_constant a b ne ell _) c

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
variable {M : ℕ} (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M)
variable (x : Index → Integral A p)

def growingStrip (k : ℕ) : Fin n → Lau n :=
  timeStrip a b (visible A d hm (M+k) k le_rfl (movingPoint A d x (M+k) k)) k

theorem growing_vector (ne : a ≠ b) (ell : Fin n → ℝ) (k : ℕ) :
    moment ell (growingStrip a b A d hm x k) =
      movingArea A d hm x k • moment ell (squareAt a b 0) := by
  rw [growingStrip,movingArea,moment_area]
  apply strip_vector a b ne
  intro i
  unfold visible
  split <;> simp

theorem changing_discrepancy (ne : a ≠ b) (hn : 3 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (det : sigma.mat.det ≠ 0)
    (len : sigma.LengthVec beta ell) (bad : ¬ uniformFrames A d.basis) :
    let v := moment ell (squareAt a b 0)
    let L := inflationOp sigma beta
    let z := L v - v
    z ≠ 0 ∧ ∃ y : Index → Integral A p, ∀ k : ℕ,
      let X := growingStrip a b A d hm y
      bd (X k) = 0 ∧ Slow sigma beta (X k) ∧
      moment ell (X k) = (k:ℝ) • v ∧
      moment ell (infl sigma 1 (X k)) - moment ell (X (k+1)) = (k:ℝ) • z - v ∧
      moment ell (infl sigma 1 (X (k+1))) - moment ell (X k) = (k:ℝ) • z + L v := by
  intro v L z
  have inj := drift_injective hn pisot det
  have nz : z ≠ 0 := by
    intro e
    have q : v = 0 := inj (e.trans (map_zero _).symm)
    have h := congrFun q b
    unfold v at h
    rw [square_read a b ne] at h
    exact (len.1 a).ne' h
  obtain ⟨y,t⟩ := moving_witness A d hm bad
  let X := growingStrip a b A d hm y
  have cl (i) : bd (X i) = 0 := strip_closed _ _ _ _
  have e (i) : moment ell (X i) = (i:ℝ) • v := by
    unfold X
    rw [growing_vector a b A d hm y ne,t]
  have inflates (i) : moment ell (infl sigma 1 (X i)) = (i:ℝ) • L v := by
    change _ = (i:ℝ) • inflationOp sigma beta v
    rw [← map_smul,← e,inflation_moment len 1 (cl i),pow_one,pow_one]
    rfl
  refine ⟨nz,y,fun k => ?_⟩
  have s := cut_strip A d hm (M+k) k le_rfl a b ne (by omega) pisot det len
    (movingPoint A d y (M+k) k)
  refine ⟨cl k,s.2.1,e k,?_,?_⟩
  · change moment ell (infl sigma 1 (X k)) - moment ell (X (k+1)) = _
    rw [inflates,e,Nat.cast_add,Nat.cast_one,add_smul,one_smul]
    unfold z
    rw [smul_sub]; abel
  · change moment ell (infl sigma 1 (X (k+1))) - moment ell (X k) = _
    rw [inflates,e,Nat.cast_add,Nat.cast_one,add_smul,one_smul]
    unfold z
    rw [smul_sub]; abel
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
