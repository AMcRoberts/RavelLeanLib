/- Ravel Project, various models
The final signed-count test of NoRealTrap on one fixed closed chain
versus the arithmetic strips. Use both edges of the strip. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.InflatedCollar
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.TileChains PisotSpec.SlowSpan
open Betti CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {n : ℕ} (a b : Fin n) {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

def sideSign (v : Fin n → ℤ) : ℝ := if v b = 0 then 1 else -1

theorem side_le_count (X : Fin n → Lau n) : ev (sideSign b) (X a) ≤ nrm X := by
  apply le_trans _ (Finset.single_le_sum
    (f := fun i => wt (fun _ => 1) (X i))
    (fun i _ => wt_nonneg one_pos' _) (Finset.mem_univ a))
  unfold ev wt
  refine Finset.sum_le_sum fun v _ => ?_
  unfold sideSign
  split
  · simp [le_abs_self]
  · simp [neg_le_abs]

theorem strip_count (ne : a ≠ b) (read : ℕ → ℝ)
    (bin : ∀ i, read i = 0 ∨ read i = 1) (w : ℕ) :
    ev (sideSign b) (timeStrip a b read w a) = 2 * ∑ i ∈ Finset.range w, read i := by
  rw [timeStrip,Finset.sum_apply,ev_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases bin i with h|h
  · simp [h,ev_zero]
  · rw [if_pos h,h]
    simp only [squareAt,Pi.sub_apply,Pi.add_apply,Pi.single_eq_same,
      Pi.single_eq_of_ne ne,add_zero,zero_add,ev_sub,ev_mon]
    norm_num [sideSign,Pi.single_eq_of_ne ne.symm]

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
variable {M : ℕ} (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M)

theorem arithmetic_count (ne : a ≠ b) (x : Index → Integral A p) (w : ℕ) :
    ev (sideSign b) (growingStrip a b A d hm x w a) = 2 * movingArea A d hm x w := by
  rw [growingStrip,movingArea,moment_area]
  exact strip_count a b ne _ (fun i => by unfold visible; split <;> simp) _

theorem fixed_chain_comparison (ne : a ≠ b) (hn : 2 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (det : sigma.mat.det ≠ 0)
    (len : sigma.LengthVec beta ell) :
    (uniformFrames A d.basis ∧ ∀ x w, movingArea A d hm x w = 0) ∨
    (¬ uniformFrames A d.basis ∧ ∃ x : Index → Integral A p,
      ∀ X : Fin n → Lau n, bd X = 0 → ∃ K : ℕ, ∀ j ≥ K, ∀ w : ℕ, beta^j ≤ (w:ℝ) →
        beta^j ≤ nrm (growingStrip a b A d hm x w - infl sigma j X)) := by
  by_cases good : uniformFrames A d.basis
  · exact Or.inl ⟨good,fun x w => returning_cut A d hm (M+w) w le_rfl good _⟩
  obtain ⟨x,t⟩ := moving_witness A d hm good
  refine Or.inr ⟨good,x,fun X cl => ?_⟩
  have h0 : sigma.mat.charpoly.coeff 0 ≠ 0 := by
    intro z
    apply det
    rw [Matrix.det_eq_sign_charpoly_coeff,z,mul_zero]
  have irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly) := by
    rw [Matrix.charpoly_map]
    exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast pisot.1.isPrimitive).mp
      (irreducible_of_pisot pisot h0)
  obtain ⟨K,hK⟩ := NoRealTrap.every_closed_slow hn pisot irr len X cl 1 one_pos
  refine ⟨K,fun j hj w hw => ?_⟩
  apply le_trans _ (side_le_count a b _)
  rw [Pi.sub_apply,ev_sub,arithmetic_count a b A d hm ne,t]
  linarith [side_le_count a b (infl sigma j X),hK j hj]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
