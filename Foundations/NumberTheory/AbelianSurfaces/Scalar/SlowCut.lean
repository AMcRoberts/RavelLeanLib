/- Ravel Project, various models
Closed-chain slowness, exact readback, and the effect of changing
the order of transport and encoding. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.InflationTransport
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.Subst PisotSpec.TileChains PisotSpec.SlowSpan
open PisotSpec.NonunitReturnSeparation Matrix
open Betti CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
variable {M : ℕ} (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M)
variable (m k : ℕ) (le : M+k ≤ m)
local notation "T" => cutTransport A d hm m k le
local notation "C" => fullCut A d m k
local notation "B" => visible A d hm m k le

theorem cut_strip (a b : Fin n) (ne : a ≠ b) (hn : 2 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (det : sigma.mat.det ≠ 0)
    (len : sigma.LengthVec beta ell) (x : C) :
    let Z := timeStrip a b ((B) x) k
    bd Z = 0 ∧ Slow sigma beta Z ∧
    (∑ i, ell i * moment ell Z i) = 0 ∧
    moment ell Z b = ell a * firstMoment ((B) x) k ∧
    moment ell Z a = -(ell b * firstMoment ((B) x) k) := by
  have h0 : sigma.mat.charpoly.coeff 0 ≠ 0 := by
    intro z
    apply det
    rw [Matrix.det_eq_sign_charpoly_coeff,z,mul_zero]
  have irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly) := by
    rw [Matrix.charpoly_map]
    exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast pisot.1.isPrimitive).mp
      (irreducible_of_pisot pisot h0)
  have bin (i : ℕ) : (B) x i = 0 ∨ (B) x i = 1 := by unfold visible; split <;> simp
  have c := strip_closed a b ((B) x) k
  refine ⟨c,strip_slow a b hn pisot irr len _ _,moment_len ell c,?_⟩
  rw [moment_area]
  exact strip_read a b ne ell _ bin k

theorem projected_moment (x : C) :
    firstMoment ((B) ((T) k x)) k = 0 := by
  rw [moment_area]
  apply Finset.sum_eq_zero
  intro i _
  apply (visible_drop A d hm m k le _ i).mpr
  rw [transport_projection,sub_self,smul_zero]

theorem detection_or_transport (len : sigma.LengthVec beta ell) (det : sigma.mat.det ≠ 0)
    (hb : 1 < beta) (hk : 0 < k) (bad : ¬ uniformFrames A d.basis)
    (X : (C) → Fin n → Lau n) (cl : ∀ x, bd (X x) = 0)
    (read : (Fin n → ℝ) → ℝ) :
    (∃ x, read (moment ell (X x)) ≠ firstMoment ((B) x) k) ∨
      ∃ x, moment ell (X ((T) 1 x)) ≠ moment ell (infl sigma 1 (X x)) := by
  by_contra! h
  obtain ⟨x,hx⟩ := longest_cut A d hm m k le bad
  have e := congrArg read (moment_factors A d hm m k le len det hb X cl h.2 x)
  rw [h.1,h.1,hx,projected_moment] at e
  exact hk.ne' (by exact_mod_cast e)

theorem strip_step_failure (a b : Fin n) (ne : a ≠ b) (hn : 2 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (det : sigma.mat.det ≠ 0)
    (len : sigma.LengthVec beta ell) (hk : 0 < k) (bad : ¬ uniformFrames A d.basis) :
    ∃ x : (C), moment ell (timeStrip a b ((B) ((T) 1 x)) k) ≠
      moment ell (infl sigma 1 (timeStrip a b ((B) x) k)) := by
  have h := detection_or_transport A d hm m k le len det pisot.2.1 hk bad
    (fun x => timeStrip a b ((B) x) k) (fun _ => strip_closed _ _ _ _)
    (fun v => v b / ell a)
  apply h.resolve_left
  rintro ⟨x,hx⟩
  apply hx
  rw [(cut_strip A d hm m k le a b ne hn pisot det len x).2.2.2.1]
  exact mul_div_cancel_left₀ _ (len.1 a).ne'
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
