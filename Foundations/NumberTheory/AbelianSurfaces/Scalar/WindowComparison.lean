/- Ravel Project, various models
Nested arithmetic cuts and the minimum discrepancy over all geometric
maps. Both bounds use the same cut and the same starting depth. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CutRigidity
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Betti CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "K" => orbitKernel A d.basis (H)
local notation "Q" => projectOrbit A d.basis (H)
local notation "V" => orbitQuotient A d.basis (H)
local notation "W" => eventualKernel A d
local notation "C" => fullCut A d
variable {M : ℕ} (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M)
local notation "Y" => principalOrbit A d
variable (m j k : ℕ) (le : M+k ≤ m)
theorem match_nested (t : ℕ) (hkt : k ≤ t) (lt : M+t ≤ m)
    (x : (C) (m+j) k) (z : (C) (m+j) t) (eq : x.val = z.val) :
    (matchCut A d hm m j k le x).val = (matchCut A d hm m j t lt z).val := by
  obtain ⟨u,hu,v,hv,e⟩ := (full_cut_rep A d _ _ _).mp x.property
  have a : p^t • v = 0 := by rw [← Nat.sub_add_cancel hkt,pow_add,mul_smul,hv,smul_zero]
  exact (match_formula A d hm m j k le x (u := u) ⟨_,hu⟩ hv e).trans
    (match_formula A d hm m j t lt z (u := u) ⟨_,hu⟩ a (e.trans eq)).symm

theorem match_compose (a : ℕ) (x : (C) (m+j+a) k) (z : (C) (m+(j+a)) k)
    (u v : Quad A) (hu : u ∈ (W)) (hv : p^k • v = 0)
    (ex : (Q) (m+j+a) (u+v) = x.val) (ez : (Q) (m+(j+a)) (u+v) = z.val) :
    matchCut A d hm m j k le (matchCut A d hm (m+j) a k (by omega) x) =
      matchCut A d hm m (j+a) k le z := by
  have e := match_formula A d hm (m+j) a k (by omega) x hu hv ex
  apply Subtype.ext
  rw [match_formula A d hm m j k le _ ((W).nsmul_mem hu (p^a)) hv e.symm,
    match_formula A d hm m (j+a) k le z hu hv ez,pow_add,mul_smul]

include hm le in
theorem matched_count :
    Nat.card ((torsionQuad (p := p) A k).map ((Q) m)) = Nat.card (stableLayer A d k) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ m by omega)
  rw [add_comm k b]
  exact (stable_card A d M hm b (by omega) k).symm

theorem minimum_cut (sc : scalarEndomorphisms A) (hj : 0 < j) :
    (∀ f : (Y) (m+j) ⟶ (Y) m, ∀ [IsMonHom f], Nat.card (stableLayer A d k) ≤
      Nat.card (cutError A d hm m j k le f).range) ∧
    Nat.card (cutError A d hm m j k le (backward A d m j)).range =
      Nat.card (stableLayer A d k) := by
  rw [← matched_count A d hm m k le]
  have a := cut_lower A d hm m j k le sc hj
  have : Finite ((torsionQuad (p := p) A k).map ((Q) m)) :=
    (quad_finite A d k).image ((Q) m)
  exact ⟨fun f _ => a f,le_antisymm (AddSubgroup.card_le_of_le
    (cut_upper A d hm m j k le)) (a (backward A d m j))⟩

theorem matched_windows (sc : scalarEndomorphisms A) :
    ∃ M r : ℕ, ∃ hm : ∀ n ≥ M, absorbed A d n = absorbed A d M,
      (r = 0 ↔ uniformFrames A d.basis) ∧ (r = 0 ∨ 3 ≤ r) ∧
      ∀ k m : ℕ, ∀ le : M+k ≤ m, ∀ j : ℕ, 0 < j →
        (∀ f : (Y) (m+j) ⟶ (Y) m, ∀ [IsMonHom f],
          p^(r*k) ≤ Nat.card (cutError A d hm m j k le f).range) ∧
        Nat.card (cutError A d hm m j k le (backward A d m j)).range = p^(r*k) := by
  obtain ⟨N,hN⟩ := largest_absorbed A d
  obtain ⟨B,r,hr,g⟩ := exact_growth A d
  refine ⟨N,r,hN,hr,three_or_zero A d B r g,fun w n h gap pos => ?_⟩
  have t : Nat.card (stableLayer A d w) = p^(r*w) :=
    (stable_card A d N hN (N+B) (by omega) w).trans (g _ (by omega) w)
  rw [← t]
  exact minimum_cut A d hN n gap w h sc pos
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
