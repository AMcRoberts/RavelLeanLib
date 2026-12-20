/- Ravel Project, various models
An additive equivariant identification on the entire p^k torsion for
every gap j. The same formula works on nested windows. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticCuts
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
variable (m j k : ℕ) (le : M+k ≤ m)

def cutRelation (x : (C) (m+j) k) (y : (C) m k) : Prop :=
  ∃ u ∈ (W), ∃ v : Quad A, p^k • v = 0 ∧
    (Q) (m+j) (u+v) = x.val ∧ (Q) m (p^j • u+v) = y.val

theorem cut_total (x : (C) (m+j) k) : ∃ y, cutRelation A d m j k x y := by
  obtain ⟨u,hu,v,hv,e⟩ := (full_cut_rep A d _ _ _).mp x.property
  have a : p^j • u ∈ (K) (m+k) := (depth_drop A d _ j _).mpr
    ⟨u,by rwa [show m+k+j = m+j+k by omega],rfl⟩
  exact ⟨⟨_,(full_cut_rep A d _ _ _).mpr ⟨_,a,v,hv,rfl⟩⟩,u,⟨_,hu⟩,v,hv,e,rfl⟩

theorem cut_onto (y : (C) m k) : ∃ x, cutRelation A d m j k x y := by
  obtain ⟨a,ha,v,hv,e⟩ := (full_cut_rep A d _ _ _).mp y.property
  obtain ⟨u,hu,rfl⟩ := (depth_drop A d (m+k) j a).mp ha
  have b : u ∈ (K) (m+j+k) := by rwa [show m+j+k = m+k+j by omega]
  exact ⟨⟨_,(full_cut_rep A d _ _ _).mpr ⟨u,b,v,hv,rfl⟩⟩,u,⟨_,hu⟩,v,hv,rfl,e⟩

theorem cut_plus {x x' : (C) (m+j) k} {y y' : (C) m k}
    (h : cutRelation A d m j k x y) (t : cutRelation A d m j k x' y') :
    cutRelation A d m j k (x+x') (y+y') := by
  obtain ⟨u,hu,v,hv,a,b⟩ := h
  obtain ⟨w,hw,z,hz,c,e⟩ := t
  refine ⟨_,(W).add_mem hu hw,v+z,by rw [smul_add,hv,hz,add_zero],?_,?_⟩
  · rw [add_add_add_comm,map_add,a,c]; rfl
  · rw [smul_add,add_add_add_comm,map_add,b,e]; rfl

include hm le in
theorem cut_unique {x x' : (C) (m+j) k} {y y' : (C) m k}
    (h : cutRelation A d m j k x y) (t : cutRelation A d m j k x' y') :
    x = x' ↔ y = y' := by
  obtain ⟨u,hu,v,hv,a,b⟩ := h
  obtain ⟨w,hw,z,hz,c,e⟩ := t
  rw [Subtype.ext_iff,Subtype.ext_iff (a1 := y),← a,← b,← c,← e]
  exact cut_agree A d hm m j k le hu hv hw hz

def matchCut (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M) (m j k : ℕ) (le : M+k ≤ m) : (C) (m+j) k ≃+ (C) m k where
  toFun x := (cut_total A d m j k x).choose
  invFun y := (cut_onto A d m j k y).choose
  left_inv x := (cut_unique A d hm m j k le
    (cut_onto A d m j k _).choose_spec (cut_total A d m j k x).choose_spec).mpr rfl
  right_inv y := (cut_unique A d hm m j k le
    (cut_total A d m j k _).choose_spec (cut_onto A d m j k y).choose_spec).mp rfl
  map_add' x z := (cut_unique A d hm m j k le (cut_total A d m j k (x+z)).choose_spec
    (cut_plus A d m j k (cut_total A d m j k x).choose_spec (cut_total A d m j k z).choose_spec)).mp rfl

theorem match_formula (x : (C) (m+j) k) {u v : Quad A}
    (hu : u ∈ (W)) (hv : p^k • v = 0) (e : (Q) (m+j) (u+v) = x.val) :
    (matchCut A d hm m j k le x).val = (Q) m (p^j • u+v) := by
  obtain ⟨a,ha,b,hb,t,f⟩ := (cut_total A d m j k x).choose_spec
  exact f.symm.trans ((cut_agree A d hm m j k le ha hb hu hv).mp (t.trans e.symm))

theorem match_galois (x : (C) (m+j) k) (g : H) (z : (C) (m+j) k)
    (eq : z.val = quotientAction A d.basis (H) (m+j) g x.val) :
    (matchCut A d hm m j k le z).val =
      quotientAction A d.basis (H) m g (matchCut A d hm m j k le x).val := by
  obtain ⟨u,hu,v,hv,e⟩ := (full_cut_rep A d _ _ _).mp x.property
  let f := diagonalAction A g.val
  have a : f u ∈ (W) := ⟨_,orbit_stable A d.basis (H) _ g u hu⟩
  have b : p^k • f v = 0 := by rw [← map_nsmul,hv,map_zero]
  have c : (Q) (m+j) (f u + f v) = z.val := by rw [eq,← e,← map_add]; rfl
  rw [match_formula A d hm m j k le z a b c,
    match_formula A d hm m j k le x (u := u) ⟨_,hu⟩ hv e,← map_nsmul,← map_add f]
  rfl
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
