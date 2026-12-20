/- Ravel Project, various models
Exact discrepancy between matched torsion cuts and geometric maps.
Even an adjacent pair of cuts detects every surviving class. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.MatchedCuts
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

theorem cut_rigidity (sc : scalarEndomorphisms A) (hj : 0 < j) (f : (Y) (m+j) ⟶ (Y) m) [IsMonHom f] (v : Quad A) (hv : p^k • v = 0)
    (agree : (quotientReading A d f) ((Q) (m+j) v) = (Q) m v) : (Q) m v = 0 := by
  induction k generalizing v with
  | zero =>
    rw [pow_zero,one_smul] at hv
    rw [hv,map_zero]
  | succ k ih =>
    have b : (Q) m (p • v) = 0 := ih (p • v)
      (by rw [← mul_smul,← pow_succ,hv]) (by rw [map_nsmul,map_nsmul,map_nsmul,agree])
    rw [project_zero] at b
    obtain ⟨w,hw,ew⟩ := (kernel_drop A d m _).mp b
    have h : p^j • (v-w) = 0 := by
      have z : p • (v-w) = 0 := by rw [smul_sub,ew,sub_self]
      obtain ⟨a,e⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      rw [e,pow_succ,mul_smul,z,smul_zero]
    have t := return_annihilates A d sc m j f (v-w) h
    have q := (project_zero A d.basis (H) (m+j) w).mpr
      (kernel_mono A d.basis (H) (by omega : m+1 ≤ m+j) hw)
    rw [map_sub,q,sub_zero,agree] at t
    exact t

def cutError (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M) (m j k : ℕ) (le : M+k ≤ m)
    (f : (Y) (m+j) ⟶ (Y) m) [IsMonHom f] : (C) (m+j) k →+ (V) m :=
  ((C) m k).subtype.comp (matchCut A d hm m j k le).toAddMonoidHom -
    (quotientReading A d f).comp ((C) (m+j) k).subtype

theorem fixed_read (f : (Y) (m+j) ⟶ (Y) m) [IsMonHom f] (v : Quad A) (hv : p^k • v = 0) :
    (Q) m v - (quotientReading A d f) ((Q) (m+j) v) ∈ (cutError A d hm m j k le f).range := by
  let x : (C) (m+j) k := ⟨(Q) (m+j) v,show p^k • (Q) (m+j) v = 0 by
    rw [← map_nsmul,hv,map_zero]⟩
  refine ⟨x,?_⟩
  change (matchCut A d hm m j k le x).val - (quotientReading A d f) ((Q) (m+j) v) = _
  rw [match_formula A d hm m j k le x (u := 0) (W).zero_mem hv (by rw [zero_add]),
    smul_zero,zero_add]

theorem cut_lower (sc : scalarEndomorphisms A) (hj : 0 < j) (f : (Y) (m+j) ⟶ (Y) m) [IsMonHom f] :
    Nat.card ((torsionQuad (p := p) A k).map ((Q) m)) ≤
      Nat.card (cutError A d hm m j k le f).range := by
  let Z := (torsionQuad (p := p) A k).map ((Q) m)
  let E := (cutError A d hm m j k le f).range
  have reps (z : Z) : ∃ v : Quad A, p^k • v = 0 ∧ (Q) m v = z.val := z.property
  choose v hv ev using reps
  let t : Z → E := fun z => ⟨_,fixed_read A d hm m j k le f _ (hv z)⟩
  have inj : Function.Injective t := by
    intro x y eq
    have a : (Q) m (v x) - (quotientReading A d f) ((Q) (m+j) (v x)) =
        (Q) m (v y) - (quotientReading A d f) ((Q) (m+j) (v y)) := congrArg Subtype.val eq
    have b := cut_rigidity A d m j k sc hj f (v x-v y)
      (by rw [smul_sub,hv,hv,sub_self]) (by rw [map_sub,map_sub,map_sub]; exact
        (sub_eq_sub_iff_sub_eq_sub.mp a).symm)
    rw [map_sub,ev,ev,sub_eq_zero] at b
    exact Subtype.ext b
  have finite : Finite ((C) (m+j) k) := by
    have a : Set.Finite ((K) (m+j+k) : Set (Quad A)) := kernel_finite A d.basis (H) _
    have b := quad_finite A d k
    apply Set.Finite.subset ((a.prod b).image (fun t => (Q) (m+j) (t.1+t.2)))
    intro x hx
    obtain ⟨u,hu,w,hw,e⟩ := (full_cut_rep A d _ _ _).mp hx
    exact ⟨(u,w),⟨hu,hw⟩,e⟩
  have : Finite E := Finite.of_surjective
    (cutError A d hm m j k le f).rangeRestrict (cutError A d hm m j k le f).rangeRestrict_surjective
  exact Nat.card_le_card_of_injective t inj

theorem cut_upper :
    (cutError A d hm m j k le (backward A d m j)).range ≤
      (torsionQuad (p := p) A k).map ((Q) m) := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨u,hu,v,hv,e⟩ := (full_cut_rep A d _ _ _).mp x.property
  change (matchCut A d hm m j k le x).val - backRead A d m j x.val ∈ _
  rw [match_formula A d hm m j k le x (u := u) ⟨_,hu⟩ hv e,← e,back_read,smul_add,← map_sub,
    add_sub_add_left_eq_sub]
  exact ⟨_,show p^k • (v - p^j • v) = 0 by rw [smul_sub,smul_comm (p^k),hv,smul_zero,sub_self],rfl⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
