/- Ravel Project, various models
Transport the canonical geometric return back along the matched cut.
This puts all gap lengths on the same group of points. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.WindowComparison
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
variable (m k : ℕ) (le : M+k ≤ m)

def cutTransport (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M) (m k : ℕ) (le : M+k ≤ m) (j : ℕ) : (C) m k →+ (C) m k :=
  let e := matchCut A d hm m j k le
  let f := (backRead A d m j).comp (((C) (m+j) k).subtype.comp e.symm.toAddMonoidHom)
  f.codRestrict ((C) m k) fun x => by
    change p^k • backRead A d m j (e.symm x).val = 0
    rw [← map_nsmul,show p^k • (e.symm x).val = 0 from (e.symm x).property,map_zero]

local notation "T" => cutTransport A d hm m k le

theorem transport_value (j : ℕ) (x : (C) m k) {u v : Quad A}
    (hu : u ∈ (K) (m+k)) (hv : p^k • v = 0) (e : (Q) m (u+v) = x.val) :
    ((T) j x).val = (Q) m (u+p^j • v) := by
  obtain ⟨a,ha,rfl⟩ := (depth_drop A d (m+k) j _).mp hu
  have h : a ∈ (K) (m+j+k) := by rwa [show m+j+k = m+k+j by omega]
  let z : (C) (m+j) k := ⟨_,(full_cut_rep A d _ _ _).mpr ⟨a,h,v,hv,rfl⟩⟩
  have t : (matchCut A d hm m j k le).symm x = z := by
    apply (matchCut A d hm m j k le).injective
    rw [AddEquiv.apply_symm_apply]
    exact Subtype.ext (e.symm.trans (match_formula A d hm m j k le z
      (u := a) ⟨_,ha⟩ hv rfl).symm)
  change backRead A d m j ((matchCut A d hm m j k le).symm x).val = _
  rw [t]
  exact (back_read A d m j (a+v)).trans (by rw [smul_add])

theorem transport_zero (x : (C) m k) : (T) 0 x = x := by
  obtain ⟨u,hu,v,hv,e⟩ := (full_cut_rep A d _ _ _).mp x.property
  apply Subtype.ext
  rw [transport_value A d hm m k le 0 x hu hv e,pow_zero,one_smul,e]

theorem transport_add (i j : ℕ) (x : (C) m k) :
    (T) (i+j) x = (T) i ((T) j x) := by
  obtain ⟨u,hu,v,hv,e⟩ := (full_cut_rep A d _ _ _).mp x.property
  have t := transport_value A d hm m k le j x hu hv e
  have z : p^k • (p^j • v) = 0 := by rw [smul_comm,hv,smul_zero]
  apply Subtype.ext
  rw [transport_value A d hm m k le i _ hu z t.symm,
    transport_value A d hm m k le (i+j) x hu hv e,pow_add,mul_smul]

theorem transport_stop (i : ℕ) (hi : k ≤ i) (x : (C) m k) :
    (T) i x = (T) k x := by
  obtain ⟨u,hu,v,hv,e⟩ := (full_cut_rep A d _ _ _).mp x.property
  have z : p^i • v = 0 := by rw [← Nat.sub_add_cancel hi,pow_add,mul_smul,hv,smul_zero]
  apply Subtype.ext
  rw [transport_value A d hm m k le i x hu hv e,transport_value A d hm m k le k x hu hv e,hv,z]

theorem transport_projection (x : (C) m k) : (T) k ((T) k x) = (T) k x := by
  rw [← transport_add,transport_stop A d hm m k le (k+k) (by omega)]

theorem transport_split (j : ℕ) (x : (C) m k) :
    (T) j x = (T) k x + p^j • (x - (T) k x) := by
  obtain ⟨u,hu,v,hv,e⟩ := (full_cut_rep A d _ _ _).mp x.property
  apply Subtype.ext
  change ((T) j x).val = ((T) k x).val + p^j • (x.val - ((T) k x).val)
  rw [transport_value A d hm m k le j x hu hv e,transport_value A d hm m k le k x hu hv e,
    hv,add_zero,← e,map_add,map_add,add_sub_cancel_left,map_nsmul]

theorem transport_kernel (x : (C) m k) :
    (T) k x = 0 ↔ x.val ∈ (torsionQuad (p := p) A k).map ((Q) m) := by
  constructor
  · intro h
    obtain ⟨u,hu,v,hv,e⟩ := (full_cut_rep A d _ _ _).mp x.property
    have a := transport_value A d hm m k le k x hu hv e
    rw [h,hv,add_zero] at a
    exact ⟨v,hv,by rw [← e,map_add,← a]; exact (zero_add _).symm⟩
  · rintro ⟨v,hv,e⟩
    change p^k • v = 0 at hv
    apply Subtype.ext
    rw [transport_value A d hm m k le k x (u := 0) (AddSubgroup.zero_mem _) hv
      (by rw [zero_add]; exact e),hv,zero_add,map_zero]
    rfl
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
