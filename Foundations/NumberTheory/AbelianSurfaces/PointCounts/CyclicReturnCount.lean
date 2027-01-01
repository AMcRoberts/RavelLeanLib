import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicBranchLaws

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti
open NumberField RamanujanBound.Statement Foundations.Logic.Survival
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {n : ℕ} [NeZero n] (w : LocalHecke.Prime) {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S
local notation "G" => GL (Fin n) 𝔸[ℚ]
local notation "Steps" => List (CentralStep n S)
local notation "Addr" => Address n S
open Filter Topology
open private archEmbed arch_archEmbed finite_archEmbed finiteEmbed finite_finiteEmbed
  arch_finiteEmbed finiteEmbed_mul continuous_archEmbed continuous_finiteEmbed
  from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport

local notation "A" => GL (Fin n) ℝ
local notation "K" => integralLevelGL n


open private secondCountableAdele from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport
namespace Individual
open Scalar.Betti.Central
local notation "P" => LocalHecke.Prime

def returnsTo (r t : Rows) (s : r.Sheet) (j : t.Sheet) : Prop :=
  ∃ k : glK r.p n, point r s * point t j * matrixAt r.p k.val = centralStep n r.p

theorem single_return (r t : Rows) (hr : r.j = 1) (ht : t.j = n-1) (same : r.p = t.p)
    (s : r.Sheet) : ∃! j : t.Sheet, returnsTo r t s j := by
  obtain ⟨p,hp,π,hπ,d,ld,hd,z⟩ := r
  obtain ⟨q,hq,τ,hτ,e,le,he,y⟩ := t
  change p = q at same
  change d = 1 at hr
  change e = n-1 at ht
  subst q d e
  let X := glHecke p n 1
  let Y := glHecke p n (n-1)
  let C := glHecke p n n
  obtain ⟨a,b,h⟩ := reverse_local (n:=n) p
  let j : Sheets (glK p n) Y := QuotientGroup.mk a
  have col : (j.out.val * Y)⁻¹ * (a.val * Y) ∈ glK p n :=
    QuotientGroup.eq.mp (column_eq _ _ a)
  let l : glK p n := ⟨_,col⟩
  let k : glK p n := l * b * s.out⁻¹
  have cent (x : LocalGL p n) : x * C = C * x :=
    Subgroup.mem_center_iff.mp (central_matrix p n) x
  have main : s.out.val * X * (j.out.val * Y) * k.val = C := by
    have back : a.val * Y * b.val = C * X⁻¹ := (eq_inv_mul_iff_mul_eq.mp h).symm
    change s.out.val * X * (j.out.val * Y) *
      ((j.out.val * Y)⁻¹ * (a.val * Y) * b.val * s.out.val⁻¹) = C
    rw [← mul_assoc,← mul_assoc,← mul_assoc,mul_inv_cancel_right,mul_assoc _ (a.val * Y),back,
      mul_assoc _ X,← mul_assoc X,cent X,mul_inv_cancel_right,cent,mul_inv_cancel_right]
  have eq : point (⟨p,hp,π,hπ,1,ld,hd,z⟩ : Rows) s *
      point (⟨p,hq,τ,hτ,n-1,le,he,y⟩ : Rows) j * matrixAt p k.val = centralStep n p := by
    change matrixAt p (s.out.val * X) * matrixAt p (j.out.val * Y) * matrixAt p k.val = _
    rw [← map_mul,← map_mul,main]
    rfl
  refine ⟨j,⟨k,eq⟩,?_⟩
  rintro i ⟨u,hu⟩
  rw [mul_assoc] at eq hu
  have hit := mul_left_cancel (hu.trans eq.symm)
  change matrixAt p (i.out.val * Y) * matrixAt p u.val =
    matrixAt p (j.out.val * Y) * matrixAt p k.val at hit
  rw [← map_mul,← map_mul] at hit
  have localEq := congrArg (pr p) hit
  rw [pr,pr,matrix_at,matrix_at,projGLAt_embedGLAt_same,projGLAt_embedGLAt_same] at localEq
  apply column_injective (glK p n) Y
  apply QuotientGroup.eq.mpr
  change (i.out.val * Y)⁻¹ * (j.out.val * Y) ∈ glK p n
  have ident : (i.out.val * Y)⁻¹ * (j.out.val * Y) = u.val * k.val⁻¹ := by
    exact (inv_mul_eq_iff_eq_mul.mpr (by rw [← mul_assoc,localEq,mul_inv_cancel_right]))
  rw [ident]
  exact (glK p n).mul_mem u.property ((glK p n).inv_mem k.property)

#print axioms single_return
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
