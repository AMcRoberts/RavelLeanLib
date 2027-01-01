import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicLastColumn

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti
open NumberField RamanujanBound.Statement
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {n : ℕ} (p : LocalHecke.Prime)
local notation "K" => (glK p n)
local notation "R" => (ResField p)
local notation "O" => (LocalInt p)
local notation "L" => (LocalField p)
local notation "Γ" => GL (Fin n) ℤ


namespace Individual
open Rat.HeightOneSpectrum Scalar.Betti.Central
variable [NeZero n]
variable {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S

theorem return_column (r t : Rows) (hr : r.j = 1) (ht : t.j = n-1) (same : r.p = t.p)
    (s : r.Sheet) (j : t.Sheet) (hit : returnsTo r t s j) :
    ∀ i, i ≠ (0 : Fin n) → (reduceK t.p n j.out).val i (last n) = 0 := by
  obtain ⟨p,hp,π,hπ,d,ld,hd,z⟩ := r
  obtain ⟨q,hq,τ,hτ,e,le,he,y⟩ := t
  change p = q at same
  change d = 1 at hr
  change e = n-1 at ht
  subst q d e
  obtain ⟨u,eq⟩ := hit
  let X := glHecke p n 1
  let Y := glHecke p n (n-1)
  let C := glHecke p n n
  change matrixAt p (s.out.val * X) * matrixAt p (j.out.val * Y) * matrixAt p u.val = matrixAt p C at eq
  rw [← map_mul,← map_mul] at eq
  have h := congrArg (pr p) eq
  rw [pr,pr,matrix_at,matrix_at,projGLAt_embedGLAt_same,projGLAt_embedGLAt_same] at h
  let k : glK p n := s.out⁻¹ * u⁻¹
  have main : X * j.out.val * Y = C * k.val := by
    have cent : C * s.out.val⁻¹ = s.out.val⁻¹ * C :=
      (Subgroup.mem_center_iff.mp (central_matrix p n) _).symm
    change _ = C * (s.out.val⁻¹ * u.val⁻¹)
    rw [← mul_assoc C,cent, mul_assoc s.out.val⁻¹,← h,mul_inv_cancel_right,
        mul_assoc s.out.val X,inv_mul_cancel_left,mul_assoc]
  intro i hi
  have e := congrArg (fun M : LocalGL p n => M.val i (last n)) main
  let D (l : ℕ) := diagonal (fun a : Fin n => (if a.val < l then localPi p else 1).val)
  change (D 1 * j.out.val.val * D (n-1)) i (last n) = (D n * k.val.val) i (last n) at e
  unfold D at e
  have off : ¬ i.val < 1 := fun h => hi (Fin.ext (by simpa using Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)))
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.diagonal_mul,if_neg off,
    if_neg (show ¬ (last n).val < n-1 from lt_irrefl _),if_pos i.isLt,Units.val_one,one_mul,mul_one] at e
  change resMk p ((integral p j.out).val i (last n)) = 0
  rw [← map_zero (resMk p),resMk_eq_iff]
  change (j.out.val.val i (last n) - 0) / (localPi p).val ∈ LocalInt p
  rw [sub_zero,e,mul_div_cancel_left₀ _ (localPi p).ne_zero]
  exact k.property.1 _ _

theorem return_iff (r t : Rows) (hr : r.j = 1) (ht : t.j = n-1) (same : r.p = t.p)
    (s : r.Sheet) (j : t.Sheet) :
    returnsTo r t s j ↔ ∀ i, i ≠ (0 : Fin n) → (reduceK t.p n j.out).val i (last n) = 0 := by
  refine ⟨return_column r t hr ht same s j,fun h => ?_⟩
  obtain ⟨b,hb,_⟩ := single_return r t hr ht same s
  have ov := col_overlap t.p b.out j.out 0 (return_column r t hr ht same s b hb) h
  have cast : b.out⁻¹ * j.out ∈ overlap (glK t.p n) (glHecke t.p n t.j) := by
    exact (congrArg (fun d => b.out⁻¹ * j.out ∈ overlap (glK t.p n) (glHecke t.p n d)) ht).mpr ov
  have eq : b = j := (Quotient.out_eq' b).symm.trans
    ((QuotientGroup.eq.mpr cast).trans (Quotient.out_eq' j))
  exact eq ▸ hb

theorem nonreturn_pivot (r t : Rows) (hr : r.j = 1) (ht : t.j = n-1) (same : r.p = t.p)
    (s : r.Sheet) (j : t.Sheet) :
    ¬ returnsTo r t s j ↔ ∃ i, i ≠ (0 : Fin n) ∧ (reduceK t.p n j.out).val i (last n) ≠ 0 := by
  rw [return_iff r t hr ht same s j,not_forall]
  exact exists_congr fun i => Classical.not_imp

#print axioms nonreturn_pivot
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
