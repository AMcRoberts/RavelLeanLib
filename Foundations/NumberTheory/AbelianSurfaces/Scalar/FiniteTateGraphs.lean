/- Ravel Project, various models
Finite geometric graphs of one operator on the integral Tate threads. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrimitiveTraceSections

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

open AlgebraicGeometry CategoryTheory Matrix Betti
open scoped CategoryTheory.MonObj

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)

local notation "T" => torsionPoints A

include d in
theorem tateGraph_level_onto (n : ℕ) : Function.Surjective (tateLevel (A := A) (p := p) n) := by
  intro x
  obtain ⟨v,hv⟩ := lift_depth A d n x.val x.property
  exact ⟨v,Subtype.ext hv⟩

private theorem tateGraph_level_ker (n : ℕ) (e : Integral A p →ₗ[ℤ_[p]] Integral A p) :
    (tateLevel (A := A) (p := p) n).ker ≤
      ((tateLevel (A := A) (p := p) n).comp e.toAddMonoidHom).ker := by
  intro x hx
  have z : x.val n = 0 := congrArg Subtype.val (AddMonoidHom.mem_ker.mp hx)
  obtain ⟨y,hy⟩ := (Tate.kernel x n).mp z
  apply AddMonoidHom.mem_ker.mpr
  apply Subtype.ext
  change (e x).val n = 0
  apply (Tate.kernel (e x) n).mpr
  exact ⟨e y, (map_smul e _ _).symm.trans (congrArg e hy)⟩

/-- Reduce a fixed operator by evaluating its output thread. No integer
matrix representative is chosen at any depth. -/
def tateGraphOperator (e : Integral A p →ₗ[ℤ_[p]] Integral A p) (n : ℕ) :
    (T) (p^n) →+ (T) (p^n) :=
  (tateLevel (A := A) (p := p) n).liftOfSurjective (tateGraph_level_onto A d n)
    ⟨(tateLevel (A := A) (p := p) n).comp e.toAddMonoidHom,tateGraph_level_ker A n e⟩

theorem tateGraphOperator_read (e : Integral A p →ₗ[ℤ_[p]] Integral A p) (n : ℕ) (x : Integral A p) :
    tateGraphOperator A d e n (tateLevel n x) = tateLevel n (e x) := by
  unfold tateGraphOperator
  rw [AddMonoidHom.liftOfRightInverse_comp_apply]
  rfl

/-- The actual division between the torsion subgroups. -/
def tateGraphDivision (n s : ℕ) : (T) (p^(n+s)) →+ (T) (p^n) where
  toFun x := ⟨p^s • x.val, by
    change p^n • (p^s • x.val) = 0
    rw [← mul_smul, ← pow_add]
    exact x.property⟩
  map_zero' := Subtype.ext (nsmul_zero _)
  map_add' x y := Subtype.ext (nsmul_add x.val y.val _)

omit [Fact p.Prime] in
theorem tateGraphDivision_read (n s : ℕ) (x : Integral A p) :
    tateGraphDivision A n s (tateLevel (n+s) x) = tateLevel n x := by
  apply Subtype.ext
  change p^s • x.val (n+s) = x.val n
  exact Tate.drop x s n

theorem tateGraphDivision_commutes (e : Integral A p →ₗ[ℤ_[p]] Integral A p) (n s : ℕ)
    (x : (T) (p^(n+s))) :
    tateGraphDivision A n s (tateGraphOperator A d e (n+s) x) =
      tateGraphOperator A d e n (tateGraphDivision A n s x) := by
  obtain ⟨v,rfl⟩ := tateGraph_level_onto A d (n+s) x
  rw [tateGraphOperator_read, tateGraphDivision_read, tateGraphDivision_read, tateGraphOperator_read]

include d in
theorem tateGraphDivision_onto (n s : ℕ) : Function.Surjective (tateGraphDivision A (p := p) n s) := by
  intro x
  obtain ⟨v,rfl⟩ := tateGraph_level_onto A d n x
  exact ⟨tateLevel (n+s) v,tateGraphDivision_read A n s v⟩

include d in
/-- Every division fibre in the parameter of a graph is an actual
torsion coset of size p^(4s), independently of the starting depth. -/
theorem tateGraphDivision_fibre_card (n s : ℕ) (x : (T) (p^n)) :
    Nat.card {y // tateGraphDivision A n s y = x} = (p^s)^4 := by
  obtain ⟨y,hy⟩ := tateGraphDivision_onto A d n s x
  let G := {w // tateGraphDivision A n s w = x}
  let F (a : (T) (p^s)) : G :=
    ⟨⟨y.val + a.val, by
      change p^(n+s) • (y.val + a.val) = 0
      rw [smul_add, show p^(n+s) • y.val = 0 from y.property, pow_add, mul_smul,
        show p^s • a.val = 0 from a.property, smul_zero, add_zero]⟩,
      Subtype.ext (by
        change p^s • (y.val+a.val) = x.val
        rw [smul_add, show p^s • a.val = 0 from a.property, add_zero]
        exact congrArg Subtype.val hy)⟩
  have bij : Function.Bijective F := by
    constructor
    · intro a b h
      exact Subtype.ext (add_left_cancel (congrArg (fun w : G => w.val.val) h))
    · intro a
      have h : p^s • (a.val.val-y.val) = 0 := by
        rw [smul_sub, show p^s • a.val.val = x.val from congrArg Subtype.val a.property,
          show p^s • y.val = x.val from congrArg Subtype.val hy, sub_self]
      refine ⟨⟨a.val.val-y.val,h⟩,Subtype.ext (Subtype.ext ?_)⟩
      change y.val + (a.val.val-y.val) = a.val.val
      abel
  exact (Nat.card_congr (Equiv.ofBijective F bij)).symm.trans (traceSurfaceTorsion_card A d s)

/-- The point subgroup of the fixed square, obtained from the same
integral operator at every precision. -/
def tateGraphGroup (e : Integral A p →ₗ[ℤ_[p]] Integral A p) (n : ℕ) :
    AddSubgroup (Points A × Points A) :=
  AddMonoidHom.range
    (AddMonoidHom.prod ((T) (p^n)).subtype
      (((T) (p^n)).subtype.comp (tateGraphOperator A d e n)))

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
