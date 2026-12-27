/- Ravel Project, various models
The fixed trace witness as an operator on the actual ordered Tate fibres. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FiniteTateGraphs
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FirstEntryContraction

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

open AlgebraicGeometry CategoryTheory Matrix Betti
open scoped CategoryTheory.MonObj BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false

section TraceAnnihilator

variable {R : Type} [CommRing R]

/-- The orthogonal space for the trace pairing on original matrices. -/
def matrixTraceAnnihilator (S : Subalgebra R (Four R)) : Submodule R (Four R) where
  carrier := {W | ∀ X ∈ S, (W * X).trace = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb x hx
    rw [add_mul,Matrix.trace_add,ha x hx,hb x hx,add_zero]
  smul_mem' := by
    intro c a ha x hx
    rw [smul_mul_assoc,Matrix.trace_smul,ha x hx,smul_zero]

theorem matrixTraceAnnihilator_left (S : Subalgebra R (Four R))
    {a w : Four R} (ha : a ∈ S) (hw : w ∈ matrixTraceAnnihilator S) :
    a*w ∈ matrixTraceAnnihilator S := by
  intro x hx
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm (x*a) w]
  exact hw (x*a) (S.mul_mem hx ha)

theorem matrixTraceAnnihilator_right (S : Subalgebra R (Four R))
    {a w : Four R} (ha : a ∈ S) (hw : w ∈ matrixTraceAnnihilator S) :
    w*a ∈ matrixTraceAnnihilator S := by
  intro x hx
  rw [mul_assoc]
  exact hw (a*x) (S.mul_mem ha hx)

/-- An involutive paired adjoint that preserves the algebra and trace
also preserves its annihilator. No semisimplicity premise enters this step. -/
theorem matrixTraceAnnihilator_adjoint (S : Subalgebra R (Four R)) (adj : Four R → Four R)
    (rev : ∀ a b, adj (a*b) = adj b * adj a)
    (inv : Function.Involutive adj) (tr : ∀ a, (adj a).trace = a.trace)
    (pres : ∀ a ∈ S, adj a ∈ S) (w : Four R) (hw : w ∈ matrixTraceAnnihilator S) :
    adj w ∈ matrixTraceAnnihilator S := by
  intro x hx
  calc
    _ = (adj (adj w*x)).trace := (tr _).symm
    _ = (adj x*w).trace := by rw [rev,inv]
    _ = (w*adj x).trace := Matrix.trace_mul_comm _ _
    _ = 0 := hw _ (pres _ hx)

end TraceAnnihilator

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "O" => ℤ_[p]
local notation "H" => principalFrame A d.basis
local notation "D" => deepAlgebra (integralDual d.basis (action A)) H

def traceWitnessOperator (W : Four O) : Integral A p →ₗ[O] Integral A p :=
  Matrix.toLin d.basis d.basis W

/-- The four output columns of the witnessed graph are read on the
actual ordered torsion frame. The transpose converts column coordinates
to the row convention of matrixPoints. -/
theorem traceWitness_graph_frame (W : Four O) (n : ℕ) :
    (fun i => (tateGraphOperator A d (traceWitnessOperator A d W) n
      (tateLevel n (d.basis i))).val) = matrixPoints A d.basis n Wᵀ := by
  funext i
  rw [tateGraphOperator_read]
  change (traceWitnessOperator A d W (d.basis i)).val n = (Tate.synth d.basis (Wᵀ i)).val n
  apply congrArg (fun t : Integral A p => t.val n)
  apply d.basis.repr.injective
  ext j
  rw [synth_row]
  unfold traceWitnessOperator
  rw [Matrix.toLin_apply, map_sum]
  simp [Matrix.mulVec, dotProduct, Module.Basis.repr_self, Finsupp.single_apply]
  cases j <;> rename_i j <;> fin_cases j <;> simp

/-- The fixed primitive trace gives a nonscalar operator even when p=2.
The trace is taken integrally, before passing to any residue field. -/
theorem traceWitness_not_scalar (W X : Four O) (hit : (W*X).trace = 1)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W*B).trace = 0) :
    ∀ c : O, W ≠ c • (1 : Four O) := by
  intro c e
  have zero := ann 1 (inside D).one_mem
  rw [mul_one,e,Matrix.trace_smul,smul_eq_mul,Matrix.trace_one] at zero
  have h : (Fintype.card Index : O) ≠ 0 := by simp [Index]
  have c0 := (mul_eq_zero.mp zero).resolve_right h
  rw [e,c0,zero_smul,zero_mul,Matrix.trace_zero] at hit
  exact zero_ne_one hit

/-- Descending a fixed family respects composition. This is an equality
on the finite torsion group, not a multiplication of quotient readings. -/
theorem tateGraphOperator_comp (e f : Integral A p →ₗ[O] Integral A p) (n : ℕ)
    (x : torsionPoints A (p^n)) :
    tateGraphOperator A d (e.comp f) n x =
      tateGraphOperator A d e n (tateGraphOperator A d f n x) := by
  obtain ⟨u,rfl⟩ := tateGraph_level_onto A d n x
  rw [tateGraphOperator_read, tateGraphOperator_read, tateGraphOperator_read]
  rfl

private def graphTorsionIncl (n s : ℕ) :
    torsionPoints A (p^n) →+ torsionPoints A (p^(n+s)) :=
  AddSubgroup.inclusion (fun x hx => by
    change p^(n+s) • x = 0
    rw [pow_add, mul_comm, mul_smul, show p^n • x = 0 from hx, smul_zero])

omit [Fact p.Prime] in
private theorem graphTorsionIncl_read (n s : ℕ) (x : Integral A p) :
    graphTorsionIncl A n s (tateLevel n x) = tateLevel (n+s) ((p^s : ℕ) • x) := by
  apply Subtype.ext
  change x.val n = ((p^s : ℕ) • x).val (n+s)
  exact (Tate.drop x s n).symm

/-- The successive finite graphs are nested in the same original square,
in addition to being related by division. -/
theorem tateGraphGroup_mono (e : Integral A p →ₗ[O] Integral A p) (n s : ℕ) :
    tateGraphGroup A d e n ≤ tateGraphGroup A d e (n+s) := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨u,rfl⟩ := tateGraph_level_onto A d n x
  use tateLevel (n+s) ((p^s : ℕ) • u)
  change
    ((tateLevel (n+s) ((p^s : ℕ) • u)).val,
      (tateGraphOperator A d e (n+s) (tateLevel (n+s) ((p^s : ℕ) • u))).val) =
    ((tateLevel n u).val,(tateGraphOperator A d e n (tateLevel n u)).val)
  apply Prod.ext
  · exact congrArg Subtype.val (graphTorsionIncl_read A n s u).symm
  · change (tateGraphOperator A d e (n+s) (tateLevel (n+s) ((p^s : ℕ) • u))).val =
      (tateGraphOperator A d e n (tateLevel n u)).val
    rw [tateGraphOperator_read, tateGraphOperator_read,
      show e ((p^s : ℕ) • u) = (p^s : ℕ) • e u from map_nsmul e _ _]
    exact congrArg Subtype.val (graphTorsionIncl_read A n s (e u)).symm

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
