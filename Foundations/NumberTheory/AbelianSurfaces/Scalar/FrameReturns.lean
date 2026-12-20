/- Ravel Project, various models
The four point operations use addition and inversion only. Their joint
occurrence is equivalent to the residual matrix calculation. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.GeometricFrame
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti CategoryTheory AlgebraicGeometry Spin
open scoped CategoryTheory.MonObj
variable {M : Type} [AddCommGroup M]

def fourPoints (a b c d : M) : Index → M := Sum.elim ![a,b] ![c,d]

def returns (x : Index → M) : List (Index → M) :=
  let a := x (.inl 0)
  let b := x (.inl 1)
  let c := x (.inr 0)
  let d := x (.inr 1)
  [fourPoints b a d c, fourPoints (-c) (-d) a b,
   fourPoints (a+c) b c d, fourPoints (a+b) b c (d-c)]

def occurs [DecidableEq M] (x : Index → M) (ys : List (Index → M)) : Bool :=
  (returns x).all fun z => ys.any fun w =>
    decide (z (.inl 0) = w (.inl 0)) && decide (z (.inl 1) = w (.inl 1)) &&
    decide (z (.inr 0) = w (.inr 0)) && decide (z (.inr 1) = w (.inr 1))

theorem occurs_iff [DecidableEq M] (x : Index → M) (ys : List (Index → M)) :
    occurs x ys = true ↔ ∀ z ∈ returns x, z ∈ ys := by
  simp only [occurs,List.all_eq_true,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h z hz
    obtain ⟨w,hw,⟨⟨a,b⟩,c⟩,d⟩ := h z hz
    have e : z = w := by
      funext i
      rcases i with i|i <;> fin_cases i
      exact a
      exact b
      exact c
      exact d
    rwa [e]
  · intro h z hz; exact ⟨z,h z hz,⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩

noncomputable section
variable {p : ℕ} [Fact p.Prime]
theorem neg_digit (x : M) (h : p • x = 0) : (-1 : ZMod p).val • x = -x := by
  cases p with
  | zero => exact False.elim ((Fact.out : Nat.Prime 0).ne_zero rfl)
  | succ n => rw [ZMod.val_neg_one]; exact eq_neg_of_add_eq_zero_left (by rw [← succ_nsmul,h])

set_option maxHeartbeats 900000 in
theorem explicit_returns (x : Index → M) (h : ∀ i, p • x i = 0) :
    returns x = [candidate x (exchange (ZMod p)),candidate x (Matrix.J (Fin 2) (ZMod p)),
      candidate x (shear (ZMod p)), candidate x (mix (ZMod p))] := by
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  have neg (i) := neg_digit (x i) (h i)
  simp only [returns,List.cons.injEq,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> funext i <;> cases i <;> rename_i i <;> fin_cases i <;>
    simp [candidate,Index,exchange,Matrix.J,shear,mix,fourPoints,Fintype.sum_sum_type,
      Fin.sum_univ_two,Matrix.one_apply,ZMod.val_one,neg,sub_eq_add_neg,add_comm]

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (b : Module.Basis Index ℤ_[p] (Integral A p))

theorem returns_iff :
    (∀ z ∈ returns (Tate.levelOne b), z ∈ Set.range (snapshot A b 1)) ↔ groundFour A b := by
  have h (i : Index) : p • Tate.levelOne b i = 0 := by
    simpa only [Tate.levelOne,pow_one] using Tate.torsion (b i) 1
  rw [explicit_returns _ h]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,
    ← point_witness,groundFour,frameAction]

theorem orbit_or_uniform (hp : 5 ≤ p) :
    ((∃ z ∈ returns (Tate.levelOne b), z ∉ Set.range (snapshot A b 1)) ∧
      Nat.card (Stage A b 1) * p ≤ Module.finrank ℚ (formField A b) *
        Nat.card (symplecticGroup (Fin 2) (ZMod p))) ∨
    (∀ H : Subgroup Galois, H.FiniteIndex →
      ∃ a : Fin 16 → H, (TraceComparison.gram
        (fun i => matrixAction b (action A) (a i))).det ≠ 0) := by
  classical
  by_cases hit : groundFour A b
  · exact Or.inr (fun H _ => ground_gram A b hp hit H)
  refine Or.inl ⟨?_,?_⟩
  · rw [← returns_iff] at hit
    push Not at hit
    exact hit
  · rw [orbit_degree]
    exact le_of_not_gt (fun h => hit (ground_of_degree A b h))
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
