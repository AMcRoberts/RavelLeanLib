import Foundations.NumberTheory.AbelianSurfaces.ATG.IndexedSurface
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Scalar.Cusp Matrix NumberField
open Classical
noncomputable section

open IsDedekindDomain HeightOneSpectrum
open scoped NumberField.AdeleRing RestrictedProduct

abbrev At (w : Prime) := w.adicCompletion ℚ
def localMatrix (w : Prime) (b : FiniteG) : Four (At w) := (coordinates w b).1

theorem local_mul (w : Prime) (a b : FiniteG) :
    localMatrix w (a*b) = localMatrix w a * localMatrix w b :=
  congrArg Prod.fst (coordinates_mul w a b)

theorem local_one (w : Prime) : localMatrix w 1 = 1 :=
  congrArg Prod.fst (coordinates_one w)

theorem sum_le_local {w : Prime} {ι : Type} (f : ι → At w) (S : Finset ι)
    {r : ℝ} (pos : 0 ≤ r) (h : ∀ i, ‖f i‖ ≤ r) : ‖∑ i ∈ S, f i‖ ≤ r := by
  induction S using Finset.induction_on with
  | empty => simpa
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h _) ih)

def IntegralAt (w : Prime) (b : FiniteG) := ∀ i j, ‖localMatrix w b i j‖ ≤ 1

theorem integral_local_one (w : Prime) : IntegralAt w 1 := by
  intro i j
  by_cases h : i = j <;> simp [local_one,h]

theorem integral_local_mul {w : Prime} {a b : FiniteG}
    (ha : IntegralAt w a) (hb : IntegralAt w b) : IntegralAt w (a*b) := by
  intro i j
  rw [local_mul,Matrix.mul_apply]
  apply sum_le_local _ _ zero_le_one
  intro k
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hb k j)).trans (ha i k)

def integralLevel : Subgroup FiniteG where
  carrier := {b | (∀ w, IntegralAt w b) ∧ ∀ w, IntegralAt w b⁻¹}
  one_mem' := ⟨integral_local_one,by rw [inv_one]; exact integral_local_one⟩
  inv_mem' := fun {b} hb => ⟨hb.2,by rw [inv_inv]; exact hb.1⟩
  mul_mem' := fun {a b} ha hb => ⟨fun w => integral_local_mul (ha.1 w) (hb.1 w),by
    rw [_root_.mul_inv_rev]; exact fun w => integral_local_mul (hb.2 w) (ha.2 w)⟩

theorem local_integer (w : Prime) (x : At w) :
    ‖x‖ ≤ 1 ↔ x ∈ w.adicCompletionIntegers ℚ := by
  rw [FinitePlace.norm_def,mem_adicCompletionIntegers]
  have q : Ideal.absNorm w.asIdeal = qNorm w := by
    rw [Ideal.absNorm_apply,Submodule.cardQuot_apply]
    rfl
  exact WithZeroMulInt.toNNReal_le_one_iff (by
    rw [q]
    exact_mod_cast (show 1 < qNorm w from Surface.cardinal_gt_one ℚ ⟨w.asIdeal,w.isMaximal⟩))

theorem open_forward : IsOpen {b : FiniteG | ∀ w, IntegralAt w b} := by
  let S := {x : 𝔸ᶠ[ℚ] | ∀ w : Prime, x w ∈ w.adicCompletionIntegers ℚ}
  have op : IsOpen S :=
    RestrictedProduct.isOpen_forall_mem (R := fun w : Prime => w.adicCompletion ℚ)
      (A := fun w => (w.adicCompletionIntegers ℚ : Set (At w)))
      (fun w => Valued.isOpen_valuationSubring (At w))
  have cs : Continuous (fun a : FiniteG => (standard _ a).val) :=
    Units.continuous_val.comp continuous_subtype_val.fst
  have eq : {b : FiniteG | ∀ w, IntegralAt w b} =
      ⋂ i : Index, ⋂ j : Index, (fun b : FiniteG => (standard _ b).val i j) ⁻¹' S := by
    ext b
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_preimage,S,IntegralAt,local_integer]
    exact ⟨fun h i j w => h w i j,fun h w i j => h i j w⟩
  rw [eq]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    op.preimage (cs.matrix_elem i j)

theorem integral_open : IsOpen (integralLevel : Set FiniteG) :=
  open_forward.inter (open_forward.preimage continuous_inv)

theorem integral_refinement (L : Subgroup FiniteG) (lc : IsCompact (L : Set FiniteG))
    (lo : IsOpen (L : Set FiniteG)) :
    IsCompact (↑(L ⊓ integralLevel) : Set FiniteG) ∧
      IsOpen (↑(L ⊓ integralLevel) : Set FiniteG) :=
  ⟨lc.inter_right (integralLevel.isClosed_of_isOpen integral_open),lo.inter integral_open⟩
end
end Foundations.NumberTheory.AbelianSurfaces.ATG

