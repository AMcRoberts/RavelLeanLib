import Mathlib

/-! The explicitly declared finite geometry field. Its positive quadratic
operator and unique classical response are independent of the unresolved
quantum ground-state expectation theorem. -/
namespace Foundations.Substitutions.Model

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def graphIncidence (source target : E → V) : Matrix E V ℝ :=
  fun e v => (if v=source e then 1 else 0)-(if v=target e then 1 else 0)

def geometryLaplacian (source target : E → V) (weight : E → ℝ) : Matrix V V ℝ :=
  (graphIncidence source target).transpose * Matrix.diagonal weight * graphIncidence source target

def geometryOperator (source target : E → V) (weight : E → ℝ) (μ : ℝ) : Matrix V V ℝ :=
  geometryLaplacian source target weight + Matrix.diagonal (fun _ => μ)

theorem graph_gradient_apply (source target : E → V) (field : V → ℝ) (e : E) :
    (graphIncidence source target).mulVec field e=field (source e)-field (target e) := by
  simp [graphIncidence,Matrix.mulVec,dotProduct,sub_mul,Finset.sum_sub_distrib,ite_mul]

theorem geometry_laplacian_apply (source target : E → V) (weight : E → ℝ)
    (field : V → ℝ) (v : V) :
    (geometryLaplacian source target weight).mulVec field v=
      ∑ e, weight e*(field (source e)-field (target e))*
        ((if v=source e then 1 else 0)-(if v=target e then 1 else 0)) := by
  rw [geometryLaplacian,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  have diagonal : (Matrix.diagonal weight).mulVec ((graphIncidence source target).mulVec field)=
      fun e => weight e*(field (source e)-field (target e)) := by
    funext e
    rw [Matrix.mulVec_diagonal,graph_gradient_apply]
  rw [diagonal]
  simp [Matrix.mulVec,Matrix.transpose_apply,dotProduct,graphIncidence,mul_comm,mul_left_comm]

theorem geometry_laplacian_positive (source target : E → V) (weight : E → ℝ)
    (nonnegative : ∀ e, 0≤weight e) : (geometryLaplacian source target weight).PosSemidef := by
  have diagonal : (Matrix.diagonal weight).PosSemidef := Matrix.posSemidef_diagonal_iff.mpr nonnegative
  simpa only [geometryLaplacian,Matrix.conjTranspose_eq_transpose_of_trivial] using
    diagonal.conjTranspose_mul_mul_same (graphIncidence source target)

theorem geometry_operator_positive (source target : E → V) (weight : E → ℝ)
    (nonnegative : ∀ e, 0≤weight e) (μ : ℝ) (positive : 0<μ) :
    (geometryOperator source target weight μ).PosDef := by
  have diagonal : (Matrix.diagonal (fun _ : V => μ)).PosDef := Matrix.posDef_diagonal_iff.mpr (fun _ => positive)
  exact diagonal.posSemidef_add (geometry_laplacian_positive source target weight nonnegative)

/-- The declared classical field response has one exact solution. -/
theorem geometry_response_unique (source target : E → V) (weight : E → ℝ)
    (nonnegative : ∀ e, 0≤weight e) (μ : ℝ) (positive : 0<μ)
    (coupling : ℝ) (density : V → ℝ) :
    ∃! field : V → ℝ, (geometryOperator source target weight μ).mulVec field=coupling • density := by
  have unit := (geometry_operator_positive source target weight nonnegative μ positive).isUnit
  have injective := Matrix.mulVec_injective_iff_isUnit.mpr unit
  have surjective : Function.Surjective (geometryOperator source target weight μ).mulVec :=
    (LinearMap.injective_iff_surjective (f := (geometryOperator source target weight μ).mulVecLin)).mp injective
  obtain ⟨field,equation⟩ := surjective (coupling • density)
  exact ⟨field,equation,fun other eq => injective (eq.trans equation.symm)⟩

/-- Maximum principle for the declared geometry equation. -/
theorem geometry_response_nonnegative [Nonempty V] (source target : E → V) (weight : E → ℝ)
    (nonnegative : ∀ e, 0≤weight e) (μ : ℝ) (positive : 0<μ)
    (coupling : ℝ) (couplingNonnegative : 0≤coupling) (density field : V → ℝ)
    (densityNonnegative : ∀ v, 0≤density v)
    (equation : (geometryOperator source target weight μ).mulVec field=coupling • density) :
    ∀ v, 0≤field v := by
  classical
  obtain ⟨v,_,minimum⟩ := Finset.exists_min_image Finset.univ field Finset.univ_nonempty
  have minNonnegative : 0≤field v := by
    by_contra negative
    have strict : field v<0 := lt_of_not_ge negative
    have term (e : E) : weight e*(field (source e)-field (target e))*
        ((if v=source e then 1 else 0)-(if v=target e then 1 else 0))≤0 := by
      by_cases hs : v=source e <;> by_cases ht : v=target e
      · simp only [if_pos hs,if_pos ht,sub_self,mul_zero]
        exact le_rfl
      · simp only [if_pos hs,if_neg ht,sub_zero,mul_one]
        apply mul_nonpos_of_nonneg_of_nonpos (nonnegative e)
        rw [← hs]
        exact sub_nonpos.mpr (minimum _ (Finset.mem_univ _))
      · simp only [if_neg hs,if_pos ht,zero_sub,mul_neg,mul_one]
        have bound : field (target e)≤field (source e) := by
          rw [← ht]
          exact minimum _ (Finset.mem_univ _)
        nlinarith [nonnegative e]
      · simp only [if_neg hs,if_neg ht,sub_self,mul_zero]
        exact le_rfl
    have laplace : (geometryLaplacian source target weight).mulVec field v≤0 := by
      rw [geometry_laplacian_apply]
      exact Finset.sum_nonpos (fun e _ => term e)
    have pointEquation := congrFun equation v
    simp only [geometryOperator,Matrix.add_mulVec,Matrix.diagonal_const_mulVec,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul] at pointEquation
    have rhs := mul_nonneg couplingNonnegative (densityNonnegative v)
    nlinarith
  intro w
  exact minNonnegative.trans (minimum w (Finset.mem_univ w))

/-- At a zero minimum, a nonnegative supersolution vanishes at each
positive-weight neighbor. This is the local strong maximum principle. -/
theorem geometry_zero_neighbor (source target : E → V) (weight : E → ℝ)
    (weightPositive : ∀ e, 0 < weight e) (field : V → ℝ)
    (fieldNonnegative : ∀ v, 0 ≤ field v) (v : V) (zero : field v=0)
    (supersolution : 0 ≤ (geometryLaplacian source target weight).mulVec field v)
    (edge : E) (incident : source edge=v ∨ target edge=v) :
    field (source edge)=0 ∧ field (target edge)=0 := by
  classical
  let term := fun e => weight e*(field (source e)-field (target e))*
    ((if v=source e then 1 else 0)-(if v=target e then 1 else 0))
  have nonpositive (e : E) : term e ≤ 0 := by
    dsimp [term]
    by_cases hs : v=source e <;> by_cases ht : v=target e
    · simp only [if_pos hs,if_pos ht,sub_self,mul_zero,le_refl]
    · simp only [if_pos hs,if_neg ht,sub_zero,mul_one]
      rw [← hs,zero,zero_sub]
      exact mul_nonpos_of_nonneg_of_nonpos (weightPositive e).le (neg_nonpos.mpr (fieldNonnegative _))
    · simp only [if_neg hs,if_pos ht,zero_sub,mul_neg,mul_one]
      rw [← ht,zero,sub_zero]
      exact neg_nonpos.mpr (mul_nonneg (weightPositive e).le (fieldNonnegative _))
    · simp only [if_neg hs,if_neg ht,sub_self,mul_zero,le_refl]
  have sumZero : ∑ e, term e=0 := by
    apply le_antisymm (Finset.sum_nonpos (fun e _ => nonpositive e))
    simpa only [geometry_laplacian_apply] using supersolution
  have eachZero := (Finset.sum_eq_zero_iff_of_nonpos (fun e _ => nonpositive e)).mp sumZero
  have edgeZero := eachZero edge (Finset.mem_univ edge)
  dsimp [term] at edgeZero
  rcases incident with hs | ht
  · have sourceZero : field (source edge)=0 := hs ▸ zero
    refine ⟨sourceZero,?_⟩
    by_cases loop : v=target edge
    · exact loop ▸ zero
    · simp only [if_pos hs.symm,if_neg loop,sub_zero,mul_one,sourceZero,zero_sub] at edgeZero
      exact neg_eq_zero.mp ((mul_eq_zero.mp edgeZero).resolve_left (ne_of_gt (weightPositive edge)))
  · have targetZero : field (target edge)=0 := ht ▸ zero
    refine ⟨?_,targetZero⟩
    by_cases loop : v=source edge
    · exact loop ▸ zero
    · simp only [if_neg loop,if_pos ht.symm,zero_sub,mul_neg,mul_one,targetZero,sub_zero] at edgeZero
      exact (mul_eq_zero.mp (neg_eq_zero.mp edgeZero)).resolve_left (ne_of_gt (weightPositive edge))

def GeometryAdjacent (source target : E → V) (u v : V) : Prop :=
  ∃ e, (source e=u ∧ target e=v) ∨ (target e=u ∧ source e=v)

/-- Strict response uses actual positive-weight connectivity and one positive
source. It does not require every vertex to carry a positive source. -/
theorem geometry_response_strict_positive [Nonempty V] (source target : E → V)
    (weight : E → ℝ) (weightPositive : ∀ e, 0 < weight e)
    (connected : ∀ u v, Relation.ReflTransGen (GeometryAdjacent source target) u v)
    (μ : ℝ) (massPositive : 0 < μ) (coupling : ℝ) (couplingPositive : 0 < coupling)
    (density field : V → ℝ) (densityNonnegative : ∀ v, 0 ≤ density v)
    (sourcePositive : ∃ p, 0 < density p)
    (equation : (geometryOperator source target weight μ).mulVec field=coupling • density) :
    ∀ v, 0 < field v := by
  have nonnegative := geometry_response_nonnegative source target weight
    (fun e => (weightPositive e).le) μ massPositive coupling couplingPositive.le
    density field densityNonnegative equation
  have propagate (v w : V) (adjacent : GeometryAdjacent source target v w)
      (zero : field v=0) : field w=0 := by
    have pointEquation := congrFun equation v
    simp only [geometryOperator,Matrix.add_mulVec,Matrix.diagonal_const_mulVec,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,zero,mul_zero,add_zero] at pointEquation
    have laplace : 0 ≤ (geometryLaplacian source target weight).mulVec field v := by
      rw [pointEquation]
      exact mul_nonneg couplingPositive.le (densityNonnegative v)
    obtain ⟨e,he | he⟩ := adjacent
    · have neighbors := geometry_zero_neighbor source target weight weightPositive field nonnegative
        v zero laplace e (Or.inl he.1)
      rw [← he.2]
      exact neighbors.2
    · have neighbors := geometry_zero_neighbor source target weight weightPositive field nonnegative
        v zero laplace e (Or.inr he.1)
      rw [← he.2]
      exact neighbors.1
  intro v
  by_contra notPositive
  have zero : field v=0 := le_antisymm (le_of_not_gt notPositive) (nonnegative v)
  obtain ⟨p,sourceStrict⟩ := sourcePositive
  have allZero (w : V) : field w=0 := by
    have route := connected v w
    induction route with
    | refl => exact zero
    | tail _ adjacent inductionHypothesis => exact propagate _ _ adjacent inductionHypothesis
  have fieldZero : field=0 := funext allZero
  have pointEquation := congrFun equation p
  rw [fieldZero,Matrix.mulVec_zero] at pointEquation
  change 0=coupling*density p at pointEquation
  linarith [mul_pos couplingPositive sourceStrict]

noncomputable def edgeMetricLength (source target : E → V) (weight : E → ℝ)
    (field : V → ℝ) (e : E) : ℝ :=
  (1+(field (source e)+field (target e))/2)/weight e

theorem edge_metric_positive (source target : E → V) (weight : E → ℝ)
    (weightPositive : ∀ e, 0<weight e) (field : V → ℝ) (fieldNonnegative : ∀ v, 0≤field v) (e : E) :
    0<edgeMetricLength source target weight field e := by
  unfold edgeMetricLength
  apply div_pos _ (weightPositive e)
  linarith [fieldNonnegative (source e),fieldNonnegative (target e)]

end Foundations.Substitutions.Model
