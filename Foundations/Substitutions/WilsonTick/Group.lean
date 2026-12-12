import PublicWilson

/-! The exponential of the Lie algebra of a gauge group, and moving the links of a Wilson lattice. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Set _root_.YangMills
open scoped Matrix.Norms.Frobenius

abbrev Mat (g : GaugeGroup) := Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ

/-- A link variable as a matrix. -/
def mat {g : GaugeGroup} (u : g.image) : Mat g := u.1.1

theorem mat_injective {g : GaugeGroup} : Function.Injective (mat (g := g)) := fun _ _ h => Subtype.ext (Subtype.ext h)

@[simp] theorem mat_mul {g : GaugeGroup} (u v : g.image) : mat (u*v) = mat u * mat v := rfl

@[simp] theorem mat_one {g : GaugeGroup} : mat (1 : g.image) = 1 := rfl

theorem mat_inv {g : GaugeGroup} (u : g.image) : mat u⁻¹ = star (mat u) := rfl

theorem mat_mul_inv {g : GaugeGroup} (u : g.image) : mat u * mat u⁻¹ = 1 := by rw [← mat_mul,mul_inv_cancel,mat_one]

theorem mat_inv_mul {g : GaugeGroup} (u : g.image) : mat u⁻¹ * mat u = 1 := by rw [← mat_mul,inv_mul_cancel,mat_one]

theorem exp_mem {g : GaugeGroup} (X : g.lieAlgebra) : ∃ u : g.image, mat u = NormedSpace.exp (X : Mat g) := by
  obtain ⟨u,h⟩ := (g.generates X.1).mp X.2 1
  exact ⟨u,by rw [one_smul] at h; exact h⟩

/-- The exponential of the Lie algebra. -/
noncomputable def move {g : GaugeGroup} (X : g.lieAlgebra) : g.image := (exp_mem X).choose

theorem mat_move {g : GaugeGroup} (X : g.lieAlgebra) : mat (move X) = NormedSpace.exp (X : Mat g) := (exp_mem X).choose_spec

theorem move_neg {g : GaugeGroup} (X : g.lieAlgebra) : move (-X) = (move X)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one]
  apply mat_injective
  have c : Commute (-(X : Mat g)) (X : Mat g) := (Commute.refl (X : Mat g)).neg_left
  rw [mat_mul,mat_move,mat_move,mat_one,Submodule.coe_neg,← Matrix.exp_add_of_commute _ _ c,neg_add_cancel,NormedSpace.exp_zero]

theorem mat_inducing {g : GaugeGroup} : Topology.IsInducing (mat (g := g)) :=
  Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal

theorem mat_continuous {g : GaugeGroup} : Continuous (mat (g := g)) := mat_inducing.continuous

theorem move_continuous {g : GaugeGroup} : Continuous (move (g := g)) := by
  rw [mat_inducing.continuous_iff]
  have e : mat ∘ move (g := g) = fun X : g.lieAlgebra => NormedSpace.exp (X : Mat g) := funext mat_move
  rw [e]
  exact NormedSpace.exp_continuous.comp continuous_subtype_val

/-- A frame change acts on the Lie algebra. -/
theorem frame_mem {g : GaugeGroup} (u : g.image) (X : g.lieAlgebra) : mat u * X * mat u⁻¹ ∈ g.lieAlgebra := by
  rw [g.generates]
  intro t
  refine ⟨u * move (t • X) * u⁻¹,?_⟩
  change mat (u * move (t • X) * u⁻¹) = _
  have inv : (mat u)⁻¹ = mat u⁻¹ := Matrix.inv_eq_right_inv (mat_mul_inv u)
  have unit : IsUnit (mat u) := ⟨⟨mat u,mat u⁻¹,mat_mul_inv u,mat_inv_mul u⟩,rfl⟩
  have e : t • (mat u * (X : Mat g) * mat u⁻¹) = mat u * (t • (X : Mat g)) * (mat u)⁻¹ := by
    rw [inv,Matrix.mul_smul,Matrix.smul_mul]
  rw [e,Matrix.exp_conj _ _ unit,mat_mul,mat_mul,mat_move,inv]
  rfl

def frame {g : GaugeGroup} (u : g.image) : g.lieAlgebra →ₗ[ℝ] g.lieAlgebra where
  toFun X := ⟨mat u * X * mat u⁻¹,frame_mem u X⟩
  map_add' X Y := Subtype.ext (by simp [Matrix.mul_add,Matrix.add_mul])
  map_smul' c X := Subtype.ext (by simp)

@[simp] theorem frame_val {g : GaugeGroup} (u : g.image) (X : g.lieAlgebra) : (frame u X : Mat g) = mat u * X * mat u⁻¹ := rfl

theorem frame_mul {g : GaugeGroup} (u v : g.image) (X : g.lieAlgebra) : frame (u*v) X = frame u (frame v X) :=
  Subtype.ext (by simp [mul_inv_rev,Matrix.mul_assoc])

theorem frame_inv {g : GaugeGroup} (u : g.image) (X : g.lieAlgebra) : frame u (frame u⁻¹ X) = X := by
  rw [← frame_mul,mul_inv_cancel]
  exact Subtype.ext (by simp)

theorem move_frame {g : GaugeGroup} (u : g.image) (X : g.lieAlgebra) : move (frame u X) = u * move X * u⁻¹ := by
  apply mat_injective
  have inv : (mat u)⁻¹ = mat u⁻¹ := Matrix.inv_eq_right_inv (mat_mul_inv u)
  have unit : IsUnit (mat u) := ⟨⟨mat u,mat u⁻¹,mat_mul_inv u,mat_inv_mul u⟩,rfl⟩
  rw [mat_move,mat_mul,mat_mul,mat_move,frame_val,← inv,Matrix.exp_conj _ _ unit]

/-- The inner product of two momenta: the real part of the trace of `X* Y`. -/
noncomputable def pair {g : GaugeGroup} : LinearMap.BilinForm ℝ g.lieAlgebra :=
  LinearMap.mk₂ ℝ (fun X Y => (Matrix.trace (star (X : Mat g) * (Y : Mat g))).re)
    (fun X Y Z => by simp [Matrix.add_mul]) (fun c X Y => by simp)
    (fun X Y Z => by simp [Matrix.mul_add]) (fun c X Y => by simp)

theorem pair_apply {g : GaugeGroup} (X Y : g.lieAlgebra) : pair X Y = (Matrix.trace (star (X : Mat g) * (Y : Mat g))).re := rfl

theorem pair_self {g : GaugeGroup} (X : g.lieAlgebra) : pair X X = ∑ a, ∑ b, ‖(X : Mat g) b a‖^2 := by
  rw [pair_apply,Matrix.trace,Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply,Matrix.mul_apply,Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.star_apply,Complex.star_def,Complex.conj_mul']
  norm_cast

theorem pair_zero {g : GaugeGroup} {X : g.lieAlgebra} (h : pair X X = 0) : X = 0 := by
  rw [pair_self] at h
  apply Subtype.ext
  ext b a
  have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg ‖(X : Mat g) b a‖).mp h a (Finset.mem_univ a)
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg ‖(X : Mat g) b a‖).mp h₁ b (Finset.mem_univ b)
  simpa using h₂

theorem pair_nondegenerate {g : GaugeGroup} : (pair (g := g)).Nondegenerate := by
  refine ⟨fun X h => pair_zero (h X),fun X h => pair_zero (h X)⟩

theorem pair_frame {g : GaugeGroup} (u : g.image) (X Y : g.lieAlgebra) : pair (frame u X) (frame u Y) = pair X Y := by
  rw [pair_apply,pair_apply,frame_val,frame_val]
  congr 1
  have s : star (mat u * (X : Mat g) * mat u⁻¹) = mat u * star (X : Mat g) * mat u⁻¹ := by
    rw [star_mul,star_mul,← mat_inv,inv_inv,← mat_inv,Matrix.mul_assoc]
  rw [s]
  have e : mat u * star (X : Mat g) * mat u⁻¹ * (mat u * (Y : Mat g) * mat u⁻¹) = mat u * (star (X : Mat g) * (Y : Mat g)) * mat u⁻¹ := by
    calc _ = mat u * star (X : Mat g) * (mat u⁻¹ * mat u) * (Y : Mat g) * mat u⁻¹ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [mat_inv_mul]; simp only [Matrix.mul_assoc,Matrix.mul_one]
  rw [e,Matrix.trace_mul_cycle,mat_inv_mul,Matrix.one_mul]

/-- The path `exp (t X)` starts in direction `X`. -/
theorem move_deriv {g : GaugeGroup} (X : g.lieAlgebra) : HasDerivAt (fun t : ℝ => mat (move (t • X))) (X : Mat g) 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (X : Mat g) (0:ℝ)
  simp only [zero_smul,NormedSpace.exp_zero,one_mul] at h
  have e : (fun t : ℝ => mat (move (t • X))) = fun t : ℝ => NormedSpace.exp (t • (X : Mat g)) := funext fun t => mat_move _
  rw [e]
  exact h

end Foundations.Substitutions.WilsonTick
