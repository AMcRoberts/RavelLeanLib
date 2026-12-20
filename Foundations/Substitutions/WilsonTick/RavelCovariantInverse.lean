import Foundations.Substitutions.WilsonTick.RavelCurvatureHodge

/-! # Inversion of the covariant lattice Laplacian on divergence sources -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
open scoped InnerProductSpace
noncomputable section

variable {g : GaugeGroup} {l : ℕ+}

abbrev ColorL2 (g : GaugeGroup) (l : ℕ+) := PiLp 2 (fun _ : Site l => WilsonColor g)
abbrev CurrentL2 (g : GaugeGroup) (l : ℕ+) := PiLp 2 (fun _ : Axis => ColorL2 g l)

def colorGradient (U : Configuration g l) : ColorL2 g l →ₗ[ℝ] CurrentL2 g l where
  toFun F := WithLp.toLp 2 (fun i => WithLp.toLp 2 (covForward U i F.ofLp))
  map_add' F G := by
    apply WithLp.ofLp_injective
    funext i
    apply WithLp.ofLp_injective
    exact map_add (covForward U i) F.ofLp G.ofLp
  map_smul' c F := by
    apply WithLp.ofLp_injective
    funext i
    apply WithLp.ofLp_injective
    exact map_smul (covForward U i) c F.ofLp

def colorDivergence (U : Configuration g l) (J : CurrentL2 g l) : ColorL2 g l :=
  WithLp.toLp 2 (∑ i, covBack U i (J i).ofLp)

theorem parallel_inner (u : g.image) (v w : WilsonColor g) :
    inner ℝ ((gaugeCore g).adjoint u v) w =
      inner ℝ v ((gaugeCore g).adjoint (u⁻¹) w) := by
  let G := gaugeCore g
  let T : G.Color →ₗᵢ[ℝ] G.Color := ⟨G.adjoint u,G.norm_adjoint u⟩
  have left : T (G.adjoint u⁻¹ w) = w := by
    let a : G.El := u
    have e := G.adjoint_mul a (a⁻¹) w
    exact e.symm.trans (by rw [mul_inv_cancel,G.adjoint_one])
  have e := T.inner_map_map v (G.adjoint (u⁻¹) w)
  rw [left] at e
  exact e

theorem covariant_sum_parts (U : Configuration g l) (i : Axis) (F G : ColorField g l) :
    ∑ x, inner ℝ (covForward U i F x) (G x) =
      -∑ x, inner ℝ (F x) (covBack U i G x) := by
  let a : Site l := Pi.single i 1
  let t (x : Site l) := inner ℝ (F x) ((gaugeCore g).adjoint (U (x-a,i))⁻¹ (G (x-a)))
  have shift : ∑ x, inner ℝ (F (x+a)) ((gaugeCore g).adjoint (U (x,i))⁻¹ (G x)) =
      ∑ x, t x := by
    have e := Equiv.sum_comp (Equiv.addRight a) t
    simpa only [t,Equiv.coe_addRight,add_sub_cancel_right] using e
  simp only [covForward,covBack,LinearMap.coe_mk,AddHom.coe_mk,inner_sub_left,inner_sub_right,
    parallel_inner,Finset.sum_sub_distrib,neg_sub]
  rw [shift]

theorem colorGradient_adjoint (U : Configuration g l) (J : CurrentL2 g l) :
    (colorGradient U).adjoint J = -colorDivergence U J := by
  apply ext_inner_left ℝ
  intro F
  rw [LinearMap.adjoint_inner_right,inner_neg_right,PiLp.inner_apply,PiLp.inner_apply]
  change ∑ i, inner ℝ (WithLp.toLp 2 (covForward U i F.ofLp) : ColorL2 g l) (J i) =
    -∑ x, inner ℝ (F x) ((∑ i, covBack U i (J i).ofLp) x)
  simp only [Finset.sum_apply,inner_sum]
  rw [Finset.sum_comm (f := fun x i => inner ℝ (F x) (covBack U i (J i).ofLp x)),← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => covariant_sum_parts U i F.ofLp (J i).ofLp

theorem colorLaplace_factor (U : Configuration g l) (F : ColorL2 g l) :
    (colorGradient U).adjoint (colorGradient U F) =
      -(WithLp.toLp 2 (colorLaplace U F.ofLp) : ColorL2 g l) := by
  rw [colorGradient_adjoint]
  rfl

theorem colorLaplace_kernel (U : Configuration g l) (F : ColorL2 g l) :
    colorLaplace U F.ofLp = 0 ↔ ∀ i, covForward U i F.ofLp = 0 := by
  have eq : (colorGradient U).adjoint (colorGradient U F) = 0 ↔ colorGradient U F = 0 := by
    change F ∈ LinearMap.ker ((colorGradient U).adjoint.comp (colorGradient U)) ↔
      F ∈ LinearMap.ker (colorGradient U)
    rw [LinearMap.ker_adjoint_comp_self]
  rw [colorLaplace_factor,neg_eq_zero] at eq
  constructor
  · intro h i
    have hz := eq.mp (by rw [h]; rfl)
    exact congrArg (fun J : CurrentL2 g l => (J i).ofLp) hz
  · intro h
    have hz : colorGradient U F = 0 := by
      apply WithLp.ofLp_injective
      funext i
      apply WithLp.ofLp_injective
      exact h i
    exact congrArg (fun X : ColorL2 g l => X.ofLp) (eq.mpr hz)

/-- Every divergence source admits a solution, even on configurations
with parallel sections. The gradient bound is independent of the period. -/
theorem solve_color_divergence (U : Configuration g l) (J : CurrentL2 g l) :
    ∃ F : ColorL2 g l, colorLaplace U F.ofLp = (colorDivergence U J).ofLp ∧
      ‖colorGradient U F‖ ≤ ‖J‖ := by
  let D := colorGradient U
  have mem : D.adjoint J ∈ LinearMap.range (D.adjoint.comp D) := by
    rw [LinearMap.range_adjoint_comp_self]
    exact ⟨J,rfl⟩
  obtain ⟨F,hF⟩ := mem
  change D.adjoint (D F) = D.adjoint J at hF
  refine ⟨F,?_,?_⟩
  · unfold D at hF
    rw [colorLaplace_factor,colorGradient_adjoint,neg_inj] at hF
    exact congrArg (fun X : ColorL2 g l => X.ofLp) hF
  · have h : ‖D F‖^2 = inner ℝ (D F) J := by
      rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right, hF,
        LinearMap.adjoint_inner_right]
    have b := h.trans_le (real_inner_le_norm (D F) J)
    change ‖D F‖ ≤ ‖J‖
    nlinarith [norm_nonneg J]


/-- Positive covariant Laplacian on the Hilbert space of site colors. -/
def positiveLaplace (U : Configuration g l) : Module.End ℝ (ColorL2 g l) :=
  (colorGradient U).adjoint.comp (colorGradient U)

theorem positiveLaplace_range (U : Configuration g l) :
    (positiveLaplace U).range = (colorGradient U).kerᗮ := by
  rw [positiveLaplace, LinearMap.range_adjoint_comp_self, LinearMap.orthogonal_ker]

theorem positiveLaplace_ker (U : Configuration g l) :
    (positiveLaplace U).ker = (colorGradient U).ker :=
  LinearMap.ker_adjoint_comp_self _

private theorem green_solution (U : Configuration g l) (Y : ColorL2 g l) :
    ∃ X : ColorL2 g l, X ∈ (colorGradient U).kerᗮ ∧
      positiveLaplace U X = (colorGradient U).kerᗮ.starProjection Y := by
  let S := (colorGradient U).ker
  have mem : Sᗮ.starProjection Y ∈ (positiveLaplace U).range := by
    rw [positiveLaplace_range]
    exact Sᗮ.starProjection_apply_mem _
  obtain ⟨X,hX⟩ := mem
  refine ⟨Sᗮ.starProjection X, Sᗮ.starProjection_apply_mem _,?_⟩
  have e : S.starProjection X ∈ (positiveLaplace U).ker := by
    rw [positiveLaplace_ker]
    exact S.starProjection_apply_mem _
  rw [Submodule.starProjection_orthogonal_val,map_sub,LinearMap.mem_ker.mp e,sub_zero]
  exact hX

private theorem green_unique (U : Configuration g l) {X Y : ColorL2 g l}
    (hx : X ∈ (colorGradient U).kerᗮ) (hy : Y ∈ (colorGradient U).kerᗮ)
    (he : positiveLaplace U X = positiveLaplace U Y) : X = Y := by
  have hm : X-Y ∈ (colorGradient U).ker := by
    rw [← positiveLaplace_ker,LinearMap.mem_ker,map_sub,he,sub_self]
  have ho := (colorGradient U).kerᗮ.sub_mem hx hy
  have h := (Submodule.mem_orthogonal _ _).mp ho (X-Y) hm
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h)

/-- Green operator with the parallel component set to zero. -/
def colorGreen (U : Configuration g l) : Module.End ℝ (ColorL2 g l) where
  toFun Y := (green_solution U Y).choose
  map_add' X Y := by
    refine green_unique U (green_solution U _).choose_spec.1
      ((colorGradient U).kerᗮ.add_mem (green_solution U X).choose_spec.1
        (green_solution U Y).choose_spec.1) ?_
    rw [(green_solution U _).choose_spec.2,map_add,map_add,
      (green_solution U X).choose_spec.2,(green_solution U Y).choose_spec.2]
  map_smul' c Y := by
    refine green_unique U (green_solution U _).choose_spec.1
      ((colorGradient U).kerᗮ.smul_mem c (green_solution U Y).choose_spec.1) ?_
    rw [(green_solution U _).choose_spec.2,map_smul,map_smul,(green_solution U Y).choose_spec.2]
    rfl

/-- Exact energy of the Green solution, also on singular configurations. -/
theorem colorGreen_energy (U : Configuration g l) (Y : ColorL2 g l) :
    ‖colorGradient U (colorGreen U Y)‖^2 = inner ℝ (colorGreen U Y) Y := by
  let S := (colorGradient U).ker
  have h : positiveLaplace U (colorGreen U Y) = Sᗮ.starProjection Y :=
    (green_solution U Y).choose_spec.2
  have m : colorGreen U Y ∈ Sᗮ := (green_solution U Y).choose_spec.1
  have z := (Submodule.mem_orthogonal _ _).mp m _ (S.starProjection_apply_mem Y)
  rw [← real_inner_self_eq_norm_sq,← LinearMap.adjoint_inner_right]
  change inner ℝ (colorGreen U Y) (positiveLaplace U (colorGreen U Y)) = _
  rw [h,Submodule.starProjection_orthogonal_val,inner_sub_right,
    real_inner_comm (S.starProjection Y) (colorGreen U Y),z,sub_zero]

theorem colorGreen_left (U : Configuration g l) (X : ColorL2 g l) :
    colorGreen U (positiveLaplace U X) = X - (colorGradient U).ker.starProjection X := by
  let S := (colorGradient U).ker
  have mem : positiveLaplace U X ∈ Sᗮ := by
    rw [show Sᗮ = (positiveLaplace U).range from (positiveLaplace_range U).symm]
    exact ⟨X,rfl⟩
  refine green_unique U (green_solution U _).choose_spec.1
    (S.sub_starProjection_mem_orthogonal X) ?_
  have h : S.starProjection X ∈ (positiveLaplace U).ker := by
    rw [positiveLaplace_ker]
    exact S.starProjection_apply_mem _
  exact (green_solution U _).choose_spec.2.trans
    ((Submodule.starProjection_eq_self_iff.mpr mem).trans
      (by rw [map_sub,LinearMap.mem_ker.mp h,sub_zero]))

theorem colorGreen_current (U : Configuration g l) (J : CurrentL2 g l) :
    ‖colorGradient U (colorGreen U (colorDivergence U J))‖ ≤ ‖J‖ := by
  obtain ⟨X,hx,hb⟩ := solve_color_divergence U J
  have e : positiveLaplace U X = -colorDivergence U J := by
    unfold positiveLaplace
    rw [LinearMap.comp_apply,colorLaplace_factor,hx]
  have h := colorGreen_left U X
  rw [e,map_neg] at h
  have d := congrArg (colorGradient U) h
  have p := (colorGradient U).ker.starProjection_apply_mem X
  rw [map_neg,map_sub,LinearMap.mem_ker.mp p,sub_zero] at d
  rw [← d,norm_neg] at hb
  exact hb

def curlCurrent (U : Configuration g l) (i j : Axis) : CurrentL2 g l :=
  WithLp.toLp 2 fun k => WithLp.toLp 2 (colorCurl U i j k)

def forceSource (U : Configuration g l) (i j : Axis) : ColorL2 g l :=
  WithLp.toLp 2 (covForward U j (divergenceField U i) - covForward U i (divergenceField U j))

def commutatorSource (U : Configuration g l) (i j : Axis) : ColorL2 g l :=
  WithLp.toLp 2 (∑ k, (transportCommutator U k j (faceField U i k) -
    transportCommutator U k i (faceField U j k)))

theorem green_curvature (U : Configuration g l) (i j : Axis) :
    let F : ColorL2 g l := WithLp.toLp 2 (faceField U i j)
    F = (colorGradient U).ker.starProjection F -
      (colorGreen U (forceSource U i j) +
       colorGreen U (colorDivergence U (curlCurrent U i j)) +
       colorGreen U (commutatorSource U i j)) := by
  let F : ColorL2 g l := WithLp.toLp 2 (faceField U i j)
  have hodge : positiveLaplace U F =
      -(forceSource U i j + colorDivergence U (curlCurrent U i j) + commutatorSource U i j) := by
    rw [positiveLaplace,LinearMap.comp_apply,colorLaplace_factor]
    congr 1
    apply WithLp.ofLp_injective
    change colorLaplace U (faceField U i j) =
      covForward U j (divergenceField U i) - covForward U i (divergenceField U j) +
      (∑ k, covBack U k (colorCurl U i j k)) +
      ∑ k, (transportCommutator U k j (faceField U i k) - transportCommutator U k i (faceField U j k))
    rw [curvature_hodge,add_assoc,← Finset.sum_add_distrib]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => ?_)
    abel
  have eq := colorGreen_left U F
  rw [hodge,map_neg,map_add,map_add] at eq
  exact (sub_eq_iff_eq_add.mp eq.symm).trans (by abel)

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.solve_color_divergence

#print axioms Foundations.Substitutions.WilsonTick.colorGreen_current
#print axioms Foundations.Substitutions.WilsonTick.green_curvature
