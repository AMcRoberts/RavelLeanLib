import Foundations.Substitutions.WilsonTick.RavelCubeClosure

/-! # Covariant lattice Hodge identity for the Wilson curvature -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
noncomputable section

variable {g : GaugeGroup} {l : ℕ+}
abbrev ColorField (g : GaugeGroup) (l : ℕ+) := Site l → WilsonColor g

def faceField (U : Configuration g l) (i j : Axis) : ColorField g l :=
  fun x => (gaugeCore g).curvature (plaquette U x i j)

theorem faceField_flip (U : Configuration g l) (i j : Axis) :
    faceField U j i = -faceField U i j := by
  funext x
  have e : plaquette U x j i = (plaquette U x i j)⁻¹ := by unfold plaquette; group
  simp only [faceField,Pi.neg_apply,e]
  exact (gaugeCore g).curvature_inv _

theorem faceField_self (U : Configuration g l) (i : Axis) : faceField U i i = 0 := by
  funext x
  have e : plaquette U x i i = 1 := by unfold plaquette; group
  simp only [faceField,Pi.zero_apply,e]
  exact (gaugeCore g).curvature_unit

def covForward (U : Configuration g l) (i : Axis) : ColorField g l →ₗ[ℝ] ColorField g l where
  toFun F x := (gaugeCore g).adjoint (U (x,i)) (F (x + Pi.single i 1)) - F x
  map_add' F G := by funext x; simp; abel
  map_smul' c F := by funext x; simp [smul_sub]

def covBack (U : Configuration g l) (i : Axis) : ColorField g l →ₗ[ℝ] ColorField g l where
  toFun F x := F x - (gaugeCore g).adjoint (U (x - Pi.single i 1,i))⁻¹ (F (x - Pi.single i 1))
  map_add' F G := by funext x; simp; abel
  map_smul' c F := by funext x; simp [smul_sub]

private theorem ordered_pairs_sum {E : Type} [AddCommMonoid E] (F : Axis → Axis → E)
    (hd : ∀ i, F i i = 0) :
    (∑ d : Directions, (F d.val.1 d.val.2 + F d.val.2 d.val.1)) =
      ∑ i, ∑ j, F i j := by
  have step (f : Axis × Axis → E) :
      (∑ d : Directions, f d.val) = ∑ p : Axis × Axis, if p.1 < p.2 then f p else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (by simp) f).symm
  rw [Finset.sum_add_distrib,step (fun p => F p.1 p.2),step (fun p => F p.2 p.1),
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|h|h
  · simp [h,not_lt_of_gt h]
  · subst j; simp [hd]
  · simp [h,not_lt_of_gt h]

private theorem face_sum (U : Configuration g l) (x : Site l) (i : Axis) (d : Directions) :
    ∑ y : Site l, orientedFace (x,i) (y,d) U =
      (if d.val.1 = i then covBack U d.val.2 (faceField U d.val.1 d.val.2) x else 0) +
      (if d.val.2 = i then covBack U d.val.1 (faceField U d.val.2 d.val.1) x else 0) := by
  have e (a : Axis) (y : Site l) : y + Pi.single a 1 = x ↔ y = x - Pi.single a 1 :=
    eq_sub_iff_add_eq.symm
  simp only [orientedFace,Finset.sum_add_distrib,Finset.sum_sub_distrib,Prod.mk.injEq,e]
  rw [faceField_flip U d.val.1 d.val.2, map_neg]
  by_cases h₁ : d.val.1 = i <;> by_cases h₂ : d.val.2 = i <;>
    simp [h₁,h₂,faceField,backColor,faceColor,covBack]

theorem curvatureDivergence_eq (U : Configuration g l) (x : Site l) (i : Axis) :
    curvatureDivergence (x,i) U = ∑ j, covBack U j (faceField U i j) x := by
  let f (a b : Axis) := if a=i then covBack U b (faceField U a b) x else 0
  have hd (a) : f a a = 0 := by simp [f,faceField_self]
  have eq : curvatureDivergence (x,i) U = ∑ p : Site l × Directions, orientedFace (x,i) p U := by
    refine Finset.sum_subset (Finset.subset_univ _) fun p hp hn => ?_
    have h : (x,i) ∉ tracePlaquetteLinks p := fun h => hn (Finset.mem_filter.mpr ⟨hp,h⟩)
    simp only [tracePlaquetteLinks,Finset.mem_insert,Finset.mem_singleton,not_or] at h
    simp only [orientedFace,if_neg (Ne.symm h.1),if_neg (Ne.symm h.2.1),
      if_neg (Ne.symm h.2.2.1),if_neg (Ne.symm h.2.2.2),add_zero,sub_zero]
  rw [eq,Fintype.sum_prod_type,Finset.sum_comm]
  simp_rw [face_sum]
  refine (ordered_pairs_sum f hd).trans ?_
  rw [Finset.sum_comm]
  simp [f]


/-- The signed covariant curl, with all orientations permitted. -/
def colorCurl (U : Configuration g l) (i j k : Axis) : ColorField g l :=
  covForward U i (faceField U j k) - covForward U j (faceField U i k) +
    covForward U k (faceField U i j)

theorem colorCurl_ordered (U : Configuration g l) (x : Site l) (i j k : Axis)
    (hij : i < j) (hjk : j < k) :
    colorCurl U i j k x = cubeCurl x i j k hij hjk U := rfl

def colorLaplace (U : Configuration g l) (F : ColorField g l) : ColorField g l :=
  ∑ k, covBack U k (covForward U k F)

def transportCommutator (U : Configuration g l) (k i : Axis) (F : ColorField g l) :
    ColorField g l :=
  covBack U k (covForward U i F) - covForward U i (covBack U k F)

def divergenceField (U : Configuration g l) (i : Axis) : ColorField g l :=
  fun x => curvatureDivergence (x,i) U

theorem divergenceField_eq (U : Configuration g l) (i : Axis) :
    divergenceField U i = ∑ k, covBack U k (faceField U i k) := by
  funext x
  rw [Finset.sum_apply]
  exact curvatureDivergence_eq U x i

/-- The covariant Laplacian of each actual face equals a difference of
Wilson forces plus the cube curl and the two ordered transport corrections. -/
theorem curvature_hodge (U : Configuration g l) (i j : Axis) :
    colorLaplace U (faceField U i j) =
      covForward U j (divergenceField U i) - covForward U i (divergenceField U j) +
        ∑ k, (covBack U k (colorCurl U i j k) +
          transportCommutator U k j (faceField U i k) -
          transportCommutator U k i (faceField U j k)) := by
  rw [divergenceField_eq,divergenceField_eq,map_sum,map_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [colorCurl,map_add,map_sub,transportCommutator,transportCommutator]
  abel

/-- The noncommutation of a backward and a forward step is a single
plaquette rotation sandwiched between the two open links. -/
theorem transportCommutator_eq (U : Configuration g l) (k i : Axis) (F : ColorField g l)
    (x : Site l) :
    let y := x - Pi.single k 1
    let G := gaugeCore g
    let v := G.adjoint (U (y,i)) (F (y+Pi.single i 1))
    transportCommutator U k i F x =
      G.adjoint (U (y,k))⁻¹ (G.adjoint (plaquette U y k i) v - v) := by
  let y := x - Pi.single k 1
  let G := gaugeCore g
  have shift : x + Pi.single i 1 - Pi.single k 1 = y + Pi.single i 1 := by unfold y; abel
  have hol : U (x,i) * (U (y+Pi.single i 1,k))⁻¹ =
      (U (y,k))⁻¹ * (plaquette U y k i * U (y,i)) := by
    unfold plaquette
    rw [show y + Pi.single k 1 = x by unfold y; abel]
    group
  have act (z : G.Color) : G.adjoint (U (x,i)) (G.adjoint (U (y+Pi.single i 1,k))⁻¹ z) =
      G.adjoint (U (y,k))⁻¹ (G.adjoint (plaquette U y k i) (G.adjoint (U (y,i)) z)) := by
    have comp (a b : g.image) (v : G.Color) :
        G.adjoint a (G.adjoint b v) = G.adjoint (a*b) v := (G.adjoint_mul a b v).symm
    calc
      _ = G.adjoint (U (x,i) * (U (y+Pi.single i 1,k))⁻¹) z :=
        comp (U (x,i)) (U (y+Pi.single i 1,k))⁻¹ z
      _ = G.adjoint ((U (y,k))⁻¹ * (plaquette U y k i * U (y,i))) z :=
        congrArg (fun a : g.image => G.adjoint a z) hol
      _ = _ := (comp (U (y,k))⁻¹ (plaquette U y k i * U (y,i)) z).symm.trans
        (congrArg (G.adjoint (U (y,k))⁻¹) (comp (plaquette U y k i) (U (y,i)) z).symm)
  dsimp only [transportCommutator,covForward,covBack,LinearMap.coe_mk,AddHom.coe_mk,Pi.sub_apply]
  rw [shift]
  simp only [map_sub]
  rw [act]
  unfold y
  abel

open scoped Matrix.Norms.Frobenius

theorem adjoint_error_bound (G : YM.Gauge) (u : G.El) (v : G.Color) :
    ‖G.adjoint u v - v‖ ≤ 2 * G.colorScale * G.chord u * ‖v‖ := by
  let A := G.mat u
  let X := G.colorMat v
  have hp := G.colorScale_pos
  have e : G.colorMat (G.adjoint u v - v) = (A-1)*X*star A + X*(star A - 1) := by
    rw [map_sub,G.mat_adjoint]
    unfold YM.Gauge.conjugate
    dsimp only [X,A]
    noncomm_ring
  apply le_of_mul_le_mul_left _ hp
  rw [← G.colorMat_norm,e]
  have eq : ‖(A-1)*X*star A‖ = ‖(A-1)*X‖ :=
    YM.Gauge.frob_mul_eq _ _ (by rw [star_star]; exact G.mat_star_mul u)
  have back : ‖star A - 1‖ = ‖A-1‖ := by rw [← star_one (R := G.Mat),← star_sub,norm_star,star_one]
  have ha : ‖A-1‖ = G.chord u * G.colorScale :=
    (div_mul_cancel₀ _ hp.ne').symm
  refine (norm_add_le _ _).trans ?_
  rw [eq]
  apply (add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _)).trans_eq
  rw [back,ha,show ‖X‖ = G.colorScale * ‖v‖ from G.colorMat_norm v]
  ring

theorem transportCommutator_bound (U : Configuration g l) (k i : Axis) (F : ColorField g l)
    (x : Site l) :
    let y := x - Pi.single k 1
    let G := gaugeCore g
    ‖transportCommutator U k i F x‖ ≤
      2 * G.colorScale * G.chord (plaquette U y k i) * ‖F (y + Pi.single i 1)‖ := by
  let G := gaugeCore g
  dsimp only
  rw [transportCommutator_eq, G.norm_adjoint]
  exact (adjoint_error_bound _ _ _).trans_eq (congrArg (_ * ·)
    (G.norm_adjoint (U (x - Pi.single k 1,i)) (F (x - Pi.single k 1 + Pi.single i 1))))

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.curvatureDivergence_eq

#print axioms Foundations.Substitutions.WilsonTick.curvature_hodge
#print axioms Foundations.Substitutions.WilsonTick.transportCommutator_bound
