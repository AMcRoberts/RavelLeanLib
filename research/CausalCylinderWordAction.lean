import research.CausalCylinderForwardCone

namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.Words
open YangMills Filter Topology
open scoped Classical InnerProductSpace
open Foundations.Substitutions.YangMills.Spectral
  (Motion slide slide_add coordinates testMove test_mul test_one test_formula)
noncomputable section

abbrev Word (L : FieldLabels) := List (L.carrier × TestFunction)

structure Labels (L : FieldLabels) where
  op : Motion → L.carrier ≃ₗ[ℂ] L.carrier
  one : ∀ l, op 1 l = l
  mul : ∀ g h l, op (g*h) l = op g (op h l)

variable {L : FieldLabels} {H : HilbertSpace}

def changeWord (A : Labels L) (g : Motion) (w : Word L) : Word L :=
  w.map (fun z => (A.op g z.1,testMove g z.2))

theorem unchanged (A : Labels L) (w : Word L) : changeWord A 1 w = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (A.op 1 a.1,testMove 1 a.2) :: changeWord A 1 w = _
    rw [A.one,test_one,ih]

theorem compose (A : Labels L) (g h : Motion) (w : Word L) :
    changeWord A (g*h) w = changeWord A g (changeWord A h w) := by
  simp only [changeWord,List.map_map,Function.comp_def,A.mul,test_mul]

structure Orbit (T : TranslationAction H) (A : Labels L) where
  vector : Word L → H.carrier
  dense : DenseRange (Finsupp.linearCombination ℂ vector)
  gram : ∀ g a b, ⟪vector (changeWord A g a),vector (changeWord A g b)⟫_ℂ =
    ⟪vector a,vector b⟫_ℂ
  cont : ∀ w, Continuous fun g => vector (changeWord A g w)
  translate : ∀ a w, vector (changeWord A (slide a) w) = T.operator a (vector w)

namespace Orbit
variable {T : TranslationAction H} {A : Labels L} (O : Orbit T A)

def moved (g : Motion) (w : Word L) := O.vector (changeWord A g w)

theorem combination (g : Motion) (f : Word L →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ (O.moved g) f‖ =
      ‖Finsupp.linearCombination ℂ O.vector f‖ := by
  have eq : ⟪Finsupp.linearCombination ℂ (O.moved g) f,
      Finsupp.linearCombination ℂ (O.moved g) f⟫_ℂ =
      ⟪Finsupp.linearCombination ℂ O.vector f,Finsupp.linearCombination ℂ O.vector f⟫_ℂ := by
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,
      inner_smul_left,inner_smul_right,moved,O.gram]
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at eq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective
    ((Complex.ofReal_pow _ _).trans (eq.trans (Complex.ofReal_pow _ _).symm)))

def state (g : Motion) : H.Operator :=
  (Finsupp.linearCombination ℂ (O.moved g)).extendOfNorm (Finsupp.linearCombination ℂ O.vector)

theorem on_word (g : Motion) (w : Word L) : O.state g (O.vector w) = O.vector (changeWord A g w) := by
  have bound (f : Word L →₀ ℂ) : ‖Finsupp.linearCombination ℂ (O.moved g) f‖ ≤
      1 * ‖Finsupp.linearCombination ℂ O.vector f‖ := by rw [combination,one_mul]
  have eq := LinearMap.extendOfNorm_eq O.dense ⟨1,bound⟩ (Finsupp.single w 1)
  simp only [Finsupp.linearCombination_single,one_smul] at eq
  exact eq

theorem word_ext (U V : H.Operator) (h : ∀ w, U (O.vector w) = V (O.vector w)) : U = V := by
  apply ContinuousLinearMap.ext
  intro x
  refine O.dense.induction_on (p := fun y => U y = V y) x
    (isClosed_eq U.continuous V.continuous) ?_
  intro f
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,h]

theorem norm (g : Motion) (x : H.carrier) : ‖O.state g x‖ = ‖x‖ := by
  refine O.dense.induction_on (p := fun y => ‖O.state g y‖ = ‖y‖) x
    (isClosed_eq (O.state g).continuous.norm continuous_norm) ?_
  intro f
  rw [← O.combination g f]
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,on_word,moved]

private theorem slice {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (op : Y → X → X) (c : Continuous (fun z : X × Y => op z.2 z.1)) (x : X) :
    Continuous fun y => op y x :=
  c.comp (continuous_const.prodMk continuous_id')

theorem strong (x : H.carrier) : Continuous fun g => O.state g x := by
  have c : Continuous (fun z : H.carrier × Motion => O.state z.2 z.1) := by
    apply continuous_prod_of_dense_continuous_lipschitzWith _ 1 O.dense
    · rintro _ ⟨f,rfl⟩
      simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,on_word]
      exact continuous_finsetSum _ (fun i _ => continuous_const.smul (O.cont i))
    intro g
    let V : H.carrier →ₗᵢ[ℂ] H.carrier :=
      { toLinearMap := (O.state g).toLinearMap, norm_map' := O.norm g }
    exact V.isometry.lipschitz
  exact slice (fun g => ⇑(O.state g)) c x

def action : PoincareAction H L where
  Symmetry := Motion
  onStates := O.state
  onLabels := A.op
  onTests := testMove
  pureTranslation := slide
  identity := O.word_ext _ _ (fun w => by rw [on_word,unchanged]; rfl)
  composition g h := O.word_ext _ _ (fun w => by
    rw [ContinuousLinearMap.comp_apply,on_word,on_word,on_word,compose])
  unitary := O.norm
  stronglyContinuous := O.strong
  coordinates := coordinates
  identityCoordinates := ⟨rfl,rfl⟩
  productCoordinates _ _ := ⟨rfl,rfl⟩
  translationCoordinates _ := ⟨rfl,rfl⟩
  pullback := test_formula
  translationZero := rfl
  translationAdd := slide_add

theorem compatible (a : Spacetime) :
    O.action.onStates (O.action.pureTranslation a) = T.operator a :=
  O.word_ext (O.state (slide a)) _ (fun w => (O.on_word _ w).trans (O.translate a w))

end Orbit
#print axioms Orbit.action
#print axioms Orbit.compatible

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.Words

