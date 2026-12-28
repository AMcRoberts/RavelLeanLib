import research.CausalCylinderWordTomography
import Mathlib.Topology.UniformSpace.UniformApproximation

namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.Source
open MeasureTheory Filter Topology YangMills Words
open Foundations.Substitutions.YangMills.Spectral (Motion testMove slide test_formula)
open scoped Classical InnerProductSpace
noncomputable section

variable {H : HilbertSpace} {T : TranslationAction H}
    {P : Probe T} {L : FieldLabels} {A : Labels L}

/-- Ordered scalar readings. The only Hilbert data used for the calibration
are the fixed empty word and the single trace family of the native probe. -/
structure Scalar (P : Probe T) (A : Labels L) where
  trace : L.carrier
  fixed : ∀ g, A.op g trace = trace
  J : L.carrier →ₛₗ[starRingEnd ℂ] L.carrier
  commute : ∀ g a, J (A.op g a) = A.op g (J a)
  value : Word L → ℂ
  capacity : Saturated P trace (fun w u => value (reverseWord J w ++ u))
  invariant : ∀ g w, value (changeWord A g w) = value w
  element : Word L → Word L → L.carrier →ₗ[ℂ] TestFunction →ₗ[ℂ] ℂ
  atSlot : ∀ u w a f, value (u ++ (a,f)::w) = element u w a f
  testing : ∀ w a, Continuous fun z : TestFunction × TestFunction =>
    value (reverseWord J ((a,z.1)::w) ++ (a,z.2)::w)

namespace Scalar
variable (K : Scalar P A)
def vec (w : Word L) := K.capacity.state w

theorem vacuum : K.vec [] = P.vacuum := K.capacity.on_sample none
theorem single (f : TestFunction) : K.vec [(K.trace,f)] = P.single f :=
  K.capacity.on_sample (some f)
theorem pair (w u : Word L) :
    ⟪K.vec w,K.vec u⟫_ℂ = K.value (reverseWord K.J w ++ u) := K.capacity.pair w u

theorem reverse_move (g : Motion) (w : Word L) :
    reverseWord K.J (changeWord A g w) = changeWord A g (reverseWord K.J w) := by
  have conj (f : TestFunction) : testMove g (conjugateTest f) = conjugateTest (testMove g f) := by
    ext z
    change testMove g (conjugateTest f) z = star (testMove g f z)
    rw [test_formula,test_formula]
    rfl
  simp only [reverseWord,changeWord,← List.map_reverse,List.map_map,Function.comp_def,K.commute,conj]

theorem gram (g : Motion) (w u : Word L) :
    ⟪K.vec (changeWord A g w),K.vec (changeWord A g u)⟫_ℂ = ⟪K.vec w,K.vec u⟫_ℂ := by
  rw [K.pair,K.pair,K.reverse_move]
  exact (congrArg K.value (List.map_append.symm)).trans (K.invariant g _)

theorem moved_single (g : Motion) (f : TestFunction) :
    K.vec (changeWord A g [(K.trace,f)]) = P.single (testMove g f) := by
  change K.vec [(A.op g K.trace,testMove g f)] = _
  rw [K.fixed,K.single]

theorem placed (p : Spacetime) (w : Word L) :
    K.vec (changeWord A (slide p) w) = T.operator p (K.vec w) := by
  have base (i : Index) :
      K.vec (changeWord A (slide p) (tag K.trace i)) = T.operator p (sample P i) := by
    cases i with
    | none => exact K.vacuum.trans (P.stable p).symm
    | some f => exact (K.moved_single _ f).trans (P.shift f p)
  have eq : T.operator (-p) (K.vec (changeWord A (slide p) w)) = K.vec w := by
    apply recover_unique (H := H) (sample_dense P)
    intro i
    rw [← (Connected.shiftIso T p).inner_map_map]
    change ⟪T.operator p (T.operator (-p) _),T.operator p (sample P i)⟫_ℂ = _
    rw [← ContinuousLinearMap.comp_apply,T.add,add_neg_cancel,T.identity,
      ContinuousLinearMap.id_apply,← base,K.gram]
    exact congrArg (fun z => ⟪K.vec w,z⟫_ℂ) (K.capacity.on_sample i)
  have hit := congrArg (T.operator p) eq
  rw [← ContinuousLinearMap.comp_apply,T.add,add_neg_cancel,T.identity] at hit
  exact hit

theorem dense : DenseRange (Finsupp.linearCombination ℂ K.vec) :=
  P.word_density K.vec K.vacuum K.trace K.single


def moved (g : Motion) (i : Index) := K.vec (changeWord A g (tag K.trace i))

theorem distance (w : Word L) (g : Motion) (z : Index →₀ ℂ) :
    dist (K.vec (changeWord A g w)) (Finsupp.linearCombination ℂ (K.moved g) z) =
      dist (K.vec w) (Finsupp.linearCombination ℂ (sample P) z) := by
  have base : sample P = fun i => K.vec (tag K.trace i) :=
    funext fun i => (K.capacity.on_sample i).symm
  rw [base,dist_eq_norm,dist_eq_norm]
  have e : ⟪K.vec (changeWord A g w) - Finsupp.linearCombination ℂ (K.moved g) z,
      K.vec (changeWord A g w) - Finsupp.linearCombination ℂ (K.moved g) z⟫_ℂ =
      ⟪K.vec w - Finsupp.linearCombination ℂ (fun i => K.vec (tag K.trace i)) z,
      K.vec w - Finsupp.linearCombination ℂ (fun i => K.vec (tag K.trace i)) z⟫_ℂ := by
    simp only [inner_sub_left,inner_sub_right,Finsupp.linearCombination_apply,Finsupp.sum,
      inner_sum,sum_inner,inner_smul_left,inner_smul_right,moved,K.gram]
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective
    ((Complex.ofReal_pow _ _).trans (e.trans (Complex.ofReal_pow _ _).symm)))

variable (cont : ∀ f, Continuous fun g => P.single (testMove g f))
include cont in
theorem continuous (w : Word L) : Continuous fun g => K.vec (changeWord A g w) := by
  have each (i : Index) : Continuous fun g => K.moved g i := by
    cases i with
    | none => exact (show Continuous (fun _ : Motion => K.vec []) from continuous_const)
    | some f => exact (cont f).congr (fun g => (K.moved_single g f).symm)
  apply continuous_of_uniform_approx_of_continuous
  intro s hs
  obtain ⟨ε,ep,sub⟩ := Metric.uniformity_basis_dist.mem_iff.mp hs
  obtain ⟨_,⟨z,rfl⟩,close⟩ := Metric.mem_closure_iff.mp (sample_dense P (K.vec w)) ε ep
  refine ⟨fun g => Finsupp.linearCombination ℂ (K.moved g) z,?_,?_⟩
  · simp only [Finsupp.linearCombination_apply,Finsupp.sum]
    exact continuous_finsetSum _ fun i _ => continuous_const.smul (each i)
  intro g
  exact sub (show dist _ _ < ε from (K.distance w g z).trans_lt close)

def data : Moments T A where
  v := K.vec
  dense := K.dense
  J := K.J
  commute := K.commute
  value := K.value
  pair := K.pair
  invariant := K.invariant
  moving w := ((K.continuous cont w).fst'.inner (K.continuous cont w).snd').congr
    (fun _ => K.pair _ _)
  placement p w := by rw [← K.placed,K.gram,K.pair]
  element := K.element
  atSlot := K.atSlot
  testing := K.testing
end Scalar
#print axioms Scalar.data

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.Source

