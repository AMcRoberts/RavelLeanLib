import research.CausalCylinderWordAction

namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.Words
open YangMills Filter Topology
open scoped Classical InnerProductSpace
open Foundations.Substitutions.YangMills.Spectral
  (Motion slide slide_add coordinates testMove test_mul test_one test_formula)
noncomputable section


variable {L : FieldLabels} {H : HilbertSpace}
  {T : TranslationAction H} {A : Labels L}

structure Readings (O : Orbit T A) where
  adj : L.carrier →ₛₗ[starRingEnd ℂ] L.carrier
  prepend : Word L → L.carrier →ₗ[ℂ] TestFunction →ₗ[ℂ] H.carrier
  exact_read : ∀ w a f, prepend w a f = O.vector ((a,f)::w)
  cont : ∀ w a, Continuous (prepend w a)
  reverse : ∀ w u a f,
    ⟪O.vector ((a,f)::w),O.vector u⟫_ℂ =
    ⟪O.vector w,O.vector ((adj a,conjugateTest f)::u)⟫_ℂ

namespace Orbit
variable (O : Orbit T A)

def sum := Finsupp.linearCombination ℂ O.vector
def domain := LinearMap.range O.sum

def node (w : Word L) : O.domain :=
  ⟨O.vector w,Finsupp.single w 1, by rw [sum,Finsupp.linearCombination_single,one_smul]⟩

def pick : O.domain →ₗ[ℂ] (Word L →₀ ℂ) :=
  (O.sum.rangeRestrict.exists_rightInverse_of_surjective O.sum.range_rangeRestrict).choose

theorem recover (x : O.domain) : O.sum (O.pick x) = x.val :=
  congrArg Subtype.val (DFunLike.congr_fun
    (O.sum.rangeRestrict.exists_rightInverse_of_surjective O.sum.range_rangeRestrict).choose_spec x)

theorem expand (x : O.domain) :
    ∑ i ∈ (O.pick x).support, (O.pick x) i • O.node i = x := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  simp only [Submodule.coe_smul_of_tower,node]
  exact O.recover x

theorem separate (x y : H.carrier) (same : ∀ w, ⟪x,O.vector w⟫_ℂ = ⟪y,O.vector w⟫_ℂ) :
    x = y := by
  apply ext_inner_right ℂ
  intro z
  refine O.dense.induction_on (p := fun u => ⟪x,u⟫_ℂ = ⟪y,u⟫_ℂ) z
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
  intro f
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,inner_sum,inner_smul_right,same]

def act (a : L.carrier) (f : TestFunction) : Module.End ℂ O.domain :=
  (Finsupp.linearCombination ℂ (fun w => O.node ((a,f)::w))).comp O.pick

theorem act_sum (a : L.carrier) (f : TestFunction) (x : O.domain) :
    (O.act a f x).val = ∑ i ∈ (O.pick x).support, O.pick x i • O.vector ((a,f)::i) := by
  simp only [act,LinearMap.comp_apply,Finsupp.linearCombination_apply,Finsupp.sum,
    Submodule.coe_sum,Submodule.coe_smul_of_tower,node]
end Orbit

namespace Readings
variable {O : Orbit T A} (M : Readings O)
include M

theorem adjoint_at (a : L.carrier) (f : TestFunction) (x : O.domain) (w : Word L) :
    ⟪(O.act a f x).val,O.vector w⟫_ℂ =
    ⟪x.val,O.vector ((M.adj a,conjugateTest f)::w)⟫_ℂ := by
  rw [O.act_sum,← O.recover x]
  simp only [Orbit.sum,Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_smul_left,
    M.reverse]

theorem letter (a : L.carrier) (f : TestFunction) (w : Word L) :
    O.act a f (O.node w) = O.node ((a,f)::w) := by
  apply Subtype.ext
  apply O.separate
  intro u
  rw [M.adjoint_at]
  exact (M.reverse w u a f).symm

theorem adjoint_all (a : L.carrier) (f : TestFunction) (x y : O.domain) :
    ⟪(O.act a f x).val,y.val⟫_ℂ =
    ⟪x.val,(O.act (M.adj a) (conjugateTest f) y).val⟫_ℂ := by
  rw [O.act_sum (M.adj a),← O.recover y]
  simp only [Orbit.sum,Finsupp.linearCombination_apply,Finsupp.sum,inner_sum,inner_smul_right,
    M.adjoint_at]


theorem act_value (a : L.carrier) (f : TestFunction) (x : O.domain) :
    (O.act a f x).val = ∑ i ∈ (O.pick x).support, O.pick x i • M.prepend i a f := by
  simp only [O.act_sum,M.exact_read]

omit M in
def field (N : Readings O) : L.carrier →ₗ[ℂ] TestFunction →ₗ[ℂ] Module.End ℂ O.domain where
  toFun a :=
    { toFun := O.act a
      map_add' := by
        intro f g
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change (O.act a (f+g) x).val = (O.act a f x).val + (O.act a g x).val
        simp only [N.act_value,map_add,smul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro c f
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change (O.act a (c • f) x).val = c • (O.act a f x).val
        simp only [N.act_value,map_smul,Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _ }
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (O.act (a+b) f x).val = (O.act a f x).val + (O.act b f x).val
    simp only [N.act_value,map_add,LinearMap.add_apply,smul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c a
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (O.act (c • a) f x).val = c • (O.act a f x).val
    simp only [N.act_value,map_smul,LinearMap.smul_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

def system : FieldSystem H L where
  domain := O.domain
  vacuum := O.node []
  field := M.field

theorem vector_value (w : Word L) : M.system.vector w = O.node w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [FieldSystem.vector,ih]
    exact M.letter _ _ _

theorem expectation {n : ℕ} (l : Fin n → L.carrier) (f : Fin n → TestFunction) :
    M.system.vacuumExpectation l f =
      ⟪O.vector [],O.vector (List.ofFn fun i => (l i,f i))⟫_ℂ := by
  rw [FieldSystem.vacuumExpectation,M.vector_value]
  rfl

theorem domain_axioms (unit : ‖O.vector []‖ = 1) : M.system.DomainAxioms where
  normalizedVacuum := unit
  denseDomain := O.dense
  cyclicVacuum := by
    have eq : (fun w : Word L => (M.system.vector w).val) = O.vector := by
      funext w
      rw [M.vector_value]
      rfl
    rw [eq]
    exact Finsupp.range_linearCombination ℂ (v := O.vector)
  tempered a x := by
    change ↥O.domain at x
    change Continuous (fun f => (O.act a f x).val)
    simp only [M.act_value]
    exact continuous_finsetSum _ (fun i _ => continuous_const.smul (M.cont i a))

theorem adjoint : M.system.AdjointAxiom M.adj := M.adjoint_all

theorem faithful (nonzero : ∀ a : L.carrier, a ≠ 0 →
    ∃ f w, O.vector ((a,f)::w) ≠ 0) : M.system.Faithful := by
  intro a ha
  obtain ⟨f,w,ne⟩ := nonzero a ha
  refine ⟨f,fun zero => ne ?_⟩
  have val : O.act a f (O.node w) = 0 :=
    DFunLike.congr_fun (show O.act a f = 0 from zero) (O.node w)
  rw [M.letter] at val
  exact congrArg Subtype.val val

end Readings
#print axioms Readings.domain_axioms
#print axioms Readings.adjoint
#print axioms Readings.faithful

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.Words

