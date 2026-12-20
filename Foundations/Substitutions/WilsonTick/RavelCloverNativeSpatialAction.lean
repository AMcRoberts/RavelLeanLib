import Foundations.Substitutions.WilsonTick.RavelCloverNativeRepoint

/-! # Spatial action on the closed span of recorded Wilson words

A normalized vector is available for every word, even at zero slack.
The construction uses the exact translated joint Gram matrix and extends
by density after taking the quotient by all null linear combinations.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested nested_mesh nested_volume)
open Bands.Wordwise
open scoped InnerProductSpace
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

namespace Repoint

theorem unit_mem (ν : History.Law) (i : ℕ) :
    MemLp (fun x => (History.unitRead (slot i+1) x : ℂ)) 2 (ν : Measure History.Cube) := by
  let c : Continuous (fun x : History.Cube => (History.unitRead (slot i+1) x : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((continuous_subtype_val.comp (continuous_apply _)).div_const _)
  let h : MemLp (fun x => (History.unitRead (slot i+1) x : ℂ)) 2 (ν : Measure History.Cube) :=
    c.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact h

def unit (ν : History.Law) (i : ℕ) : Space ν := (unit_mem ν i).toLp _

theorem unit_ae (ν : History.Law) (i : ℕ) :
    ⇑(unit ν i) =ᵐ[(ν : Measure History.Cube)] fun x => (History.unitRead (slot i+1) x : ℂ) :=
  (unit_mem ν i).coeFn_toLp

theorem unit_gram (ν : History.Law) (i j : ℕ) :
    ⟪unit ν i,unit ν j⟫_ℂ = (kernel ν i j : ℂ) := by
  rw [L2.inner_def,kernel,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [unit_ae ν i,unit_ae ν j] with x a b
  rw [a,b,RCLike.inner_apply]
  simp [mul_comm]

def hull (ν : History.Law) : Submodule ℂ (Space ν) :=
  (LinearMap.range (Finsupp.linearCombination ℂ (unit ν))).topologicalClosure

instance (ν : History.Law) : CompleteSpace (hull ν) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

def gen (ν : History.Law) (i : ℕ) : hull ν :=
  ⟨unit ν i,Submodule.le_topologicalClosure _ (show unit ν i ∈
    LinearMap.range (Finsupp.linearCombination ℂ (unit ν)) from
      ⟨Finsupp.single i 1,by simp [Finsupp.linearCombination_single]⟩)⟩

theorem dense (ν : History.Law) :
    Dense (LinearMap.range (Finsupp.linearCombination ℂ (gen ν)) : Set (hull ν)) := by
  let R := LinearMap.range (Finsupp.linearCombination ℂ (unit ν))
  have sub : (R : Set (Space ν)) ⊆ (hull ν : Set (Space ν)) := R.le_topologicalClosure
  have d := (denseRange_inclusion_iff sub).mpr (show (hull ν : Set (Space ν)) ⊆
    closure (R : Set (Space ν)) from subset_rfl)
  refine Dense.mono ?_ d
  rintro _ ⟨⟨y,x,hx⟩,rfl⟩
  refine ⟨x,Subtype.ext ?_⟩
  change (hull ν).subtype (Finsupp.linearCombination ℂ (gen ν) x) = y
  rw [← LinearMap.comp_apply,← Finsupp.linearCombination_linear_comp]
  exact hx

theorem gen_ext (ν : History.Law) (U V : hull ν →ₗᵢ[ℂ] hull ν)
    (eq : ∀ i, U (gen ν i) = V (gen ν i)) (x : hull ν) : U x = V x := by
  have h : DenseRange (Finsupp.linearCombination ℂ (gen ν)) := dense ν
  refine h.induction_on (p := fun z => U z = V z) x (isClosed_eq U.continuous V.continuous) ?_
  intro a
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,eq]

variable {Γ : Type} [AddGroup Γ] (D : Charts g slope Γ) (T : History.Family g slope)
  {S : Row g slope m o hm F} {W : Recut.Tables}
  {row base : ℕ → History.Law} {rows : Bands.Rows}
  (C : Record (orbit D T) W S row base rows)

/-- A right action, matching the order of origin changes in the original
configuration. No commutation of arbitrary group elements is needed. -/
theorem spatial_action (hs : 0 < slope) :
    ∃ U : Γ → (hull C.law ≃ₗᵢ[ℂ] hull C.law),
      (∀ a i, U a (gen C.law i) = gen C.law (rebase D a i)) ∧
      (∀ x, U 0 x = x) ∧ ∀ a b x, U b (U a x) = U (a+b) x := by
  have move (a : Γ) : ∃ U : hull C.law →ₗᵢ[ℂ] hull C.law,
      ∀ i, U (gen C.law i) = gen C.law (rebase D a i) := by
    apply from_gram (gen C.law) (fun i => gen C.law (rebase D a i)) (dense C.law)
    intro i j
    change ⟪unit C.law (rebase D a i),unit C.law (rebase D a j)⟫_ℂ =
      ⟪unit C.law i,unit C.law j⟫_ℂ
    rw [unit_gram,unit_gram,kernel_invariant D T C hs]
  choose V rule using move
  have zero (x) : V 0 x = x := by
    apply gen_ext C.law (V 0) (LinearIsometry.id)
    intro i
    rw [rule,rebase_zero]
    rfl
  have add (a b : Γ) (x) : V b (V a x) = V (a+b) x := by
    apply gen_ext C.law ((V b).comp (V a)) (V (a+b))
    intro i
    change V b (V a (gen C.law i)) = _
    rw [rule,rule,rebase_add,rule]
  let U := fun a : Γ => LinearIsometryEquiv.ofSurjective (V a)
    (fun x => ⟨V (-a) x,by rw [add,neg_add_cancel,zero]⟩)
  exact ⟨U,rule,zero,add⟩

/-- Every original spatial grid displacement supplies a full integer orbit. -/
def integerCharts (b : Origin g slope) : Charts g slope ℤ where
  index := (Denumerable.eqv (ℤ × ℕ)).symm
  frame z := ⟨fun N p => z • b.site N p,fun N p => by
    rw [Pi.smul_apply,b.spatial,smul_zero]⟩
  add a c N p := add_smul a c (b.site N p)

theorem original (b : Origin g slope) (i : ℕ) :
    orbit (integerCharts b) T ((integerCharts b).index.symm (0,i)) = T i := by
  unfold orbit
  rw [Equiv.apply_symm_apply]
  simp [shift,integerCharts]

end Repoint
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly

#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Repoint.spatial_action

