/- Ravel Project, various models
Borel inverse and invariant measures for the common-matrix translation. -/
import Foundations.Substitutions.AdelicSadic.Factor
namespace PisotSpec.AdelicSadic.SadicGeomContext
open Matrix Subst Filter Topology MeasureTheory TopologicalSpace
noncomputable section
attribute [local instance] discrete_residue
variable {d : ℕ} [NeZero d] {F : Family d} (ctx : SadicGeomContext d F)
local notation "G" => ctx.GroupSpace
variable (σ : ℕ → F.ι) (hd : 2 ≤ d) (j : Fin d)
local notation "X" => ShiftSpace F σ

theorem move_haar (t : ℤ) : MeasurePreserving (ctx.orbit j t) ctx.haar ctx.haar :=
  measurePreserving_add_right ctx.haar _

theorem inverse_exists (hv : ctx.v = F.ell) :
    ∃ g : (G) → (X), Measurable g ∧
      ∀ᵐ y ∂ctx.haar, ctx.codingMap σ hd j (g y) = y ∧
        ∀ w, ctx.codingMap σ hd j w = y → g y = w := by
  classical
  let f := ctx.codingMap σ hd j
  let S := {y : G | ∀ t : ℤ, ctx.clear σ (ctx.orbit j t y)}
  have clearM : MeasurableSet {y : G | ctx.clear σ y} := by
    unfold clear
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun k => ?_
    by_cases e : i = k
    · simp [e]
    · have r : {y | y ∈ ctx.domain σ i → y ∈ ctx.domain σ k → i = k} =
          (ctx.domain σ i ∩ ctx.domain σ k)ᶜ := by ext; simp [e]
      rw [r]
      exact ((ctx.domain_compact σ i).measurableSet.inter (ctx.domain_compact σ k).measurableSet).compl
  have ms : MeasurableSet S := by
    simp only [S,Set.ofPred_forall]
    exact MeasurableSet.iInter fun t => clearM.preimage (ctx.move_haar j t).measurable
  choose u hu using ctx.coding_onto σ hd j
  let g := fun y => if y ∈ S then u y else u 0
  have inv (y) (hy : y ∈ S) : f (g y) = y := by rw [show g y = u y from if_pos hy]; exact hu y
  have back (y) (hy : y ∈ S) (w) (e : f w = y) : g y = w := by
    have a : ctx.reads σ j (f (g y)) (g y).val := ctx.coding_reads σ hd j _
    have b : ctx.reads σ j (f w) w.val := ctx.coding_reads σ hd j w
    rw [inv y hy] at a
    rw [e] at b
    exact Subtype.ext (funext fun t => hy t _ _ (a t) (b t))
  refine ⟨g,measurable_of_isClosed fun K hK => ?_,(ctx.orbit_clear hd hv σ j).mono
    fun y h => ⟨inv y h,back y h⟩⟩
  have eq : g ⁻¹' K = (S ∩ f '' K) ∪ (Sᶜ ∩ (fun _ : G => u 0) ⁻¹' K) := by
    ext y
    by_cases h : y ∈ S
    · constructor
      · intro t; exact Or.inl ⟨h,g y,t,inv y h⟩
      · rintro (⟨_,w,hw,e⟩|⟨n,_⟩)
        · exact show g y ∈ K by rwa [back y h w e]
        · exact (n h).elim
    · simp [g,h]
  rw [eq]
  exact (ms.inter (hK.isCompact.image (ctx.coding_cont σ hd j)).measurableSet).union
    (ms.compl.inter (hK.measurableSet.preimage measurable_const))

theorem unique_rotation (μ : Measure (G)) [IsProbabilityMeasure μ]
    (h : Measure.map (ctx.orbit j 1) μ = μ) : μ = ctx.haar := by
  have all (t : ℤ) : Measure.map (ctx.orbit j t) μ = μ := by
    induction t using Int.induction_on with
    | zero => rw [show ctx.orbit j 0 = id by funext x; simp [orbit], Measure.map_id]
    | succ n ih =>
      rw [show ctx.orbit j ((n:ℤ)+1) = ctx.orbit j n ∘ ctx.orbit j 1 from
        funext fun x => (ctx.orbit_add j 1 n x).symm,
        ← Measure.map_map (ctx.move_haar j n).measurable (ctx.move_haar j 1).measurable,h,ih]
    | pred n ih =>
      rw [← h,Measure.map_map (ctx.move_haar _ _).measurable (ctx.move_haar _ _).measurable,
        show ctx.orbit j (-(n:ℤ)-1) ∘ ctx.orbit j 1 = ctx.orbit j (-(n:ℤ)) by
          funext x; rw [Function.comp_apply,ctx.orbit_add,sub_add_cancel],ih]
      exact h.symm
  have inv : μ.IsAddLeftInvariant := by
    constructor
    intro g
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    rw [integral_map (by fun_prop) (by fun_prop)]
    let I (z : G) := ∫ x, f (z+x) ∂μ
    have cont : Continuous I := by
      have t := continuous_parametric_integral_of_continuous (μ := μ)
        (f := fun z x => f (z+x)) (by unfold Function.uncurry; fun_prop) isCompact_univ
      simpa using t
    have eq : I = fun _ => ∫ x, f x ∂μ := by
      apply (ctx.dense_translation j).equalizer cont continuous_const
      funext n
      have e := congrArg (fun ν => ∫ x, f x ∂ν) (all n)
      change (∫ x, f x ∂Measure.map (ctx.orbit j n) μ) = _ at e
      rw [integral_map (ctx.move_haar j n).measurable.aemeasurable (by fun_prop)] at e
      simpa only [I,Function.comp_apply,orbit,add_comm] using e
    exact congrFun eq g
  have t : μ = μ Set.univ • ctx.haar := Measure.addHaarMeasure_unique μ ctx.groupWhole
  simpa using t
end
end PisotSpec.AdelicSadic.SadicGeomContext
