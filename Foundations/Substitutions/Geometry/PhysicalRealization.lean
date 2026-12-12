import Foundations.Substitutions.Geometry.PhysicalGoodContinuity
import Foundations.Substitutions.Geometry.SolenoidSource
import Foundations.Substitutions.Geometry.FlowRealization

/-! # The physical realization of a solenoid presentation

For a self-replicating tiling with a presentation, dense `γ(Q)` and generic degree one:

* the compact model carries a physical tiling at each good point, exactly flow equivariant;
* it depends continuously on the point (on the good set), hence measurably;
* so a solenoid presentation `R` yields a `Realization` of the companion-solenoid spectral source
  in the physical tiling space, with the target flow translating at rate `c`, where
  `R.real (t • D.vector) = (0, c * t)`.

The matrix, word order, direction and rate are parameters; nothing is specific to one family. -/
namespace Foundations.Substitutions.Geometry
open Foundations.FiniteAdelicCarrier.Executable Foundations.WordSubstitution Filter Topology
open MeasureTheory Foundations.Spectral Foundations.Spectral.CompanionSolenoid
open Foundations.Substitutions.Geometry.PhysicalWordRealization

section physicalFlow

variable {A : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
  (σ : Substitution A) (length : A → ℝ)

theorem translate_zero' (C : Configuration σ length) : translate 0 C = C :=
  Configuration.ext rfl (funext fun i => by simp [PhysicalWordRealization.translate])

theorem translate_add' (s t : ℝ) (C : Configuration σ length) :
    translate (s + t) C = translate s (translate t C) :=
  Configuration.ext rfl (funext fun i => by simp only [PhysicalWordRealization.translate]; ring)

theorem translate_continuous' (t : ℝ) : Continuous (translate (σ := σ) (length := length) t) := by
  apply continuous_induced_rng.2
  have hc : Continuous (fun C : Configuration σ length => (C.label, C.endpoint)) :=
    continuous_induced_dom
  have hl := continuous_fst.comp hc
  have he := continuous_snd.comp hc
  exact hl.prodMk (continuous_pi fun i => ((continuous_apply i).comp he).add continuous_const)

theorem physicalTranslate_continuous' (t : ℝ) :
    Continuous (physicalTranslate (σ := σ) (length := length) t) := by
  apply continuous_quot_map _ (translate_continuous' σ length t)
  intro C D h
  change tileSet (translate t C) = tileSet (translate t D)
  rw [tileSet_translate, tileSet_translate]
  exact congrArg _ h

/-- The physical translation flow, run at rate `c`. -/
noncomputable def physicalFlow (c : ℝ) : RealFlow (PhysicalTiling σ length) where
  act t := physicalTranslate (c * t)
  zero_act x := by
    induction x using Quotient.inductionOn with
    | h C => exact congrArg (Quotient.mk _) (by rw [mul_zero]; exact translate_zero' σ length C)
  add_act s t x := by
    induction x using Quotient.inductionOn with
    | h C => exact congrArg (Quotient.mk _) (by rw [mul_add]; exact translate_add' σ length _ _ C)

theorem physicalFlow_measurable (c t : ℝ) : Measurable ((physicalFlow σ length c).act t) :=
  (physicalTranslate_continuous' σ length (c * t)).measurable

end physicalFlow

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B] [DecidableEq B] [Fintype E]
  [DecidableEq E] [AddCommGroup Q] (S : SelfReplicatingTiling T B E Q)

namespace SelfReplicatingTiling
section model
variable [Countable Q] [MeasurableSpace T] [BorelSpace T] [ProperSpace T]
  [TopologicalSpace B] [DiscreteTopology B]
  {S} (P : S.Presentation) (hdeg : ∀ y ∈ S.Off, S.degree y = 1)
  (d₀ : PhysicalTiling P.subst S.w)

open Classical in
/-- The physical tiling at a point of the compact model (a junk default off the good set). -/
noncomputable def modelTiling (ω : S.CompactModel) : PhysicalTiling P.subst S.w :=
  if h : ∃ y, (QuotientAddGroup.mk y : S.CompactModel) = ω ∧ S.Good y then
    S.goodTiling P hdeg h.choose_spec.2
  else d₀

theorem ambientTileSet_eq_of_mk_eq {y y' : T × ℝ}
    (h : (QuotientAddGroup.mk y' : S.CompactModel) = QuotientAddGroup.mk y) :
    S.ambientTileSet y' = S.ambientTileSet y := by
  obtain ⟨q, hq⟩ := QuotientAddGroup.eq.1 h
  have hy : y = y' + S.g q := by rw [hq]; abel
  rw [hy, S.ambientTileSet_add_lattice]

theorem modelTiling_mk {y : T × ℝ} (hy : S.Good y) :
    S.modelTiling P hdeg d₀ (QuotientAddGroup.mk y) = S.goodTiling P hdeg hy := by
  have h : ∃ y', (QuotientAddGroup.mk y' : S.CompactModel) = QuotientAddGroup.mk y ∧ S.Good y' :=
    ⟨y, rfl, hy⟩
  rw [modelTiling, dif_pos h]
  exact S.goodTiling_eq_of_tileSet P hdeg _ _ (S.ambientTileSet_eq_of_mk_eq h.choose_spec.1)

theorem continuousOn_modelTiling :
    ContinuousOn (S.modelTiling P hdeg d₀) {ω | S.GoodModel ω} := by
  rw [continuousOn_iff_continuous_restrict]
  have hopen : IsOpenMap (({ω | S.GoodModel ω} : Set S.CompactModel).restrictPreimage
      (QuotientAddGroup.mk : T × ℝ → S.CompactModel)) :=
    (QuotientAddGroup.isOpenMap_coe).restrictPreimage _
  have hsurj : Function.Surjective (({ω | S.GoodModel ω} : Set S.CompactModel).restrictPreimage
      (QuotientAddGroup.mk : T × ℝ → S.CompactModel)) := by
    rintro ⟨ω, hω⟩
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective ω
    exact ⟨⟨y, hω⟩, rfl⟩
  have hqm := hopen.isQuotientMap (continuous_quotient_mk'.restrictPreimage) hsurj
  rw [hqm.continuous_iff]
  have : (({ω | S.GoodModel ω} : Set S.CompactModel).domRestrict (S.modelTiling P hdeg d₀)) ∘
      (({ω | S.GoodModel ω} : Set S.CompactModel).restrictPreimage
        (QuotientAddGroup.mk : T × ℝ → S.CompactModel)) =
      fun y : {y : T × ℝ // S.Good y} => S.goodTiling P hdeg y.2 := by
    funext y
    exact S.modelTiling_mk P hdeg d₀ y.2
  rw [this]
  exact S.continuous_goodTiling P hdeg

/-- **Exact flow equivariance on the compact model.** -/
theorem modelTiling_flow (τ : ℝ) {ω : S.CompactModel} (hω : S.GoodModel ω) :
    S.modelTiling P hdeg d₀ (S.modelFlow.act τ ω) =
      physicalTranslate τ (S.modelTiling P hdeg d₀ ω) := by
  induction ω using QuotientAddGroup.induction_on with
  | H y =>
    have hy : S.Good y := hω
    have hy' : S.Good ((0, τ) + y) := (S.good_add_time y τ).2 hy
    rw [S.modelFlow_mk, S.modelTiling_mk P hdeg d₀ hy', S.modelTiling_mk P hdeg d₀ hy]
    exact S.goodTiling_flow P hdeg τ hy hy'

end model

namespace SolenoidPresentation
open Foundations.Spectral.BetaPrimary

variable {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {Pr : Fin m → ℕ} [∀ i, Fact (Pr i).Prime]
  [Countable Q] [MeasurableSpace T] [BorelSpace T] [ProperSpace T]
  [TopologicalSpace B] [DiscreteTopology B]
  {S} (R : S.SolenoidPresentation A Pr)

/-- A measurable full-measure set of solenoid points with good image. -/
noncomputable def goodSet : Set (Solenoid A) :=
  (toMeasurable (haar A) {x | ¬ S.GoodModel (R.ρ x)})ᶜ

theorem measurableSet_goodSet : MeasurableSet R.goodSet :=
  (measurableSet_toMeasurable _ _).compl

theorem goodSet_subset : R.goodSet ⊆ {x | S.GoodModel (R.ρ x)} := by
  intro x hx
  by_contra h
  exact hx (subset_toMeasurable _ _ h)

theorem ae_mem_goodSet (hae : ∀ᵐ x ∂haar A, S.GoodModel (R.ρ x)) :
    ∀ᵐ x ∂haar A, x ∈ R.goodSet := by
  rw [ae_iff] at hae ⊢
  have : {x | ¬ x ∈ R.goodSet} = toMeasurable (haar A) {x | ¬ S.GoodModel (R.ρ x)} := by
    ext x; simp [goodSet]
  rw [this, measure_toMeasurable]; exact hae

theorem exists_physicalTiling (P : S.Presentation) (hdeg : ∀ y ∈ S.Off, S.degree y = 1)
    (hae : ∀ᵐ x ∂haar A, S.GoodModel (R.ρ x)) : Nonempty (PhysicalTiling P.subst S.w) := by
  obtain ⟨x, hx⟩ := hae.exists
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (R.ρ x)
  have hgy : S.Good y := by rw [← goodModel_mk, hy]; exact hx
  exact ⟨S.goodTiling P hdeg hgy⟩

variable (P : S.Presentation) (hdeg : ∀ y ∈ S.Off, S.degree y = 1)
  (d₀ : PhysicalTiling P.subst S.w)

/-- The solenoid-level physical tiling (junk default off the good set). -/
noncomputable def realize : Solenoid A → PhysicalTiling P.subst S.w := by
  classical
  exact R.goodSet.piecewise (fun x => S.modelTiling P hdeg d₀ (R.ρ x)) (fun _ => d₀)

theorem realize_of_mem {x : Solenoid A} (hx : x ∈ R.goodSet) :
    R.realize P hdeg d₀ x = S.modelTiling P hdeg d₀ (R.ρ x) := by
  classical
  unfold realize
  exact Set.piecewise_eq_of_mem _ _ _ hx

theorem measurable_realize : Measurable (R.realize P hdeg d₀) := by
  classical
  have hf : ContinuousOn (fun x => S.modelTiling P hdeg d₀ (R.ρ x)) R.goodSet :=
    ((S.continuousOn_modelTiling P hdeg d₀).comp R.ρ_continuous.continuousOn
      (fun x hx => R.goodSet_subset hx))
  unfold realize
  exact ContinuousOn.measurable_piecewise hf continuousOn_const R.measurableSet_goodSet

/-- **The physical realization of the companion solenoid.**  Given a solenoid presentation, a
presentation of the word order, an eigendirection and a rate `c` with
`R.real (t • D.vector) = (0, c t)`, almost every solenoid point maps to its physical tiling and the
solenoid translation becomes physical translation at rate `c`, almost everywhere. -/
noncomputable def physicalRealization (D : Direction A) (c : ℝ)
    (hdir : ∀ t : ℝ, R.real (t • D.vector) = (0, c * t))
    (hae : ∀ᵐ x ∂haar A, S.GoodModel (R.ρ x)) :
    Realization (spectralSource A D) (physicalFlow P.subst S.w c) where
  realize := R.realize P hdeg d₀
  measurable := R.measurable_realize P hdeg d₀
  flow_measurable := physicalFlow_measurable _ _ c
  translation t := by
    have h1 := R.ae_mem_goodSet hae
    have h2 : ∀ᵐ x ∂haar A, shift A D t x ∈ R.goodSet :=
      (shift_measurePreserving A D t).quasiMeasurePreserving.ae h1
    filter_upwards [h1, h2] with x hx hx'
    change R.realize P hdeg d₀ (shift A D t x) =
      physicalTranslate (c * t) (R.realize P hdeg d₀ x)
    rw [R.realize_of_mem P hdeg d₀ hx', R.realize_of_mem P hdeg d₀ hx, R.ρ_shift D c hdir,
      S.modelTiling_flow P hdeg d₀ (c * t) (show S.GoodModel (R.ρ x) from R.goodSet_subset hx)]

/-- **The physical realization from multiplicity one alone.**  With a presentation of the word
order, dense `γ(Q)` and generic covering degree one, every solenoid presentation, eigendirection
and compatible rate gives a measurable, almost-everywhere equivariant realization of the solenoid
in the physical tiling space. -/
noncomputable def physicalRealizationOfGenericOne (P : S.Presentation)
    (hdense : Dense (Set.range S.γ)) (hgen : S.genericDegree = 1)
    (D : Direction A) (c : ℝ) (hdir : ∀ t : ℝ, R.real (t • D.vector) = (0, c * t)) :
    Realization (spectralSource A D) (physicalFlow P.subst S.w c) :=
  have hdeg : ∀ y ∈ S.Off, S.degree y = 1 := S.degree_one_off_of_generic hgen
  have hex := S.exists_haar_data
  haveI : hex.choose.IsAddHaarMeasure := hex.choose_spec.choose
  have hae : ∀ᵐ x ∂haar A, S.GoodModel (R.ρ x) :=
    R.ae_good hex.choose hdeg (S.overlap_null_of_generic_one P hdense hgen hex.choose)
  R.physicalRealization P hdeg (Classical.choice (R.exists_physicalTiling P hdeg hae)) D c hdir hae

end SolenoidPresentation
end SelfReplicatingTiling

end Foundations.Substitutions.Geometry

#print axioms Foundations.Substitutions.Geometry.SelfReplicatingTiling.SolenoidPresentation.physicalRealizationOfGenericOne
