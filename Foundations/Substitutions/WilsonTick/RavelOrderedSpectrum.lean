import Foundations.Substitutions.WilsonTick.RavelOrderedContact

/-! # Distinguishing the ordered-product law from the centered local trace -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Topology BoundedContinuousFunction
noncomputable section
variable {g : GaugeGroup} {l L : ℕ+} {m : ℕ} {s : ℝ}
  (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

def orderedCovariance (μ : Measure (Configuration g l)) (x : Site l) :=
  ∫ U, fluctuation μ (plaqEnergy 0 baseFace) U *
    fluctuation μ (plaqEnergy x baseFace) U ∂μ

private theorem price_away {x : Site l} (hx : siteTime x ≠ 0) (v : g.image) (U : Configuration g l) :
    plaqEnergy x baseFace (editLink (0,0) v U) = plaqEnergy x baseFace U := by
  have ne : x ≠ 0 := by rintro rfl; simp [siteTime] at hx
  have nw : x + Pi.single (1:Axis) 1 ≠ 0 := by
    intro h
    have a := siteTime_add_space x (show (1:Axis) ≠ timeAxis by decide)
    rw [h] at a
    exact hx (a.symm.trans (by simp [siteTime]))
  apply plaqEnergy_congr
  change plaquette (editLink (0,0) v U) x 0 1 = plaquette U x 0 1
  simp [plaquette,editLink,ne,nw]

theorem ordered_pair_formula {μ : Measure (Configuration g l)} [IsProbabilityMeasure μ]
    (hl : 2 ≤ l.val) (law : LocalEditLaw μ (0,0))
    (S : ContactSplit (gaugeCore g)) {x : Site l} (hx : siteTime x ≠ 0) :
    orderedCovariance μ x =
      ∫ U, fluctuation μ (orbitPrice S 0 baseFace) U *
        fluctuation μ (plaqEnergy x baseFace) U ∂μ := by
  apply local_centered_pair S _ _ hl law ((plaqEnergy_continuous _ _).sub continuous_const)
  intro u U
  simp only [Pi.sub_apply,baseFace,spatialFace] -- explicit first edge
  exact congrArg (fun z => z - ∫ V, plaqEnergy x baseFace V ∂μ) (price_away hx u U)

theorem ordered_pair_zero [PreconnectedSpace g.image]
    {μ : Measure (Configuration g l)} [IsProbabilityMeasure μ]
    (hl : 2 ≤ l.val) (law : LocalEditLaw μ (0,0))
    {x : Site l} (hx : siteTime x ≠ 0) : orderedCovariance μ x = 0 := by
  apply local_centered_connected _ _ hl law ((plaqEnergy_continuous _ _).sub continuous_const)
  intro u U
  simp only [Pi.sub_apply,baseFace,spatialFace] -- explicit first edge
  exact congrArg (fun z => z - ∫ V, plaqEnergy x baseFace V ∂μ) (price_away hx u U)

theorem ordered_limit (hg : g.IsSimple) (hs : 0 < s)
    (len : ∀ j, 1 < (dyadicLen L j).val) :
    ∃ c > 0, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ ν : ∀ m, ProbabilityMeasure (Configuration g (dyadicLen L m)),
        (∀ m, (ν (m + 1)).map (dyadicDown_continuous L m (m + 1)).measurable.aemeasurable = ν m) ∧
        ∀ m, let μ := (ν m : Measure (Configuration g (dyadicLen L m)))
          BlockLimit g L s haar φ m μ ∧ LocalEditLaw μ (0,0) ∧
          c ≤ (∫ U, plaqEnergy 0 baseFace U ∂μ) ∧
          ∀ (S : ContactSplit (gaugeCore g)) (x : Site (dyadicLen L m)), siteTime x ≠ 0 →
            orderedCovariance μ x =
              ∫ U, fluctuation μ (orbitPrice S 0 baseFace) U *
                fluctuation μ (plaqEnergy x baseFace) U ∂μ := by
  obtain ⟨c,hc,φ,hφ,ν,step,conv,lower⟩ := solenoid_excitation haar hg hs len
  refine ⟨c,hc,φ,hφ,ν,step,fun m => ?_⟩
  let μ := (ν m : Measure (Configuration g (dyadicLen L m)))
  have h : BlockLimit g L s haar φ m μ := by
    intro F cf
    exact conv m (BoundedContinuousFunction.mkOfCompact ⟨F,cf⟩)
  have law : LocalEditLaw μ (0,0) := fun _ cf =>
    block_locally_constant haar len hs hφ.tendsto_atTop h cf
  exact ⟨h,law,lower m,fun S _ hx => ordered_pair_formula (len m) law S hx⟩

theorem connected_ordered_limit [PreconnectedSpace g.image] (hg : g.IsSimple) (hs : 0 < s)
    (len : ∀ j, 1 < (dyadicLen L j).val) :
    ∃ c > 0, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ ν : ∀ m, ProbabilityMeasure (Configuration g (dyadicLen L m)),
        (∀ m, (ν (m + 1)).map (dyadicDown_continuous L m (m + 1)).measurable.aemeasurable = ν m) ∧
        ∀ m, let μ := (ν m : Measure (Configuration g (dyadicLen L m)))
          BlockLimit g L s haar φ m μ ∧
          c ≤ (∫ U, plaqEnergy 0 baseFace U ∂μ) ∧
          ∀ x : Site (dyadicLen L m), siteTime x ≠ 0 → orderedCovariance μ x = 0 := by
  obtain ⟨c,hc,φ,hφ,ν,step,h⟩ := ordered_limit haar hg hs len
  exact ⟨c,hc,φ,hφ,ν,step,fun m =>
    ⟨(h m).1,(h m).2.2.1,fun _ hx => ordered_pair_zero (len m) (h m).2.1 hx⟩⟩

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.ordered_limit
#print axioms Foundations.Substitutions.WilsonTick.connected_ordered_limit
