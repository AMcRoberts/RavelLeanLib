import Foundations.Substitutions.WilsonTick.RavelTraceFlux

/-! # The trace differences as Wilson boundary amplitudes -/

namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
noncomputable section

variable {g : GaugeGroup} {l : ℕ+} {h : ℕ} {β : ℝ}

abbrev PlaneValues (g : GaugeGroup) (l : ℕ+) (h : ℕ) := PlaneLinkS (l := l) h → g.image
abbrev HalfValues (g : GaugeGroup) (l : ℕ+) (h : ℕ) := PosLinkS (l := l) h → g.image

variable (haar : Measure g.image) [IsProbabilityMeasure haar]

def halfAmplitude (β : ℝ) (F : Configuration g l → ℝ) (Z : PlaneValues g l h) :=
  ∫ X : HalfValues g l h, Real.exp (-β * posES X Z) * F (reconS X 1 Z)
    ∂(Measure.pi fun _ => haar)

def planeBilinear (h : ℕ) (β : ℝ) (F G : Configuration g l → ℝ) :=
  ∫ Z : PlaneValues g l h, (Real.exp (-β * planeES Z) / wilsonPartition l β haar) *
    (halfAmplitude haar β F Z * halfAmplitude haar β G Z) ∂(Measure.pi fun _ => haar)

variable [haar.IsHaarMeasure] (hl : l.val = 2*h) (hh : 2 ≤ h)

include hl hh in
theorem planeBilinear_eq {F G : Configuration g l → ℝ} (hc : Continuous F) (hd : Continuous G)
    (hf : ∀ U, F (reconS (posPartS (h := h) U) 1 (planePart U)) = F U)
    (hg : ∀ U, G (reconS (mirPartS (h := h) U) 1 (planePart U)) = G (reflConf U)) :
    planeBilinear haar h β F G = ∫ U, F U * G (reflConf U) ∂wilsonLaw g l β haar := by
  have := compact_haar_invInvariant haar
  let Zp := wilsonPartition l β haar
  let ψ (q : PlaneValues g l h × HalfValues g l h × HalfValues g l h) :=
    Real.exp (-β * wilsonEnergy (reconS q.2.1 q.2.2 q.1)) / Zp *
      (F (reconS q.2.1 1 q.1) * G (reconS q.2.2 1 q.1))
  have cont : Continuous ψ := by
    have r : Continuous (fun q : PlaneValues g l h × HalfValues g l h × HalfValues g l h =>
        reconS q.2.1 q.2.2 q.1) := reconS_continuous
    have a : Continuous (fun q : PlaneValues g l h × HalfValues g l h × HalfValues g l h =>
        reconS q.2.1 1 q.1) := reconS_continuous.comp
          (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk continuous_const))
    have b : Continuous (fun q : PlaneValues g l h × HalfValues g l h × HalfValues g l h =>
        reconS q.2.2 1 q.1) := reconS_continuous.comp
          (continuous_fst.prodMk ((continuous_snd.comp continuous_snd).prodMk continuous_const))
    exact ((Real.continuous_exp.comp ((wilsonEnergy_continuous.comp r).const_mul _)).div_const _).mul
      ((hc.comp a).mul (hd.comp b))
  let ν := Measure.pi fun _ : PosLinkS (l := l) h => haar
  let η := Measure.pi fun _ : PlaneLinkS (l := l) h => haar
  have hi : Integrable ψ (η.prod (ν.prod ν)) :=
    cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have mp := coordsS_measurePreserving hl (by omega) haar
  have map := integral_map (μ := Measure.pi fun _ : Site l × Axis => haar)
    mp.measurable.aemeasurable cont.aestronglyMeasurable
  rw [mp.map_eq] at map
  rw [integral_wilsonLaw]
  calc
    _ = ∫ q, ψ q ∂η.prod (ν.prod ν) := by
      rw [integral_prod _ hi]
      apply integral_congr_ae
      refine Eventually.of_forall fun Z => ?_
      let a (X : HalfValues g l h) := Real.exp (-β * posES X Z) * F (reconS X 1 Z)
      let b (X : HalfValues g l h) := Real.exp (-β * posES X Z) * G (reconS X 1 Z)
      have e : (fun XY : HalfValues g l h × HalfValues g l h => ψ (Z,XY)) =
          fun XY => Real.exp (-β * planeES Z) / Zp * (a XY.1 * b XY.2) := by
        funext XY
        dsimp only [ψ,a,b]
        rw [wilsonEnergy_reconS hl (by omega),mul_add,mul_add,Real.exp_add,Real.exp_add]
        ring
      dsimp only
      rw [e,integral_const_mul,integral_prod_mul a b]
      rfl
    _ = _ := by
      refine map.trans ?_
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      dsimp only [ψ]
      rw [reconS_coords hl (by omega),hf,hg]


include hl hh in
theorem traceDiff_boundary (w : SlabWeight l) (i j k m : ℕ)
    (hi : i+k < h) (hj : j+m < h) :
    let μ := wilsonLaw g l β haar
    traceDiff (slabProfile w μ) (k+m) (i+j+1) =
      planeBilinear haar h β (traceDiff (forwardRead w μ) k i)
        (traceDiff (forwardRead w μ) m j) := by
  let μ := wilsonLaw g l β haar
  let F := forwardRead w μ
  let G := backwardRead w μ 1
  have cf (u) : Continuous (F u) := weightedSlabRead_continuous _ _ _
  have cg (u) : Continuous (G u) := weightedSlabRead_continuous _ _ _
  have eq (u v : ℕ) : (∫ U, F u U * G v U ∂μ) = slabProfile w μ (u+v+1) := by
    have e := weightedSlabCorr_pair w (β := β) haar (u : ZMod l.val) (-1-v)
    rw [show (u : ZMod l.val) - (-1-v) = ((u+v+1 : ℕ) : ZMod l.val) by push_cast; ring] at e
    simpa only [F,G,forwardRead,backwardRead,Nat.cast_one,slabProfile,μ] using e
  have sh (r n : ℕ) : traceDiff (fun a => slabProfile w μ (a+1)) r n =
      traceDiff (slabProfile w μ) r (n+1) := by
    induction r generalizing n with
    | zero => rfl
    | succ r ih => rw [traceDiff.eq_2,traceDiff.eq_2,ih,ih]
  have e := diff_pair μ F G cf cg (fun a => slabProfile w μ (a+1)) eq k m i j
  rw [sh] at e
  have matchF (n r : ℕ) (hn : n+r < h) (U : Configuration g l) :
      traceDiff F r n (reconS (posPartS (h := h) U) 1 (planePart U)) = traceDiff F r n U := by
    refine diff_eval F F _ _ n r fun u _ hu => ?_
    have ht : (u : ZMod l.val).val < h := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]; omega
    exact congrArg (· - ∫ V, weightedSlabEnergy w 0 V ∂μ) (slab_site_reads hl hh w ht U).1
  have matchG (U : Configuration g l) :
      traceDiff F m j (reconS (mirPartS (h := h) U) 1 (planePart U)) =
        traceDiff F m j (reflConf U) := by
    have ea : posPartS (h := h) (reflConf U) = mirPartS U := rfl
    have eb : planePart (h := h) (reflConf U) = planePart U := by
      funext p
      simp only [planePart,reflConf,reflLinkS_plane hl p.property,orientAxis,if_neg p.property.1]
    simpa only [ea,eb] using matchF j m hj (reflConf U)
  have idG (U : Configuration g l) :
      traceDiff F m j (reflConf U) = traceDiff G m j U := by
    refine diff_eval F G _ _ j m fun u _ _ => ?_
    unfold F G forwardRead backwardRead
    rw [Nat.cast_one,weightedSlabRead_refl hl hh]
  refine e.symm.trans ?_
  have p := planeBilinear_eq (β := β) haar hl hh (diff_continuous cf k i)
    (diff_continuous cf m j) (matchF i k hi) matchG
  simp_rw [idG] at p
  exact p.symm

/-- The order-nine contribution is a product of the fourth and fifth
interior differences at the same two boundary configurations. -/
theorem cell_trace_flux_boundary (C : WilsonFamily g) (Z : ℕ → ℝ) (N p : ℕ)
    (he : (C.period p * C.denominator N).val = 2*h) (hh' : 2 ≤ h)
    {n j : ℕ} (hn : 1 ≤ n) (hj : n+8 ≤ j) (hfit : j < h) :
    let L := C.period p * C.denominator N
    let μ := wilsonLaw g L (C.beta N p) C.haar
    let F := forwardRead (tracePointWeight L (Z N)) μ
    let i := (j-9)/2
    traceCutFlux (cellMomentProfile C Z N p) n j 8 =
      ((j-n).choose 8 : ℝ) * planeBilinear C.haar h (C.beta N p)
        (traceDiff F 4 i) (traceDiff F 5 (j-9-i)) := by
  have : IsProbabilityMeasure C.haar := C.probability
  have : C.haar.IsHaarMeasure := C.invariantHaar
  let i := (j-9)/2
  dsimp only
  rw [traceCutFlux,cellMomentProfile_eq]
  congr 1
  have e := traceDiff_boundary (β := C.beta N p) C.haar he hh'
    (tracePointWeight _ (Z N)) i (j-9-i) 4 5 (by unfold i; omega) (by unfold i; omega)
  rw [show i+(j-9-i)+1 = j-8 by unfold i; omega] at e
  exact e

end
end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.cell_trace_flux_boundary
