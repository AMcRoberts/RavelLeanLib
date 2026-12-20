import Foundations.Substitutions.WilsonTick.RavelCloverControl

/-! # A regular Wilson family retaining the original and centered placements -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {l : ℕ+}

private def signedOffset (d : Directions) (b : AxisBits) : Axis → ℤ :=
  fun i => if (i = d.val.1 ∨ i = d.val.2) ∧ b i = true then -1 else 0

private def cloverStencil : Finset (Axis → ℤ) :=
  Finset.univ.biUnion fun b : AxisBits => Finset.univ.biUnion fun d : Directions =>
    (plaqStencil d).image (fun z => z + signedOffset d b)

theorem clover_local (x : Site l) (U V : Configuration g l)
    (h : ∀ e : Site l × Axis,
      e.1 ∈ cloverStencil.image (fun z => (fun k => (z k : ZMod l.val)) + x) →
      e.1 + Pi.single e.2 1 ∈ cloverStencil.image (fun z => (fun k => (z k : ZMod l.val)) + x) →
      U e = V e) : cloverEnergy x U = cloverEnergy x V := by
  unfold cloverEnergy cornerAction
  refine congrArg (· / 16) (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_)
  have sub : (plaqStencil d).image
      (fun z => (fun k => (z k : ZMod l.val)) + cornerBase x d b) ⊆
      cloverStencil.image (fun z => (fun k => (z k : ZMod l.val)) + x) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨z + signedOffset d b, Finset.mem_biUnion.mpr
      ⟨b,Finset.mem_univ _,Finset.mem_biUnion.mpr
        ⟨d,Finset.mem_univ _,Finset.mem_image_of_mem _ hz⟩⟩,?_⟩
    funext i
    simp only [Pi.add_apply,Int.cast_add,signedOffset,cornerBase]
    split_ifs <;> push_cast <;> abel
  have e := plaqTrace_local d (cornerBase x d b) U V fun a h₁ h₂ => h a (sub h₁) (sub h₂)
  change 1 - (plaqTrace d _ U).re / _ = 1 - (plaqTrace d _ V).re / _
  rw [e]

theorem clover_invariant (x : Site l) (U : Configuration g l) (t : Site l → g.image) :
    cloverEnergy x (fun e => t e.1 * U e * (t (e.1 + Pi.single e.2 1))⁻¹) =
      cloverEnergy x U := by
  unfold cloverEnergy cornerAction
  refine congrArg (· / 16) (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_)
  change 1 - (plaqTrace d _ _).re / _ = 1 - (plaqTrace d _ U).re / _
  rw [plaqTrace_invariant]

def cloverFamily (g : GaugeGroup) (slope : ℝ) : WilsonFamily g :=
  let C := criticalFamily g slope
  { C with
    Token := RavelTraceToken ⊕ ℂ
    insertion := fun N p v x U => match v with
      | .inl a => C.insertion N p a x U
      | .inr c => c * Complex.ofReal (traceNormalization g slope N *
          (cloverEnergy x U - sliceMean (wilsonLaw g (C.period p * C.denominator N)
            (C.beta N p) C.haar))) }

abbrev cloverLabels : Fin 2 → RavelTraceToken ⊕ ℂ := fun _ => Sum.inr 1

theorem clover_regular (g : GaugeGroup) (hs : 0 < slope) :
    WilsonRegularity (cloverFamily g slope) where
  running := (ravelTraceWilsonFamily_regular (g := g) hs (traceNormalization g slope)).running
  continuous N p v x := by
    cases v with
    | inl a => exact (ravelTraceWilsonFamily_regular (g := g) hs (traceNormalization g slope)).continuous N p a x
    | inr c => exact (Complex.continuous_ofReal.comp
        ((clover_cont _).sub continuous_const |>.const_mul _)).const_mul c
  invariant N p v x t U := by
    cases v with
    | inl a => exact (ravelTraceWilsonFamily_regular (g := g) hs (traceNormalization g slope)).invariant N p a x t U
    | inr c =>
      change Site (ravelLattice g slope N p) at x
      change Configuration g (ravelLattice g slope N p) at U
      let C := criticalFamily g slope
      let m := sliceMean (wilsonLaw g (ravelLattice g slope N p) (C.beta N p) C.haar)
      exact congrArg (fun r => c * Complex.ofReal (traceNormalization g slope N * (r-m)))
        (clover_invariant x U t)
  localSupport v := by
    cases v with
    | inl a => exact (ravelTraceWilsonFamily_regular (g := g) hs (traceNormalization g slope)).localSupport a
    | inr c =>
      refine ⟨cloverStencil,fun N p x U V h => ?_⟩
      let C := criticalFamily g slope
      let m := sliceMean (wilsonLaw g (ravelLattice g slope N p) (C.beta N p) C.haar)
      exact congrArg (fun r => c * Complex.ofReal (traceNormalization g slope N * (r-m)))
        (clover_local (l := ravelLattice g slope N p) x U V h)

theorem clover_moment {N p : ℕ} (x : Fin 2 → Site (ravelLattice g slope N p)) :
    (cloverFamily g slope).finiteMoment N p cloverLabels x =
      (cloverRead g slope N p (x 1) (x 0) : ℂ) := by
  let C := criticalFamily g slope
  let μ := wilsonLaw g (ravelLattice g slope N p) (C.beta N p) C.haar
  let Z := traceNormalization g slope N
  let A := fun i (U : Configuration g (ravelLattice g slope N p)) => cloverEnergy (x i) U - sliceMean μ
  change (∫ U, ∏ i, (1:ℂ) * ((Z * A i U : ℝ) : ℂ) ∂μ) =
    ((Z^2 * ∫ U, A 1 U * A 0 U ∂μ : ℝ) : ℂ)
  rw [← integral_const_mul,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with U
  rw [Fin.prod_univ_two]
  push_cast
  ring

def cloverKernel (g : GaugeGroup) (slope : ℝ) : PairKernel g slope :=
  fun N p x => (boxWeight p (pairPlace (criticalFamily g slope) N p x):ℂ) *
    (cloverFamily g slope).finiteMoment N p cloverLabels x

theorem clover_kernel_bound (hg : g.IsSimple) (hs : 0 < slope) :
    PairBound (cloverKernel g slope) := by
  obtain ⟨K,hK,b⟩ := clover_all_axis hg hs
  refine ⟨K,hK,?_⟩
  filter_upwards [b] with N h p x
  rw [cloverKernel,clover_moment (g := g) (slope := slope) (N := N) (p := p) x,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (boxWeight_bounds _ _).1,
    Complex.norm_real,Real.norm_eq_abs]
  exact h p x

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.clover_regular
#print axioms Foundations.Substitutions.WilsonTick.clover_kernel_bound
