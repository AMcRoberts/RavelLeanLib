import Foundations.Substitutions.WilsonTick.RavelFaceCancellation

/-! # The cancellation forced by loss of the all-axis normalization -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m : ℕ → ℕ}

def FaceCancellation (g : GaugeGroup) (slope : ℝ) (N p t : ℕ)
    (f : Directions) (δ : ℝ) : Prop :=
  let C := ravelWilsonFamily g slope
  let μ := wilsonLaw g (ravelLattice g slope N p) (C.beta N p) C.haar
  let h := (p+1)*(N+2)
  let X := placedFaceRead (h := h) μ t f
  let Y := remainingFaces (h := h) μ t f
  let A := reflForm μ X X
  0 < A ∧ |reflForm μ X Y + A| ≤ δ * A

def EscapingFaces (g : GaugeGroup) (slope : ℝ) (m : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, ∀ ε δ B : ℝ, 0 < ε → 0 < δ → 0 < B →
  ∀ᶠ u in atTop, ∃ p : ℕ, ∃ d : Site (ravelLattice g slope (m u) p), ∃ i : Axis,
    i ≠ timeAxis ∧ k < axisTicks d i ∧
    stripWidth (m u) (axisTicks d timeAxis) < ε * stripWidth (m u) (axisTicks d i) ∧
    ∃ f t, 1 ≤ t ∧ t+2 ≤ (p+1)*(m u+2) ∧
      let j := 2*t+1+faceStep f
      k < j ∧ axisTicks d i ≤ j+2 ∧ j ≤ axisTicks d i+2 ∧
      B < axialFace g slope (m u) p j f ∧ FaceCancellation g slope (m u) p t f δ

theorem ratio_loss_forces_cancellation (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (loss : Tendsto (fun n => pairRatio g slope (m n)) atTop (𝓝 0)) :
    EscapingFaces g slope m := by
  intro k ε δ B he hd hb
  obtain ⟨T,tp,a⟩ := time_axis_cap hg hs
  let A := max B (4*(256*T)/δ^2)
  have ap : 0 < A := hb.trans_le (le_max_left _ _)
  let C := ravelWilsonFamily g slope
  have : IsProbabilityMeasure C.haar := C.probability
  have : C.haar.IsHaarMeasure := C.invariantHaar
  filter_upwards [hm.tendsto_atTop.eventually a,axial_excess_required hg hs hm loss (k+8) he ap]
    with u cap e
  obtain ⟨p,d,i,hi,hk,w,f,j,hj,near,near',⟨t,lo,fit,hi',eq⟩,big⟩ := e
  have non : 0 ≤ axisCharge g slope (m u) p (tsite _ j) timeAxis :=
    mul_nonneg (by positivity) (abs_nonneg _)
  have high : A < axialFace g slope (m u) p j f :=
    (le_mul_of_one_le_right ap.le (le_add_of_nonneg_right non)).trans_lt big
  have base := face_scale_cap (p := p) cap (by omega : 8 ≤ j) hi' eq
  have b := (div_lt_iff₀ (pow_pos hd 2)).mp ((le_max_right _ _).trans_lt high)
  have ab : B < axialFace g slope (m u) p j f := (le_max_left _ _).trans_lt high
  subst j
  refine ⟨p,d,i,hi,by omega,w,f,t,lo,fit,by omega,near,near',ab,?_⟩
  let μ := wilsonLaw g (ravelLattice g slope (m u) p) (C.beta (m u) p) C.haar
  let q := stripWidth (m u) (2*t+1+faceStep f)^8 * traceNormalization g slope (m u)^2
  have v : 4 * |sliceF μ (2*t+1)| < δ^2 *
      |facePair μ 0 (tsite _ (2*t+1+faceStep f)) f f| := by
    apply lt_of_mul_lt_mul_left _ (by unfold q; positivity : 0 ≤ q)
    have x : q * |sliceF μ (2*t+1)| ≤ 256*T := by unfold q; rw [mul_assoc]; exact base
    have y : 4*(256*T) < q * |facePair μ 0 (tsite _ (2*t+1+faceStep f)) f f| * δ^2 := by
      unfold q
      rw [mul_assoc _ (traceNormalization g slope (m u)^2)]
      exact b
    linarith
  obtain ⟨pa,eqA,h⟩ := reflection_cancel C.haar
    (ravel_lattice_even slope (m u) p) (ravel_h_ge (m u) p)
    (ravel_beta_nonneg (g := g) hs.le (m u) p) t f lo fit hd v
  unfold FaceCancellation
  dsimp only
  rw [eqA]
  exact ⟨pa,h⟩

theorem wilson_trace_alternative (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ m : ℕ → ℕ, ∃ hm : StrictMono m,
    WilsonRegularity (refineWilsonMesh (balancedFamily g slope) m hm) ∧
    (∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
      ∃ G, FullTracePair g slope (balancedZ g slope) m hm (p ∘ q) G) ∧
    ((∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
      ∃ H, FullTracePair g slope (traceNormalization g slope) m hm (p ∘ q) H) ∨
    (EscapingFaces g slope m ∧
      ∀ p t, (balancedFamily g slope).suitable p t →
        Tendsto (fun i => (balancedFamily g slope).smear (m i) p traceLabels t)
          atTop (𝓝 0))) := by
  obtain ⟨n,hn,a,ha,lim,reg,vol,zero⟩ := full_pair_alternative hg hs
  refine ⟨n,hn,reg,fun p hp => ?_,?_⟩
  · obtain ⟨q,hq,G,L,_⟩ := vol p hp
    exact ⟨q,hq,G,L⟩
  rcases ha.1.eq_or_lt with h|h
  · exact Or.inr ⟨ratio_loss_forces_cancellation hg hs hn (h.symm ▸ lim),zero h.symm⟩
  left
  intro p hp
  obtain ⟨q,hq,G,_,back⟩ := vol p hp
  exact ⟨q,hq,_,back h⟩

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.wilson_trace_alternative
