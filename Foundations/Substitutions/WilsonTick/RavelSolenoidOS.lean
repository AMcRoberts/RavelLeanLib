import Foundations.Substitutions.WilsonTick.RavelSolenoidInfinite
import Foundations.Substitutions.WilsonTick.RavelOSTransfer

/-!
# The OS system of the infinite-volume Wilson solenoid

Every continuum level `ρ m` of the infinite-volume solenoid is an `OSSystem` on `ℤ⁴`
configurations: reflection `zReflConf`, unit time shift `zShift e_t`, positive-time observables the
continuous `ZLocal` ones. Its transfer operator is a self-adjoint contraction on the OS Hilbert
space (`RavelOSTransfer`).

`limit_invariant`: a continuous map of `ℤ⁴` configurations that lifts maps on every torus leaving
the torus measures invariant leaves the limit invariant.
-/

namespace Foundations.Substitutions.WilsonTick

open YangMills MeasureTheory Filter Topology BoundedContinuousFunction

noncomputable section

variable {g : GaugeGroup}

/-- Translation of `ℤ⁴` configurations. -/
def zShift (y : ZSite) (V : ZConf g) : ZConf g := fun e => V (e.1 + y, e.2)

theorem zShift_continuous (y : ZSite) : Continuous (zShift (g := g) y) :=
  continuous_pi fun _ => continuous_apply _

theorem periodicExt_shift (l : ℕ+) (y : ZSite) (U : Configuration g l) :
    periodicExt l (shiftConf (toSite l y) U) = zShift y (periodicExt l U) := by
  funext e
  simp only [periodicExt, shiftConf, zShift, toSite_add]

theorem zShift_zShift (y y' : ZSite) (V : ZConf g) : zShift y (zShift y' V) = zShift (y + y') V := by
  funext e; simp only [zShift, add_assoc, add_comm y y']

theorem zShift_zero (V : ZConf g) : zShift 0 V = V := by funext e; simp [zShift]

/-- **Invariance passes to the infinite-volume limit.** -/
theorem limit_invariant {L₀ : ℕ → ℕ+}
    {ν : ∀ p m, ProbabilityMeasure (Configuration g (dyadicLen (L₀ p) m))}
    {ψ : ℕ → ℕ} {ρ : ℕ → ProbabilityMeasure (ZConf g)}
    (hlim : ∀ m, Tendsto (fun k => zMeasure ν (ψ k) m) atTop (𝓝 (ρ m))) (m : ℕ)
    {f : ZConf g → ZConf g} (hf : Continuous f)
    (gp : ∀ p, Configuration g (dyadicLen (L₀ p) m) → Configuration g (dyadicLen (L₀ p) m))
    (hgp : ∀ p, Continuous (gp p))
    (hcomm : ∀ p U, periodicExt _ (gp p U) = f (periodicExt _ U))
    (hinv : ∀ p, (ν p m).toMeasure.map (gp p) = ν p m) :
    MeasurePreserving f (ρ m : Measure (ZConf g)) (ρ m : Measure (ZConf g)) := by
  refine ⟨hf.measurable, ?_⟩
  have hc := (ProbabilityMeasure.continuous_map hf).continuousAt.tendsto.comp (hlim m)
  have hsame : (ρ m).map hf.measurable.aemeasurable = ρ m := by
    refine tendsto_nhds_unique hc ((hlim m).congr fun k => ?_)
    apply ProbabilityMeasure.toMeasure_injective
    symm
    change (((zMeasure ν (ψ k) m).map hf.measurable.aemeasurable : ProbabilityMeasure (ZConf g)) :
      Measure (ZConf g)) = _
    rw [ProbabilityMeasure.toMeasure_map]
    have hz : (zMeasure ν (ψ k) m : Measure (ZConf g)) =
        (ν (ψ k) m).toMeasure.map (periodicExt _) := ProbabilityMeasure.toMeasure_map _ _
    rw [hz, Measure.map_map hf.measurable (periodicExt_continuous _).measurable]
    have hfun : f ∘ periodicExt (dyadicLen (L₀ (ψ k)) m) = periodicExt _ ∘ gp (ψ k) :=
      funext fun U => (hcomm (ψ k) U).symm
    rw [hfun, ← Measure.map_map (periodicExt_continuous _).measurable (hgp (ψ k)).measurable,
      hinv (ψ k)]
  rw [← ProbabilityMeasure.toMeasure_map (ρ m) hf.measurable.aemeasurable, hsame]

/-! ## Positive-time observables -/

/-- Continuous observables of finitely many positive-time links. -/
def zPosSub : Submodule ℂ C(ZConf g, ℂ) where
  carrier := {G | ZLocal G}
  zero_mem' := ⟨∅, by simp, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨S, hS, ha⟩ ⟨S', hS', hb⟩
    refine ⟨S ∪ S', fun e he => ?_, fun V W hVW => ?_⟩
    · rcases Finset.mem_union.mp he with h | h
      · exact hS e h
      · exact hS' e h
    · show a V + b V = a W + b W
      rw [ha V W fun e he => hVW e (Finset.mem_union_left _ he),
        hb V W fun e he => hVW e (Finset.mem_union_right _ he)]
  smul_mem' := by
    rintro c a ⟨S, hS, ha⟩
    exact ⟨S, hS, fun V W hVW => by show c * a V = c * a W; rw [ha V W hVW]⟩

/-- The unit time step. -/
abbrev eTZ : ZSite := Pi.single timeAxis 1

theorem zPos_shift (G : C(ZConf g, ℂ)) (hG : G ∈ zPosSub (g := g)) :
    G.comp ⟨zShift eTZ, zShift_continuous _⟩ ∈ zPosSub (g := g) := by
  obtain ⟨S, hS, hGS⟩ := hG
  refine ⟨S.image fun e => (e.1 + eTZ, e.2), fun e he => ?_, fun V W hVW => ?_⟩
  · obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    have := hS e' he'
    unfold zPos at this ⊢
    simp only [Pi.add_apply, Pi.single_eq_same]
    omega
  · show G (zShift eTZ V) = G (zShift eTZ W)
    exact hGS _ _ fun e he => hVW _ (Finset.mem_image_of_mem _ he)

/-! ## Reflection and time shift -/

theorem zReflS_sub_eT (z : ZSite) : zReflS (z - eTZ) = zReflS z + eTZ := by
  funext i
  by_cases hi : i = timeAxis
  · subst hi; simp [zReflS]; ring
  · simp [zReflS, hi, Pi.single_apply]

theorem zReflLink_sub (e : ZSite × Axis) :
    zReflLink (e.1 - eTZ, e.2) = ((zReflLink e).1 + eTZ, (zReflLink e).2) := by
  unfold zReflLink
  split_ifs <;> simp [zReflS_sub_eT]

theorem zReflConf_shift (V : ZConf g) :
    zReflConf (zShift eTZ V) = zShift (-eTZ) (zReflConf V) := by
  funext e
  simp only [zReflConf, zShift]
  rw [← sub_eq_add_neg, zReflLink_sub]

theorem zReflLink_zReflLink (e : ZSite × Axis) : zReflLink (zReflLink e) = e := by
  obtain ⟨z, μ⟩ := e
  have hrr : ∀ z : ZSite, zReflS (zReflS z) = z := fun z => by
    funext i; by_cases hi : i = timeAxis
    · subst hi; simp [zReflS]
    · simp [zReflS, hi]
  by_cases hμ : μ = timeAxis
  · subst hμ
    simp only [zReflLink, if_true]
    rw [zReflS_sub_eT, hrr, add_sub_cancel_right]
  · simp [zReflLink, hμ, hrr]

theorem zReflConf_zReflConf (V : ZConf g) : zReflConf (zReflConf V) = V := by
  funext e
  have hs : ∀ e : ZSite × Axis, (zReflLink e).2 = e.2 := fun e => by
    unfold zReflLink; split_ifs with h <;> simp [h]
  simp only [zReflConf, hs, zReflLink_zReflLink, orientAxis]
  split_ifs <;> simp

/-- **The OS system of a continuum level.** -/
def infiniteOS {L₀ : ℕ → ℕ+} {h₀ : ℕ → ℕ}
    (hL₀ : ∀ p, (L₀ p : ℕ) = 2 * h₀ p) (hgrow : Tendsto h₀ atTop atTop)
    (ν : ∀ p m, ProbabilityMeasure (Configuration g (dyadicLen (L₀ p) m)))
    (hpos : ∀ p m (G : Configuration g (dyadicLen (L₀ p) m) → ℂ), Continuous G →
      PZLocal (dyadicHalf (h₀ p) m) G →
      0 ≤ (∫ U, G U * starRingEnd ℂ (G (reflConf U)) ∂(ν p m).toMeasure).re)
    (hrefl : ∀ p m, (ν p m).toMeasure.map reflConf = ν p m)
    (hshift : ∀ p m (y : Site (dyadicLen (L₀ p) m)), (ν p m).toMeasure.map (shiftConf (g := g) y) = ν p m)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {ρ : ℕ → ProbabilityMeasure (ZConf g)}
    (hlim : ∀ m, Tendsto (fun k => zMeasure ν (ψ k) m) atTop (𝓝 (ρ m))) (m : ℕ) :
    OSSystem (ZConf g) where
  μ := ρ m
  prob := inferInstance
  θ := zReflConf
  θ_cont := zReflConf_continuous
  θ_invol := zReflConf_zReflConf
  θ_mp := limit_invariant hlim m zReflConf_continuous (fun _ => reflConf) (fun _ => reflConf_continuous)
    (fun p U => periodicExt_reflConf _ U) (fun p => hrefl p m)
  τ := zShift eTZ
  τi := zShift (-eTZ)
  τ_cont := zShift_continuous _
  τi_cont := zShift_continuous _
  τ_left V := by rw [zShift_zShift, neg_add_cancel, zShift_zero]
  τ_right V := by rw [zShift_zShift, add_neg_cancel, zShift_zero]
  τ_mp := limit_invariant hlim m (zShift_continuous _) (fun p => shiftConf (toSite _ eTZ))
    (fun p => shiftConf_continuous _) (fun p U => periodicExt_shift _ _ U)
    (fun p => hshift p m _)
  θτ := zReflConf_shift
  Pos := zPosSub
  pos_shift := zPos_shift
  positive G hG := infinite_reflection_positive hL₀ hgrow ν hpos hψ hlim m G.continuous hG

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.infiniteOS
