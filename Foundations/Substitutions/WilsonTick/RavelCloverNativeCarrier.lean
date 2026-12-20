import Foundations.Substitutions.WilsonTick.RavelCloverNativeMotion

/-! # Linear carrier of an observable Wilson distinction -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


open scoped InnerProductSpace
variable {ρ : Measure ℝ} {s t r u : ℝ}

theorem evolve_injective (hn : ρ (Iio 0) = 0) (hu : 0 ≤ u) :
    Function.Injective (evolve hn hu) := by
  intro x y h
  apply Lp.ext
  have a := evolve_ae hn hu x
  rw [h] at a
  filter_upwards [a,evolve_ae hn hu y] with E hx hy
  exact mul_left_cancel₀ (show timeFactor u E ≠ 0 from
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (hx.symm.trans hy)

theorem strict_energy (hn : ρ (Iio 0) = 0) (cut : HasEnergyCutoffs ρ)
    (sp : 0 < s) (st : s < t) :
    energyRead ρ t < energyRead ρ s ↔ 0 < ρ (Ioi 0) := by
  let f := fun E : ℝ => Real.exp (-s*E) - Real.exp (-t*E)
  have hpos : ∀ᵐ E ∂ρ, 0 ≤ E := by
    rw [ae_iff]
    simpa only [not_le] using! hn
  have nn : 0 ≤ᵐ[ρ] f := by
    filter_upwards [hpos] with E he
    exact sub_nonneg.mpr (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg st.le) he))
  have su : Function.support f =ᵐ[ρ] Ioi (0:ℝ) := by
    filter_upwards [hpos] with E he
    apply propext
    change f E ≠ 0 ↔ 0 < E
    rcases he.eq_or_lt with h|h
    · subst E; simp [f]
    · exact iff_of_true (sub_pos.mpr (Real.exp_lt_exp.mpr
        (mul_lt_mul_of_pos_right (neg_lt_neg st) h))).ne' h
  have hi : Integrable f ρ := (energyRead_integrable cut sp).sub
    (energyRead_integrable cut (sp.trans st))
  rw [← measure_congr su,← integral_pos_iff_support_of_nonneg_ae nn hi]
  unfold f energyRead
  rw [integral_sub (energyRead_integrable cut sp)
    (energyRead_integrable cut (sp.trans st)),sub_pos]

/-- The kernel of the observation by all stationary vectors. -/
def mobile (hn : ρ (Iio 0) = 0) : Submodule ℂ (TraceSpace ρ) where
  carrier := {d | ∀ z : TraceSpace ρ, (∀ v : ℝ, ∀ hv : 0 ≤ v, evolve hn hv z = z) →
    inner ℂ z d = 0}
  zero_mem' := fun _ _ => inner_zero_right _
  add_mem' := by
    intro a b ha hb z hz
    rw [inner_add_right,ha z hz,hb z hz,add_zero]
  smul_mem' := by
    intro c x hx z hz
    rw [inner_smul_right,hx z hz,mul_zero]

theorem mobile_evolve (hn : ρ (Iio 0) = 0) (hu : 0 ≤ u)
    {x : TraceSpace ρ} (hx : x ∈ mobile hn) : evolve hn hu x ∈ mobile hn := by
  intro z hz
  rw [← evolve_symm hn hu,hz u hu]
  exact hx z hz

theorem difference_mobile (hn : ρ (Iio 0) = 0) (hu : 0 ≤ u) (x : TraceSpace ρ) :
    x - evolve hn hu x ∈ mobile hn := by
  intro z hz
  rw [inner_sub_right,← evolve_symm hn hu,hz u hu,sub_self]

def difference (cut : HasEnergyCutoffs ρ) (sp : 0 < s) (st : s < t) : TraceSpace ρ :=
  traceState cut (half_pos sp) - traceState cut (add_pos (sub_pos.mpr st) (half_pos sp))

theorem difference_read (hn : ρ (Iio 0) = 0) (cut : HasEnergyCutoffs ρ)
    (sp : 0 < s) (st : s < t) (rp : 0 < r) (hu : 0 ≤ u) :
    inner ℂ (traceState cut rp) (evolve hn hu (difference cut sp st)) =
      ((energyRead ρ (r + (u + s/2)) - energyRead ρ (r + (u + (t-s+s/2))) : ℝ) : ℂ) := by
  rw [difference,map_sub,inner_sub_right,evolve_trace,evolve_trace,traceState_gram,
    traceState_gram,Complex.ofReal_sub]

/-- The same concrete difference witnesses the loss and remains detectable
by every positive-time probe after any finite forward evolution. -/
theorem carrier (hn : ρ (Iio 0) = 0) (cut : HasEnergyCutoffs ρ)
    (sp : 0 < s) (st : s < t) (drop : energyRead ρ t < energyRead ρ s) :
    let d := difference cut sp st
    d ≠ 0 ∧ d ∈ mobile hn ∧
    (inner ℂ (traceState cut (half_pos sp)) d).re = energyRead ρ s - energyRead ρ t ∧
    ∀ u : ℝ, ∀ hu : 0 ≤ u, evolve hn hu d ≠ 0 ∧ evolve hn hu d ∈ mobile hn ∧
      ∀ r : ℝ, ∀ rp : 0 < r, 0 < (inner ℂ (traceState cut rp) (evolve hn hu d)).re := by
  intro d
  have mem : d ∈ mobile hn := by
    have e := difference_mobile hn (sub_pos.mpr st).le (traceState cut (half_pos sp))
    rw [evolve_trace] at e
    exact e
  have price : (inner ℂ (traceState cut (half_pos sp)) d).re =
      energyRead ρ s - energyRead ρ t := by
    unfold d difference
    rw [inner_sub_right,traceState_gram,traceState_gram,Complex.sub_re,
      Complex.ofReal_re,Complex.ofReal_re,add_halves,show s/2+(t-s+s/2)=t by ring]
  have nz : d ≠ 0 := by
    intro e
    rw [e,inner_zero_right,Complex.zero_re] at price
    exact (sub_pos.mpr drop).ne price
  refine ⟨nz,mem,price,fun u hu => ⟨?_,mobile_evolve hn hu mem,fun r rp => ?_⟩⟩
  · exact fun e => nz (evolve_injective hn hu (e.trans (map_zero _).symm))
  · rw [difference_read hn cut sp st rp hu,Complex.ofReal_re]
    exact sub_pos.mpr ((strict_energy hn cut (by positivity) (by linarith)).mpr
      ((strict_energy hn cut sp st).mp drop))

variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}

theorem wilson_carrier (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) {δ : ℝ} (sp : 0 < s) (st : s < t) (hp : 0 < δ)
    (h : Distinction g slope m o s t δ) :
    ∃ cut : HasEnergyCutoffs ρ, ∃ hn : ρ (Iio 0) = 0,
      ∃ d : TraceSpace ρ, d ≠ 0 ∧ d ∈ mobile hn ∧
        δ^2 ≤ 32 * G s * (inner ℂ (traceState cut (half_pos sp)) d).re ∧
        ∀ u : ℝ, ∀ hu : 0 ≤ u, evolve hn hu d ≠ 0 ∧ evolve hn hu d ∈ mobile hn ∧
          ∀ r : ℝ, ∀ rp : 0 < r, 0 < (inner ℂ (traceState cut rp) (evolve hn hu d)).re := by
  obtain ⟨cut,hn,_,_,read,_⟩ := R
  have loss := strict_drop hs L sp st hp h
  have less : energyRead ρ t < energyRead ρ s := by
    rwa [← read t (sp.trans st),← read s sp]
  obtain ⟨nz,mem,eq,all⟩ := carrier hn cut sp st less
  refine ⟨cut,hn,difference cut sp st,nz,mem,?_,all⟩
  rw [eq,← read s sp,← read t (sp.trans st)]
  have g0 := (limit_order L hs sp le_rfl).1
  have q := pow_le_pow_left₀ hp.le (distinction_bound hs L sp st h) 2
  rw [mul_pow,Real.sq_sqrt (mul_nonneg g0 (mul_nonneg (by norm_num) (sub_nonneg.mpr loss.le)))] at q
  linarith only [q]

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.wilson_carrier
