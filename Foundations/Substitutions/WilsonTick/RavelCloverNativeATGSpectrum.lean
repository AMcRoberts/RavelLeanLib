import Foundations.Substitutions.WilsonTick.RavelCloverNativeRealTime
import Foundations.Substitutions.SpectralBridge.SpectralIdentification

/-! The selected temporal sector uses the same spectral profile and finite
selection theorem as the tile flow. Energies here are those of the Wilson
trace measure. The statements concern the embedded temporal sector. -/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.RealTime
open MeasureTheory Foundations.Substitutions.Geometry
noncomputable section
variable {ρ : Measure ℝ}

def profile (ρ : Measure ℝ) : SpectralProfile (Multiplicative ℝ) (TraceSpace ρ) where
  action t := (linear ρ t.toAdd).toLinearMap
  action_one := LinearMap.ext fun x => identity x
  action_mul s t := LinearMap.ext fun x => composition s.toAdd t.toAdd x
  norm_preserving t x := (linear ρ t.toAdd).norm_map x

theorem identifies (W : Submodule ℂ (TraceSpace ρ)) [FiniteDimensional ℂ W] :
    ∃ s : Finset (Multiplicative ℝ), ∀ x ∈ W,
      (profile ρ).IsEigenfunction x ↔ x ≠ 0 ∧ ∀ t ∈ s, act t.toAdd x ∈ ℂ ∙ x :=
  Ravel.History.spectral_identification (profile ρ) W

theorem phase_separates {E F : ℝ} (h : ∀ q : ℚ, phase (q:ℝ) E = phase q F) : E = F := by
  have ct (a : ℝ) : Continuous (fun t => phase t a) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const)
  have eq := Rat.denseRange_cast.equalizer (ct E) (ct F) (funext h)
  have turn (a t : ℝ) :
      Ravel.History.phaseAt (Ravel.History.frequency a) t = phase (t * (2 * Real.pi)) a := by
    change Complex.exp (↑(a*t) * (2 * ↑Real.pi * Complex.I)) = _
    rw [phase,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul,
      Complex.ofReal_ofNat,mul_assoc (a:ℂ),mul_comm (a:ℂ),← mul_assoc,← mul_assoc]
  by_contra ne
  obtain ⟨t,ht⟩ := Ravel.History.frequency_distinct ne
  rw [turn,turn] at ht
  exact ht (congrFun eq _)

theorem concentrated (x : TraceSpace ρ) (E : ℝ) :
    (∀ t, act t x = phase t E • x) ↔ ∀ᵐ a ∂ρ, a ≠ E → x a = 0 := by
  constructor
  · intro eig
    have all : ∀ᵐ a ∂ρ, ∀ q : ℚ, phase q a * x a = phase q E * x a := by
      apply ae_all_iff.mpr
      intro q
      have eq := act_ae (q:ℝ) x
      rw [eig] at eq
      exact eq.symm.trans (Lp.coeFn_smul _ _)
    filter_upwards [all] with a ha
    intro ne
    by_contra nz
    exact ne (phase_separates fun q => mul_right_cancel₀ nz (ha q))
  · intro supp t
    apply Lp.ext
    filter_upwards [act_ae t x,Lp.coeFn_smul (phase t E) x,supp] with a h g e
    rw [h,g,Pi.smul_apply,smul_eq_mul]
    by_cases same : a = E
    · rw [same]
    · rw [e same,mul_zero,mul_zero]

theorem energy_line [SigmaFinite ρ] (E : ℝ) :
    (∃ x : TraceSpace ρ, x ≠ 0 ∧ ∀ t, act t x = phase t E • x) ↔ ρ {E} ≠ 0 := by
  constructor
  · rintro ⟨x,nz,e⟩ zero
    have off : ∀ᵐ a ∂ρ, a ≠ E := by
      rw [ae_iff]
      simpa only [not_not,Set.ofPred_eq_eq_singleton] using zero
    apply nz
    apply Lp.ext
    filter_upwards [off,(concentrated x E).mp e,Lp.coeFn_zero ℂ 2 ρ] with a h ha he
    exact (ha h).trans he.symm
  · intro nz
    let g := ({E} : Set ℝ).indicator (fun _ => (1 : ℂ))
    have mem : MemLp g 2 ρ := memLp_indicator_const 2 (measurableSet_singleton E) 1
      (Or.inr measure_singleton_lt_top.ne)
    let x := mem.toLp g
    have hx : ⇑x =ᵐ[ρ] g := mem.coeFn_toLp
    refine ⟨x,?_,(concentrated x E).mpr ?_⟩
    · intro zero
      rw [zero] at hx
      have h := hx.symm.trans (Lp.coeFn_zero ℂ 2 ρ)
      apply nz
      apply measure_mono_null _ (ae_iff.mp h)
      intro a ha
      exact fun bad => one_ne_zero ((Set.indicator_of_mem ha _).symm.trans bad)
    · filter_upwards [hx] with a ha
      exact fun ne => ha.trans (Set.indicator_of_notMem (show a ∉ ({E} : Set ℝ) from ne) _)

theorem all_lines (x : TraceSpace ρ) :
    (profile ρ).IsEigenfunction x ↔
      x ≠ 0 ∧ ∃ E : ℝ, ∀ t, act t x = phase t E • x := by
  constructor
  · rintro ⟨nz,χ,_,eig⟩
    have all : ∀ᵐ a ∂ρ, ∀ q : ℚ,
        phase q a * x a = χ (Multiplicative.ofAdd (q:ℝ)) * x a := by
      apply ae_all_iff.mpr
      intro q
      have e : act q x = χ (Multiplicative.ofAdd (q:ℝ)) • x := eig _
      have eq := act_ae (q:ℝ) x
      rw [e] at eq
      exact eq.symm.trans (Lp.coeFn_smul _ _)
    have someE : ∃ E : ℝ, x E ≠ 0 ∧ ∀ q : ℚ,
        phase q E * x E = χ (Multiplicative.ofAdd (q:ℝ)) * x E := by
      by_contra none
      apply nz
      apply Lp.ext
      filter_upwards [all,Lp.coeFn_zero ℂ 2 ρ] with a ha h0
      exact (not_not.mp (fun ne => none ⟨a,ne,ha⟩) : x a = 0).trans h0.symm
    obtain ⟨E,ne,h⟩ := someE
    refine ⟨nz,E,(concentrated x E).mpr ?_⟩
    filter_upwards [all] with a ha
    intro diff
    by_contra na
    exact diff (phase_separates fun q =>
      (mul_right_cancel₀ na (ha q)).trans (mul_right_cancel₀ ne (h q)).symm)
  · rintro ⟨nz,E,h⟩
    let χ : Multiplicative ℝ →* ℂ :=
      { toFun := fun t => phase t.toAdd E
        map_one' := by
          change phase 0 E = 1
          rw [phase,Complex.ofReal_zero,zero_mul,zero_mul,Complex.exp_zero]
        map_mul' := fun s t => by
          change phase (s.toAdd+t.toAdd) E = phase s.toAdd E * phase t.toAdd E
          rw [phase,phase,phase,Complex.ofReal_add,add_mul,add_mul,Complex.exp_add] }
    exact ⟨nz,χ,fun t => phase_one _ _,fun t => h t.toAdd⟩

open YangMills Bands.Wordwise Repoint UV.Recut UV.Recut.SpectralBalance
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {Γ : Type} [AddGroup Γ] {D : Charts g slope Γ}
  {A : History.Family g slope} {S : Row g slope m o hm F} {W : Recut.Tables}
  {row base : ℕ → History.Law} {rows : Bands.Rows}

open Filter Topology
open scoped InnerProductSpace
variable {C : Record (allWords D A) W S row base rows}

/-- At every spatial translate the selected two-point function is the
Gram reading of the very sector used to construct the action. -/
theorem selected_gram (Z : ATGClosure C) (a : Γ) {s t : ℝ} (sp : 0 < s) (tp : 0 < t) :
    Z.hierarchy.traceTwo (s+t) = (Z.scale:ℂ)^2 *
      ⟪translate C Z.action.E (Z.action.V a) (traceState Z.action.E.cut sp),
        translate C Z.action.E (Z.action.V a) (traceState Z.action.E.cut tp)⟫_ℂ := by
  rw [Z.read (add_pos sp tp),Complex.ofReal_mul,Complex.ofReal_pow]
  exact congrArg ((Z.scale:ℂ)^2 * ·) (Z.action.correlation a s t sp tp).symm

theorem selected_boundary (Z : ATGClosure C) (a : Γ) (f : SchwartzMap ℝ ℂ) :
    Tendsto (fun h => ∫ x, (if hp : 0 < h then
      ⟪translate C Z.action.E (Z.action.V a) (traceState Z.action.E.cut (half_pos hp)),
       translate C Z.action.E (Z.action.V a)
        (act (-(2*Real.pi*x)) (traceState Z.action.E.cut (half_pos hp)))⟫_ℂ
       else 0) * f x) (𝓝[>] 0) (𝓝 (timeBoundary S.spectrum f)) :=
  translated_boundary C Z.action.E (Z.action.V a) f

/-- All conclusions are indexed by the supplied closure. No second choice
of cut, calibration, action or hierarchy occurs here. -/
theorem closure_spectrum (hg : g.IsSimple) (hs : 0 < slope) (Z : ATGClosure C) :
    Z.hierarchy.Properties o ∧
    Identifies Z.hierarchy S.answers S.spectrum Z.scale ∧
    ¬ Integrable (fun E : ℝ => E) S.spectrum ∧
    (∀ E : ℝ, (∃ x : TraceSpace S.spectrum, x ≠ 0 ∧ ∀ t, act t x = phase t E • x) ↔
      S.spectrum {E} ≠ 0) ∧
    ∀ W' : Submodule ℂ (TraceSpace S.spectrum), FiniteDimensional ℂ W' →
      ∃ s : Finset (Multiplicative ℝ), ∀ x ∈ W',
        (x ≠ 0 ∧ ∃ E : ℝ, ∀ t, act t x = phase t E • x) ↔
        x ≠ 0 ∧ ∀ t ∈ s, act t.toAdd x ∈ ℂ ∙ x := by
  obtain ⟨_,_,compact,_⟩ := S.pair.spectral
  let i := Z.start
  have fit := Z.fit
  have pay := Z.paid
  obtain ⟨B,cap⟩ := pay
  have finite : Summable (fun k => tick (i+k)*Waiting.count C.law i k) := by
    rw [Waiting.ATG.price_eq C hs fit] at cap
    exact summable_of_sum_range_le (fun k => mul_nonneg (tick_pos _).le
      (Finset.sum_nonneg fun j _ => (Waiting.bounds C.law i j k).1)) (c := B)
      (fun k => cap (Set.mem_range_self k))
  have exits := ((Waiting.Survivor.full_loss C fit).mp finite).1
  have regular := (Waiting.ATG.clears C.law i).mpr exits
  refine ⟨Z.properties hg,Z.identification,?_,fun E => energy_line E,?_⟩
  · intro mom
    obtain ⟨d,sing⟩ := (Waiting.ATG.singular_moment C hs fit).mpr mom
    obtain ⟨r,nonzero⟩ := regular d
    exact nonzero (sing r)
  · intro W' fd
    obtain ⟨s,test⟩ := identifies W'
    exact ⟨s,fun x hx => (all_lines x).symm.trans (test x hx)⟩

theorem hierarchy_spectrum (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record (allWords D A) W S row base rows) (input : ATGInputs C) :
    (∃ T : Hierarchy (model g slope m hm), T.Properties o) ∧
    ¬ Integrable (fun E : ℝ => E) S.spectrum ∧
    (∀ E : ℝ, (∃ x : TraceSpace S.spectrum, x ≠ 0 ∧ ∀ t, act t x = phase t E • x) ↔
      S.spectrum {E} ≠ 0) ∧
    ∀ W' : Submodule ℂ (TraceSpace S.spectrum), FiniteDimensional ℂ W' →
      ∃ s : Finset (Multiplicative ℝ), ∀ x ∈ W',
        (x ≠ 0 ∧ ∃ E : ℝ, ∀ t, act t x = phase t E • x) ↔
        x ≠ 0 ∧ ∀ t ∈ s, act t.toAdd x ∈ ℂ ∙ x := by
  obtain ⟨Z⟩ := close_atg hg hs C input
  obtain ⟨props,_,spectral⟩ := closure_spectrum hg hs Z
  exact ⟨⟨Z.hierarchy,props⟩,spectral⟩

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.RealTime

#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.RealTime.energy_line
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.RealTime.all_lines
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.RealTime.hierarchy_spectrum
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.RealTime.selected_gram
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.RealTime.selected_boundary
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.RealTime.closure_spectrum
