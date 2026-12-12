import Foundations.Substitutions.WilsonTick.FieldContinuumShellFilling
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Likelihood and common mass of a native Wilson exchange observed
through a recut of its recorded history. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Doeblin YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open scoped ENNReal BigOperators

noncomputable section

variable {a : Axis} {n : Side} {N : ℕ}

/-- The law of a reference-preserving involution on an actual
Wilson history is tilted by its signed density change. -/
theorem stationary_involution_exchange_map {β : ℝ} (hβ : 0 ≤ β)
    (T : PairedHistory N a n → PairedHistory N a n) (A : PairedHistory N a n → ℝ)
    (pres : let ν := trans n SUtwo a
      let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
      let base := (ρ.prod ρ).prod (Measure.pi fun _ : Fin N => ν.prod ν)
      MeasurePreserving T base base)
    (invert : Function.Involutive T)
    (action : ∀ z, wilsonHistoryDensity (wilsonDirectPairRow β) (T z).1 (T z).2 =
      Real.exp (-A z)*wilsonHistoryDensity (wilsonDirectPairRow β) z.1 z.2) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    μ.map T = μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-A z))) := by
  intro μ
  let d (z : PairedHistory N a n) := wilsonHistoryDensity (wilsonDirectPairRow β) z.1 z.2
  let p (z : PairedHistory N a n) := ENNReal.ofReal (d z)
  let q (z : PairedHistory N a n) := ENNReal.ofReal (Real.exp (-A z))
  have pm : Measurable p := (history_density_joint_bm _ (direct_pair_row_bm hβ) N).1.ennreal_ofReal
  have qm : Measurable q := by
    have eq (z : PairedHistory N a n) : Real.exp (-A z) = d (T z)/d z :=
      (eq_div_iff (pinned_direct_history_density_pos hβ z.1 z.2).ne').2 (action z).symm
    unfold q
    simp_rw [eq]
    have dm : Measurable d := (history_density_joint_bm _ (direct_pair_row_bm hβ) N).1
    exact ((dm.comp pres.measurable).div dm).ennreal_ofReal
  have shift (z : PairedHistory N a n) : p (T z) = p z*q z := by
    have h := action z
    change d (T z) = Real.exp (-A z)*d z at h
    change ENNReal.ofReal (d (T z)) = ENNReal.ofReal (d z)*ENNReal.ofReal (Real.exp (-A z))
    rw [h,mul_comm,ENNReal.ofReal_mul (direct_path_nonneg hβ z.1 z.2)]
  let ν := trans n SUtwo a
  let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
  let base := (ρ.prod ρ).prod (Measure.pi fun _ : Fin N => ν.prod ν)
  change (base.withDensity p).map T = (base.withDensity p).withDensity q
  rw [← withDensity_mul base pm qm]
  have eq (z : PairedHistory N a n) : (p ∘ T) (T z) = p z :=
    congrArg p (invert z)
  calc
    _ = (base.withDensity (fun z => (p ∘ T) (T z))).map T := by rw [funext eq]
    _ = base.withDensity (p ∘ T) := map_density_composition pres (p ∘ T) (pm.comp pres.measurable)
    _ = _ := by rw [show p ∘ T = p*q from funext shift]

/-- The tilt is the log action of the actual fine exchange. -/
theorem stationary_shell_exchange_map {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (U : ShellInteriorField R → Thread SUtwo a n)
    (Um : Measurable U) (noParent : ∀ e : Tile a n, (0,e) ∉ R) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    μ.map (exchangeSelectedShell R U) =
      μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-selectedShellLogAction β R U z))) := by
  exact stationary_involution_exchange_map hβ _ _
    (exchange_selected_shell_preserving hβ R U Um) (exchange_selected_shell_involutive R U)
    (selected_shell_log_density hβ R U noParent)

/-- When the physical exchange descends to a coarse exchange, its
law is the pushforward of the actual fine likelihood tilt. -/
theorem recut_shell_exchange_map {X : Type*} [MeasurableSpace X]
    {π : PairedHistory N a n → X} (πm : Measurable π) {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (U : ShellInteriorField R → Thread SUtwo a n)
    (Um : Measurable U) (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (E : X → X) (Em : Measurable E)
    (descend : ∀ z, π (exchangeSelectedShell R U z) = E (π z)) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    (μ.map π).map E =
      (μ.withDensity fun z => ENNReal.ofReal (Real.exp (-selectedShellLogAction β R U z))).map π := by
  intro μ
  have tm := (exchange_selected_shell_preserving hβ R U Um).measurable
  rw [Measure.map_map Em πm,← show π ∘ exchangeSelectedShell R U = E ∘ π from funext descend,
    ← Measure.map_map πm tm,stationary_shell_exchange_map hβ R U Um noParent]

/-- The ordered pair of recut observations before and after one
physical fine exchange. -/
def recutShellPair {X : Type*} (π : PairedHistory N a n → X)
    (R : Finset (PinnedLink N a n)) (U : ShellInteriorField R → Thread SUtwo a n)
    (z : PairedHistory N a n) : X × X :=
  (π z,π (exchangeSelectedShell R U z))

theorem recut_shell_pair_measurable {X : Type*} [MeasurableSpace X]
    {π : PairedHistory N a n → X} (πm : Measurable π) {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (U : ShellInteriorField R → Thread SUtwo a n) (Um : Measurable U) :
    Measurable (recutShellPair π R U) :=
  πm.prodMk (πm.comp (exchange_selected_shell_preserving hβ R U Um).measurable)

/-- Reversing a recut transition pushes forward the native fine
likelihood tilt. This also applies when one recut observation has
several possible partners. -/
theorem recut_shell_reverse_law {X : Type*} [MeasurableSpace X]
    {π : PairedHistory N a n → X} (πm : Measurable π) {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (U : ShellInteriorField R → Thread SUtwo a n)
    (Um : Measurable U) (noParent : ∀ e : Tile a n, (0,e) ∉ R) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let read := recutShellPair π R U
    (μ.map read).map Prod.swap =
      (μ.withDensity fun z => ENNReal.ofReal (Real.exp (-selectedShellLogAction β R U z))).map read := by
  intro μ read
  have rm : Measurable read := recut_shell_pair_measurable πm hβ R U Um
  have tm := (exchange_selected_shell_preserving hβ R U Um).measurable
  have eq : Prod.swap ∘ read = read ∘ exchangeSelectedShell R U := by
    funext z
    exact Prod.ext rfl (congrArg π (exchange_selected_shell_involutive R U z).symm)
  rw [Measure.map_map measurable_swap rm,eq,← Measure.map_map rm tm,
    stationary_shell_exchange_map hβ R U Um noParent]

/-- The observable likelihood ratio is characterized by the
conditional average of the fine tilt on every recut event. -/
theorem recut_shell_likelihood_on_event {X : Type*} [MeasurableSpace X]
    {π : PairedHistory N a n → X} (πm : Measurable π) {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (U : ShellInteriorField R → Thread SUtwo a n)
    (Um : Measurable U) (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (B : Set (X × X)) (hB : MeasurableSet B) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let read := recutShellPair π R U
    let J := μ.map read
    let Jrev := J.map Prod.swap
    (∫⁻ xy in B,Jrev.rnDeriv J xy ∂J) =
      ∫⁻ z in read ⁻¹' B, ENNReal.ofReal (Real.exp (-selectedShellLogAction β R U z)) ∂μ := by
  intro μ read J Jrev
  have rm : Measurable read := recut_shell_pair_measurable πm hβ R U Um
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  let _ : IsFiniteMeasure J := Measure.isFiniteMeasure_map μ read
  let _ : IsFiniteMeasure Jrev := Measure.isFiniteMeasure_map J Prod.swap
  have rev : Jrev = (μ.withDensity fun z => ENNReal.ofReal
      (Real.exp (-selectedShellLogAction β R U z))).map read :=
    recut_shell_reverse_law πm hβ R U Um noParent
  have ac : Jrev ≪ J := by
    rw [rev]
    exact (withDensity_absolutelyContinuous _ _).map rm
  let _ : Jrev.HaveLebesgueDecomposition J := Measure.haveLebesgueDecomposition_of_finiteMeasure
  rw [Measure.setLIntegral_rnDeriv' ac hB,rev,Measure.map_apply rm hB,withDensity_apply _ (rm hB)]

section Common

variable {Y : Type*} [MeasurableSpace Y]

private theorem rnDeriv_le_of_measure_le {J K L : Measure Y}
    [IsFiniteMeasure J] [IsFiniteMeasure K] [IsFiniteMeasure L]
    (KL : K ≤ L) (acK : K ≪ J) (acL : L ≪ J) :
    K.rnDeriv J ≤ᵐ[J] L.rnDeriv J := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (K.measurable_rnDeriv J) fun s hs _ => ?_
  rw [Measure.setLIntegral_rnDeriv' acK hs,Measure.setLIntegral_rnDeriv' acL hs]
  exact KL s

/-- A common submeasure is bounded by the common part computed with
the actual likelihood ratio. -/
theorem measure_le_likelihood_overlap {J K L : Measure Y}
    [IsFiniteMeasure J] [IsFiniteMeasure K] [IsFiniteMeasure L]
    (KJ : K ≤ J) (KL : K ≤ L) (acL : L ≪ J) :
    K ≤ J.withDensity (fun y => min 1 (L.rnDeriv J y)) := by
  have acK : K ≪ J := Measure.absolutelyContinuous_of_le KJ
  rw [← Measure.withDensity_rnDeriv_eq K J acK]
  apply withDensity_mono
  filter_upwards [Measure.rnDeriv_le_one_of_le KJ,rnDeriv_le_of_measure_le KL acK acL] with y h₁ h₂
  exact le_min h₁ h₂

end Common

section SurvivingExchange

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private theorem invariant_density_exchange_map {μ : Measure X} {T : X → X}
    (tm : Measurable T) (w : X → ℝ≥0∞) (wm : Measurable w) (fixed : ∀ x, w (T x) = w x) :
    (μ.withDensity w).map T = (μ.map T).withDensity w := by
  have pres : MeasurePreserving T μ (μ.map T) := ⟨tm,rfl⟩
  simpa only [fixed] using map_density_composition pres w wm

private theorem common_measure_of_tilt {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} (tm : Measurable T) (r : X → ℝ≥0∞) (rm : Measurable r)
    (tilt : μ.map T = μ.withDensity r) :
    μ ⊓ μ.map T = μ.withDensity (fun x => min 1 (r x)) := by
  let _ : IsFiniteMeasure (μ.map T) := Measure.isFiniteMeasure_map μ T
  let _ : IsFiniteMeasure (μ ⊓ μ.map T) := isFiniteMeasure_of_le μ inf_le_left
  have ac : μ.map T ≪ μ := by
    rw [tilt]
    exact withDensity_absolutelyContinuous _ _
  apply le_antisymm
  · apply (measure_le_likelihood_overlap (K := μ ⊓ μ.map T) inf_le_left inf_le_right ac).trans_eq
    apply withDensity_congr_ae
    have deriv : (μ.map T).rnDeriv μ =ᵐ[μ] r := by
      rw [tilt]
      exact Measure.rnDeriv_withDensity μ rm
    filter_upwards [deriv] with x hx
    rw [hx]
  · refine le_inf ?_ ?_
    · simpa only [withDensity_one] using
        (withDensity_mono (μ := μ) (f := fun x => min 1 (r x)) (g := 1)
          (Eventually.of_forall fun x => show min 1 (r x) ≤ 1 from min_le_left _ _))
    · rw [tilt]
      exact withDensity_mono (Eventually.of_forall fun _ => min_le_right _ _)

private theorem abs_contourOdds_reflect (A : ℝ) : |contourOdds (-A)| = |contourOdds A| := by
  let r := Real.exp (-A)
  have r0 : 0 < r := Real.exp_pos _
  have rinv : Real.exp A = r⁻¹ := by
    dsimp [r]
    rw [← Real.exp_neg,neg_neg]
  have sign : contourOdds (-A) = -contourOdds A := by
    unfold contourOdds
    rw [neg_neg,rinv]
    change (1-r⁻¹)/(1+r⁻¹) = -((1-r)/(1+r))
    field_simp [r0.ne',ne_of_gt (by positivity : 0 < 1+r),ne_of_gt (by positivity : 0 < 1+r⁻¹)] <;> ring
  rw [sign,abs_neg]

private theorem contour_odds_density_sum (A : ℝ) :
    (|contourOdds A|+Real.exp (-A)*|contourOdds A|)+
      (min 1 (Real.exp (-A))+min 1 (Real.exp (-A))) = 1+Real.exp (-A) := by
  let r := Real.exp (-A)
  have r0 : 0 < r := Real.exp_pos _
  have h : (1+r)*|contourOdds A| = |1-r| := by
    have p : 0 < 1+r := by positivity
    change (1+r)*|((1-r)/(1+r))| = _
    rw [abs_div,abs_of_pos p,mul_comm,div_mul_cancel₀ _ p.ne']
  change (|contourOdds A|+r*|contourOdds A|)+(min 1 r+min 1 r) = 1+r
  by_cases hr : r ≤ 1
  · rw [abs_of_nonneg (sub_nonneg.mpr hr)] at h
    rw [min_eq_right hr]
    linarith only [h]
  · have hr' := le_of_not_ge hr
    rw [abs_of_nonpos (sub_nonpos.mpr hr')] at h
    rw [min_eq_left hr']
    linarith only [h]

/-- The odds survivor and the exact common submeasure partition every
exchange-invariant read. The equality holds on each event of that read. -/
theorem contour_exchange_common_partition {μ : Measure X} [IsFiniteMeasure μ]
    (T : X → X) (tm : Measurable T) (A : X → ℝ) (am : Measurable A)
    (tilt : μ.map T = μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-A x))))
    (reflect : ∀ x, A (T x) = -A x)
    (read : X → Y) (readm : Measurable read) (fixed : ∀ x, read (T x) = read x) :
    let common := μ ⊓ μ.map T
    let next := μ.withDensity (fun x => ENNReal.ofReal |contourOdds (A x)|)
    common.map read + next.map read = μ.map read := by
  intro common next
  let r := fun x => ENNReal.ofReal (Real.exp (-A x))
  let v := fun x => ENNReal.ofReal |contourOdds (A x)|
  let c := fun x => min 1 (r x)
  have rm : Measurable r := am.neg.exp.ennreal_ofReal
  have vm : Measurable v := ((continuous_contourOdds.measurable.comp am).abs).ennreal_ofReal
  have cm : Measurable c := measurable_const.min rm
  have shared : common = μ.withDensity c := common_measure_of_tilt tm r rm tilt
  have move : next.map T = μ.withDensity (r*v) := by
    change (μ.withDensity v).map T = _
    rw [invariant_density_exchange_map tm v vm (fun x => by
      simp only [v,reflect,abs_contourOdds_reflect]),tilt,withDensity_mul μ rm vm]
  have identity : (v + r*v) + (c+c) = (1 : X → ℝ≥0∞)+r := by
    funext x
    simp only [Pi.add_apply,Pi.mul_apply,Pi.one_apply,v,r,c,← ENNReal.ofReal_one,
      ← ENNReal.ofReal_min,← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← ENNReal.ofReal_add (abs_nonneg _) (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)),
      ← ENNReal.ofReal_add (le_min zero_le_one (Real.exp_nonneg _))
        (le_min zero_le_one (Real.exp_nonneg _)),
      ← ENNReal.ofReal_add (add_nonneg (abs_nonneg _) (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)))
        (add_nonneg (le_min zero_le_one (Real.exp_nonneg _)) (le_min zero_le_one (Real.exp_nonneg _))),
      ← ENNReal.ofReal_add zero_le_one (Real.exp_nonneg _), contour_odds_density_sum]
  have twice : (next+next.map T)+(common+common) = μ+μ.map T := by
    calc
      _ = (μ.withDensity v+μ.withDensity (r*v))+(μ.withDensity c+μ.withDensity c) := by rw [move,shared]
      _ = μ.withDensity ((v+r*v)+(c+c)) := by
        rw [withDensity_add_left (vm.add (rm.mul vm)),withDensity_add_left vm,withDensity_add_left cm]
      _ = _ := by
        have one : Measurable (1 : X → ℝ≥0∞) := measurable_const
        rw [identity,withDensity_add_left one,withDensity_one,tilt]
  have forget (ν : Measure X) : (ν.map T).map read = ν.map read := by
    rw [Measure.map_map readm tm,show read ∘ T = read from funext fixed]
  have pushed := congrArg (fun ν : Measure X => ν.map read) twice
  simp only [Measure.map_add _ _ readm,forget] at pushed
  ext1 s hs
  have sum := congrArg (fun ν : Measure Y => ν s) pushed
  simp only [Measure.add_apply] at sum
  apply (ENNReal.mul_right_inj (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).mp
  simp only [two_mul, Measure.add_apply]
  exact (show (common.map read) s + (next.map read) s + ((common.map read) s + (next.map read) s) =
      (next.map read) s + (next.map read) s + ((common.map read) s + (common.map read) s) by ac_rfl).trans sum

/-- A cut tilts the surviving law by the actual Wilson likelihood
after retaining all earlier odds. Its greatest common submeasure
has the original survivor density times the acceptance factor. -/
theorem stationary_weighted_involution_common {β : ℝ} (hβ : 0 ≤ β)
    (T : PairedHistory N a n → PairedHistory N a n) (A W : PairedHistory N a n → ℝ)
    (am : Measurable A) (wm : Measurable W) (w0 : ∀ z, 0 ≤ W z) (w1 : ∀ z, W z ≤ 1)
    (pres : let ν := trans n SUtwo a
      let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
      let base := (ρ.prod ρ).prod (Measure.pi fun _ : Fin N => ν.prod ν)
      MeasurePreserving T base base)
    (inv : Function.Involutive T)
    (action : ∀ z, wilsonHistoryDensity (wilsonDirectPairRow β) (T z).1 (T z).2 =
      Real.exp (-A z)*wilsonHistoryDensity (wilsonDirectPairRow β) z.1 z.2)
    (fixed : ∀ z, W (T z) = W z) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let ρ := μ.withDensity (fun z => ENNReal.ofReal (W z))
    (ρ.map T = ρ.withDensity (fun z => ENNReal.ofReal (Real.exp (-A z)))) ∧
    (ρ ⊓ ρ.map T = μ.withDensity (fun z => ENNReal.ofReal (W z * min 1 (Real.exp (-A z))))) := by
  intro μ ρ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  let w z := ENNReal.ofReal (W z)
  let r z := ENNReal.ofReal (Real.exp (-A z))
  have rm : Measurable r := am.neg.exp.ennreal_ofReal
  have wm' : Measurable w := wm.ennreal_ofReal
  have dom : ρ ≤ μ := by
    simpa only [withDensity_one] using
      (withDensity_mono (μ := μ) (f := w) (g := 1) (Eventually.of_forall fun z => by
        change ENNReal.ofReal (W z) ≤ 1
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (w1 z)))
  let _ : IsFiniteMeasure ρ := isFiniteMeasure_of_le μ dom
  have native := stationary_involution_exchange_map hβ T A pres inv action
  have tilt : ρ.map T = ρ.withDensity r := by
    change (μ.withDensity w).map T = _
    rw [invariant_density_exchange_map pres.measurable w wm' (fun z => congrArg ENNReal.ofReal (fixed z)),
      native,← withDensity_mul μ rm wm',← withDensity_mul μ wm' rm,mul_comm r w]
  refine ⟨tilt,?_⟩
  rw [common_measure_of_tilt pres.measurable r rm tilt]
  change (μ.withDensity w).withDensity (fun x => min 1 (r x)) = _
  rw [← withDensity_mul μ wm' (measurable_const.min rm)]
  congr 1
  funext z
  simp only [Pi.mul_apply,w,r,ENNReal.ofReal_mul (w0 z),ENNReal.ofReal_min,ENNReal.ofReal_one]

/-- Every step of an ordered sweep removes the common submeasure
of the current law and its exchanged orientation. On a read fixed
by the sweep, these removed measures and the final survivor add
exactly to the original law. -/
theorem stationary_ordered_survivor_partition {β : ℝ} (hβ : 0 ≤ β) (M : ℕ)
    (A : ℕ → PairedHistory N a n → ℝ) (T : ℕ → PairedHistory N a n → PairedHistory N a n)
    (am : ∀ k < M, Measurable (A k))
    (pres : ∀ k < M,
      let ν := trans n SUtwo a
      let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
      let base := (ρ.prod ρ).prod (Measure.pi fun _ : Fin N => ν.prod ν)
      MeasurePreserving (T k) base base)
    (inv : ∀ k < M, Function.Involutive (T k))
    (action : ∀ k < M, ∀ z,
      wilsonHistoryDensity (wilsonDirectPairRow β) (T k z).1 (T k z).2 =
        Real.exp (-A k z)*wilsonHistoryDensity (wilsonDirectPairRow β) z.1 z.2)
    (earlier : ∀ i k, i < k → k < M → ∀ z, A i (T k z) = A i z)
    (read : PairedHistory N a n → Y) (readm : Measurable read)
    (fixed : ∀ k < M, ∀ z, read (T k z) = read z) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let W k z := ∏ i ∈ Finset.range k, |contourOdds (A i z)|
    let ρ k := μ.withDensity (fun z => ENNReal.ofReal (W k z))
    let common k := ρ k ⊓ (ρ k).map (T k)
    (∀ k < M,
      (ρ k).map (T k) = (ρ k).withDensity (fun z => ENNReal.ofReal (Real.exp (-A k z))) ∧
      common k = μ.withDensity (fun z => ENNReal.ofReal (W k z*min 1 (Real.exp (-A k z)))) ∧
      (common k).map read + (ρ (k+1)).map read = (ρ k).map read) ∧
    ((∑ k ∈ Finset.range M, (common k).map read) + (ρ M).map read = μ.map read) ∧
    (∑ k ∈ Finset.range M, ∫ z,W k z*min 1 (Real.exp (-A k z)) ∂μ) + (∫ z,W M z ∂μ) = 1 := by
  intro μ W ρ common
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  have w0 (k : ℕ) (z : PairedHistory N a n) : 0 ≤ W k z :=
    Finset.prod_nonneg fun _ _ => abs_nonneg _
  have w1 (k : ℕ) (z : PairedHistory N a n) : W k z ≤ 1 :=
    Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ =>
      (abs_contourOdds_le (A i z)).trans (sub_le_self _ (Real.exp_nonneg _)))
  have wm (k : ℕ) (hk : k ≤ M) : Measurable (W k) :=
    Finset.measurable_prod _ fun i hi =>
      (continuous_contourOdds.measurable.comp (am i ((Finset.mem_range.mp hi).trans_le hk))).abs
  have dom (k : ℕ) : ρ k ≤ μ := by
    simpa only [withDensity_one] using (withDensity_mono (μ := μ)
      (f := fun z => ENNReal.ofReal (W k z)) (g := 1) (Eventually.of_forall fun z => by
        change ENNReal.ofReal (W k z) ≤ 1
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (w1 k z)))
  have step (k : ℕ) (hk : k < M) :
      (ρ k).map (T k) = (ρ k).withDensity (fun z => ENNReal.ofReal (Real.exp (-A k z))) ∧
      common k = μ.withDensity (fun z => ENNReal.ofReal (W k z*min 1 (Real.exp (-A k z)))) ∧
      (common k).map read + (ρ (k+1)).map read = (ρ k).map read := by
    have keeps (z : PairedHistory N a n) : W k (T k z) = W k z := by
      unfold W
      exact Finset.prod_congr rfl fun i hi => by rw [earlier i k (Finset.mem_range.mp hi) hk]
    let _ : IsFiniteMeasure (ρ k) := isFiniteMeasure_of_le μ (dom k)
    obtain ⟨tilt,exactCommon⟩ := stationary_weighted_involution_common hβ (T k) (A k) (W k)
      (am k hk) (wm k hk.le) (w0 k) (w1 k) (pres k hk) (inv k hk) (action k hk) keeps
    have reflect (z : PairedHistory N a n) : A k (T k z) = -A k z := by
      let d (z : PairedHistory N a n) := wilsonHistoryDensity (wilsonDirectPairRow β) z.1 z.2
      have once : d (T k z) = Real.exp (-A k z)*d z := action k hk z
      have twice : d z = Real.exp (-A k (T k z))*d (T k z) := by
        simpa only [inv k hk z] using action k hk (T k z)
      have equal : Real.exp (-A k (T k z) + -A k z)*d z = Real.exp 0*d z := by
        rw [Real.exp_add,mul_assoc,← once,← twice,Real.exp_zero,one_mul]
      have p := Real.exp_injective (mul_right_cancel₀
        (pinned_direct_history_density_pos hβ z.1 z.2).ne' equal)
      linarith only [p]
    have next :
        ρ (k+1) = (ρ k).withDensity (fun z => ENNReal.ofReal |contourOdds (A k z)|) := by
      unfold ρ
      have oddsM : Measurable (fun z => ENNReal.ofReal |contourOdds (A k z)|) :=
        (continuous_contourOdds.measurable.comp (am k hk)).abs.ennreal_ofReal
      rw [← withDensity_mul μ (wm k hk.le).ennreal_ofReal oddsM]
      congr 1
      funext z
      simp only [W,Finset.prod_range_succ,Pi.mul_apply,ENNReal.ofReal_mul (w0 k z)]
    refine ⟨tilt,exactCommon,?_⟩
    rw [next]
    exact contour_exchange_common_partition (T k) (pres k hk).measurable (A k)
      (am k hk) tilt reflect read readm (fixed k hk)
  have total (k : ℕ) (hk : k ≤ M) :
      (∑ j ∈ Finset.range k, (common j).map read)+(ρ k).map read = μ.map read := by
    induction k with
    | zero => simp [ρ,W]
    | succ k ih =>
      rw [Finset.sum_range_succ,add_assoc,(step k hk).2.2,ih (Nat.le_of_succ_le hk)]
  refine ⟨step,total M le_rfl,?_⟩
  have mass (f : PairedHistory N a n → ℝ) (fm : Measurable f) (f0 : ∀ z, 0 ≤ f z) :
      ((μ.withDensity (fun z => ENNReal.ofReal (f z))).map read Set.univ).toReal = ∫ z,f z ∂μ := by
    rw [Measure.map_apply readm MeasurableSet.univ,Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← integral_toReal fm.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (f0 _)]
  have μone : μ.map read Set.univ = 1 := by
    rw [Measure.map_apply readm MeasurableSet.univ,Set.preimage_univ,measure_univ]
  have survivorFinite : (ρ M).map read Set.univ ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [μone]; exact ENNReal.one_ne_top) (Measure.map_mono (dom M) readm _)
  have commonFinite (k : ℕ) : (common k).map read Set.univ ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [μone]; exact ENNReal.one_ne_top)
      (Measure.map_mono (inf_le_left.trans (dom k) : common k ≤ μ) readm _)
  have totalMass := congrArg (fun ν : Measure Y => ν Set.univ) (total M le_rfl)
  simp only [Measure.add_apply,Measure.finsetSum_apply,μone] at totalMass
  have equal := congrArg ENNReal.toReal totalMass
  rw [ENNReal.toReal_add (ENNReal.sum_ne_top.mpr fun k _ => commonFinite k) survivorFinite,
    ENNReal.toReal_sum (fun k _ => commonFinite k),ENNReal.toReal_one] at equal
  have paid (k : ℕ) (hk : k ∈ Finset.range M) :
      ((common k).map read Set.univ).toReal = ∫ z,W k z*min 1 (Real.exp (-A k z)) ∂μ := by
    have hk' := Finset.mem_range.mp hk
    rw [(step k hk').2.1]
    exact mass _ ((wm k hk'.le).mul (measurable_const.min (am k hk').neg.exp))
      (fun z => mul_nonneg (w0 k z) (le_min zero_le_one (Real.exp_nonneg _)))
  rw [Finset.sum_congr rfl paid,mass _ (wm M le_rfl) (w0 M)] at equal
  exact equal

end SurvivingExchange

/-- An observable overlap retains at least the genuine fine common
mass. Its weighting can depend on both observations of the exchange. -/
theorem recut_shell_likelihood_overlap {X : Type*} [MeasurableSpace X]
    {π : PairedHistory N a n → X} (πm : Measurable π) {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (U : ShellInteriorField R → Thread SUtwo a n)
    (Um : Measurable U) (noParent : ∀ e : Tile a n, (0,e) ∉ R) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let read := recutShellPair π R U
    let J := μ.map read
    let Jrev := J.map Prod.swap
    (μ.withDensity (fun z => ENNReal.ofReal (min 1
      (Real.exp (-selectedShellLogAction β R U z))))).map read ≤
        J.withDensity (fun xy => min 1 (Jrev.rnDeriv J xy)) := by
  intro μ read J Jrev
  have rm : Measurable read := recut_shell_pair_measurable πm hβ R U Um
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  let _ : IsFiniteMeasure J := Measure.isFiniteMeasure_map μ read
  let _ : IsFiniteMeasure Jrev := Measure.isFiniteMeasure_map J Prod.swap
  let A := selectedShellLogAction β R U
  let K := (μ.withDensity fun z => ENNReal.ofReal (min 1 (Real.exp (-A z)))).map read
  have KJ : K ≤ J := by
    refine Measure.map_mono ?_ rm
    have b : μ.withDensity (fun z => ENNReal.ofReal (min 1 (Real.exp (-A z)))) ≤ μ.withDensity 1 :=
      withDensity_mono (Filter.Eventually.of_forall fun z => by
        change ENNReal.ofReal (min 1 (Real.exp (-A z))) ≤ 1
        simp)
    simpa only [withDensity_one] using b
  have rev : Jrev = (μ.withDensity fun z => ENNReal.ofReal (Real.exp (-A z))).map read :=
    recut_shell_reverse_law πm hβ R U Um noParent
  have KL : K ≤ Jrev := by
    rw [rev]
    exact Measure.map_mono (withDensity_mono (Filter.Eventually.of_forall fun _ =>
      ENNReal.ofReal_le_ofReal (min_le_right _ _))) rm
  have acL : Jrev ≪ J := by
    rw [rev]
    exact (withDensity_absolutelyContinuous _ _).map rm
  let _ : IsFiniteMeasure K := ⟨(KJ Set.univ).trans_lt (measure_lt_top J _)⟩
  exact measure_le_likelihood_overlap KJ KL acL

private theorem likelihoodOverlap_le {Y : Type*} [MeasurableSpace Y] (J L : Measure Y) :
    J.withDensity (fun y => min 1 (L.rnDeriv J y)) ≤ J := by
  calc
    _ ≤ J.withDensity 1 := withDensity_mono (Filter.Eventually.of_forall fun _ => min_le_left _ _)
    _ = _ := withDensity_one

/-- A weighted fine action bound pays genuine common mass in the
recut transition law, with its projected likelihood. -/
theorem recut_shell_payment_from_fine_mean {X : Type*} [MeasurableSpace X]
    {π : PairedHistory N a n → X} (πm : Measurable π) {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (U : ShellInteriorField R → Thread SUtwo a n)
    (Um : Measurable U) (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (weight : X × X → ℝ) (wb : BM weight) (w0 : ∀ xy, 0 ≤ weight xy) (C : ℝ) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let read := recutShellPair π R U
    let A := selectedShellLogAction β R U
    let J := μ.map read
    let Jrev := J.map Prod.swap
    let mass := ∫ xy,weight xy ∂J
    (∫ z,(weight ∘ read) z*|A z| ∂μ) ≤ C*mass →
      mass*Real.exp (-C) ≤ ∫ xy,weight xy*(min 1 (Jrev.rnDeriv J xy)).toReal ∂J := by
  intro μ read A J Jrev mass mean
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  have rm : Measurable read := recut_shell_pair_measurable πm hβ R U Um
  let _ : IsProbabilityMeasure J := ⟨by
    change (μ.map read) Set.univ = 1
    rw [Measure.map_apply rm MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  let W := weight ∘ read
  have Wb : BM W := Replica.bm_comp wb rm
  have W0 (z : PairedHistory N a n) : 0 ≤ W z := w0 (read z)
  have ab := selected_shell_log_action_bm hβ R U Um
  have absB : BM (fun z => |A z|) := by
    obtain ⟨B,hB⟩ := ab.2
    exact ⟨ab.1.abs,B,fun z => by simpa only [abs_abs] using hB z⟩
  have mass_eq : mass = ∫ z,W z ∂μ :=
    integral_map (μ := μ) rm.aemeasurable wb.1.aestronglyMeasurable
  rw [mass_eq] at mean ⊢
  have paid := contour_paid_mass_from_mean (μ := μ) Wb absB W0 mean
  let fine (z : PairedHistory N a n) := min 1 (Real.exp (-A z))
  let fm := μ.withDensity (fun z => ENNReal.ofReal (fine z))
  let cm := J.withDensity (fun xy => min 1 (Jrev.rnDeriv J xy))
  have leq : fm.map read ≤ cm := recut_shell_likelihood_overlap πm hβ R U Um noParent
  let _ : Nonempty (X × X) := ⟨read (1 : PairedHistory N a n)⟩
  have wi : Integrable weight cm := wb.int.mono_measure (likelihoodOverlap_le J Jrev)
  have compare := integral_mono_measure leq (Filter.Eventually.of_forall w0) wi
  have wf : AEStronglyMeasurable weight (fm.map read) := wb.1.aestronglyMeasurable
  rw [integral_map (μ := fm) rm.aemeasurable wf] at compare
  have fine0 (z : PairedHistory N a n) : 0 ≤ fine z :=
    le_min zero_le_one (Real.exp_pos _).le
  have fineM : Measurable (fun z => ENNReal.ofReal (fine z)) :=
    (measurable_const.min ab.1.neg.exp).ennreal_ofReal
  have coM : Measurable (fun xy => min 1 (Jrev.rnDeriv J xy)) :=
    measurable_const.min (Jrev.measurable_rnDeriv J)
  change (∫ z,W z ∂μ.withDensity (fun z => ENNReal.ofReal (fine z))) ≤
      ∫ xy,weight xy ∂J.withDensity (fun xy => min 1 (Jrev.rnDeriv J xy)) at compare
  rw [integral_withDensity_eq_integral_toReal_smul fineM (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul coM (Filter.Eventually.of_forall fun _ =>
      (min_le_left _ _).trans_lt ENNReal.one_lt_top)] at compare
  simp_rw [ENNReal.toReal_ofReal (fine0 _),smul_eq_mul,mul_comm] at compare
  have fastB : BM (fun z => Real.exp (-|A z|)) := by
    refine ⟨ab.1.abs.neg.exp,1,fun z => ?_⟩
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  have fineB : BM fine := by
    refine ⟨measurable_const.min ab.1.neg.exp,1,fun z => ?_⟩
    rw [abs_of_nonneg (fine0 z)]
    exact min_le_left _ _
  have point (z : PairedHistory N a n) : Real.exp (-|A z|) ≤ fine z :=
    le_min (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))
      (Real.exp_le_exp.mpr (neg_le_neg (le_abs_self _)))
  have step := integral_mono (μ := μ) (Wb.mul fastB).int (Wb.mul fineB).int
    (fun z => mul_le_mul_of_nonneg_left (point z) (W0 z))
  rw [mul_comm]
  exact paid.trans (step.trans (by simpa only [mul_comm] using compare))

/-- The full native fine-mask action pays for common mass after recutting.
The same original fine measure controls the held returns and curvature. -/
theorem recut_shell_payment_from_native_cut {X : Type*} [MeasurableSpace X]
    {π : PairedHistory N a n → X} (πm : Measurable π) {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (F : HeldShellForest R)
    (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (weight : X × X → ℝ) (wb : BM weight) (w0 : ∀ xy, 0 ≤ weight xy) (C : ℝ) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let read := recutShellPair π R F.frame
    let J := μ.map read
    let Jrev := J.map Prod.swap
    let mass := ∫ xy,weight xy ∂J
    nativeHeldCutActionBill β μ R F (weight ∘ read) ≤ C*mass →
      mass*Real.exp (-C) ≤ ∫ xy,weight xy*(min 1 (Jrev.rnDeriv J xy)).toReal ∂J := by
  intro μ read J Jrev mass budget
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  have rm : Measurable read := recut_shell_pair_measurable πm hβ R F.frame F.continuous_frame.measurable
  have mean := native_held_cut_action_mean hβ μ R F (weight ∘ read)
    (Replica.bm_comp wb rm) (fun w => w0 (read w))
  exact recut_shell_payment_from_fine_mean πm hβ R F.frame F.continuous_frame.measurable
    noParent weight wb w0 C (mean.trans budget)

/-- The fine-to-recut action discrepancy and the recut action mean
give a joint payment bound. The residual is measured on the original
fine law, so the estimate requires no pointwise density comparison. -/
theorem recut_shell_payment_from_action_residual {X : Type*} [MeasurableSpace X]
    {π : PairedHistory N a n → X} (πm : Measurable π) {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (U : ShellInteriorField R → Thread SUtwo a n)
    (Um : Measurable U) (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (weight proxy : X → ℝ) (wb : BM weight) (pb : BM proxy)
    (w0 : ∀ xy, 0 ≤ weight xy) (bound : ℝ) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let read := recutShellPair π R U
    let A := selectedShellLogAction β R U
    let J := μ.map read
    let Jrev := J.map Prod.swap
    let residual := ∫ z,weight (π z)*|A z-proxy (π z)| ∂μ
    let mass := ∫ z,weight (π z) ∂μ
    (∫ xy,weight xy*|proxy xy| ∂μ.map π) ≤ bound →
      0 < mass →
      mass*Real.exp (-((bound+residual)/mass)) ≤
        ∫ xy,weight xy.1*(min 1 (Jrev.rnDeriv J xy)).toReal ∂J := by
  intro μ read A J Jrev residual mass cap mass0
  have rm : Measurable read := recut_shell_pair_measurable πm hβ R U Um
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  have mass_eq : (∫ xy,weight xy.1 ∂J) = mass :=
    integral_map (μ := μ) rm.aemeasurable (wb.1.comp measurable_fst).aestronglyMeasurable
  have ref := integral_map (μ := μ) πm.aemeasurable (wb.1.mul pb.1.abs).aestronglyMeasurable
  let W := weight ∘ π
  let C := proxy ∘ π
  have Wb : BM W := Replica.bm_comp wb πm
  have ab := selected_shell_log_action_bm hβ R U Um
  have Cb : BM C := Replica.bm_comp pb πm
  have absB {f : PairedHistory N a n → ℝ} (fb : BM f) : BM (fun z => |f z|) := by
    obtain ⟨B,hB⟩ := fb.2
    exact ⟨fb.1.abs,B,fun z => by simpa only [abs_abs] using hB z⟩
  have er := Wb.mul (absB (ab.sub Cb))
  have refB := Wb.mul (absB Cb)
  have comp := integral_mono (μ := μ) (Wb.mul (absB ab)).int (er.int.add refB.int) fun z => by
    have h : |A z| ≤ |A z-C z|+|C z| := by
      simpa only [sub_add_cancel] using abs_add_le (A z-C z) (C z)
    change W z*|A z| ≤ W z*|A z-C z|+W z*|C z|
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h (w0 (π z))
  simp only [Pi.add_apply] at comp
  rw [integral_add er.int refB.int] at comp
  have combined : (∫ z,W z*|A z| ∂μ) ≤ ((bound+residual)/mass)*mass := by
    rw [div_mul_cancel₀ _ mass0.ne']
    have ref' : (∫ x,weight x*|proxy x| ∂μ.map π) = ∫ z,W z*|C z| ∂μ := ref
    exact comp.trans (by change residual + (∫ z,W z*|C z| ∂μ) ≤ _
                         rw [← ref',add_comm residual]
                         linarith only [cap])
  have payment := recut_shell_payment_from_fine_mean πm hβ R U Um noParent
    (fun xy => weight xy.1) (Replica.bm_comp wb measurable_fst) (fun xy => w0 xy.1)
    ((bound+residual)/mass) (by rwa [mass_eq])
  change (∫ xy,weight xy.1 ∂J)*Real.exp (-((bound+residual)/mass)) ≤
    ∫ xy,weight xy.1*(min 1 (Jrev.rnDeriv J xy)).toReal ∂J at payment
  rw [mass_eq] at payment
  exact payment


set_option maxHeartbeats 1400000 in
/-- The Pisot recut estimate enters an actual projected likelihood
payment. The remaining cost is a weighted discrepancy against the
signed action of the physical fine exchange. -/
theorem wilson_box_pisot_induced_payment (sigma : PisotSpec.Subst 4)
    {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (hn : 2 ≤ n.val) (hN : 0 < N)
    (times : Finset (Fin (N+1))) (box : Flat a → Finset (Per n))
    (noParent : 0 ∉ times) (buffer : Fin.last N ∉ times)
    (proper : ∀ d, ∃ x : Per n, x ∉ box d) :
    let Rc := pinnedBoxRegion times box
    let hold := wilsonBoxHeldOccurrence times box noParent buffer
    ∃ (F : HeldShellForest Rc) (origin : Row a n) (k : ℕ) (B : ℝ), 0 < k ∧ 0 ≤ B ∧
      ∀ m : ℕ, ∃ (t : Cover) (M : ℕ), ∀ (nf : Side) (Nf : ℕ), M < nf.val → M ≤ Nf →
        ∀ {β : ℝ}, 1 ≤ β → ∀ (W : PairedHistory N a n → ℝ), BM W →
          (∀ z, 0 ≤ W z) → (∀ z, W z ≤ 1) →
          let π := refinedWilsonHistory (N := N) (nf := nf) (Nf := Nf) sigma m t origin
          let μ := wilsonStationaryPairPathLaw (a := a) (n := nf) β Nf
          let mass := ∫ z,W (π z) ∂μ
          let active := (Finset.univ : Finset (pinnedCutInteractions Rc)).filter
            (fun i => (hold i).1 ∉ F.parentOccurrences)
          let rate := B*((1/2)^(m/k))^2
          let bound := rate+2*Real.sqrt (rate*(4*β*(active.card:ℝ)*mass/lambda^(2*m)))
          refinedWilsonHistoryRecorded sigma m t origin N nf Nf ∧
          ∀ (Rf : Finset (PinnedLink Nf a nf)) (U : ShellInteriorField Rf → Thread SUtwo a nf),
            Measurable U → (∀ e : Tile a nf, (0,e) ∉ Rf) →
            let read := recutShellPair π Rf U
            let J := μ.map read
            let Jrev := J.map Prod.swap
            let proxy (x : PairedHistory N a n) := selectedShellLogAction β Rc F.frame x / lambda^(2*m)
            let residual :=
              ∫ z,W (π z)*|selectedShellLogAction β Rf U z-proxy (π z)| ∂μ
            0 < mass →
              mass*Real.exp (-((bound+residual)/mass)) ≤
                ∫ xy,W xy.1*(min 1 (Jrev.rnDeriv J xy)).toReal ∂J := by
  classical
  intro Rc hold
  obtain ⟨F,origin,k,B,k0,B0,H⟩ :=
    wilson_box_pisot_recut_crossing_thermal sigma pisot irreducible lengths hn hN
      times box noParent buffer proper
  refine ⟨F,origin,k,B,k0,B0,fun m => ?_⟩
  obtain ⟨t,M,H⟩ := H m
  refine ⟨t,M,fun nf Nf hnf hNf β hβ W wb W0 W1 => ?_⟩
  intro π μ mass active rate bound
  have πm : Measurable π := (continuous_refined_wilson_history sigma m t origin).measurable
  have place := H nf Nf hnf hNf hβ W wb W0 W1
  refine ⟨place.1,?_⟩
  intro Rf U Um free read J Jrev proxy residual mass0
  have scale_pos : 0 < lambda^(2*m) := pow_pos (zero_lt_one.trans pisot.2.1) _
  have ab := selected_shell_log_action_bm (zero_le_one.trans hβ) Rc F.frame F.continuous_frame.measurable
  have pb : BM proxy := by
    obtain ⟨C,hC⟩ := ab.2
    refine ⟨ab.1.div_const _,C/lambda^(2*m),fun x => ?_⟩
    unfold proxy
    rw [abs_div,abs_of_pos scale_pos]
    exact div_le_div_of_nonneg_right (hC x) scale_pos.le
  have mass_eq : (∫ z,W z ∂μ.map π) = mass :=
    integral_map (μ := μ) πm.aemeasurable wb.1.aestronglyMeasurable
  have action := place.2.2
  change (∫ x,W x*|selectedShellLogAction β Rc F.frame x| ∂μ.map π)/lambda^(2*m) ≤
    rate+2*Real.sqrt (rate*(4*β*(active.card:ℝ)*(∫ x,W x ∂μ.map π)/lambda^(2*m))) at action
  rw [mass_eq] at action
  apply recut_shell_payment_from_action_residual πm (zero_le_one.trans hβ) Rf U Um free
    W proxy wb pb W0 bound _ mass0
  change (∫ x,W x*|selectedShellLogAction β Rc F.frame x/lambda^(2*m)| ∂μ.map π) ≤ bound
  simp_rw [abs_div,abs_of_pos scale_pos,← mul_div_assoc]
  rw [integral_div]
  exact action


/-- The recorded address of a spatial fine edge of a recut route. -/
def wilsonFineHistoryAddress (l : Edge (Site n)) (space : l.2 ≠ a)
    (recorded : (l.1 a).val < N+1) : PinnedLink N a n :=
  (⟨(l.1 a).val,recorded⟩,(drop a l.1,⟨l.2,space⟩))

theorem fine_history_spatial_read (z : PairedHistory N a n) (l : Edge (Site n))
    (space : l.2 ≠ a) (recorded : (l.1 a).val < N+1) :
    HeldShellForest.nativeHistoryLinks z.1 z.2 l =
      pinnedHistoryLink z.1 z.2 (wilsonFineHistoryAddress l space recorded) := by
  let s : Fin (N+1) := ⟨(l.1 a).val,recorded⟩
  let e : Tile a n := (drop a l.1,⟨l.2,space⟩)
  simp only [HeldShellForest.nativeHistoryLinks,stationaryHistoryTorusField,chain,dif_neg space,dif_pos recorded]
  change ((Fin.cons (α := fun _ => Leaf SUtwo a n) z.1.1 (fun i => (z.2 i).1) s) e,
    (Fin.cons (α := fun _ => Leaf SUtwo a n) z.1.2 (fun i => (z.2 i).2) s) e) = pinnedHistoryLink z.1 z.2 (s,e)
  induction s using Fin.cases <;> rfl

theorem fine_history_time_read (z : PairedHistory N a n) (x : Site n) :
    HeldShellForest.nativeHistoryLinks z.1 z.2 (x,a) = 1 := by
  simp [HeldShellForest.nativeHistoryLinks,stationaryHistoryTorusField,chain]

private theorem travel_pair_swap (V : Links (Per n) WilsonPairedLink) (x : Site n) (w : Walk) :
    travel (fun e => (V e).swap) x w = (travel V x w).swap := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih =>
    simp only [travel,ih,Step.read]
    split <;> rfl

/-- All spatial occurrences of the ordered route have the specified
side of the fine cut. Axial time edges already have identity values. -/
def WilsonFineRouteColor (R : Finset (PinnedLink N a n)) (x : Site n) (w : Walk) (held : Bool) : Prop :=
  ∀ l ∈ returnReadLinks x w, ∀ space : l.2 ≠ a,
    ∃ recorded : (l.1 a).val < N+1, (wilsonFineHistoryAddress l space recorded ∈ R ↔ held = true)

def fineExchangeRouteFrame (u : Thread SUtwo a n) (x : Site n) : WilsonPairedLink :=
  ((u (drop a x))⁻¹,u (drop a x))

private theorem fine_route_exchange_read_of_links (R : Finset (PinnedLink N a n))
    (u : Thread SUtwo a n) (z z' : PairedHistory N a n)
    (linkExchange : ∀ v : PinnedLink N a n,
      let p := pinnedHistoryLink z.1 z.2 v
      pinnedHistoryLink z'.1 z'.2 v = if v ∈ R then p else
        ((u v.2.1)⁻¹*p.2*u (forward a v.2.1 v.2.2),
          u v.2.1*p.1*(u (forward a v.2.1 v.2.2))⁻¹))
    (x : Site n) (w : Walk) (held : Bool) (color : WilsonFineRouteColor R x w held) :
    let V := HeldShellForest.nativeHistoryLinks z.1 z.2
    let V' := HeldShellForest.nativeHistoryLinks z'.1 z'.2
    let frame := fineExchangeRouteFrame u
    travel V' x w = if held then travel V x w
      else frame x * (travel V x w).swap * (frame (stop x w))⁻¹ := by
  classical
  intro V V' frame
  cases held with
  | true =>
    rw [if_pos rfl]
    apply return_travel_eq_of_agree_links
    intro l mem
    obtain ⟨y,d⟩ := l
    by_cases space : d ≠ a
    · obtain ⟨s,mask⟩ := color (y,d) mem space
      have inside := mask.mpr rfl
      have step := linkExchange
        (wilsonFineHistoryAddress (y,d) space s)
      dsimp only at step
      rw [if_pos inside] at step
      exact (fine_history_spatial_read z' (y,d) space s).trans
        (step.trans (fine_history_spatial_read z (y,d) space s).symm)
    · have axial : d = a := by simpa using space
      subst d
      exact (fine_history_time_read z' y).trans (fine_history_time_read z y).symm
  | false =>
    simp only [Bool.false_eq_true,if_false]
    calc
      _ = travel (Lattice.gauge frame (fun l => (V l).swap)) x w := by
        apply return_travel_eq_of_agree_links
        intro l mem
        obtain ⟨y,d⟩ := l
        by_cases space : d ≠ a
        · obtain ⟨s,mask⟩ := color (y,d) mem space
          have outside : wilsonFineHistoryAddress (y,d) space s ∉ R := fun h =>
            Bool.noConfusion (mask.mp h)
          have step := linkExchange
            (wilsonFineHistoryAddress (y,d) space s)
          dsimp only at step
          rw [if_neg outside] at step
          have last : drop a (y+YM.Lattice.step d) = forward a (drop a y) ⟨d,space⟩ := by
            calc
              _ = drop a (plane a (y a) (drop a y)+YM.Lattice.step d) := by rw [plane_from]
              _ = _ := by rw [Slice.shift (p := ⟨d,space⟩),dropped]
          change V' (y,d) = frame y * (V (y,d)).swap * (frame (y+YM.Lattice.step d))⁻¹
          dsimp only [V',V]
          rw [fine_history_spatial_read z' (y,d) space s, fine_history_spatial_read z (y,d) space s]
          dsimp only [frame, fineExchangeRouteFrame]
          rw [last]
          apply Prod.ext
          · simpa only [Prod.fst_mul,Prod.fst_inv,Prod.fst_swap,inv_inv,wilsonFineHistoryAddress] using congrArg Prod.fst step
          · simpa only [Prod.snd_mul,Prod.snd_inv,Prod.snd_swap,wilsonFineHistoryAddress] using congrArg Prod.snd step
        · have axial : d = a := by simpa using space
          subst d
          have same : drop a (y+step a) = drop a y := by
            calc
              _ = drop a (plane a (y a) (drop a y)+step a) := by rw [plane_from]
              _ = _ := by rw [lift_time,dropped]
          change V' (y,a) = frame y * (V (y,a)).swap * (frame (y+step a))⁻¹
          dsimp only [V',V]
          rw [fine_history_time_read z' y,fine_history_time_read z y]
          change (1:WilsonPairedLink) = frame y*1*(frame (y+step a))⁻¹
          dsimp only [frame, fineExchangeRouteFrame]
          rw [same,mul_one,mul_inv_cancel]
      _ = _ := by rw [travel_gauge,travel_pair_swap]

/-- An ordered route fully on one side of the native cut transforms
as one link. The exterior frame telescopes to its two endpoints. -/
theorem fine_route_exchange_read (R : Finset (PinnedLink N a n))
    (U : ShellInteriorField R → Thread SUtwo a n) (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (z : PairedHistory N a n) (x : Site n) (w : Walk) (held : Bool)
    (color : WilsonFineRouteColor R x w held) :
    let z' := exchangeSelectedShell R U z
    let V := HeldShellForest.nativeHistoryLinks z.1 z.2
    let V' := HeldShellForest.nativeHistoryLinks z'.1 z'.2
    let frame := fineExchangeRouteFrame (U ((joinStationaryShell R).symm z).1)
    travel V' x w = if held then travel V x w
      else frame x * (travel V x w).swap * (frame (stop x w))⁻¹ := by
  exact fine_route_exchange_read_of_links R (U ((joinStationaryShell R).symm z).1)
    z (exchangeSelectedShell R U z) (exchange_selected_shell_link_read R U noParent z)
    x w held color


/-- A pinned exchange leaves the parent fixed and exchanges the chosen
free links in a common frame selected from that parent. -/
def exchangeParentFramedHistory (u : Thread SUtwo a n) (E : Finset (PinnedLink N a n))
    (q : Fin N → WilsonSlicePair a n) : Fin N → WilsonSlicePair a n :=
  pinnedStripRepaint u (exchangePinnedHistory E (pinnedStripRepaint u⁻¹ q))

set_option maxHeartbeats 1000000 in
theorem parent_framed_history_link_read (u : Thread SUtwo a n)
    (E : Finset (PinnedLink N a n)) (parent : ∀ e : Tile a n, (0,e) ∉ E)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) (v : PinnedLink N a n) :
    let x := pinnedHistoryLink p q v
    pinnedHistoryLink p (exchangeParentFramedHistory u E q) v =
      if v ∈ (Finset.univ \ E) then x else
        ((u v.2.1)⁻¹*x.2*u (forward a v.2.1 v.2.2),
          u v.2.1*x.1*(u (forward a v.2.1 v.2.2))⁻¹) := by
  classical
  have safe : Disjoint E (pinnedDisagreement N (pinnedStripRepaintPair u⁻¹ p)) := by
    refine Finset.disjoint_left.mpr ?_
    rintro ⟨s,e⟩ hv hbad
    have zero : s = 0 := (Finset.mem_filter.mp hbad).2.1
    subst s
    exact parent e hv
  rcases v with ⟨s,e⟩
  induction s using Fin.cases with
  | zero =>
    simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,parent,not_false_eq_true,if_true]
    rfl
  | succ j =>
    let y := pinnedHistoryLink (pinnedStripRepaintPair u⁻¹ p)
          (exchangePinnedHistory E (pinnedStripRepaint u⁻¹ q)) (j.succ,e)
    change (y.1,u e.1*y.2*(u (forward a e.1 e.2))⁻¹) = _
    have formula := pinnedHistoryLink_exchange (pinnedStripRepaintPair u⁻¹ p)
      (pinnedStripRepaint u⁻¹ q) E safe (j.succ,e)
    by_cases h : (j.succ,e) ∈ E
    · simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,h,not_true_eq_false,if_false]
      dsimp only [y]
      rw [formula,if_pos h]
      simp only [pinnedHistoryLink,Fin.cons_succ,pinnedStripRepaint,pinnedStripRepaintPair,
        repaint,Pi.inv_apply,inv_inv,Prod.fst_swap,Prod.snd_swap]
    · simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,h,not_false_eq_true,if_true]
      dsimp only [y]
      rw [formula,if_neg h]
      simp only [pinnedHistoryLink,Fin.cons_succ,pinnedStripRepaint,pinnedStripRepaintPair,
        repaint,Pi.inv_apply,inv_inv]
      apply Prod.ext
      · rfl
      · group

theorem fine_route_parent_framed_exchange_read (u : Thread SUtwo a n)
    (E : Finset (PinnedLink N a n)) (parent : ∀ e : Tile a n, (0,e) ∉ E)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (x : Site n) (w : Walk) (held : Bool)
    (color : WilsonFineRouteColor (Finset.univ \ E) x w held) :
    let V := HeldShellForest.nativeHistoryLinks p q
    let V' := HeldShellForest.nativeHistoryLinks p (exchangeParentFramedHistory u E q)
    let frame := fineExchangeRouteFrame u
    travel V' x w = if held then travel V x w
      else frame x * (travel V x w).swap * (frame (stop x w))⁻¹ :=
  fine_route_exchange_read_of_links (Finset.univ \ E) u (p,q)
    (p,exchangeParentFramedHistory u E q) (parent_framed_history_link_read u E parent p q)
    x w held color

/-- The exact transported reading of one recut address under the
physical fine exchange, whenever its route stays on one cut side. -/
theorem refined_wilson_link_exchange_read (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover)
    (b : Row a n) {nf : Side} {Nf : ℕ} (z : PairedHistory Nf a nf)
    (Rf : Finset (PinnedLink Nf a nf)) (U : ShellInteriorField Rf → Thread SUtwo a nf)
    (noParent : ∀ e : Tile a nf, (0,e) ∉ Rf) (v : PinnedLink N a n) (held : Bool) :
    let route := refinedWilsonReadRoute sigma m t b nf v
    WilsonFineRouteColor Rf route.1 route.2 held →
      let π := refinedWilsonHistory (N := N) sigma m t b z
      let π' := refinedWilsonHistory (N := N) sigma m t b (exchangeSelectedShell Rf U z)
      let V := pinnedHistoryLink π.1 π.2 v
      let frame := fineExchangeRouteFrame (U ((joinStationaryShell Rf).symm z).1)
      pinnedHistoryLink π'.1 π'.2 v = if held then V
        else frame route.1 * V.swap * (frame (stop route.1 route.2))⁻¹ := by
  intro route color π π' V frame
  rw [show pinnedHistoryLink π'.1 π'.2 v = _ from
    refined_wilson_history_link_read sigma m t b (exchangeSelectedShell Rf U z) v]
  have p := fine_route_exchange_read Rf U noParent z route.1 route.2 held color
  exact p.trans (by rw [show V = _ from refined_wilson_history_link_read sigma m t b z v])


/-- The recorded spatial addresses that actually occur in an ordered
fine route. Temporal unit links need no exchange color. -/
def wilsonFineRouteSupport (N : ℕ) (a : Axis) (x : Site n) (w : Walk) : Finset (PinnedLink N a n) := by
  classical
  exact Finset.univ.filter fun v =>
    ∃ l ∈ returnReadLinks x w, ∃ (space : l.2 ≠ a) (time : (l.1 a).val < N+1),
      wilsonFineHistoryAddress l space time = v

private theorem fine_route_color_of_support (Rf : Finset (PinnedLink N a n)) (x : Site n) (w : Walk)
    (held : Bool) (recorded : ∀ l ∈ returnReadLinks x w, (l.1 a).val < N+1)
    (mask : ∀ v ∈ wilsonFineRouteSupport N a x w, (v ∈ Rf ↔ held = true)) :
    WilsonFineRouteColor Rf x w held := by
  classical
  intro l ml space
  have s := recorded l ml
  refine ⟨s,mask _ ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,ml,space,s,rfl⟩

/-- The union of physical fine reads of the indicated coarse
coordinates. Occurrences sharing an address must share its color. -/
def refinedWilsonSupport (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover)
    (b : Row a n) (nf : Side) (Nf : ℕ) (S : Finset (PinnedLink N a n)) :
    Finset (PinnedLink Nf a nf) := by
  classical
  exact S.biUnion fun v =>
    let route := refinedWilsonReadRoute sigma m t b nf v
    wilsonFineRouteSupport Nf a route.1 route.2

/-- A uniform exchange color exists precisely when the two families
of actual reads have disjoint spatial support. -/
theorem existence_of_refined_shell_mask (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover)
    (b : Row a n) (nf : Side) (Nf : ℕ) (Rc : Finset (PinnedLink N a n)) :
    let held := refinedWilsonSupport sigma m t b nf Nf Rc
    let exterior := refinedWilsonSupport sigma m t b nf Nf (Finset.univ \ Rc)
    (∃ Rf : Finset (PinnedLink Nf a nf), held ⊆ Rf ∧ Disjoint exterior Rf) ↔
      Disjoint exterior held := by
  intro held exterior
  exact ⟨fun ⟨_,subset,apart⟩ => apart.mono_right subset,fun apart => ⟨held,fun _ mem => mem,apart⟩⟩

/-- For a pure-color lift, the canonical mask is the union of the
held read addresses. Its exterior reads visibly swap with the
transported fine endpoint frames. -/
theorem refined_shell_mask_reads (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover)
    (b : Row a n) (Rc : Finset (PinnedLink N a n)) {nf : Side} {Nf : ℕ}
    (recorded : refinedWilsonHistoryRecorded sigma m t b N nf Nf) :
    let Rf := refinedWilsonSupport sigma m t b nf Nf Rc
    let exterior := refinedWilsonSupport sigma m t b nf Nf (Finset.univ \ Rc)
    Disjoint exterior Rf →
      (∀ e : Tile a nf, (0,e) ∉ Rf) →
      ∀ (U : ShellInteriorField Rf → Thread SUtwo a nf) (z : PairedHistory Nf a nf)
        (v : PinnedLink N a n),
        let route := refinedWilsonReadRoute sigma m t b nf v
        let π := refinedWilsonHistory (N := N) sigma m t b z
        let π' := refinedWilsonHistory (N := N) sigma m t b (exchangeSelectedShell Rf U z)
        let V := pinnedHistoryLink π.1 π.2 v
        let frame := fineExchangeRouteFrame (U ((joinStationaryShell Rf).symm z).1)
        pinnedHistoryLink π'.1 π'.2 v = if v ∈ Rc then V
          else frame route.1 * V.swap * (frame (stop route.1 route.2))⁻¹ := by
  classical
  intro Rf exterior apart free U z v route π π' V frame
  have s : ∀ l ∈ returnReadLinks route.1 route.2, (l.1 a).val < Nf+1 :=
    fun l mem => (recorded v.1 v.2 l mem).trans (Nat.lt_succ_self Nf)
  by_cases inside : v ∈ Rc
  · have colors : WilsonFineRouteColor Rf route.1 route.2 true := by
      apply fine_route_color_of_support Rf route.1 route.2 true s
      intro l hl
      exact ⟨fun _ => rfl,fun _ => Finset.mem_biUnion.mpr ⟨v,inside,hl⟩⟩
    rw [if_pos inside]
    exact refined_wilson_link_exchange_read sigma m t b z Rf U free v true colors
  · have colors : WilsonFineRouteColor Rf route.1 route.2 false := by
      apply fine_route_color_of_support Rf route.1 route.2 false s
      intro l hl
      have hl' : l ∈ exterior :=
        Finset.mem_biUnion.mpr ⟨v,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,inside⟩,hl⟩
      exact ⟨fun h => (Finset.disjoint_left.mp apart hl' h).elim,fun h => Bool.noConfusion h⟩
    rw [if_neg inside]
    exact refined_wilson_link_exchange_read sigma m t b z Rf U free v false colors


private theorem paired_history_eq_of_reads (p q : PairedHistory N a n)
    (h : ∀ v, pinnedHistoryLink p.1 p.2 v = pinnedHistoryLink q.1 q.2 v) : p = q := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · funext e
    exact congrArg Prod.fst (h (0,e))
  · funext e
    exact congrArg Prod.snd (h (0,e))
  · funext j
    refine Prod.ext ?_ ?_
    · funext e
      exact congrArg Prod.fst (h (j.succ,e))
    · funext e
      exact congrArg Prod.snd (h (j.succ,e))

/-- A pure-color mask and compatible endpoint frames give an actual
lift of the coarse exchange. The two tests are expressed on the
recorded refined routes of the recut, including their time legs. -/
theorem refined_shell_exchange_intertwines (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover)
    (b : Row a n) (Rc : Finset (PinnedLink N a n)) {nf : Side} {Nf : ℕ}
    (recorded : refinedWilsonHistoryRecorded sigma m t b N nf Nf)
    (freec : ∀ e : Tile a n, (0,e) ∉ Rc) :
    let Rf := refinedWilsonSupport sigma m t b nf Nf Rc
    let exterior := refinedWilsonSupport sigma m t b nf Nf (Finset.univ \ Rc)
    Disjoint exterior Rf →
      (∀ e : Tile a nf, (0,e) ∉ Rf) →
      ∀ (U : ShellInteriorField Rf → Thread SUtwo a nf) (C : ShellInteriorField Rc → Thread SUtwo a n)
        (z : PairedHistory Nf a nf),
        let π := refinedWilsonHistory (N := N) sigma m t b
        let u := U ((joinStationaryShell Rf).symm z).1
        let c := C ((joinStationaryShell Rc).symm (π z)).1
        (∀ v : PinnedLink N a n, v ∉ Rc →
          let route := refinedWilsonReadRoute sigma m t b nf v
          u (drop a route.1) = c v.2.1 ∧
          u (drop a (stop route.1 route.2)) = c (forward a v.2.1 v.2.2)) →
          π (exchangeSelectedShell Rf U z) = exchangeSelectedShell Rc C (π z) := by
  classical
  intro Rf exterior apart freef U C z π u c endpoints
  apply paired_history_eq_of_reads
  intro v
  have fine := refined_shell_mask_reads sigma m t b Rc recorded apart freef U z v
  have coarse := exchange_selected_shell_link_read Rc C freec (π z) v
  dsimp only at fine coarse
  rw [fine,coarse]
  by_cases inside : v ∈ Rc
  · rw [if_pos inside,if_pos inside]
  · rw [if_neg inside,if_neg inside]
    have eq := endpoints v inside
    dsimp only at eq
    unfold fineExchangeRouteFrame
    rw [show U ((joinStationaryShell Rf).symm z).1
      (drop a (refinedWilsonReadRoute sigma m t b nf v).1) = c v.2.1 from eq.1,
      show U ((joinStationaryShell Rf).symm z).1
        (drop a (stop (refinedWilsonReadRoute sigma m t b nf v).1
          (refinedWilsonReadRoute sigma m t b nf v).2)) = c (forward a v.2.1 v.2.2) from eq.2]
    apply Prod.ext <;> simp only [Prod.fst_mul,Prod.snd_mul,Prod.fst_inv,Prod.snd_inv,
      Prod.fst_swap,Prod.snd_swap,inv_inv] <;> rfl


/-- When the fine exchange induces the coarse exchange, projection of
the joint common part is bounded by the common part of the true
coarse forward and exchanged measures. -/
theorem recut_shell_common_first {X : Type*} [MeasurableSpace X]
    {π : PairedHistory N a n → X} (πm : Measurable π) {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (U : ShellInteriorField R → Thread SUtwo a n)
    (Um : Measurable U) (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (E : X → X) (Em : Measurable E)
    (descend : ∀ z, π (exchangeSelectedShell R U z) = E (π z)) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let read := recutShellPair π R U
    let J := μ.map read
    let Jrev := J.map Prod.swap
    let P := μ.map π
    let Prev := P.map E
    (J.withDensity (fun xy => min 1 (Jrev.rnDeriv J xy))).map Prod.fst ≤
      P.withDensity (fun x => min 1 (Prev.rnDeriv P x)) := by
  intro μ read J Jrev P Prev
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  let _ : IsFiniteMeasure J := Measure.isFiniteMeasure_map μ read
  let _ : IsFiniteMeasure Jrev := Measure.isFiniteMeasure_map J Prod.swap
  let _ : IsFiniteMeasure P := Measure.isFiniteMeasure_map μ π
  let _ : IsFiniteMeasure Prev := Measure.isFiniteMeasure_map P E
  let C := J.withDensity (fun xy => min 1 (Jrev.rnDeriv J xy))
  have CJ : C ≤ J := likelihoodOverlap_le J Jrev
  have CJR : C ≤ Jrev :=
    (withDensity_mono (Filter.Eventually.of_forall fun _ => min_le_right _ _)).trans
      (Measure.withDensity_rnDeriv_le Jrev J)
  have readm := recut_shell_pair_measurable πm hβ R U Um
  have J1 : J.map Prod.fst = P := by
    change (μ.map read).map Prod.fst = μ.map π
    rw [Measure.map_map measurable_fst readm]
    rfl
  have J2 : Jrev.map Prod.fst = Prev := by
    change ((μ.map read).map Prod.swap).map Prod.fst = (μ.map π).map E
    rw [Measure.map_map measurable_fst measurable_swap,Measure.map_map (measurable_fst.comp measurable_swap) readm,
      Measure.map_map Em πm]
    exact congrArg (fun f : PairedHistory N a n → X => μ.map f) (funext descend)
  have projected1 : C.map Prod.fst ≤ P := (Measure.map_mono CJ measurable_fst).trans_eq J1
  have projected2 : C.map Prod.fst ≤ Prev := (Measure.map_mono CJR measurable_fst).trans_eq J2
  have ac : Prev ≪ P := by
    change (μ.map π).map E ≪ μ.map π
    rw [recut_shell_exchange_map πm hβ R U Um noParent E Em descend]
    exact (withDensity_absolutelyContinuous _ _).map πm
  let _ : IsFiniteMeasure (C.map Prod.fst) :=
    ⟨(projected1 Set.univ).trans_lt (measure_lt_top P _)⟩
  exact measure_le_likelihood_overlap projected1 projected2 ac


private theorem return_read_links_append (x : Site n) (p q : Walk) :
    returnReadLinks x (p++q) = returnReadLinks x p ++ returnReadLinks (stop x p) q := by
  induction p generalizing x with
  | nil => rfl
  | cons d p ih =>
    exact congrArg ((d.used x) :: ·) (ih (x+d.vec))

private theorem refined_read_positive_time_prefix (sigma : PisotSpec.Subst 4) (m : ℕ) (d : Axis)
    {s : ℕ} (pos : 0 < s) :
    ∃ tail, refineReturnWalk (substitutionReturnPath sigma m) (chartedHistoryRoute a s d) =
      substitutionReturnPath sigma m a ++ tail := by
  cases s with
  | zero => omega
  | succ k =>
    let rest := (List.replicate k (posDir a) ++ [posDir d]) ++
      reverse (List.replicate (k+1) (posDir a))
    have eq : chartedHistoryRoute a (k+1) d = [posDir a] ++ rest := by rfl
    refine ⟨refineReturnWalk (substitutionReturnPath sigma m) rest,?_⟩
    rw [eq,refine_return_append]
    have head : refineReturnWalk (substitutionReturnPath sigma m) [posDir a] =
        substitutionReturnPath sigma m a := List.append_nil _
    rw [head]

private theorem positive_route_reads_direction (x : Site n) (w : List Axis) (d : Axis)
    (found : d ∈ w) :
    ∃ l ∈ returnReadLinks x (positiveWalk w), l.2 = d := by
  induction w generalizing x with
  | nil => simp at found
  | cons c w ih =>
    rcases List.mem_cons.mp found with rfl|mem
    · exact ⟨(x,d),List.mem_cons_self ..,rfl⟩
    · obtain ⟨l,ml,dir⟩ := ih (x+(posDir c).vec) mem
      exact ⟨l,List.mem_cons_of_mem _ ml,dir⟩

/-- An early refined temporal leg is shared by all positive-time
reads based at the same row. If the leg contains a spatial link,
held and exterior reads at that row cannot be assigned pure colors. -/
theorem refined_box_mask_shared_temporal_leg (sigma : PisotSpec.Subst 4)
    (m : ℕ) (t : Cover) (b : Row a n) (Rc : Finset (PinnedLink N a n))
    {nf : Side} {Nf : ℕ} (recorded : refinedWilsonHistoryRecorded sigma m t b N nf Nf)
    (d : Axis) (transverse : d ≠ a) (occurs : d ∈ sigma.iter m a)
    (u v : PinnedLink N a n) (held : u ∈ Rc) (outside : v ∉ Rc)
    (sameRow : u.2.1 = v.2.1) (lateU : 0 < u.1.val) (lateV : 0 < v.1.val) :
    ¬Disjoint (refinedWilsonSupport sigma m t b nf Nf (Finset.univ \ Rc))
      (refinedWilsonSupport sigma m t b nf Nf Rc) := by
  classical
  let P := refinedWilsonReadRoute sigma m t b nf u
  let Q := refinedWilsonReadRoute sigma m t b nf v
  have root : P.1 = Q.1 := by
    unfold P Q refinedWilsonReadRoute
    rw [sameRow]
  obtain ⟨pu,eqp⟩ := refined_read_positive_time_prefix sigma m u.2.2.val lateU
  obtain ⟨qv,eqq⟩ := refined_read_positive_time_prefix sigma m v.2.2.val lateV
  obtain ⟨l,ml,dir⟩ := positive_route_reads_direction P.1 (sigma.iter m a) d occurs
  have mp : l ∈ returnReadLinks P.1 P.2 := by
    change l ∈ returnReadLinks P.1 (refineReturnWalk (substitutionReturnPath sigma m)
      (chartedHistoryRoute a u.1.val u.2.2.val))
    rw [eqp,return_read_links_append]
    exact List.mem_append_left _ ml
  have mq : l ∈ returnReadLinks Q.1 Q.2 := by
    change l ∈ returnReadLinks Q.1 (refineReturnWalk (substitutionReturnPath sigma m)
      (chartedHistoryRoute a v.1.val v.2.2.val))
    rw [← root,eqq,return_read_links_append]
    exact List.mem_append_left _ ml
  have space : l.2 ≠ a := dir.symm ▸ transverse
  have s : (l.1 a).val < Nf+1 := (recorded u.1 u.2 l mp).trans (Nat.lt_succ_self _)
  let address := wilsonFineHistoryAddress l space s
  have hp : address ∈ wilsonFineRouteSupport Nf a P.1 P.2 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,mp,space,s,rfl⟩
  have hq : address ∈ wilsonFineRouteSupport Nf a Q.1 Q.2 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,mq,space,s,rfl⟩
  intro disjoint
  exact Finset.disjoint_left.mp disjoint
    (Finset.mem_biUnion.mpr ⟨v,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,outside⟩,hq⟩)
    (Finset.mem_biUnion.mpr ⟨u,held,hp⟩)


/-- Every sufficiently deep refinement of an irreducible Pisot
time letter has a transverse occurrence. A native time cut with
both sides reading the same coarse row therefore needs a frame
correction in every sufficiently fine recut. -/
theorem pisot_refined_box_pure_mask_eventually_fails (sigma : PisotSpec.Subst 4)
    (pisot : sigma.IrredPisot) {β : ℝ} (hβ : 0 < β) {ell : Fin 4 → ℝ}
    (lengths : sigma.LengthVec β ell) (a : Axis) :
    ∃ k : ℕ, ∀ m ≥ k, ∀ (t : Cover) (b : Row a n) (Rc : Finset (PinnedLink N a n))
      (nf : Side) (Nf : ℕ), refinedWilsonHistoryRecorded sigma m t b N nf Nf →
      ∀ (u v : PinnedLink N a n), u ∈ Rc → v ∉ Rc → u.2.1 = v.2.1 → 0 < u.1.val → 0 < v.1.val →
        ¬Disjoint (refinedWilsonSupport sigma m t b nf Nf (Finset.univ \ Rc))
          (refinedWilsonSupport sigma m t b nf Nf Rc) := by
  obtain ⟨k,all⟩ := sigma.iter_mem_of_isPrimitive (sigma.irredPisot_isPrimitive pisot)
  refine ⟨k,fun m hm t b Rc nf Nf recorded u v hu hv same pu pv => ?_⟩
  have nonempty : sigma.iter (m-k) a ≠ [] := by
    intro empty
    have len := sigma.len_iter lengths (m-k) a
    rw [empty] at len
    simp only [PisotSpec.Subst.len,List.map_nil,List.sum_nil] at len
    exact (mul_pos (pow_pos hβ _) (lengths.1 a)).ne' len.symm
  obtain ⟨c,cs,hcs⟩ := List.exists_cons_of_ne_nil nonempty
  have mc : c ∈ sigma.iter (m-k) a := by rw [hcs]; exact List.mem_cons_self ..
  let d : Axis := if a = 0 then 1 else 0
  have da : d ≠ a := by
    unfold d
    split_ifs with h
    · rw [h]; decide
    · exact Ne.symm h
  have md := sigma.mem_iter_trans mc (all d c)
  rw [Nat.sub_add_cancel hm] at md
  exact refined_box_mask_shared_temporal_leg sigma m t b Rc recorded d da md u v hu hv same pu pv

private theorem reverse_walk_twice (w : Walk) : reverse (reverse w) = w := by
  have append (p q : Walk) : reverse (p++q) = reverse q++reverse p := by
    simp [reverse,List.reverse_append,List.map_append]
  induction w with
  | nil => rfl
  | cons d w ih =>
    have turn : reverse (reverse [d]) = [d] := by
      rcases d with ⟨d,h|h⟩ <;> rfl
    change reverse (reverse ([d]++w)) = [d]++w
    rw [append,append,turn,ih]

/-- A route can keep both temporal legs fixed while exchanging its
spatial core. The shared time transports conjugate the exchange
through the two actual endpoint frames. -/
theorem fine_route_exchange_with_held_temporal_legs (R : Finset (PinnedLink N a n))
    (U : ShellInteriorField R → Thread SUtwo a n) (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (z : PairedHistory N a n) (x : Site n) (rise core : Walk) (held : Bool)
    (left : WilsonFineRouteColor R x rise true)
    (middle : WilsonFineRouteColor R (stop x rise) core held)
    (right : WilsonFineRouteColor R (stop (stop x rise) core) (reverse rise) true) :
    let z' := exchangeSelectedShell R U z
    let V := HeldShellForest.nativeHistoryLinks z.1 z.2
    let V' := HeldShellForest.nativeHistoryLinks z'.1 z'.2
    let frame := fineExchangeRouteFrame (U ((joinStationaryShell R).symm z).1)
    let first := stop x rise
    let last := stop first core
    let P := travel V x rise
    let Q := travel V (stop last (reverse rise)) rise
    let leftFrame := P * frame first * P.swap⁻¹
    let rightFrame := Q * frame last * Q.swap⁻¹
    let route := (rise++core)++reverse rise
    travel V' x route = if held then travel V x route else
      leftFrame * (travel V x route).swap * rightFrame⁻¹ := by
  intro z' V V' frame first last P Q leftFrame rightFrame route
  have hf : travel V' x rise = P :=
    fine_route_exchange_read R U noParent z x rise true left
  have hc : travel V' first core =
      if held then travel V first core else frame first*(travel V first core).swap*(frame last)⁻¹ :=
    fine_route_exchange_read R U noParent z first core held middle
  have hb : travel V' last (reverse rise) = travel V last (reverse rise) :=
    fine_route_exchange_read R U noParent z last (reverse rise) true right
  have stop_last : stop (stop last (reverse rise)) rise = last := by
    nth_rw 2 [← reverse_walk_twice rise]
    exact reverse_stop (reverse rise) last
  have back : travel V last (reverse rise) = Q⁻¹ := by
    have r := travel_reverse rise V (stop last (reverse rise))
    rw [stop_last] at r
    exact r
  have read_before : travel V x route = P * travel V first core * Q⁻¹ := by
    unfold route
    rw [travel_append,stop_append,travel_append]
    change _ * travel V last (reverse rise) = _
    rw [back]
  have read_after : travel V' x route = P * travel V' first core * Q⁻¹ := by
    unfold route
    rw [travel_append,stop_append,travel_append,hf]
    change _ * travel V' last (reverse rise) = _
    rw [hb,back]
  cases held
  · simp only [Bool.false_eq_true,if_false] at hc ⊢
    rw [read_after,hc,read_before]
    have swap : (P*travel V first core*Q⁻¹).swap = P.swap*(travel V first core).swap*Q.swap⁻¹ := rfl
    rw [swap]
    unfold leftFrame rightFrame
    group
  · rw [if_pos rfl,read_after,read_before]
    exact congrArg (fun s => P*s*Q⁻¹) hc

private theorem refined_read_temporal_core (sigma : PisotSpec.Subst 4) (m s : ℕ) (d : Axis) :
    let rise := refineReturnWalk (substitutionReturnPath sigma m) (List.replicate s (posDir a))
    refineReturnWalk (substitutionReturnPath sigma m) (chartedHistoryRoute a s d) =
      (rise++substitutionReturnPath sigma m d)++reverse rise := by
  intro rise
  change refineReturnWalk (substitutionReturnPath sigma m)
    ((List.replicate s (posDir a)++[posDir d])++reverse (List.replicate s (posDir a))) = _
  rw [refine_return_append,refine_return_append,refine_return_reverse]
  change (rise++(substitutionReturnPath sigma m d++[]))++reverse rise = _
  rw [List.append_nil]

/-- Recut the spatial part of a recorded link in the fine shell
while retaining its shared temporal legs. The effective frame
is allowed to vary with the coarse slice. -/
theorem refined_wilson_link_exchange_with_held_temporal_legs
    (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover) (b : Row a n)
    {nf : Side} {Nf : ℕ} (z : PairedHistory Nf a nf)
    (Rf : Finset (PinnedLink Nf a nf)) (U : ShellInteriorField Rf → Thread SUtwo a nf)
    (noParent : ∀ e : Tile a nf, (0,e) ∉ Rf) (v : PinnedLink N a n) (held : Bool) :
    let route := refinedWilsonReadRoute sigma m t b nf v
    let rise := refineReturnWalk (substitutionReturnPath sigma m) (List.replicate v.1.val (posDir a))
    let core := substitutionReturnPath sigma m v.2.2.val
    let first := stop route.1 rise
    let last := stop first core
    WilsonFineRouteColor Rf route.1 rise true →
    WilsonFineRouteColor Rf first core held →
    WilsonFineRouteColor Rf last (reverse rise) true →
      let π := refinedWilsonHistory (N := N) sigma m t b z
      let π' := refinedWilsonHistory (N := N) sigma m t b (exchangeSelectedShell Rf U z)
      let V := HeldShellForest.nativeHistoryLinks z.1 z.2
      let P := travel V route.1 rise
      let Q := travel V (stop last (reverse rise)) rise
      let g := fineExchangeRouteFrame (U ((joinStationaryShell Rf).symm z).1)
      let leftFrame := P * g first * P.swap⁻¹
      let rightFrame := Q * g last * Q.swap⁻¹
      let p := pinnedHistoryLink π.1 π.2 v
      pinnedHistoryLink π'.1 π'.2 v = if held then p else leftFrame*p.swap*rightFrame⁻¹ := by
  intro route rise core first last left middle right π π' V P Q g leftFrame rightFrame p
  have word : route.2 = (rise++core)++reverse rise :=
    refined_read_temporal_core sigma m v.1.val v.2.2.val
  have native := fine_route_exchange_with_held_temporal_legs Rf U noParent z route.1 rise core held left middle right
  dsimp only at native
  rw [← word] at native
  have out : pinnedHistoryLink π'.1 π'.2 v = _ :=
    refined_wilson_history_link_read sigma m t b (exchangeSelectedShell Rf U z) v
  have before : p = travel V route.1 route.2 := refined_wilson_history_link_read sigma m t b z v
  rw [out,before]
  exact native


/-- The native refined read uses a temporal leg, its spatial core, and the reversed leg. -/
theorem refined_wilson_read_temporal_core (sigma : PisotSpec.Subst 4) (m s : ℕ) (d : Axis) :
    let rise := refineReturnWalk (substitutionReturnPath sigma m) (List.replicate s (posDir a))
    refineReturnWalk (substitutionReturnPath sigma m) (chartedHistoryRoute a s d) =
      (rise++substitutionReturnPath sigma m d)++reverse rise :=
  refined_read_temporal_core sigma m s d

/-- Each axis occurring in a positive word appears in the physical read list. -/
theorem positive_wilson_route_reads_direction (x : Site n) (w : List Axis) (d : Axis)
    (found : d ∈ w) : ∃ l ∈ returnReadLinks x (positiveWalk w), l.2 = d :=
  positive_route_reads_direction x w d found

end
end Foundations.Substitutions.WilsonTick
