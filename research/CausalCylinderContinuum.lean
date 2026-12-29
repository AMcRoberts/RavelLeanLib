import research.CausalCylinderPeeling
import research.CausalCylinderHorizon
import Mathlib.Analysis.Real.Cardinality

namespace NativePisotInterface.Singular.Past.Wilson.Continuum
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly
open UV.Recut (radius radius_positive radius_small)
open scoped Classical
noncomputable section

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  (P : Record A W S row base rows)

def values (ν : History.Law) : Set ℝ :=
  {b | ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧
    Tendsto (diagonal ν) (U : Filter ℕ) (𝓝 b)}

def signal (G : ℝ → ℝ) (r : ℝ) := zoomWeight r * G r

theorem tangent_read {b : ℝ} (mem : b ∈ values P.law) :
    ∃ U : Ultrafilter ℝ, (U : Filter ℝ) ≤ 𝓝[>] 0 ∧
      Tendsto (signal S.timeRead) (U : Filter ℝ) (𝓝 b) := by
  obtain ⟨V,fine,lim⟩ := mem
  have rad : Tendsto radius atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨radius_small,Eventually.of_forall radius_positive⟩
  refine ⟨V.map radius,rad.mono_left fine,?_⟩
  change Tendsto _ (Filter.map radius (V : Filter ℕ)) _
  rw [tendsto_map'_iff]
  exact lim.congr fun i => exact_diagonal P i

theorem grid_read (hg : g.IsSimple) (hs : 0 < slope)
    {U : Ultrafilter ℝ} (fine : (U : Filter ℝ) ≤ 𝓝[>] 0) {b : ℝ}
    (lim : Tendsto (signal S.timeRead) (U : Filter ℝ) (𝓝 b)) :
    b ∈ values P.law := by
  let idx := fun s : ℝ => ⌊s⁻¹⌋₊
  have far : Tendsto idx (𝓝[>] 0) atTop :=
    tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero
  refine ⟨U.map idx,far.mono_left fine,?_⟩
  change Tendsto _ (Filter.map idx (U : Filter ℝ)) _
  rw [tendsto_map'_iff]
  have z : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have l := z.const_mul (-2048)
  have u := (((z.const_mul 2).const_add 1).pow 8).sub_const 1
  rw [mul_zero] at l
  norm_num at u
  have diff : Tendsto (fun s => signal S.timeRead s - diagonal P.law (idx s))
      (𝓝[>] 0) (𝓝 0) := by
    have step : ∀ᶠ s in 𝓝[>] (0:ℝ), -2048*s ≤ signal S.timeRead s - diagonal P.law (idx s) ∧
        signal S.timeRead s - diagonal P.law (idx s) ≤ (1+2*s)^8-1 := by
      filter_upwards [Ioc_mem_nhdsGT (half_pos radius_pos)] with s h
      rw [exact_diagonal P]
      exact UV.Recut.between hg hs S.pair.axial h.1 ((le_div_iff₀' zero_lt_two).mp h.2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' l u (step.mono fun _ h => h.1)
      (step.mono fun _ h => h.2)
  have atGrid := lim.sub (diff.mono_left fine)
  rw [sub_zero] at atGrid
  exact atGrid.congr fun s => sub_sub_cancel _ _

theorem physical_values (hg : g.IsSimple) (hs : 0 < slope) (b : ℝ) :
    b ∈ values P.law ↔
      ∃ μ : Measure ℝ, UV.LimitMeasure S.timeRead μ ∧ energyRead μ 1 = b := by
  constructor
  · intro mem
    obtain ⟨U,fine,lim⟩ := tangent_read P mem
    obtain ⟨μ,h⟩ := UV.physical_measure hg hs S.pair.axial S.pair.spectral fine
    refine ⟨μ,⟨U,fine,h⟩,tendsto_nhds_unique ?_ lim⟩
    exact (h.2.2.2.2 1 one_pos).congr fun r => by simp [UV.blowup,signal]
  rintro ⟨μ,⟨U,fine,h⟩,rfl⟩
  exact grid_read P hg hs fine ((h.2.2.2.2 1 one_pos).congr fun r => by simp [UV.blowup,signal])

theorem exact_hit (hg : g.IsSimple) (hs : 0 < slope) {a b c : ℝ}
    (ha : a ∈ values P.law) (hb : b ∈ values P.law) (hc : c ∈ Set.Ioo a b) :
    ∃ᶠ r in 𝓝[>] (0:ℝ), signal S.timeRead r = c := by
  obtain ⟨U,fu,lu⟩ := tangent_read P ha
  obtain ⟨V,fv,lv⟩ := tangent_read P hb
  have cont := (UV.trace_shape hg hs S.pair.axial S.pair.spectral).1
  intro no
  obtain ⟨δ,dp,away⟩ := (nhdsGT_basis (0:ℝ)).mem_iff.mp no
  have good : ContinuousOn (signal S.timeRead) (Set.Ioo 0 δ) := by
    have zw : ContinuousOn zoomWeight (Set.Ioo 0 δ) := by
      intro x hx
      have pos : 0 < x := hx.1
      unfold zoomWeight
      apply ContinuousAt.continuousWithinAt
      fun_prop (disch := positivity)
    exact zw.mul (cont.mono (fun _ h => h.1))
  have near : 𝓝[>] (0:ℝ) ≤ 𝓟 (Set.Ioo 0 δ) :=
    le_principal_iff.mpr ((nhdsGT_basis _).mem_of_mem dp)
  obtain ⟨r,mem,eq⟩ := isPreconnected_Ioo.intermediate_value_Ioo (fu.trans near)
    (fv.trans near) good lu lv hc
  exact away mem eq

theorem interval (hg : g.IsSimple) (hs : 0 < slope) {a b : ℝ}
    (ha : a ∈ values P.law) (hb : b ∈ values P.law) : Set.Ioo a b ⊆ values P.law := by
  intro c hc
  have live := frequently_iff_neBot.mp (exact_hit P hg hs ha hb hc)
  let L := (𝓝[>] (0:ℝ)) ⊓ 𝓟 {r | signal S.timeRead r = c}
  let U := Ultrafilter.of L
  have fine : (U : Filter ℝ) ≤ L := Ultrafilter.of_le L
  apply grid_read P hg hs (U := U) (fine.trans inf_le_left)
  apply tendsto_const_nhds.congr'
  have eq : ∀ᶠ r in (U : Filter ℝ), signal S.timeRead r = c := le_principal_iff.mp (fine.trans inf_le_right)
  exact eq.mono fun _ h => h.symm

theorem bounded (hg : g.IsSimple) (hs : 0 < slope) :
    ∀ᶠ i in atTop, diagonal P.law i ∈ Set.Icc (0:ℝ) 1 := by
  have shape := UV.trace_shape hg hs S.pair.axial S.pair.spectral
  filter_upwards [radius_small.eventually (gt_mem_nhds radius_pos)] with i small
  rw [exact_diagonal P]
  exact ⟨mul_nonneg (zoomWeight_pos (radius_positive _) (small.trans radius_lt)).le
    (shape.2.2.1 _ (radius_positive _)),shape.2.2.2 _ (radius_positive _) small.le⟩

theorem limit_on (hg : g.IsSimple) (hs : 0 < slope)
    {U : Ultrafilter ℕ} (fine : (U : Filter ℕ) ≤ atTop) :
    ∃ b ∈ Set.Icc (0:ℝ) 1, Tendsto (diagonal P.law) (U : Filter ℕ) (𝓝 b) := by
  exact isCompact_Icc.ultrafilter_le_nhds (U.map (diagonal P.law)) (by
    change Filter.map _ (U : Filter ℕ) ≤ 𝓟 _
    exact le_principal_iff.mpr (eventually_map.mpr (fine (bounded P hg hs))))

theorem countable_iff (hg : g.IsSimple) (hs : 0 < slope) :
    (values P.law).Countable ↔ ∃ b ∈ Set.Icc (0:ℝ) 1,
      Tendsto (diagonal P.law) atTop (𝓝 b) := by
  constructor
  · intro small
    have unique {a b : ℝ} (ha : a ∈ values P.law) (hb : b ∈ values P.law) : a = b :=
      le_antisymm (Cardinal.Real.Ioo_countable_iff.mp (small.mono (interval P hg hs hb ha)))
        (Cardinal.Real.Ioo_countable_iff.mp (small.mono (interval P hg hs ha hb)))
    let U := Ultrafilter.of (atTop : Filter ℕ)
    have fine : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
    obtain ⟨b,mem,lim⟩ := limit_on P hg hs fine
    refine ⟨b,mem,(tendsto_iff_ultrafilter _ _ _).mpr ?_⟩
    intro V below
    obtain ⟨a,_,hit⟩ := limit_on P hg hs below
    rw [← unique (a := a) (b := b) ⟨V,below,hit⟩ ⟨U,fine,lim⟩]
    exact hit
  rintro ⟨b,_,lim⟩
  refine (Set.countable_singleton b).mono ?_
  rintro a ⟨U,fine,hit⟩
  exact tendsto_nhds_unique hit (lim.mono_left fine)

theorem calibrated (hg : g.IsSimple) (hs : 0 < slope)
    (small : (values P.law).Countable) {a : ℝ} (mem : a ∈ values P.law) (pos : 0 < a) :
    Tendsto (diagonal P.law) atTop (𝓝 a) ∧
    (∀ c, S.Calibrated c ↔ c = Real.sqrt (target g / a)) ∧
    ∃! μ, UV.LimitMeasure S.timeRead μ := by
  obtain ⟨b,_,lim⟩ := (countable_iff P hg hs).mp small
  obtain ⟨U,fine,hit⟩ := mem
  obtain rfl := tendsto_nhds_unique hit (lim.mono_left fine)
  exact ⟨lim,record_calibration P hg hs pos lim,
    (UV.unique_law hg hs S.pair.axial S.pair.spectral).mpr
      ⟨_,(diagonal_law P hg hs _).mp lim⟩⟩

theorem many_values (hg : g.IsSimple) (hs : 0 < slope)
    (many : ¬ (values P.law).Countable) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      ∀ c ∈ Set.Ioo a b, (∃ᶠ r in 𝓝[>] (0:ℝ), signal S.timeRead r = c) ∧
        c ∈ values P.law ∧ ∃ μ : Measure ℝ, UV.LimitMeasure S.timeRead μ ∧
          μ ≠ 0 ∧ energyRead μ 1 = c := by
  have limits {c : ℝ} (h : c ∈ values P.law) : c ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨U,fine,hit⟩ := h
    obtain ⟨b,mem,lim⟩ := limit_on P hg hs fine
    rwa [tendsto_nhds_unique hit lim]
  have pair : ∃ a ∈ values P.law, ∃ b ∈ values P.law, a < b := by
    by_contra! one
    exact many (Set.Subsingleton.countable (fun {x} hx {y} hy =>
      le_antisymm (one y hy x hx) (one x hx y hy)))
  obtain ⟨a,ha,b,hb,lt⟩ := pair
  refine ⟨a,b,(limits ha).1,lt,(limits hb).2,fun c hc => ?_⟩
  have mem := interval P hg hs ha hb hc
  obtain ⟨μ,phys,eq⟩ := (physical_values P hg hs c).mp mem
  refine ⟨exact_hit P hg hs ha hb hc,mem,μ,phys,(UV.limit_nonzero phys).mpr ?_,eq⟩
  rw [eq]
  exact (limits ha).1.trans_lt hc.1


open Waiting

theorem calibrated_value (hg : g.IsSimple) (hs : 0 < slope) {c : ℝ} (cal : S.Calibrated c) :
    values P.law = {target g / c^2} ∧ 0 < target g / c^2 := by
  have denom := pow_pos cal.1 2
  have lim : UVRead S.timeRead (target g / c^2) := by
    have h := cal.2
    unfold UVRead at *
    apply (h.div_const (c^2)).congr
    intro t
    rw [mul_left_comm, mul_div_cancel_left₀ _ denom.ne']
  have hit := (diagonal_law P hg hs _).mpr lim
  refine ⟨Set.ext fun b => ?_,div_pos (Wick.amplitude_positive hg) denom⟩
  constructor
  · rintro ⟨U,fine,h⟩
    exact tendsto_nhds_unique h (hit.mono_left fine)
  intro mem
  rw [Set.mem_singleton_iff] at mem
  subst b
  exact ⟨Ultrafilter.of atTop,Ultrafilter.of_le _,hit.mono_left (Ultrafilter.of_le _)⟩

theorem calibration_iff (hg : g.IsSimple) (hs : 0 < slope) :
    (∃! c, S.Calibrated c) ↔
      (values P.law).Countable ∧ ∃ b ∈ values P.law, 0 < b := by
  constructor
  · rintro ⟨c,cal,_⟩
    obtain ⟨eq,pos⟩ := calibrated_value P hg hs cal
    rw [eq]
    exact ⟨Set.countable_singleton _,_,Set.mem_singleton _,pos⟩
  rintro ⟨small,b,mem,pos⟩
  obtain ⟨_,law,_⟩ := calibrated P hg hs small mem pos
  exact ⟨_,(law _).mpr rfl,fun c h => (law c).mp h⟩

theorem all_exit (hg : g.IsSimple) (hs : 0 < slope)
    (many : ¬ (values P.law).Countable)
    {i : ℕ} (fit : radius i ≤ traceRadius) :
    (∀ d, ∃ r, ((ATG.geometry P.law i d).capacity r).det ≠ 0) ∧
    ¬ Summable (Survivor.waitingBefore P.law i) ∧
    ∀ D T : ℕ, ∃ b t, T ≤ t ∧ b ∈ ReCut.exits P.law i t ∧ b+D ≤ t ∧
      (Matrix.of fun a r : Fin (D+1) => Horizon.response P.law i (b,t-a.val) r.val) = 1 := by
  have no {b : ℝ} (h : Tendsto (diagonal P.law) atTop (𝓝 b)) : False := by
    apply many
    refine (Set.countable_singleton b).mono ?_
    rintro c ⟨U,fine,lim⟩
    exact tendsto_nhds_unique lim (h.mono_left fine)
  have nonzero : ¬ UVRead S.timeRead 0 := fun h => no ((diagonal_law P hg hs _).mpr h)
  have exit := ATG.exit_of_signal P hs nonzero fit
  refine ⟨exit,?_,fun D T => Horizon.late_blocks ?_ D T⟩
  · intro cost
    obtain ⟨c,cal⟩ := ((ATG.payment P hs fit hg).mp ⟨exit,cost⟩).2.2.2.2
    apply many
    rw [(calibrated_value P hg hs cal).1]
    exact Set.countable_singleton _
  intro cap
  rcases Horizon.finite_trace P hg hs fit cap with ⟨_,zero,_⟩|⟨_,_,_,lim,_⟩
  · exact no zero
  exact no lim

theorem trichotomy (hg : g.IsSimple) (hs : 0 < slope) :
    (Tendsto (diagonal P.law) atTop (𝓝 0) ∧ ∀ c, ¬ S.Calibrated c) ∨
    (∃ b ∈ Set.Ioc (0:ℝ) 1, Tendsto (diagonal P.law) atTop (𝓝 b) ∧
      (∀ c, S.Calibrated c ↔ c = Real.sqrt (target g / b)) ∧
      ∃! μ, UV.LimitMeasure S.timeRead μ) ∨
    (¬ (values P.law).Countable ∧ ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      ∀ c ∈ Set.Ioo a b, (∃ᶠ r in 𝓝[>] (0:ℝ), signal S.timeRead r = c) ∧
        c ∈ values P.law ∧ ∃ μ : Measure ℝ, UV.LimitMeasure S.timeRead μ ∧
          μ ≠ 0 ∧ energyRead μ 1 = c) := by
  by_cases small : (values P.law).Countable
  · obtain ⟨b,mem,lim⟩ := (countable_iff P hg hs).mp small
    rcases mem.1.eq_or_lt with eq|pos
    · subst b
      refine Or.inl ⟨lim,fun c cal => ?_⟩
      obtain ⟨single,cp⟩ := calibrated_value P hg hs cal
      have hit : (0:ℝ) ∈ values P.law :=
        ⟨Ultrafilter.of atTop,Ultrafilter.of_le _,lim.mono_left (Ultrafilter.of_le _)⟩
      exact cp.ne (Set.mem_singleton_iff.mp (single ▸ hit))
    have hit : b ∈ values P.law :=
      ⟨Ultrafilter.of atTop,Ultrafilter.of_le _,lim.mono_left (Ultrafilter.of_le _)⟩
    exact Or.inr (Or.inl ⟨b,⟨pos,mem.2⟩,calibrated P hg hs small hit pos⟩)
  exact Or.inr (Or.inr ⟨small,many_values P hg hs small⟩)


open Repoint CrossTime
open scoped InnerProductSpace
variable (K : Record (allWords (grid g slope) A) W S row base rows)
  (B : Action (grid g slope) A K) (Q : Translation B)

def probePair (x : ℝ → Moves) (u : ℝ → ℝ) (s t r : ℝ) : ℂ :=
  if hs : 0 < s*r then
    if ht : 0 < t*r then
      (zoomWeight r:ℂ) * ⟪Q.op (x r) (u r) (includeAt B 0 (traceState B.E.cut hs)),
        Q.op (x r) (u r) (includeAt B 0 (traceState B.E.cut ht))⟫_ℂ
    else 0
  else 0

theorem gram_exact (x : ℝ → Moves) (u : ℝ → ℝ) {s t r : ℝ}
    (sp : 0 < s) (tp : 0 < t) (rp : 0 < r) :
    probePair K B Q x u s t r = (UV.blowup S.timeRead (s+t) r : ℂ) := by
  have e := B.E.gram _ _ (mul_pos sp rp) (mul_pos tp rp)
  rw [B.E.U.inner_map_map] at e
  rw [probePair,dif_pos (mul_pos sp rp),dif_pos (mul_pos tp rp),
    (Q.op _ _).inner_map_map,(includeAt B 0).inner_map_map,e,UV.blowup,add_mul,Complex.ofReal_mul]

theorem tangent_gram (hg : g.IsSimple) (hs : 0 < slope) {b : ℝ}
    (mem : b ∈ values K.law) :
    ∃ U : Ultrafilter ℝ, ∃ μ : Measure ℝ, (U : Filter ℝ) ≤ 𝓝[>] 0 ∧
      UV.Physical S.timeRead U μ ∧ energyRead μ 1 = b ∧
      ∀ x : ℝ → Moves, ∀ u : ℝ → ℝ, ∀ s t : ℝ, 0 < s → 0 < t →
        Tendsto (probePair K B Q x u s t) (U : Filter ℝ) (𝓝 (energyRead μ (s+t):ℂ)) := by
  obtain ⟨μ,⟨U,fine,phys⟩,eq⟩ := (physical_values K hg hs b).mp mem
  refine ⟨U,μ,fine,phys,eq,fun x u s t sp tp => ?_⟩
  have lim := phys.2.2.2.2 (s+t) (add_pos sp tp)
  apply ((Complex.continuous_ofReal.tendsto _).comp lim).congr'
  filter_upwards [fine self_mem_nhdsWithin] with r rp
  exact (gram_exact K B Q x u sp tp rp).symm

theorem stable_of_countable (hg : g.IsSimple) (hs : 0 < slope)
    (small : (values K.law).Countable) (live : ∃ b ∈ values K.law, 0 < b) :
    CauchySeq (relativeReserve K.law) := by
  obtain ⟨b,mem,pos⟩ := live
  have lim := (calibrated K hg hs small mem pos).1
  exact ((clock_limit K pos).mp lim).cauchySeq


/-- A countable set of possible unit readings suffices. No prescribed
coefficient, convergence rate, or summable waiting time is assumed. -/
def unitReadings (G : ℝ → ℝ) :=
  {b : ℝ | ∃ μ : Measure ℝ, UV.LimitMeasure G μ ∧ energyRead μ 1 = b}

theorem measure_calibration (hg : g.IsSimple) (hs : 0 < slope)
    (few : (unitReadings S.timeRead).Countable)
    {μ : Measure ℝ} (lim : UV.LimitMeasure S.timeRead μ) (nz : μ ≠ 0) :
    Tendsto (diagonal P.law) atTop (𝓝 (energyRead μ 1)) ∧
      S.Calibrated (Real.sqrt (target g / energyRead μ 1)) ∧
      ∀ ν, UV.LimitMeasure S.timeRead ν → ν = μ := by
  have eq : values P.law = unitReadings S.timeRead :=
    Set.ext fun b => physical_values P hg hs b
  have mem := (physical_values P hg hs _).mpr ⟨μ,lim,rfl⟩
  obtain ⟨grid,cal,ν,_,only⟩ := calibrated P hg hs (eq.symm ▸ few) mem
    ((UV.limit_nonzero lim).mp nz)
  exact ⟨grid,(cal _).mpr rfl,fun τ h => (only τ h).trans (only μ lim).symm⟩

open Orbit Orbit.Branch Bands.Wordwise

theorem joint
    (input : ∀ g : GaugeGroup, g.IsSimple → ∃ slope : ℝ, 0 < slope ∧
      ∃ A : History.Family g slope, ∃ W : Recut.Tables,
      ∀ {m o r : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
        {S : Row g slope m o hm F} {row base : ℕ → History.Law} {rows : Bands.Rows}
        (K : Record (allWords (grid g slope) A) W S row base rows)
        (B : Action (grid g slope) A K) (_ : Translation B) (L : RatioLimit g slope m o r),
        (MobileFailure g slope m o → ∀ k, ∀ v : Letters (k+1), ∀ t : WilsonFamily.SeparatedTest (k+1),
          Active g slope m o v t → PersistentRows g slope m v t → DenseLines g slope m v t →
          TensorDemand g slope m v t → OrderDemand g slope m v t →
          WordBudget.ScalarTails g slope m o v t ∧ WordBudget.GroupedBands g slope m o v t) ∧
        (unitReadings S.timeRead).Countable ∧
        (∃ μ, UV.LimitMeasure S.timeRead μ ∧ μ ≠ 0) ∧
        ∀ μ, UV.LimitMeasure S.timeRead μ → μ ≠ 0 →
          (∀ ν, UV.LimitMeasure S.timeRead ν → ν = μ) →
          Tendsto (diagonal K.law) atTop (𝓝 (energyRead μ 1)) →
          ∃ T : Hierarchy (model g slope (m ∘ r) (hm.comp L.order)),
            T.Reconstructed ∧ PhaseEstimates T ∧
            Identifies T (centeredAnswers (scaledAnswers S.answers L.value.val))
              S.spectrum (Real.sqrt (target g / energyRead μ 1))) :
    JointExistence := by
  intro g hg
  obtain ⟨s,hs,A,W,inputs⟩ := input g hg
  obtain ⟨m,hm,r,hr,F,row,base,rows,reg,_,pick⟩ := joint_selection hg hs A W
  refine ⟨_,reg,fun p hp => ?_⟩
  obtain ⟨q,hq,S,K,B,Q,⟨L⟩,_⟩ := pick p hp
  obtain ⟨pay,few,⟨μ,lim,nz⟩,build⟩ := inputs K B Q L
  have control := fun failure => ordered_control hg hs hm S.order (pay failure)
  obtain ⟨grid,cal,unique⟩ := measure_calibration K hg hs few lim nz
  obtain ⟨T,recon,phase,ident⟩ := build μ lim nz unique grid
  exact ⟨q,hq,Orbit.transport T,refined_finish S hg hs L control cal recon phase ident⟩

end
end NativePisotInterface.Singular.Past.Wilson.Continuum

#print axioms NativePisotInterface.Singular.Past.Wilson.Continuum.physical_values
#print axioms NativePisotInterface.Singular.Past.Wilson.Continuum.exact_hit
#print axioms NativePisotInterface.Singular.Past.Wilson.Continuum.countable_iff
#print axioms NativePisotInterface.Singular.Past.Wilson.Continuum.calibration_iff
#print axioms NativePisotInterface.Singular.Past.Wilson.Continuum.all_exit
#print axioms NativePisotInterface.Singular.Past.Wilson.Continuum.trichotomy
#print axioms NativePisotInterface.Singular.Past.Wilson.Continuum.gram_exact
#print axioms NativePisotInterface.Singular.Past.Wilson.Continuum.tangent_gram
#print axioms NativePisotInterface.Singular.Past.Wilson.Continuum.stable_of_countable
#print axioms NativePisotInterface.Singular.Past.Wilson.Continuum.measure_calibration
#print axioms NativePisotInterface.Singular.Past.Wilson.Continuum.joint
