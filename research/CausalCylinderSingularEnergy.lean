import research.CausalCylinderDeterminantRigidity
namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull.Tangent
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open UV.Recut UV.Recut.SpectralBalance
open scoped Classical
noncomputable section
namespace Rigidity

variable {ρ : Measure ℝ} (cu : HasEnergyCutoffs ρ) (hn : ρ (Set.Iio 0) = 0)
local notation "F₁" => SpectralBalance.first

def varianceRead (x e : ℝ) := (e-x)^2 * Real.exp (-1*e)

include cu hn in
theorem exact_variance (x : ℝ) :
    Integrable (varianceRead x) ρ ∧
    (∫ e, varianceRead x e ∂ρ) =
      secondMoment ρ 1 - 2*x*F₁ ρ 1 + x^2 * energyRead ρ 1 := by
  have a := energyRead_integrable cu (one_pos : (0:ℝ)<1)
  have b := first_integrable cu hn (one_pos : (0:ℝ)<1)
  have c := second_finite cu hn (one_pos : (0:ℝ)<1)
  have eq : varianceRead x = fun e => e^2 * Real.exp (-1*e) -
      (2*x)*(e*Real.exp (-1*e)) + x^2*Real.exp (-1*e) := by
    funext e
    unfold varianceRead
    ring
  rw [eq]
  refine ⟨(c.sub' (b.const_mul (2*x))).add (a.const_mul (x^2)),?_⟩
  rw [integral_add (c.sub' (b.const_mul _)) (a.const_mul _),integral_sub c (b.const_mul _),
    integral_const_mul,integral_const_mul]
  rfl

include cu hn in
theorem det_variance (nz : ρ ≠ 0) :
    (momentGram ρ).det = energyRead ρ 1 *
      ∫ e, varianceRead (mean ρ 1) e ∂ρ := by
  have p := read_pos cu nz (one_pos : (0:ℝ)<1)
  rw [momentGram,Matrix.det_fin_two_of,(exact_variance cu hn _).2]
  unfold mean
  field_simp
  ring

include cu hn in
theorem singular_support (zero : (momentGram ρ).det = 0) :
    ∀ᵐ e ∂ρ, e = mean ρ 1 := by
  by_cases nz : ρ = 0
  · simp [nz]
  rw [det_variance cu hn nz] at zero
  have vanish := (mul_eq_zero.mp zero).resolve_left (read_pos cu nz one_pos).ne'
  have nn : 0 ≤ varianceRead (mean ρ 1) := fun _ =>
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have ae := (integral_eq_zero_iff_of_nonneg nn (exact_variance cu hn _).1).mp vanish
  filter_upwards [ae] with e he
  change (e-mean ρ 1)^2 * Real.exp (-1*e) = 0 at he
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_right (Real.exp_ne_zero _)))

theorem from_support {x : ℝ} (single : ∀ᵐ e ∂ρ, e = x) (s t : ℝ) :
    energyRead ρ t = Real.exp ((s-t)*x) * energyRead ρ s := by
  rw [energyRead,energyRead,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [single] with e he
  rw [he,← Real.exp_add]
  congr 1
  ring

theorem support_det {x : ℝ} (single : ∀ᵐ e ∂ρ, e = x) : (momentGram ρ).det = 0 := by
  have l : F₁ ρ 1 = x * energyRead ρ 1 := by
    rw [SpectralBalance.first,energyRead,← integral_const_mul]
    exact integral_congr_ae (single.mono fun e he => by rw [he])
  have r : secondMoment ρ 1 = x^2 * energyRead ρ 1 := by
    rw [secondMoment,energyRead,← integral_const_mul]
    exact integral_congr_ae (single.mono fun e he => by rw [he])
  rw [momentGram,Matrix.det_fin_two_of,l,r]
  ring

include cu hn in
theorem singular_peak (nz : ρ ≠ 0) (zero : (momentGram ρ).det = 0) (balance : balanced ρ) :
    (∀ᵐ e ∂ρ, e = 8) ∧
    ∀ t : ℝ, curve ρ t = t^8 * Real.exp ((1-t)*8) * energyRead ρ 1 := by
  have eq : mean ρ 1 = 8 := by
    rw [mean,show F₁ ρ 1 = _ from balance,mul_div_cancel_right₀ _ (read_pos cu nz one_pos).ne']
  have h := singular_support cu hn zero
  rw [eq] at h
  exact ⟨h,fun t => by rw [curve,from_support h 1 t,mul_assoc]⟩

#print axioms singular_peak

def triple (H : ℝ → ℝ) := H 1 * H 3 - H 2 ^ 2

def chord (x e : ℝ) := (Real.exp (-e) - x)^2 * Real.exp (-e)

include cu in
theorem chord_identity (x : ℝ) :
    Integrable (chord x) ρ ∧ (∫ e, chord x e ∂ρ) =
      energyRead ρ 3 - 2*x*energyRead ρ 2 + x^2*energyRead ρ 1 := by
  have a := energyRead_integrable cu (one_pos : (0:ℝ)<1)
  have b := energyRead_integrable cu (by norm_num : (0:ℝ)<2)
  have c := energyRead_integrable cu (by norm_num : (0:ℝ)<3)
  have eq : chord x = fun e => Real.exp (-3*e) - 2*x * Real.exp (-2*e) +
      x^2 * Real.exp (-1*e) := by
    funext e
    have k (n : ℕ) : Real.exp (-(n:ℝ)*e) = (Real.exp (-e))^n := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have k₂ := k 2
    have k₃ := k 3
    norm_num at k₂ k₃
    rw [chord,neg_mul,neg_mul,neg_mul,k₂,k₃]
    ring
  rw [eq]
  refine ⟨(c.sub' (b.const_mul (2*x))).add (a.const_mul (x^2)),?_⟩
  rw [integral_add (c.sub' (b.const_mul _)) (a.const_mul _),integral_sub c (b.const_mul _),
    integral_const_mul,integral_const_mul]
  rfl

include cu in
theorem triple_identity (nz : ρ ≠ 0) :
    triple (energyRead ρ) = energyRead ρ 1 *
      ∫ e, chord (energyRead ρ 2 / energyRead ρ 1) e ∂ρ := by
  rw [triple,(chord_identity cu _).2]
  have p := read_pos cu nz (one_pos : (0:ℝ)<1)
  field_simp
  ring

include cu hn in
theorem triple_zero : triple (energyRead ρ) = 0 ↔ (momentGram ρ).det = 0 := by
  by_cases nz : ρ = 0
  · simp [nz,triple,momentGram,Matrix.det_fin_two,energyRead,SpectralBalance.first,secondMoment]
  rw [triple_identity cu nz,mul_eq_zero,or_iff_right (read_pos cu nz one_pos).ne']
  let x := energyRead ρ 2 / energyRead ρ 1
  have nn : 0 ≤ chord x := fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  rw [integral_eq_zero_iff_of_nonneg nn (chord_identity cu x).1]
  constructor
  · intro h
    apply support_det (x := -Real.log x)
    filter_upwards [h] with e he
    change (Real.exp (-e) - x)^2 * Real.exp (-e) = 0 at he
    have eq := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_right
      (Real.exp_ne_zero _)))
    rw [← eq,Real.log_exp,neg_neg]
  intro h
  have single := singular_support cu hn h
  have eq : x = Real.exp (-mean ρ 1) := by
    unfold x
    rw [from_support single 1 2,mul_div_cancel_right₀ _ (read_pos cu nz one_pos).ne']
    norm_num
  filter_upwards [single] with e he
  change chord x e = 0
  rw [chord,he,eq,sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul]

#print axioms triple_zero

def areaRead (ρ : Measure ℝ) (r : ℝ) := (momentGram (window ρ r)).det

theorem area_formula {r : ℝ} (rp : 0 < r) :
    areaRead ρ r = (zoomWeight r)^2 * r^2 *
      (energyRead ρ r * secondMoment ρ r - (F₁ ρ r)^2) := by
  have l : F₁ (window ρ r) 1 = zoomWeight r * (r * F₁ ρ r) := by
    rw [SpectralBalance.first,window,if_pos rp,integral_smul_measure,
      ENNReal.toReal_ofReal (show 0 ≤ zoomWeight r by unfold zoomWeight; positivity),
      integral_map (by fun_prop) (by fun_prop),smul_eq_mul,SpectralBalance.first,
      ← integral_const_mul (r := r)]
    congr 1
    apply integral_congr_ae
    filter_upwards with e
    ring
  have s : secondMoment (window ρ r) 1 = zoomWeight r * (r^2 * secondMoment ρ r) := by
    rw [secondMoment,window,if_pos rp,integral_smul_measure,
      ENNReal.toReal_ofReal (show 0 ≤ zoomWeight r by unfold zoomWeight; positivity),
      integral_map (by fun_prop) (by fun_prop),smul_eq_mul,secondMoment,
      ← integral_const_mul (r := r^2)]
    congr 1
    apply integral_congr_ae
    filter_upwards with e
    ring
  rw [areaRead,momentGram,Matrix.det_fin_two_of,l,s,window_read rp,UV.blowup,one_mul]
  ring

include cu hn in
theorem area_cont : ContinuousOn (areaRead ρ) (Set.Ioi 0) := by
  intro r rp
  have p : 0 < r := rp
  have z : ContinuousAt zoomWeight r := by
    unfold zoomWeight
    fun_prop (disch := positivity)
  have s : ContinuousAt (secondMoment ρ) r := by
    have pos : ∀ᵐ e : ℝ ∂ρ, 0 ≤ e := by
      rw [ae_iff,show {e : ℝ | ¬ 0 ≤ e} = Set.Iio 0 from Set.ext fun _ => not_le]
      exact hn
    refine continuousAt_of_dominated (F := fun t e => e^2 * Real.exp (-t*e)) ?_ ?_
      (second_finite cu hn (half_pos p)) ?_
    · exact Eventually.of_forall fun _ => (by fun_prop : Continuous _).aestronglyMeasurable
    · filter_upwards [lt_mem_nhds (half_lt_self p)] with t ht
      filter_upwards [pos] with e he
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg ht.le) he)) (sq_nonneg _)
    · exact Eventually.of_forall fun _ => by fun_prop
  have h := ((z.pow 2).mul ((show ContinuousAt (fun x : ℝ => x) r from continuousAt_id) |>.pow 2)).mul
    (((read_deriv cu hn p).continuousAt.mul s).sub ((first_deriv cu hn p).continuousAt.pow 2))
  refine (h.congr ?_).continuousWithinAt
  filter_upwards [lt_mem_nhds p] with t ht
  exact (area_formula ht).symm

def detValues (ρ : Measure ℝ) :=
  {d | ∃ μ, UV.LimitMeasure (energyRead ρ) μ ∧ (momentGram μ).det = d}

include cu hn in
theorem area_interval (all : HasLimits (energyRead ρ)) {a b : ℝ}
    (ha : a ∈ detValues ρ) (hb : b ∈ detValues ρ) :
    Set.Ioo a b ⊆ detValues ρ := by
  rintro c hc
  obtain ⟨μ,⟨U,fu,u⟩,rfl⟩ := ha
  obtain ⟨ν,⟨V,fv,v⟩,rfl⟩ := hb
  have often : ∃ᶠ r in 𝓝[>] (0:ℝ), areaRead ρ r = c := by
    intro no
    obtain ⟨δ,dp,away⟩ := (nhdsGT_basis (0:ℝ)).mem_iff.mp no
    have near : 𝓝[>] (0:ℝ) ≤ 𝓟 (Set.Ioo 0 δ) :=
      le_principal_iff.mpr ((nhdsGT_basis _).mem_of_mem dp)
    obtain ⟨r,mem,eq⟩ := isPreconnected_Ioo.intermediate_value_Ioo (fu.trans near)
      (fv.trans near) ((area_cont cu hn).mono (fun _ h => h.1))
      (det_transfer cu hn fu u) (det_transfer cu hn fv v) hc
    exact away mem eq
  let L := (𝓝[>] (0:ℝ)) ⊓ 𝓟 {r | areaRead ρ r = c}
  have live : NeBot L := frequently_iff_neBot.mp often
  let Z := Ultrafilter.of L
  have fine : (Z : Filter ℝ) ≤ 𝓝[>] 0 := (Ultrafilter.of_le L).trans inf_le_left
  have hit : ∀ᶠ r in (Z : Filter ℝ), areaRead ρ r = c :=
    le_principal_iff.mp ((Ultrafilter.of_le L).trans inf_le_right)
  obtain ⟨σ,h⟩ := all Z fine
  exact ⟨σ,⟨Z,fine,h⟩,tendsto_nhds_unique (det_transfer cu hn fine h)
    (tendsto_const_nhds.congr' (hit.mono fun _ e => e.symm))⟩

#print axioms area_interval

def chords (ρ : Measure ℝ) (n : ℕ) :=
  triple (fun t => UV.blowup (energyRead ρ) t (radius n))

def detectsTwo (ρ : Measure ℝ) :=
  ∃ b : ℝ, 0 < b ∧ ∃ᶠ n in atTop, b ≤ chords ρ n

theorem chord_transfer {μ : Measure ℝ} {V : Ultrafilter ℕ}
    (h : UV.Physical (energyRead ρ) (V.map radius) μ) :
    Tendsto (chords ρ) (V : Filter ℕ) (𝓝 (triple (energyRead μ))) := by
  have part (t : ℝ) (tp : 0 < t) :
      Tendsto (fun n => UV.blowup (energyRead ρ) t (radius n)) (V : Filter ℕ)
        (𝓝 (energyRead μ t)) := tendsto_map'_iff.mp (h.2.2.2.2 t tp)
  exact ((part 1 one_pos).mul (part 3 (by norm_num))).sub ((part 2 zero_lt_two).pow 2)

theorem zero_test (all : HasLimits (energyRead ρ)) (zero : UniformDet ρ 0) :
    Tendsto (chords ρ) atTop (𝓝 0) := by
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro V fine
  have rad : Tendsto radius (V : Filter ℕ) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨radius_small.mono_left fine,Eventually.of_forall radius_positive⟩
  obtain ⟨μ,h⟩ := all (V.map radius) rad
  have eq := (triple_zero h.2.2.1 h.2.1).mpr (zero μ ⟨V.map radius,rad,h⟩)
  exact eq ▸ chord_transfer h

include cu hn in
theorem unique_area (all : HasLimits (energyRead ρ)) (few : (detValues ρ).Countable)
    (hit : detectsTwo ρ) : ∃ D : ℝ, 0 < D ∧ UniformDet ρ D := by
  have unique : (detValues ρ).Subsingleton := by
    intro a ha b hb
    exact le_antisymm (Cardinal.Real.Ioo_countable_iff.mp (few.mono (area_interval cu hn all hb ha)))
      (Cardinal.Real.Ioo_countable_iff.mp (few.mono (area_interval cu hn all ha hb)))
  let V := Ultrafilter.of (𝓝[>] (0:ℝ))
  have fine : (V : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  obtain ⟨μ,h⟩ := all V fine
  have mem : (momentGram μ).det ∈ detValues ρ := ⟨μ,⟨V,fine,h⟩,rfl⟩
  have uniform : UniformDet ρ (momentGram μ).det :=
    fun σ k => unique ⟨σ,k,rfl⟩ mem
  refine ⟨_,lt_of_le_of_ne (momentGram_nonneg h.2.2.1 h.2.1) ?_,uniform⟩
  intro eq
  obtain ⟨b,p,high⟩ := hit
  rw [← eq] at uniform
  exact high ((zero_test all uniform).eventually (gt_mem_nhds p) |>.mono fun _ e => e.not_ge)

theorem standard_chord {a : ℝ} (uv : UVRead (energyRead ρ) a) :
    Tendsto (chords ρ) atTop (𝓝 (a^2 * (1 / 3^8 - 1 / 2^16))) := by
  have rad : Tendsto radius atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨radius_small,Eventually.of_forall radius_positive⟩
  have pt (t : ℝ) (tp : 0 < t) := (uv_dilate uv tp).comp rad
  have lim := ((pt 1 one_pos).mul (pt 3 (by norm_num))).sub ((pt 2 zero_lt_two).pow 2)
  convert lim using 2
  · rfl
  ring

#print axioms unique_area
#print axioms standard_chord

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ}
  {hm : StrictMono m} {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B) (hg : g.IsSimple) (hs : 0 < slope)
local notation "X" => visible B Q hg hs

def chordIndex (n : ℕ) := 6*n+5

theorem base_far : Tendsto chordIndex atTop atTop :=
  tendsto_atTop_mono (show ∀ n : ℕ, n ≤ chordIndex n from fun n => by unfold chordIndex; omega) tendsto_id

theorem ratios (n : ℕ) :
    radius (3*n+2) = 2 * radius (chordIndex n) ∧ radius (2*n+1) = 3 * radius (chordIndex n) := by
  unfold chordIndex radius
  push_cast
  constructor <;> field_simp <;> ring

def gridChord (T : Row g slope m o hm F) (n : ℕ) :=
  zoomWeight (radius (chordIndex n))^2 *
    (limitPair T (chordIndex n) * limitPair T (2*n+1) - limitPair T (3*n+2)^2)

theorem gridChord_eq (n : ℕ) :
    gridChord S n = triple (fun t => UV.blowup (energyRead X) t (radius (chordIndex n)) +
      zoomWeight (radius (chordIndex n)) * Source.stationaryWeight B Q hg hs) := by
  rw [gridChord,physical_pair B Q hs hg,physical_pair B Q hs hg,physical_pair B Q hs hg,
    (ratios n).1,(ratios n).2,triple]
  simp only [UV.blowup,one_mul]
  unfold visible Source.observed
  ring

theorem grid_transfer {V : Ultrafilter ℕ} {μ : Measure ℝ} (fine : (V : Filter ℕ) ≤ atTop)
    (h : UV.Physical (energyRead X) (V.map (radius ∘ chordIndex)) μ) :
    Tendsto (gridChord S) (V : Filter ℕ) (𝓝 (triple (energyRead μ))) := by
  have rad : Tendsto (radius ∘ chordIndex) (V : Filter ℕ) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(radius_small.comp base_far).mono_left fine,
      Eventually.of_forall fun _ => radius_positive _⟩
  let Y := fun n t => UV.blowup (energyRead X) t (radius (chordIndex n)) +
    zoomWeight (radius (chordIndex n)) * Source.stationaryWeight B Q hg hs
  have each (t : ℝ) (tp : 0 < t) :
      Tendsto (fun n => Y n t) (V : Filter ℕ) (𝓝 (energyRead μ t)) := by
    have p := h.2.2.2.2 t tp
    change Tendsto _ (Filter.map (radius ∘ chordIndex) (V : Filter ℕ)) _ at p
    rw [tendsto_map'_iff] at p
    have sum := p.add ((Source.constant_limit (Source.stationaryWeight B Q hg hs)).comp rad)
    rw [add_zero] at sum
    exact sum
  have lim := ((each 1 one_pos).mul (each 3 (by norm_num))).sub ((each 2 zero_lt_two).pow 2)
  exact lim.congr fun n => (gridChord_eq B Q hg hs n).symm

theorem grid_positive (few : (detValues X).Countable)
    (present : ∃ b : ℝ, 0 < b ∧ ∃ᶠ n in atTop, b ≤ gridChord S n) :
    ∃ D : ℝ, 0 < D ∧ Tendsto (levelDet X) atTop (𝓝 D) := by
  have sub := visible_le B Q hg hs
  have c : HasEnergyCutoffs X := fun t ht =>
    (lintegral_mono' sub le_rfl).trans_lt (B.E.cut t ht)
  have zero : X (Set.Iio 0) = 0 := le_antisymm ((sub _).trans_eq B.E.hn) bot_le
  have all : HasLimits (energyRead X) := fun _ fine => component B hg hs fine sub
  have hit : detectsTwo X := by
    obtain ⟨b,bp,often⟩ := present
    let L := (atTop : Filter ℕ) ⊓ 𝓟 {n | b ≤ gridChord S n}
    have live : NeBot L := frequently_iff_neBot.mp often
    let V := Ultrafilter.of L
    have fine : (V : Filter ℕ) ≤ atTop := (Ultrafilter.of_le L).trans inf_le_left
    have high : ∀ᶠ n in (V : Filter ℕ), b ≤ gridChord S n :=
      le_principal_iff.mp ((Ultrafilter.of_le L).trans inf_le_right)
    have rad : Tendsto (radius ∘ chordIndex) (V : Filter ℕ) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨(radius_small.comp base_far).mono_left fine,
        Eventually.of_forall fun _ => radius_positive _⟩
    obtain ⟨μ,h⟩ := all (V.map (radius ∘ chordIndex)) rad
    have ge := ge_of_tendsto (grid_transfer B Q hg hs fine h) high
    have lim : Tendsto (chords X) (V.map chordIndex : Filter ℕ) (𝓝 (triple (energyRead μ))) := by
      apply chord_transfer
      rw [Ultrafilter.map_map]
      exact h
    refine ⟨b/2,half_pos bp,?_⟩
    have later := lim.eventually (le_mem_nhds ((half_lt_self bp).trans_le ge))
    exact later.frequently.filter_mono (base_far.mono_left fine)
  obtain ⟨D,dp,same⟩ := unique_area c zero all few hit
  have rad : Tendsto radius atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨radius_small,Eventually.of_forall radius_positive⟩
  exact ⟨D,dp,((det_iff c zero all).mp same).comp rad⟩

#print axioms grid_positive

local notation "G" => Source.observed B Q hg hs

theorem axis_limits {a : ℝ} (ep : edgeValue G a) : 0 ≤ a ∧ a ≤ 1 := by
  obtain ⟨V,fine,lim⟩ := mapClusterPt_iff_ultrafilter.mp (endpoints_live B Q hg hs ep)
  have bd : ∀ᶠ r in (V : Filter ℝ), normalized G r ∈ Set.Icc (0:ℝ) 1 :=
    fine (observed_range B Q hg hs)
  exact isClosed_Icc.mem_of_tendsto lim bd

theorem singular_iff : 0 ∈ detValues X ↔ bottomValue G = 0 := by
  constructor
  · rintro ⟨μ,⟨U,fine,h⟩,zero⟩
    have sup := singular_support h.2.2.1 h.2.1 zero
    have law (t : ℝ) : curve μ t = t^8 * (Real.exp ((1-t)*mean μ 1) * energyRead μ 1) := by
      rw [curve,from_support sup 1 t]
    have vanish : Tendsto (curve μ) (𝓝[>] 0) (𝓝 0) := by
      have cont : Continuous (fun t : ℝ =>
          t^8 * (Real.exp ((1-t)*mean μ 1) * energyRead μ 1)) := by fun_prop
      have l := (cont.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
      rw [zero_pow (by decide : 8 ≠ 0),zero_mul] at l
      exact l.congr fun t => (law t).symm
    refine le_antisymm (ge_of_tendsto vanish ?_) (axis_limits B Q hg hs (Or.inl rfl)).1
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (curve_cluster fine h ht).liminf_le (range_bounds B Q hg hs).1
  intro z
  obtain ⟨U,μ,ν,fine,h,_,_,eq,_⟩ := endpoint_law B Q hg hs (a := 0) (Or.inl z.symm)
  refine ⟨μ,⟨U,fine,h⟩,?_⟩
  have null : μ = 0 := by
    by_contra nz
    exact (read_pos h.2.2.1 nz one_pos).ne' eq
  rw [null]
  simp [momentGram,Matrix.det_fin_two,energyRead,SpectralBalance.first,secondMoment]

theorem single_burst (dead : UniformDet X 0) (pos : 0 < topValue G) :
    bottomValue G = 0 ∧ Set.Icc 0 (topValue G) ⊆ heights S ∧
    ∃ μ : Measure ℝ, clearedLaw B Q hg hs μ ∧ (∀ᵐ e ∂μ, e = 8) ∧
      ∀ t : ℝ, curve μ t = t^8 * Real.exp ((1-t)*8) * topValue G := by
  obtain ⟨V,σ,_,fine,obs,_⟩ := endpoint_law B Q hg hs (a := topValue G) (Or.inr rfl)
  have mem : UV.LimitMeasure (energyRead X) σ := ⟨V,fine,obs⟩
  have z := (singular_iff B Q hg hs).mp ⟨σ,mem,dead σ mem⟩
  have gap := z.trans_lt pos
  refine ⟨z,by rw [← z]; exact twice_cleared B Q hg hs gap,?_⟩
  obtain ⟨μ,live,eq,bal,_⟩ := critical_pair B Q hg hs gap (a := topValue G) (Or.inr rfl)
  refine ⟨μ,live,?_⟩
  obtain ⟨U,ν,uf,_,vis,_⟩ := live
  have rad : Tendsto radius (U : Filter ℕ) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨radius_small.mono_left uf,Eventually.of_forall radius_positive⟩
  have det := dead μ ⟨U.map radius,rad,vis⟩
  have nz : μ ≠ 0 := by
    intro null
    rw [null] at eq
    simp [energyRead] at eq
    exact pos.ne eq
  obtain ⟨one,law⟩ := singular_peak vis.2.2.1 vis.2.1 nz det bal
  exact ⟨one,fun t => by rw [law t,eq]⟩

theorem determinant_alternatives :
    (∃ a : ℝ, 0 < a ∧ Tendsto (price S) atTop (𝓝 a)) ∨
    (UniformDet X 0 ∧ Tendsto (gridChord S) atTop (𝓝 0) ∧ bottomValue G = 0) ∨
    (∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ Set.Icc a b ⊆ detValues X) := by
  have sub := visible_le B Q hg hs
  have c : HasEnergyCutoffs X := fun t ht =>
    (lintegral_mono' sub le_rfl).trans_lt (B.E.cut t ht)
  have zero : X (Set.Iio 0) = 0 := le_antisymm ((sub _).trans_eq B.E.hn) bot_le
  have all : HasLimits (energyRead X) := fun _ fine => component B hg hs fine sub
  have positive {a : ℝ} (ha : a ∈ detValues X) : 0 ≤ a := by
    obtain ⟨μ,⟨V,_,h⟩,rfl⟩ := ha
    exact momentGram_nonneg h.2.2.1 h.2.1
  by_cases wide : ∃ a ∈ detValues X, ∃ b ∈ detValues X, a < b
  · obtain ⟨a,ha,b,hb,lt⟩ := wide
    refine Or.inr (Or.inr ⟨a,b,positive ha,lt,?_⟩)
    intro x hx
    rcases hx.1.eq_or_lt with e|l
    · exact e ▸ ha
    rcases hx.2.eq_or_lt with e|r
    · exact e.symm ▸ hb
    exact area_interval c zero all ha hb ⟨l,r⟩
  obtain ⟨V,σ,_,fine,obs,_⟩ := endpoint_law B Q hg hs (a := topValue G) (Or.inr rfl)
  have mem : (momentGram σ).det ∈ detValues X := ⟨σ,⟨V,fine,obs⟩,rfl⟩
  have same : UniformDet X (momentGram σ).det := by
    intro τ h
    have ht : (momentGram τ).det ∈ detValues X := ⟨τ,h,rfl⟩
    exact le_antisymm (le_of_not_gt fun lt => wide ⟨_,mem,_,ht,lt⟩)
      (le_of_not_gt fun lt => wide ⟨_,ht,_,mem,lt⟩)
  rcases (positive mem).eq_or_lt with eq | dp
  · rw [← eq] at same
    refine Or.inr (Or.inl ⟨same,?_,(singular_iff B Q hg hs).mp (eq.symm ▸ mem)⟩)
    apply (tendsto_iff_ultrafilter _ _ _).mpr
    intro U uf
    have rad : Tendsto (radius ∘ chordIndex) (U : Filter ℕ) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨(radius_small.comp base_far).mono_left uf,
        Eventually.of_forall fun _ => radius_positive _⟩
    obtain ⟨μ,h⟩ := all (U.map (radius ∘ chordIndex)) rad
    have z := (triple_zero h.2.2.1 h.2.1).mpr (same μ ⟨U.map (radius ∘ chordIndex),rad,h⟩)
    exact z ▸ grid_transfer B Q hg hs uf h
  exact Or.inl ⟨_,Real.sqrt_pos.mpr (div_pos dp (by norm_num : (0:ℝ)<8)),
    coefficient B Q hg hs dp same⟩

#print axioms singular_iff
#print axioms single_burst
#print axioms determinant_alternatives

theorem discrete_area : detValues X = marks (levelDet X) := by
  have cont : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ => M.det) := continuous_id.matrix_det
  ext d
  constructor
  · rintro ⟨σ,⟨V,vf,h⟩,rfl⟩
    have along := mesh_physical vf (monotone B Q hs hg) h
    let Z := V.map idx
    have far : (Z : Filter ℕ) ≤ atTop := idx_far.mono_left vf
    have vis' : UV.Physical G (Z.map radius) σ := by
      unfold Z
      rw [Ultrafilter.map_map]
      exact along
    exact ⟨Z,far,(cont.tendsto _).comp (transfer_at B Q hg hs far vis').2⟩
  rintro ⟨V,fine,lim⟩
  have rad : Tendsto radius (V : Filter ℕ) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨radius_small.mono_left fine,Eventually.of_forall radius_positive⟩
  obtain ⟨μ,_,h,_⟩ := shared B Q hg hs (U := V.map radius) rad
  exact ⟨μ,⟨V.map radius,rad,h⟩,
    tendsto_nhds_unique ((cont.tendsto _).comp (transfer_at B Q hg hs fine h).2) lim⟩

include B Q hg hs in
theorem price_chord {a : ℝ} (lim : Tendsto (price S) atTop (𝓝 a)) :
    Tendsto (gridChord S) atTop (𝓝 (a^2 * (1 / 3^8 - 1 / 2^16))) := by
  have law : UVRead (energyRead X) a := (direct B Q hs hg).mp lim
  have rad : Tendsto (radius ∘ chordIndex) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨radius_small.comp base_far,Eventually.of_forall fun _ => radius_positive _⟩
  have each (t : ℝ) (tp : 0 < t) := ((uv_dilate law tp).comp rad).add
    ((Source.constant_limit (Source.stationaryWeight B Q hg hs)).comp rad)
  have l := ((each 1 one_pos).mul (each 3 (by norm_num))).sub ((each 2 zero_lt_two).pow 2)
  rw [show a^2 * (1 / 3^8 - 1 / 2^16) = (a / 1^8 + 0) * (a / 3^8 + 0) -
        (a / 2^8 + 0)^2 by ring]
  exact l.congr fun n => (gridChord_eq B Q hg hs n).symm

def acrossLevels (T : Row g slope m o hm F) (ρ : Measure ℝ) : Prop :=
  (∀ a b : ℝ, 0 ≤ a → a < b → ¬ Set.Icc a b ⊆ marks (levelDet ρ)) ∧
  ∃ b : ℝ, 0 < b ∧ ∃ᶠ n in atTop, b ≤ gridChord T n

theorem across_iff :
    acrossLevels S X ↔ ∃ a : ℝ, 0 < a ∧ Tendsto (price S) atTop (𝓝 a) := by
  rw [acrossLevels,← discrete_area B Q hg hs]
  constructor
  · rintro ⟨narrow,b,bp,high⟩
    rcases determinant_alternatives B Q hg hs with ok|⟨_,quiet,_⟩|⟨x,y,xp,lt,broad⟩
    · exact ok
    · exact (high ((quiet.eventually (gt_mem_nhds bp)).mono fun _ e => e.not_ge)).elim
    exact (narrow x y xp lt broad).elim
  rintro ⟨a,ap,lim⟩
  have det := (exact_det B Q hg hs ap).mpr lim
  have same := grid_uniform B Q hg hs det
  have uniq {x : ℝ} (h : x ∈ detValues X) : x = 8*a^2 := by
    obtain ⟨μ,m,rfl⟩ := h
    exact same μ m
  have pos : 0 < a^2 * (1 / 3^8 - 1 / 2^16) := mul_pos (pow_pos ap 2) (by norm_num)
  refine ⟨?_,_,half_pos pos,((price_chord B Q hg hs lim).eventually
    (le_mem_nhds (half_lt_self pos))).frequently⟩
  intro x y _ lt inside
  exact lt.ne ((uniq (inside ⟨le_rfl,lt.le⟩)).trans (uniq (inside ⟨lt.le,le_rfl⟩)).symm)

#print axioms discrete_area
#print axioms price_chord
#print axioms across_iff

local notation "Y" => visible B Q hg hs + fixed B Q hg hs

theorem combined :
    HasEnergyCutoffs (Y) ∧ (Y) (Set.Iio 0) = 0 ∧
    ∀ n, limitPair S n = energyRead (Y) (radius n) := by
  have le : (Y) ≤ S.spectrum := (Measure.le_add_right (le_refl (Y))).trans_eq (partition B Q hg hs)
  have cu' : HasEnergyCutoffs (Y) := fun t ht =>
    (lintegral_mono' le le_rfl).trans_lt (B.E.cut t ht)
  have fixedCut : HasEnergyCutoffs (fixed B Q hg hs) := fun t ht =>
    (lintegral_mono' (Measure.le_add_left le_rfl) le_rfl).trans_lt (cu' t ht)
  have mainCut : HasEnergyCutoffs X := fun t ht =>
    (lintegral_mono' (visible_le B Q hg hs) le_rfl).trans_lt (B.E.cut t ht)
  refine ⟨cu',le_antisymm ((le _).trans_eq B.E.hn) bot_le,?_⟩
  intro n
  rw [UV.common_read mainCut fixedCut (radius_positive _),physical_pair B Q hs hg]
  have rest : energyRead (fixed B Q hg hs) (radius n) = Source.stationaryWeight B Q hg hs :=
    Source.stationary_read _ _ _
  rw [rest]
  rfl

theorem exact_grid (n : ℕ) :
    gridChord S n = triple (energyRead (window (Y) (radius (chordIndex n)))) := by
  have law := (combined B Q hg hs).2.2
  rw [gridChord,law,law,law,(ratios n).1,(ratios n).2,triple,
      window_read (radius_positive _),window_read (radius_positive _),window_read (radius_positive _)]
  simp only [UV.blowup,one_mul]
  ring

include B Q hg hs in
theorem grid_nonneg (n : ℕ) : 0 ≤ gridChord S n := by
  rw [exact_grid B Q hg hs]
  let μ := window (Y) (radius (chordIndex n))
  have c : HasEnergyCutoffs μ := window_cut (combined B Q hg hs).1 _
  by_cases null : μ = 0
  · change 0 ≤ triple (energyRead μ)
    simp [null,triple,energyRead]
  rw [triple_identity c null]
  exact mul_nonneg (read_pos c null one_pos).le
    (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)

theorem grid_zero {n : ℕ} :
    gridChord S n = 0 ↔ ∃ x : ℝ, ∀ᵐ e ∂(Y), e = x := by
  obtain ⟨c,h,_⟩ := combined B Q hg hs
  let r := radius (chordIndex n)
  have rp : 0 < r := radius_positive _
  have small : r < 1 := by
    unfold r radius chordIndex
    apply inv_lt_one_of_one_lt₀
    exact lt_add_of_pos_left _ (Nat.cast_pos.mpr (by omega))
  rw [exact_grid B Q hg hs,triple_zero (window_cut c r) (window_zero h r)]
  have wt := (ENNReal.ofReal_pos.mpr (zoomWeight_pos rp small)).ne'
  have scale_ae (σ : Measure ℝ) (p : ℝ → Prop) :
      (∀ᵐ e ∂(ENNReal.ofReal (zoomWeight r) • σ), p e) ↔ ∀ᵐ e ∂σ, p e := by
    simp [ae_iff,wt]
  constructor
  · intro det
    let x := mean (window (Y) r) 1
    have all : ∀ᵐ e ∂window (Y) r, e = x := singular_support (window_cut c r) (window_zero h r) det
    rw [window,if_pos rp,scale_ae] at all
    refine ⟨x/r,?_⟩
    filter_upwards [ae_of_ae_map (by fun_prop) all] with e he
    exact (eq_div_iff rp.ne').mpr ((mul_comm e r).trans he)
  rintro ⟨x,hx⟩
  apply support_det (x := r*x)
  rw [window,if_pos rp,scale_ae,ae_map_iff (by fun_prop) (by simp)]
  exact hx.mono fun e he => congrArg (r*·) he

include B Q hg hs in
theorem zero_propagates {n : ℕ} (empty : gridChord S n = 0) :
    (∀ k, gridChord S k = 0) ∧ Tendsto (price S) atTop (𝓝 0) := by
  obtain ⟨x,hx⟩ := (grid_zero B Q hg hs).mp empty
  refine ⟨fun k => (grid_zero B Q hg hs).mpr ⟨x,hx⟩,?_⟩
  have rad : Tendsto radius atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨radius_small,Eventually.of_forall radius_positive⟩
  have z := (Source.constant_limit (energyRead (Y) 1)).comp rad
  have p := (((radius_small.const_sub 1).mul_const x).rexp).mul z
  rw [mul_zero] at p
  refine p.congr fun k => ?_
  rw [price,(combined B Q hg hs).2.2 k,from_support hx 1 (radius k),Function.comp_apply]
  exact mul_left_comm _ _ _

include B Q hg hs in
theorem every_cut_positive (live : signalPresent g slope m o) (n : ℕ) :
    0 < gridChord S n := by
  refine lt_of_le_of_ne (grid_nonneg B Q hg hs n) ?_
  intro z
  have lim := (zero_propagates B Q hg hs z.symm).2
  obtain ⟨b,bp,often⟩ := live
  rw [exact_value B Q hs] at often
  exact often ((lim.eventually (gt_mem_nhds bp)).mono fun _ h => h.not_ge)

#print axioms every_cut_positive
#print axioms grid_zero
#print axioms zero_propagates

end Rigidity
end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull.Tangent

namespace NativePisotInterface.Singular.Past.Wilson
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime SpaceTime Connected
open Orbit Orbit.Branch Bands.Wordwise Waiting.Horizon
open UV.Recut (radius radius_positive radius_small)
open scoped Classical
noncomputable section
open SpaceTime.Source LocalHull LocalHull.Tangent

theorem joint_from_shared_levels
    (input : ∀ g : GaugeGroup, ∀ hg : g.IsSimple, ∃ slope : ℝ, ∃ hs : 0 < slope,
      ∃ A : History.Family g slope, ∃ W : Recut.Tables,
      ∀ {m o r : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
        {S : Row g slope m o hm F} {row base : ℕ → History.Law} {rows : Bands.Rows}
        (K : Record (allWords (grid g slope) A) W S row base rows)
        (B : Action (grid g slope) A K) (Q : Translation B) (L : RatioLimit g slope m o r),
        (MobileFailure g slope m o → ∀ k, ∀ v : Letters (k+1), ∀ t : WilsonFamily.SeparatedTest (k+1),
          Active g slope m o v t → PersistentRows g slope m v t → DenseLines g slope m v t →
          TensorDemand g slope m v t → OrderDemand g slope m v t →
          WordBudget.ScalarTails g slope m o v t ∧ WordBudget.GroupedBands g slope m o v t) ∧
        Rigidity.acrossLevels S (visible B Q hg hs) ∧
        ∀ c, ∀ pos : 0 < c, UVRead (fun t => c^2 * Source.observed B Q hg hs t) (target g) →
          ReadingsAt B Q hg hs L pos) :
    JointExistence := by
  apply joint_from_pairs
  intro g hg
  obtain ⟨s,hs,A,W,h⟩ := input g hg
  refine ⟨s,hs,A,W,?_⟩
  intro m o r hm F S row base rows K B Q L
  obtain ⟨pay,trace,build⟩ := h K B Q L
  exact ⟨pay,(Rigidity.across_iff B Q hg hs).mp trace,build⟩

#print axioms joint_from_shared_levels
end
end NativePisotInterface.Singular.Past.Wilson
