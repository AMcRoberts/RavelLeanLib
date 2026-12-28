import research.ObserverRecord

/-! Spacetime densities of the one-thread record. Each encounter is
measured on the interval between the two signals at the observer.
Use the open causal diamond as its finite resolution cell. -/
namespace NativePisotInterface.Singular
open PisotSpec PisotSpec.Subst JointSpectral JointSpectral.Observer MeasureTheory Filter
open Foundations.Substitutions.YangMills.Spectral
open scoped Topology Classical ENNReal Pointwise
noncomputable section

def diamond (r : ℝ) : Set Momentum :=
  {p | ‖space p‖ < energy p ∧ ‖space p‖ < r - energy p}

theorem diamond_open (r : ℝ) : IsOpen (diamond r) :=
  (isOpen_lt space_cont.norm energy_cont).inter
    (isOpen_lt space_cont.norm (continuous_const.sub energy_cont))

theorem rest_space (r : ℝ) : space (timeStep r) = 0 := by
  ext j
  exact (PiLp.single_apply 2 ℝ (Fin.last 3) r j.castSucc).trans (if_neg (Fin.castSucc_ne_last j))

theorem rest_energy (r : ℝ) : energy (timeStep r) = r := by simp [timeStep,energy]

theorem diamond_signals (r : ℝ) (p : Momentum) :
    p ∈ diamond r ↔ ‖space p‖ < energy p ∧
      ‖space (timeStep r - p)‖ < energy (timeStep r - p) := by
  rw [show space (timeStep r - p) = space (timeStep r) - space p from rfl,
    show energy (timeStep r - p) = energy (timeStep r) - energy p from rfl,
    rest_space,rest_energy,zero_sub,norm_neg]
  rfl

theorem diamond_dilate {r : ℝ} (hr : 0 < r) : diamond r = r • diamond 1 := by
  have eq (p : Momentum) : r • p ∈ diamond r ↔ p ∈ diamond 1 := by
    change ‖r • space p‖ < r * energy p ∧ ‖r • space p‖ < r - r * energy p ↔ _
    change _ ↔ ‖space p‖ < energy p ∧ ‖space p‖ < 1 - energy p
    rw [norm_smul,Real.norm_of_nonneg hr.le,show r - r * energy p = r * (1 - energy p) by
      rw [mul_sub,mul_one],mul_lt_mul_iff_right₀ hr,mul_lt_mul_iff_right₀ hr]
  ext p
  constructor
  · intro h
    exact ⟨r⁻¹ • p,(eq _).mp (by rwa [smul_inv_smul₀ hr.ne']),smul_inv_smul₀ hr.ne' _⟩
  · rintro ⟨q,hq,rfl⟩
    exact (eq q).mpr hq

def unitVolume := volume.real (diamond 1)

theorem unitVolume_pos : 0 < unitVolume := by
  have ne : (diamond 1).Nonempty := by
    refine ⟨timeStep (1/2),?_⟩
    unfold diamond
    simp only [Set.mem_ofPred_eq,rest_space,rest_energy,norm_zero]
    exact ⟨one_half_pos,sub_pos.mpr (half_lt_self one_pos)⟩
  have sub : diamond 1 ⊆ Metric.closedBall (0 : Momentum) (Real.sqrt 2) := by
    intro p hp
    have lo := (norm_nonneg _).trans hp.1.le
    have hi := (sub_nonneg.mp ((norm_nonneg _).trans hp.2.le))
    have sn : ‖space p‖ ≤ 1 := hp.1.le.trans hi
    have sq : ‖p‖^2 = ‖space p‖^2 + energy p ^ 2 := by
      rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
        PiLp.inner_apply,Fin.sum_univ_castSucc,PiLp.inner_apply,sq]
      rfl
    rw [Metric.mem_closedBall,dist_zero_right,Real.le_sqrt (norm_nonneg _) zero_le_two,sq]
    have h := add_le_add (pow_le_pow_left₀ (norm_nonneg _) sn 2) (pow_le_pow_left₀ lo hi 2)
    rwa [one_pow,one_add_one_eq_two] at h
  exact ENNReal.toReal_pos ((diamond_open _).measure_pos volume ne).ne'
    ((measure_mono sub).trans_lt measure_closedBall_lt_top).ne

theorem volume_exact {r : ℝ} (hr : 0 < r) :
    volume.real (diamond r) = r^4 * unitVolume := by
  have dim : Module.finrank ℝ Momentum = 4 := by simp [Momentum]
  rw [Measure.real,diamond_dilate hr,Measure.addHaar_smul_of_nonneg volume hr.le,
    ENNReal.toReal_mul,dim,ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  rfl


/-- The detector's origin is at its opening event in the rest chart.
The chart can subsequently be moved by any public motion. -/
def cell (g : Motion) (r : ℝ) :=
  (· + g.shift) '' (g.frame.val.val '' diamond r)

theorem cell_volume (g : Motion) {r : ℝ} (hr : 0 < r) :
    volume.real (cell g r) = r^4 * unitVolume := by
  have eq : volume (cell g r) = volume (diamond r) := by
    rw [cell,Set.image_add_right,measure_preimage_add_right]
    change volume (g.frame.val.val.toLinearMap '' diamond r) = _
    rw [Measure.addHaar_image_linearMap,g.frame.property.1,abs_one,ENNReal.ofReal_one,one_mul]
  rw [Measure.real,eq]
  exact volume_exact hr

theorem volume_pos {r : ℝ} (hr : 0 < r) :
    0 < volume.real (diamond r) := by
  rw [volume_exact hr]
  exact mul_pos (pow_pos hr _) unitVolume_pos

def density (sign r : ℝ) := sign * r / volume.real (diamond r)

theorem integrates (s : ℝ) {r : ℝ} (hr : 0 < r) (g : Motion) :
    (∫ _ : Momentum in cell g r, density s r) = s * r := by
  rw [setIntegral_const,smul_eq_mul,cell_volume g hr,← volume_exact hr,density,
    mul_div_cancel₀ _ (volume_pos hr).ne']

theorem density_formula (s : ℝ) {r : ℝ} (hr : 0 < r) :
    density s r = s / (r^3 * unitVolume) := by
  rw [density,volume_exact hr,show r^4 = r * r^3 from pow_succ' r 3,
    mul_assoc,mul_comm s,mul_div_mul_left _ _ hr.ne']

/-- The coefficient of a constant density in the unit L² cell vector. -/
def coefficient (s r : ℝ) := density s r * Real.sqrt (volume.real (diamond r))

theorem coefficient_exact (s : ℝ) {r : ℝ} (hr : 0 < r) (g : Motion) :
    coefficient s r ^ 2 = ∫ _ : Momentum in cell g r, density s r ^ 2 := by
  rw [coefficient,mul_pow,Real.sq_sqrt (volume_pos hr).le,setIntegral_const,smul_eq_mul,
    cell_volume g hr,← volume_exact hr,mul_comm]

theorem coefficient_sq (s : ℝ) {r : ℝ} (hr : 0 < r) (unit : s^2 = 1) :
    coefficient s r ^ 2 = 1 / (r^2 * unitVolume) := by
  rw [coefficient,mul_pow,Real.sq_sqrt (volume_pos hr).le,density_formula _ hr,
    volume_exact hr,div_pow,unit]
  have nv := unitVolume_pos.ne'
  have nz := hr.ne'
  field_simp

variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ} {T : Finset (Overlap n)}
    (R : ReturnPair σ β ℓ T) (w : Thread)
    (len : σ.LengthVec β ℓ) (ex : 1 < β) (tr : σ.IsTrapSet β ℓ T)
local notation "G" => returnGeometry R len ex tr
local notation "I₀" => startingVertex R len ex tr

def eventDensity (t : ℤ) (k : ℕ) :=
  density (orientation R w t k) (exposureAt R w k t)

include len ex tr in
theorem recover_atom (t : ℤ) (k : ℕ) (g : Motion) :
    (∫ _ : Momentum in cell g (exposureAt R w k t), eventDensity R w t k) =
      orientation R w t k * (logMeasure R w k {markAt R w k t}).toReal := by
  have pos : 0 < exposureAt R w k t := by
    unfold exposureAt radius
    rw [span_time R len]
    exact duration_pos R _ len ex tr
  rw [eventDensity,integrates _ pos,event_atom,ENNReal.toReal_ofReal pos.le]

include len in
theorem exposure_eq (k : ℕ) (t : ℤ) :
    exposureAt R w k t = ovLen ℓ R.root / (β^R.depth)^k := by
  have size (h : ℕ → Bool) (m : ℕ) : (walk R h m).length = R.depth * m := by
    induction m with
    | zero => simp [walk]
    | succ m ih => rw [walk,List.length_append,R.size,ih,Nat.mul_succ,add_comm]
  rw [exposureAt,radius,span_time R len,size,pow_mul]

theorem expansion (l : List Bool) : (G).B l = (β^R.depth)^l.length := by
  induction l with
  | nil => simp [Ravel.LevelCarrier.Geometry.B]
  | cons a l ih =>
    rw [Ravel.LevelCarrier.Geometry.B,ih,List.length_cons,pow_succ]
    rfl


variable (k : ℕ)
local notation "Occ" => Ravel.LevelCarrier.Geometry.Occurrences G k I₀
local notation "Idx" => Option Occ

theorem time_positive (a : Occ) : 0 < (G).clockTime k I₀ a :=
  div_pos ((G).width_pos k I₀ a)
    ((G).B_pos _ (((G).mem_level _ _).mp a.1.property).1)

theorem time_exact (a : Occ) :
    (G).clockTime k I₀ a = ovLen ℓ a.2.1.val / (β^R.depth)^k := by
  rw [Ravel.LevelCarrier.Geometry.clockTime,expansion R len ex tr,
    (((G).mem_level _ _).mp a.1.property).2]
  rfl

/-- Only the actually encountered history contributes. Divide its
integrated signed reading by the square root of the volume because
the indicator of that cell has this L² norm. -/
def densityInput (t : ℤ) : Idx → ℝ
  | none => 0
  | some a => observedInput R w len ex tr t k (some a) /
      Real.sqrt (volume.real (diamond ((G).clockTime k I₀ a)))

theorem density_flux (t : ℤ) (a : Occ) :
    (G).flux k I₀ (densityInput R w len ex tr k t) a =
      if a.1.val = recent w (t+1) k then
        coefficient (orientation R w t k) ((G).clockTime k I₀ a) else 0 := by
  let r := (G).clockTime k I₀ a
  have hr := time_positive R len ex tr k a
  have z : observedInput R w len ex tr t k none = 0 := rfl
  have rel : (G).flux k I₀ (densityInput R w len ex tr k t) a =
      (G).flux k I₀ (observedInput R w len ex tr t k) a /
        Real.sqrt (volume.real (diamond r)) := by
    rw [Ravel.LevelCarrier.Geometry.flux,Ravel.LevelCarrier.Geometry.flux,
      densityInput,densityInput,z,sub_zero,sub_zero,mul_div_assoc]
  rw [rel,observed_flux]
  split
  · rw [coefficient,density,div_mul_eq_mul_div,div_eq_div_iff
      (Real.sqrt_pos.mpr (volume_pos hr)).ne' (volume_pos hr).ne',
      mul_assoc _ (Real.sqrt _),← sq,Real.sq_sqrt (volume_pos hr).le]
  · rw [zero_div]

theorem density_locality (t : ℤ) (g : Motion) (v : EuclideanSpace ℂ Idx) :
    ((G).sharedSystem k I₀ ((G).site k I₀ g) (densityInput R w len ex tr k t) v).LocalCommutativity :=
  (G).clock_locality k I₀ g _ v

include len in
theorem orientation_unit (t : ℤ) : (orientation R w t k)^2 = 1 := by
  rw [orientation_read R w len]
  split <;> simp

theorem density_power (t : ℤ) :
    (G).power k I₀ (densityInput R w len ex tr k t) =
      2 * ∑ a : Occ, if a.1.val = recent w (t+1) k then
        1 / (((G).clockTime k I₀ a)^2 * unitVolume) else 0 := by
  unfold Ravel.LevelCarrier.Geometry.power
  apply congrArg (2 * ·)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [density_flux]
  split
  · exact coefficient_sq _ (time_positive R len ex tr k a) (orientation_unit R w len k t)
  · exact zero_pow (by decide : (2:ℕ) ≠ 0)

theorem recorded_time (t : ℤ) :
    (∑ a : Occ, if a.1.val = recent w (t+1) k then (G).clockTime k I₀ a else 0) =
      ovLen ℓ R.root := by
  let law := realized R w len ex tr (t+1) k
  have eq := (G).clock_total k I₀ law
  have loss (l : List Bool) : (G).defect l R.root = 0 := by
    induction l with
    | nil => exact (G).defect_root R.mem
    | cons a l ih =>
      rw [(G).defect_cons l (a := a) (Finset.mem_univ _),ih,mul_zero,zero_add]
      exact Finset.sum_eq_zero fun _ _ => mul_zero _
  have lost (l : List Bool) : (G).lostTime (I₀).val l = 0 :=
    by unfold Ravel.LevelCarrier.Geometry.lostTime; rw [show (I₀).val = R.root from rfl,loss,zero_div]
  simp only [lost,mul_zero,Finset.sum_const_zero,add_zero] at eq
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) eq
  rw [Ravel.LevelCarrier.Geometry.clock_flux]
  simp only [law,realized,Subtype.ext_iff,ite_mul,one_mul,zero_mul]


def shape (o : Overlap n) :=
  (ovLen ℓ R.root / ovLen ℓ o)^3 / unitVolume

theorem local_scale (t : ℤ) (a : Occ) :
    exposureAt R w k t ^ 3 * (1 / (((G).clockTime k I₀ a)^2 * unitVolume)) =
      shape R a.2.1.val * (G).clockTime k I₀ a := by
  rw [exposure_eq R w len,time_exact R len ex tr,shape]
  have nn := (ovLen_pos len.1 (tr.overlap _ (show a.2.1.val ∈ T from a.2.1.property))).ne'
  have bp := (pow_pos (zero_lt_one.trans ex) R.depth).ne'
  have nz := unitVolume_pos.ne'
  field_simp

theorem power_identity (t u : ℤ) :
    exposureAt R w k t ^ 3 * (G).power k I₀ (densityInput R w len ex tr k u) =
      2 * ∑ a : Occ, if a.1.val = recent w (u+1) k then
        shape R a.2.1.val * (G).clockTime k I₀ a else 0 := by
  rw [density_power,mul_left_comm,Finset.mul_sum]
  apply congrArg (2 * ·)
  refine Finset.sum_congr rfl fun a _ => ?_
  split
  · exact local_scale R w len ex tr k t a
  · exact mul_zero _

def densityCap :=
  2 * (T.sup' ⟨R.root,R.mem⟩ (shape R) * ovLen ℓ R.root)

theorem power_scale (t u : ℤ) :
    exposureAt R w k t ^ 3 * (G).power k I₀ (densityInput R w len ex tr k u) ≤
      densityCap R := by
  rw [power_identity,densityCap,← recorded_time R w len ex tr k u]
  apply mul_le_mul_of_nonneg_left _ two_pos.le
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  split
  · exact mul_le_mul_of_nonneg_right
      (Finset.le_sup' (shape R) (show a.2.1.val ∈ T from a.2.1.property))
      (time_positive R len ex tr k a).le
  · rw [mul_zero]


def densityPair (t u : ℤ) (mass : Idx → ℝ) :=
  (G).crossTrace k I₀ (densityInput R w len ex tr k t) (densityInput R w len ex tr k u)
    mass (exposureAt R w k t)

include len ex tr in
theorem exposure_positive (t : ℤ) : 0 < exposureAt R w k t := by
  unfold exposureAt radius
  rw [span_time R len]
  exact duration_pos R _ len ex tr

theorem density_control (t u : ℤ) (mass : Idx → ℝ) (small : exposureAt R w k t ≤ 1) :
    exposureAt R w k t ^ 7 * |densityPair R w len ex tr k t u mass| ≤
      2 * (densityCap R * normalization^2) := by
  let r := exposureAt R w k t
  let X := densityInput R w len ex tr k
  have hr : 0 < r := exposure_positive R w len ex tr k t
  have bound (a : ℤ) :
      r^7 * (G).sharedTrace k I₀ (X a) mass r ≤ densityCap R * normalization^2 := by
    rw [show r^7 = r^3 * r^4 from pow_add r 3 4,mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_left
      ((G).shared_budget k I₀ (X a) mass hr small).2 (pow_pos hr 3).le)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (power_scale R w len ex tr k t a) (sq_nonneg _)
  apply le_trans (mul_le_mul_of_nonneg_left
    ((G).cross_control k I₀ (X t) (X u) mass hr small) (pow_pos hr 7).le)
  rw [mul_add,two_mul]
  exact add_le_add (bound t) (bound u)

theorem scaled_radius :
    Tendsto (fun r : ℝ => r * (Real.log r⁻¹)^2) (𝓝[>] 0) (𝓝 0) := by
  have c : Continuous (fun r : ℝ => 4 * (Real.sqrt r * Real.log (Real.sqrt r))^2) :=
    continuous_const.mul ((Real.continuous_mul_log.comp Real.continuous_sqrt).pow 2)
  have lim := c.continuousAt (x := 0) |>.continuousWithinAt (s := Set.Ioi (0:ℝ)) |>.tendsto
  simp only [Real.sqrt_zero,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have pos : 0 < r := hr
  rw [mul_pow,Real.sq_sqrt pos.le,Real.log_sqrt pos.le,Real.log_inv,neg_sq]
  ring

include tr in
theorem density_limit (t : ℤ) (u : ℕ → ℤ)
    (mass : ∀ d, Option ((G).Occurrences d I₀) → ℝ) :
    Tendsto (fun d => scale (exposureAt R w d t) * densityPair R w len ex tr d t (u d) (mass d))
      atTop (𝓝 0) := by
  have small : Tendsto (fun d => exposureAt R w d t) atTop (𝓝[>] 0) :=
    radius_limit R len ex tr (past w (t+1))
  have upper := (scaled_radius.comp small).mul
    (tendsto_const_nhds (x := 2 * (densityCap R * normalization^2)))
  rw [zero_mul] at upper
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [(tendsto_nhdsWithin_iff.mp small).1.eventually
    (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with d live
  let r := exposureAt R w d t
  have pos : 0 < r := exposure_positive R w len ex tr d t
  have nn := mul_nonneg pos.le (sq_nonneg (Real.log r⁻¹))
  have eq : scale r = r * (Real.log r⁻¹)^2 * r^7 := by unfold scale; ring
  change ‖scale r * _‖ ≤ r * (Real.log r⁻¹)^2 * _
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ scale r by rw [scale_eq]; exact sq_nonneg _),
    eq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (density_control R w len ex tr d t _ _ live.le) nn


theorem density_hierarchy (t : ℤ) (u : ℕ → ℤ)
    (mass : ∀ d, Option ((G).Occurrences d I₀) → ℝ)
    {g : YangMills.GaugeGroup} {Y : YangMills.WilsonFamily g}
    (P : YangMills.Hierarchy Y) (order : ℕ → ℕ) :
    P.Properties order → ∀ᶠ d in atTop, densityPair R w len ex tr d t (u d) (mass d) <
      (P.traceTwo (exposureAt R w d t)).re := by
  intro props
  let c := 3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4
  have hp : 0 < c := props.nonfree.amplitudePositive
  have lim : Tendsto (fun r => (scale r • P.traceTwo r).re) (𝓝[>] (0:ℝ)) (𝓝 c) :=
    Complex.continuous_re.continuousAt.tendsto.comp props.nonfree.shortDistance
  filter_upwards [(density_limit R w len ex tr t u mass).eventually (gt_mem_nhds (half_pos hp)),
    (lim.comp (radius_limit R len ex tr (past w (t+1)))).eventually
      (lt_mem_nhds (half_lt_self hp))] with d low high
  have hi : c/2 < (scale (exposureAt R w d t) • P.traceTwo (exposureAt R w d t)).re := high
  rw [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hi
  exact lt_of_mul_lt_mul_left (low.trans hi) (by rw [scale_eq]; exact sq_nonneg _)

/-- Operational time counts only live observation intervals. -/
def epoch (t : ℤ) := (t : ℝ) * exposureAt R w k 0

include len in
theorem epoch_step (t : ℤ) :
    epoch R w k (t+1) - epoch R w k t = exposureAt R w k t := by
  rw [epoch,epoch,Int.cast_add,Int.cast_one,add_mul,one_mul,add_sub_cancel_left,
    exposure_eq R w len,exposure_eq R w len]

def liveCell (g : Motion) (t : ℤ) :=
  (fun p => g.frame.val.val p + g.shift) ''
    ((· + timeStep (epoch R w k t)) '' diamond (exposureAt R w k t))

theorem cell_order {a b r s : ℝ} (order : a+r ≤ b)
    {p q : Momentum} (hp : p ∈ diamond r) (hq : q ∈ diamond s) :
    0 ≤ square ((q + timeStep b) - (p + timeStep a)) := by
  have sp (x y : Momentum) : space (x+y) = space x + space y := rfl
  have sb (x y : Momentum) : space (x-y) = space x - space y := rfl
  have ep (x y : Momentum) : energy (x+y) = energy x + energy y := rfl
  have eb (x y : Momentum) : energy (x-y) = energy x - energy y := rfl
  rw [square,sb,eb,sp,sp,ep,ep,rest_space,rest_space,rest_energy,rest_energy,
    add_zero,add_zero,sub_nonneg]
  apply pow_le_pow_left₀ (norm_nonneg _)
  calc
    _ ≤ ‖space q‖ + ‖space p‖ := norm_sub_le _ _
    _ ≤ energy q + (r - energy p) := add_le_add hq.1.le hp.2.le
    _ = energy q + (a+r) - (energy p+a) := by abel
    _ ≤ _ := sub_le_sub (add_le_add_right order _) le_rfl

include len ex tr in
theorem live_order (g : Motion) {t u : ℤ} (ord : t < u) {x y : Momentum}
    (hx : x ∈ liveCell R w k g t) (hy : y ∈ liveCell R w k g u) :
    0 ≤ square (y-x) := by
  obtain ⟨_,⟨p,hp,rfl⟩,rfl⟩ := hx
  obtain ⟨_,⟨q,hq,rfl⟩,rfl⟩ := hy
  rw [add_sub_add_right_eq_sub,← map_sub,(preserved g.frame _).1]
  apply cell_order _ hp hq
  rw [← epoch_step R w len k t,add_sub_cancel]
  have lt : t+1 ≤ u := ord
  exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr lt) (exposure_positive R w len ex tr k 0).le

local notation "Test" => YangMills.TestFunction

def cellRead (g : Motion) (t : ℤ) : Test →ₗ[ℂ] ℂ where
  toFun f := ∫ p in liveCell R w k g t, f p
  map_add' f h := by
    simp only [_root_.add_apply]
    exact integral_add f.integrable.integrableOn h.integrable.integrableOn
  map_smul' c f := by
    simp only [_root_.smul_apply,RingHom.id_apply,integral_smul]

theorem read_witness (g : Motion) (t : ℤ) (f : Test)
    (read : cellRead R w k g t f ≠ 0) :
    ∃ p ∈ liveCell R w k g t, p ∈ tsupport f := by
  by_contra no
  apply read
  exact setIntegral_eq_zero_of_forall_eq_zero fun p hp =>
    Classical.byContradiction fun ne => no ⟨p,hp,subset_tsupport f ne⟩

include len ex tr in
theorem separated_reads (g : Motion) {t u : ℤ} {f q : Test}
    (sep : YangMills.FieldSystem.SpacelikeSeparated f q)
    (hf : cellRead R w k g t f ≠ 0) (hq : cellRead R w k g u q ≠ 0) :
    t = u := by
  obtain ⟨x,hx,fx⟩ := read_witness R w k g t f hf
  obtain ⟨y,hy,qy⟩ := read_witness R w k g u q hq
  have sp : square (x-y) < 0 := sep x fx y qy
  rcases lt_trichotomy t u with lt | eq | gt
  · have e : square (y-x) = square (x-y) := by
      rw [← neg_sub x y,square,square,show energy (-(x-y)) = -energy (x-y) from rfl,
        show space (-(x-y)) = -space (x-y) from rfl,neg_sq,norm_neg]
    exact False.elim ((live_order R w len ex tr k g lt hx hy).not_gt (e.trans_lt sp))
  · exact eq
  · exact False.elim ((live_order R w len ex tr k g gt hy hx).not_gt sp)


/-- A normalized test on the observer's whole live cell. -/
def testCoefficient (g : Motion) (t : ℤ) : Test →ₗ[ℂ] ℂ :=
  (↑(Real.sqrt (volume.real (diamond (exposureAt R w k t)))) : ℂ)⁻¹ • cellRead R w k g t

local notation "Domain" => Ravel.LevelCarrier.Geometry.Domain G k I₀

def eventCurrent (t : ℤ) : Module.End ℂ Domain :=
  (G).applyAt k I₀ ((G).exchange k I₀ fun a =>
    Complex.I * (↑((G).flux k I₀ (densityInput R w len ex tr k t) a) : ℂ))

def smeared (g : Motion) (t : ℤ) : Test →ₗ[ℂ] Module.End ℂ Domain :=
  (testCoefficient R w k g t).smulRight (eventCurrent R w len ex tr k t)

theorem smeared_exchange (g : Motion) (t u : ℤ) {f q : Test}
    (sep : YangMills.FieldSystem.SpacelikeSeparated f q) :
    Commute (smeared R w len ex tr k g t f) (smeared R w len ex tr k g u q) := by
  simp only [smeared,LinearMap.smulRight_apply,testCoefficient,LinearMap.smul_apply]
  by_cases a : cellRead R w k g t f = 0
  · rw [a,smul_zero,zero_smul]
    exact Commute.zero_left _
  by_cases b : cellRead R w k g u q = 0
  · rw [b,smul_zero,zero_smul]
    exact Commute.zero_right _
  rw [separated_reads R w len ex tr k g sep a b]
  exact ((Commute.refl _).smul_left _).smul_right _

abbrev EventLabels : YangMills.FieldLabels where
  carrier := ℤ →₀ ℂ

def constantMode : EuclideanSpace ℂ Idx := WithLp.toLp 2 (fun _ => 1)

def ground : EuclideanSpace ℂ Idx :=
  ‖constantMode R len ex tr k‖⁻¹ • constantMode R len ex tr k

theorem normalized : ‖ground R len ex tr k‖ = 1 := by
  have ne : constantMode R len ex tr k ≠ 0 := by
    intro h
    exact one_ne_zero (congrArg (fun v : EuclideanSpace ℂ Idx => v none) h : (1:ℂ) = 0)
  rw [ground,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)]

def system (g : Motion) : YangMills.FieldSystem ((G).spaceAt k I₀) EventLabels where
  domain := Domain
  vacuum := ⟨ground R len ex tr k,Submodule.mem_top⟩
  field := Finsupp.linearCombination ℂ (smeared R w len ex tr k g)

theorem cell_locality (g : Motion) :
    (system R w len ex tr k g).LocalCommutativity := by
  intro l r f q sep v
  have e : Commute ((system R w len ex tr k g).field l f)
      ((system R w len ex tr k g).field r q) := by
    change Commute ((Finsupp.linearCombination ℂ (smeared R w len ex tr k g) l) f)
      ((Finsupp.linearCombination ℂ (smeared R w len ex tr k g) r) q)
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,LinearMap.sum_apply,LinearMap.smul_apply]
    refine Commute.sum_left _ _ _ fun t _ => Commute.sum_right _ _ _ fun u _ => ?_
    exact ((smeared_exchange R w len ex tr k g t u sep).smul_left _).smul_right _
  exact DFunLike.congr_fun e.eq v


/-- Split off the clock coordinate with the native Lebesgue measure. -/
theorem split_volume :
    MeasurePreserving (fun p : Momentum => (energy p, space p)) volume
      ((volume : Measure ℝ).prod (volume : Measure Spatial)) := by
  have a := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3)).comp
    (PiLp.volume_preserving_ofLp (Fin 4))
  have b := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (PiLp.volume_preserving_toLp (Fin 3))
  have h := b.comp a
  convert h using 1 <;> try rfl
  funext p
  apply Prod.ext
  · rfl
  · ext j
    change p j.castSucc = p ((Fin.last 3).succAbove j)
    rw [Fin.succAbove_last]

theorem volume_slices :
    unitVolume = ∫ x : ℝ in (0:ℝ)..1, (min x (1-x))^3 * (Real.pi * 4 / 3) := by
  let S := {z : ℝ × Spatial | ‖z.2‖ < min z.1 (1-z.1)}
  have ms : MeasurableSet S :=
    (isOpen_lt continuous_snd.norm (continuous_fst.min (continuous_const.sub continuous_fst))).measurableSet
  have eq : diamond 1 = (fun p : Momentum => (energy p,space p)) ⁻¹' S := by
    ext p
    exact (lt_min_iff).symm
  have e : volume (diamond 1) =
      ∫⁻ x : ℝ, ENNReal.ofReal (min x (1-x)) ^ 3 * ENNReal.ofReal (Real.pi*4/3) := by
    rw [eq,split_volume.measure_preimage ms.nullMeasurableSet,Measure.prod_apply ms]
    apply lintegral_congr
    intro x
    have setEq : (fun y : Spatial => (x,y)) ⁻¹' S = Metric.ball 0 (min x (1-x)) := by
      ext y
      rw [Metric.mem_ball,dist_zero_right]
      rfl
    rw [setEq,EuclideanSpace.volume_ball_fin_three]
  let F := fun x : ℝ => ENNReal.ofReal (min x (1-x)) ^ 3 * ENNReal.ofReal (Real.pi*4/3)
  have fm : AEMeasurable F volume := by unfold F; fun_prop
  have finite : ∀ᵐ x ∂volume, F x < ⊤ := Eventually.of_forall fun _ => by unfold F; finiteness
  rw [unitVolume,Measure.real,e,← integral_toReal fm finite,
    intervalIntegral.integral_of_le zero_le_one]
  have zero : ∀ x ∉ Set.Ioc (0:ℝ) 1, (F x).toReal = 0 := by
    intro x out
    have h : min x (1-x) ≤ 0 := by
      rcases le_or_gt x 0 with h|h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (sub_nonpos.mpr (le_of_not_ge (fun b => out ⟨h,b⟩)))
    unfold F
    rw [ENNReal.ofReal_of_nonpos h,zero_pow (by decide : (3:ℕ) ≠ 0),
      zero_mul,ENNReal.toReal_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero zero]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  change (F x).toReal = _
  unfold F
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal
    (le_min hx.1.le (sub_nonneg.mpr hx.2)),ENNReal.toReal_ofReal (by positivity)]


theorem unitVolume_exact : unitVolume = Real.pi / 24 := by
  let f (x : ℝ) := (min x (1-x))^3 * (Real.pi * 4 / 3)
  have c : Continuous f :=
    ((continuous_id.min (continuous_const.sub continuous_id)).pow 3).mul continuous_const
  have left : (∫ x in (0:ℝ)..(1/2), f x) = ∫ x in (0:ℝ)..(1/2), x^3 * (Real.pi*4/3) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le one_half_pos.le] at hx
    have h : x ≤ 1 - x := le_sub_iff_add_le.mpr
      ((add_le_add hx.2 hx.2).trans_eq (add_halves (1:ℝ)))
    exact congrArg (fun y => y^3 * (Real.pi*4/3)) (min_eq_left h)
  have right : (∫ x in (1/2:ℝ)..1, f x) = ∫ x in (1/2:ℝ)..1, (1-x)^3 * (Real.pi*4/3) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le one_half_lt_one.le] at hx
    have h : 1-x ≤ x := sub_le_iff_le_add.mpr
      ((add_halves (1:ℝ)).symm.trans_le (add_le_add hx.1 hx.1))
    exact congrArg (fun y => y^3 * (Real.pi*4/3)) (min_eq_right h)
  rw [volume_slices]
  change (∫ x in (0:ℝ)..1, f x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 (1/2))
    (c.intervalIntegrable (1/2) 1),left,right,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const,intervalIntegral.integral_comp_sub_left (fun x => x^3) 1,
    integral_pow,integral_pow]
  ring


include len ex tr in
theorem live_volume (g : Motion) (t : ℤ) :
    volume.real (liveCell R w k g t) =
      exposureAt R w k t ^ 4 * (Real.pi / 24) := by
  let r := exposureAt R w k t
  let a := timeStep (epoch R w k t)
  have eq : liveCell R w k g t = (· + g.shift) '' (g.frame.val.val '' ((· + a) '' diamond r)) := by
    rw [Set.image_image]
    rfl
  have transform : volume (liveCell R w k g t) = volume (diamond r) := by
    rw [eq,Set.image_add_right,measure_preimage_add_right]
    change volume (g.frame.val.val.toLinearMap '' ((· + a) '' diamond r)) = _
    rw [Measure.addHaar_image_linearMap,g.frame.property.1,abs_one,ENNReal.ofReal_one,
      one_mul,Set.image_add_right,measure_preimage_add_right]
  rw [Measure.real,transform]
  exact (volume_exact (exposure_positive R w len ex tr k t)).trans
    (congrArg (_ * ·) unitVolume_exact)

include len ex tr in
theorem point_calibration (g : Motion) (t : ℤ) :
    let r := exposureAt R w k t
    let s := orientation R w t k
    eventDensity R w t k = s / (r^3 * (Real.pi / 24)) ∧
    (∫ _ : Momentum in liveCell R w k g t, eventDensity R w t k) =
      s * (logMeasure R w k {markAt R w k t}).toReal ∧
    (∫ _ : Momentum in liveCell R w k g t, eventDensity R w t k ^ 2) =
      1 / (r^2 * (Real.pi / 24)) := by
  intro r s
  have pos : 0 < r := exposure_positive R w len ex tr k t
  have eq : volume.real (liveCell R w k g t) = volume.real (cell g r) := by
    rw [live_volume R w len ex tr,cell_volume g pos,unitVolume_exact]
  constructor
  · rw [eventDensity,density_formula _ pos,unitVolume_exact]
  constructor
  · rw [setIntegral_const,eq,← setIntegral_const]
    exact recover_atom R w len ex tr t k g
  · rw [setIntegral_const,eq,← setIntegral_const,eventDensity,← coefficient_exact _ pos,
      coefficient_sq _ pos (orientation_unit R w len k t),unitVolume_exact]

theorem density_packet (singular : ATGConclusions.SingularPacket len ex) :
    ∃ (S : Finset (Overlap n)) (cl : σ.IsTrapSet β ℓ S) (paths : ReturnPair σ β ℓ S),
      (∀ o ∈ S, σ.RealOverlap β ℓ o) ∧
      ∀ v : Thread, ∀ d : ℕ, ∀ g : Motion,
        (system paths v len ex cl d g).LocalCommutativity ∧
        ‖(system paths v len ex cl d g).vacuum.val‖ = 1 ∧
        ∀ t : ℤ, let r := exposureAt paths v d t
        volume.real (liveCell paths v d g t) = r^4 * (Real.pi / 24) ∧
        (∫ _ : Momentum in liveCell paths v d g t, eventDensity paths v t d) =
          orientation paths v t d * (logMeasure paths v d {markAt paths v d t}).toReal ∧
        (∀ side, ∀ j, actual paths v t j side =
          duration ℓ (counts σ side (paths.path (v t))) ∧
          address paths (past v (t+1)) side -
            AdelicSadic.act σ.mat paths.depth (address paths (past v t) side) =
              AdelicSadic.diagonal σ.mat (counts σ side (paths.path (v t)))) := by
  obtain ⟨S,cl,paths,real,_⟩ := refined_packet len ex singular
  refine ⟨S,cl,paths,real,fun v d g => ⟨cell_locality paths v len ex cl d g,
    normalized paths len ex cl d,fun t => ?_⟩⟩
  exact ⟨live_volume paths v len ex cl d g t,(point_calibration paths v len ex cl d g t).2.1,
    (one_record paths v len ex cl t d).2.1⟩

end
end NativePisotInterface.Singular
#print axioms NativePisotInterface.Singular.unitVolume_exact
#print axioms NativePisotInterface.Singular.point_calibration
#print axioms NativePisotInterface.Singular.power_identity
#print axioms NativePisotInterface.Singular.density_packet
#print axioms NativePisotInterface.Singular.density_hierarchy
