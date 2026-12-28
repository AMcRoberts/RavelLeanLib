import research.SingularGroundField

/-! One return record and one spectral sum. There are no separately
addressable momentum windows in this reading. -/
namespace NativePisotInterface.Singular
open MeasureTheory Filter Set Foundations.Substitutions.YangMills
open Foundations.Substitutions.YangMills.Spectral Foundations.Substitutions.Model
open Foundations.Substitutions.Model.PisotMassGap
open PisotSpec PisotSpec.Subst PisotSpec.AdelicSadic
open scoped Topology Classical ComplexOrder
noncomputable section

variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ} {T : Finset (Overlap n)}
    (R : ReturnPair σ β ℓ T)

/-- The joint coefficient is the product of the two readings along
one and the same extension of the paired cuts. -/
def jointWeight (h : ℕ → Bool) (k : ℕ) : ℝ :=
  contrast R h k false * contrast R h k true

theorem weight_exact (len : σ.LengthVec β ℓ) (ex : 1 < β) (h : ℕ → Bool) (k : ℕ) :
    jointWeight R h k = (gain R false false)^2 := by
  rw [jointWeight,contrast_read R len ex,contrast_read R len ex,← sq]
  cases h k
  · rfl
  · rw [show gain R true false = -gain R false false from (neg_sub _ _).symm,neg_sq]

theorem weight_pos (len : σ.LengthVec β ℓ) (ex : 1 < β) (h : ℕ → Bool) (k : ℕ) :
    0 < jointWeight R h k := by
  rw [weight_exact R len ex]
  exact sq_pos_of_ne_zero (gain_pair R len false).1

namespace JointSpectral

def E (a : ℝ) (p : Spatial) := Real.sqrt (a^2 + ‖p‖^2)
def mode (a : ℝ) (z : ℂ) (p : Spatial) :=
  (↑(1 / (2 * E a p)) : ℂ) * Complex.exp (-z * (E a p : ℂ))
def radial (a : ℝ) (z : ℂ) := ∫ p : Spatial, mode a z p

theorem decay {b : ℝ} (hb : 0 < b) :
    Integrable (fun p : Spatial => Real.exp (-b * ‖p‖)) := by
  apply (integrable_fun_norm_addHaar (volume : Measure Spatial)
    (f := fun r => Real.exp (-b * r))).mpr
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow
    (show (-1:ℝ) < ((Module.finrank ℝ Spatial - 1 : ℕ) : ℝ) from
      neg_one_lt_zero.trans_le (Nat.cast_nonneg _)) one_pos hb
  simpa only [Real.rpow_one,Real.rpow_natCast,smul_eq_mul] using hi

theorem e_low {a : ℝ} (ha : 0 < a) (p : Spatial) : a ≤ E a p :=
  (Real.sqrt_sq ha.le).symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))

theorem e_space (a : ℝ) (p : Spatial) : ‖p‖ ≤ E a p :=
  (Real.sqrt_sq (norm_nonneg p)).symm.trans_le
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))

theorem mode_cont {a : ℝ} (ha : 0 < a) (z : ℂ) : Continuous (mode a z) := by
  have ce : Continuous (E a) := (continuous_const.add (continuous_norm.pow 2)).sqrt
  exact (Complex.continuous_ofReal.comp (continuous_const.div (continuous_const.mul ce)
    (fun p => (mul_pos two_pos (ha.trans_le (e_low ha p))).ne'))).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp ce)))

theorem mode_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {z : ℂ} (hz : b ≤ z.re)
    (p : Spatial) : ‖mode a z p‖ ≤ 1 / (2*a) * Real.exp (-b * ‖p‖) := by
  have ep := ha.trans_le (e_low ha p)
  rw [mode,norm_mul,Complex.norm_real,Real.norm_of_nonneg (one_div_pos.mpr (mul_pos two_pos ep)).le,
    Complex.norm_exp,Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.neg_re,
    Complex.ofReal_re]
  refine mul_le_mul (one_div_le_one_div_of_le (mul_pos two_pos ha)
    (mul_le_mul_of_nonneg_left (e_low ha p) two_pos.le)) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (one_div_pos.mpr (mul_pos two_pos ha)).le
  rw [neg_mul,neg_mul]
  exact neg_le_neg (mul_le_mul hz (e_space a p) (norm_nonneg _) (hb.le.trans hz))

theorem mode_int {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 < z.re) :
    Integrable (mode a z) :=
  ((decay hz).const_mul (1 / (2*a))).mono' (mode_cont ha z).aestronglyMeasurable
    (Eventually.of_forall (mode_le ha hz le_rfl))

theorem radial_cont {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 < z.re) :
    ContinuousAt (radial a) z := by
  have hb := half_pos hz
  refine continuousAt_of_dominated (F := mode a)
    (Eventually.of_forall fun u => (mode_cont ha u).aestronglyMeasurable)
    ?_ ((decay hb).const_mul (1 / (2*a))) ?_
  · filter_upwards [Complex.continuous_re.continuousAt.eventually
      (lt_mem_nhds (half_lt_self hz))] with u hu
    exact Eventually.of_forall (mode_le ha hb hu.le)
  · exact Eventually.of_forall fun p =>
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_neg.mul continuous_const))).continuousAt


def modeDeriv (a : ℝ) (z : ℂ) (p : Spatial) :=
  -(1 / 2 : ℂ) * Complex.exp (-z * (E a p : ℂ))

theorem radial_deriv {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (radial a) (∫ p : Spatial, modeDeriv a z p) z := by
  let b := z.re / 2
  let s := {u : ℂ | b < u.re}
  have hs : s ∈ 𝓝 z := Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (half_lt_self hz))
  have ce : Continuous (E a) := (continuous_const.add (continuous_norm.pow 2)).sqrt
  have cd : Continuous (modeDeriv a z) := continuous_const.mul
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp ce)))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := mode a) (F' := modeDeriv a)
    hs (Eventually.of_forall fun u => (mode_cont ha u).aestronglyMeasurable)
    (mode_int ha hz) cd.aestronglyMeasurable ?_
    ((decay (half_pos hz)).const_mul (1 / 2 : ℝ)) ?_).2
  · refine Eventually.of_forall fun p u hu => ?_
    change b < u.re at hu
    rw [modeDeriv,norm_mul,norm_neg,norm_div,norm_one,Complex.norm_two,
      Complex.norm_exp,Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero,
      Complex.neg_re,Complex.ofReal_re]
    apply mul_le_mul_of_nonneg_left _ (one_div_pos.mpr two_pos).le
    rw [Real.exp_le_exp,neg_mul,neg_mul]
    exact neg_le_neg (mul_le_mul hu.le (e_space a p) (norm_nonneg _) ((half_pos hz).trans hu).le)
  · refine Eventually.of_forall fun p u _ => ?_
    have nz : (E a p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha.trans_le (e_low ha p)).ne'
    have h := (((hasDerivAt_id' u).neg.mul_const (E a p : ℂ)).cexp).const_mul
      (↑(1 / (2 * E a p)) : ℂ)
    convert h using 1 <;> try rfl
    rw [modeDeriv,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_one,Complex.ofReal_ofNat]
    simp only [Pi.neg_apply]
    field_simp

theorem radial_real {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    radial a r = ↑(∫ p : Spatial, 1 / (2 * E a p) * Real.exp (-r * E a p)) ∧
    0 < (radial a r).re := by
  let f (p : Spatial) := 1 / (2 * E a p) * Real.exp (-r * E a p)
  have point (p : Spatial) : mode a r p = (f p : ℂ) := by
    unfold mode f
    rw [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]
  have eq : radial a r = (↑(∫ p, f p) : ℂ) := by
    rw [radial,← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall point)
  refine ⟨eq,?_⟩
  rw [eq,Complex.ofReal_re]
  have re : f = fun p => (mode a r p).re := funext fun p => by rw [point,Complex.ofReal_re]
  have c : Continuous f := re.symm ▸ (Complex.continuous_re.comp (mode_cont ha r))
  have i : Integrable f := by
    rw [re]
    exact (mode_int ha (z := r) hr).re
  have pos (p : Spatial) : 0 < f p := mul_pos
    (one_div_pos.mpr (mul_pos two_pos (ha.trans_le (e_low ha p)))) (Real.exp_pos _)
  exact integral_pos_of_integrable_nonneg_nonzero c i (fun p => (pos p).le) (pos 0).ne'


variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    (D : CompletePacket L V ℝ) [Nonempty D.NC]

/-- Retain the multiplicity of every positive mode of the original
packet. Vacuum normalization is separate from the connected sum. -/
def positive := Finset.univ.filter (fun j : D.NC => 0 < masses D j)

def packetRead (z : ℂ) :=
  (Fintype.card D.NC : ℂ)⁻¹ * ∑ j ∈ positive D, radial (masses D j) z

theorem packet_diff {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (packetRead D) z := by
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.fun_sum
  intro j hj
  exact (radial_deriv (Finset.mem_filter.mp hj).2 hz).differentiableAt

theorem packet_positive (moving : velocity D ≠ 0) {r : ℝ} (hr : 0 < r) :
    0 < (packetRead D r).re := by
  obtain ⟨m,pm,occ,_⟩ := D.first_positive_mass moving
  obtain ⟨i,hi⟩ := (phase_spectrum D moving m).mpr occ
  have mem : i ∈ positive D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.symm ▸ pm⟩
  have sum : 0 < ∑ j ∈ positive D, (radial (masses D j) r).re := by
    apply Finset.sum_pos _ ⟨i,mem⟩
    exact fun j hj => (radial_real (Finset.mem_filter.mp hj).2 hr).2
  rw [packetRead,← Complex.ofReal_natCast,← Complex.ofReal_inv,
    Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re,Complex.re_sum]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) sum

/-- Minus the complex Minkowski square of x - i y, by polarization. -/
def interval (x y : Momentum) : ℂ :=
  ↑(square y - square x) + ↑(square (x+y) - square x - square y) * Complex.I

def paired (h : ℕ → Bool) (k : ℕ) (x y : Momentum) : ℂ :=
  (jointWeight R h k : ℂ) * packetRead D (Complex.sqrt (interval x y))

theorem paired_frame (h : ℕ → Bool) (k : ℕ) (g : Motion) (x x' y : Momentum) :
    let M := g.frame.val.val
    paired R D h k ((M x + g.shift) - (M x' + g.shift)) (M y) =
      paired R D h k (x-x') y := by
  intro M
  have sq (v : Momentum) : square (M v) = square v := (preserved g.frame v).1
  rw [add_sub_add_right_eq_sub,← map_sub,paired,paired,interval,interval,← map_add,sq,sq,sq]

theorem square_zero : square 0 = 0 := by
  rw [square,show energy 0 = 0 from rfl,show space 0 = 0 from rfl,norm_zero,sub_self]

theorem interval_zero (x : Momentum) : interval x 0 = ↑(-square x) := by
  rw [interval,add_zero,square_zero,sub_self,sub_zero,Complex.ofReal_zero,zero_mul,
    add_zero,zero_sub]

theorem interval_limit {x : Momentum} (sp : square x < 0) :
    Tendsto (fun y => Complex.sqrt (interval x y)) (𝓝 0)
      (𝓝 (↑(Real.sqrt (-square x)) : ℂ)) := by
  have cs : Continuous square := (energy_cont.pow 2).sub (space_cont.norm.pow 2)
  have c : Continuous (interval x) :=
    (Complex.continuous_ofReal.comp (cs.sub continuous_const)).add
      ((Complex.continuous_ofReal.comp
        (((cs.comp (continuous_const.add continuous_id)).sub continuous_const).sub cs)).mul
        continuous_const)
  have pos := neg_pos.mpr sp
  have lim : Tendsto (interval x) (𝓝 0) (𝓝 (↑(-square x) : ℂ)) := by
    rw [← interval_zero]
    exact c.continuousAt
  have root := (Complex.continuousAt_sqrt (z := (↑(-square x) : ℂ))
    (Or.inl pos.le)).tendsto.comp lim
  rw [Complex.sqrt_of_nonneg (Complex.nonneg_iff.mpr ⟨pos.le,rfl⟩),Complex.ofReal_re] at root
  exact root

theorem paired_boundary (h : ℕ → Bool) (k : ℕ) {x : Momentum} (sp : square x < 0) :
    Tendsto (paired R D h k x) (𝓝 0)
      (𝓝 ((jointWeight R h k : ℂ) * packetRead D (Real.sqrt (-square x)))) := by
  have root := interval_limit sp
  have pos := neg_pos.mpr sp
  exact tendsto_const_nhds.mul
    ((packet_diff D (z := (↑(Real.sqrt (-square x)) : ℂ))
      (Real.sqrt_pos.mpr pos)).continuousAt.tendsto.comp root)


theorem paired_spacelike (len : σ.LengthVec β ℓ) (ex : 1 < β)
    (moving : velocity D ≠ 0) (h h' : ℕ → Bool) (k l : ℕ)
    {x : Momentum} (sp : square x < 0) :
    ∃ value : ℝ, 0 < value ∧
      Tendsto (paired R D h k x) (𝓝 0) (𝓝 (value : ℂ)) ∧
      Tendsto (paired R D h' l (-x)) (𝓝 0) (𝓝 (value : ℂ)) := by
  let r := Real.sqrt (-square x)
  have hr : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr sp)
  have real : (packetRead D (r : ℂ)).im = 0 := by
    rw [packetRead,← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.mul_im,
      Complex.ofReal_im,zero_mul,add_zero,Complex.im_sum]
    have zero : ∑ j ∈ positive D, (radial (masses D j) r).im = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [(radial_real (Finset.mem_filter.mp hj).2 hr).1,Complex.ofReal_im]
    rw [zero,mul_zero]
  have value : (↑((gain R false false)^2 * (packetRead D (r : ℂ)).re) : ℂ) =
      (↑((gain R false false)^2) : ℂ) * packetRead D (r : ℂ) := by
    have e := Complex.re_add_im (packetRead D (r : ℂ))
    rw [real,Complex.ofReal_zero,zero_mul,add_zero] at e
    rw [Complex.ofReal_mul,e]
  have nx : square (-x) = square x := by
    rw [square,square,show energy (-x) = -energy x from rfl,
      show space (-x) = -space x from rfl,neg_sq,norm_neg]
  refine ⟨_,mul_pos (sq_pos_of_ne_zero (gain_pair R len false).1)
    (packet_positive D moving hr),?_,?_⟩
  · rw [value,← weight_exact R len ex h k]
    exact paired_boundary R D h k sp
  · have b := paired_boundary R D h' l (nx.trans_lt sp)
    rw [nx,weight_exact R len ex] at b
    rw [value]
    exact b

/-- Exchange on the entire separated support, including arbitrary
independent real return refinements and arbitrary approach directions. -/
theorem paired_tests (len : σ.LengthVec β ℓ) (ex : 1 < β) (moving : velocity D ≠ 0)
    (h h' : ℕ → Bool) (k l : ℕ) (f g : YangMills.TestFunction)
    (sep : YangMills.FieldSystem.SpacelikeSeparated f g)
    (x y : Momentum) :
    Tendsto (fun u : Momentum =>
      f x * g y * paired R D h k (x-y) u - g y * f x * paired R D h' l (y-x) u)
      (𝓝 0) (𝓝 0) := by
  by_cases fx : f x = 0
  · simp only [fx,zero_mul,mul_zero,sub_self]; exact tendsto_const_nhds
  by_cases gy : g y = 0
  · simp only [gy,zero_mul,mul_zero,sub_self]; exact tendsto_const_nhds
  have sp : square (x-y) < 0 := sep x (subset_tsupport f fx) y (subset_tsupport g gy)
  obtain ⟨r,_,a,b⟩ := paired_spacelike R D len ex moving h h' k l sp
  rw [neg_sub] at b
  have lim := (a.const_mul (f x * g y)).sub (b.const_mul (g y * f x))
  rw [mul_comm (g y) (f x),sub_self] at lim
  rwa [mul_comm (g y) (f x)]

open YangMills.Hierarchy

def singleMode (a : ℝ) : Mode where
  mass := a.toNNReal
  spatialOrder := 0
  timeOrder := 0
  numerator := fun _ => 1
  continuous := continuous_const
  homogeneous := by intro p r _; rw [pow_zero,one_mul]

def singleTrack (a : ℝ) : Track := ⟨1,fun _ => singleMode a⟩

theorem track_value {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (↑(∏ i, ∫ p : YangMills.Space, ((singleTrack a).modes i).kernel r p) : ℂ) =
      radial a r := by
  rw [(radial_real ha hr).1]
  change (↑(∏ _i : Fin 1, ∫ p : YangMills.Space, (singleMode a).kernel r p) : ℂ) = _
  rw [Fin.prod_univ_one]
  simp only [singleMode,Mode.kernel,Real.coe_toNNReal a ha.le,
    pow_zero,mul_one,E]

def tracks (w : ℝ) : List (ℂ × Track) :=
  (positive D).toList.map fun j =>
    ((w : ℂ) * (Fintype.card D.NC : ℂ)⁻¹,singleTrack (masses D j))

theorem track_sum (w : ℝ) {r : ℝ} (hr : 0 < r) :
    wickProfile (tracks D w) r = (w : ℂ) * packetRead D r := by
  rw [wickProfile,tracks,List.map_map,Finset.sum_map_toList,packetRead,← mul_assoc,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  dsimp only [Function.comp_apply]
  rw [track_value (Finset.mem_filter.mp hj).2 hr]

theorem trace_test {g : YangMills.GaugeGroup} {Y : YangMills.WilsonFamily g}
    (P : YangMills.Hierarchy Y) (w : ℝ)
    (reads : ∀ᶠ r : ℝ in 𝓝[>] 0, P.traceTwo r = (w : ℂ) * packetRead D r) :
    ¬ P.TraceTest := by
  intro nonfree
  apply nonfree.excludes (tracks D w)
  filter_upwards [reads,self_mem_nhdsWithin] with r e hr
  exact e.trans (track_sum D w hr).symm


def timeStep (r : ℝ) : Momentum := EuclideanSpace.single (Fin.last 3) r

theorem interval_axis {r : ℝ} (hr : 0 < r) :
    Complex.sqrt (interval 0 (timeStep r)) = (r : ℂ) := by
  have ht : energy (timeStep r) = r := by simp [timeStep,energy]
  have hs : space (timeStep r) = 0 := by
    ext i
    change EuclideanSpace.single (Fin.last 3) r i.castSucc = 0
    exact (PiLp.single_apply 2 ℝ (Fin.last 3) r i.castSucc).trans (if_neg (Fin.castSucc_ne_last i))
  have sq : square (timeStep r) = r^2 := by
    rw [square,ht,hs,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero]
  have e : interval 0 (timeStep r) = (↑(r^2) : ℂ) := by
    rw [interval,zero_add,square_zero,sub_zero,sub_self,Complex.ofReal_zero,zero_mul,add_zero,sq]
  rw [e,Complex.sqrt_of_nonneg (Complex.nonneg_iff.mpr ⟨sq_nonneg r,rfl⟩),
    Complex.ofReal_re,Real.sqrt_sq hr.le]

theorem imaginary_axis (h : ℕ → Bool) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    paired R D h k 0 (timeStep r) = (jointWeight R h k : ℂ) * packetRead D r := by
  rw [paired,interval_axis hr]

theorem no_trace_identification (h : ℕ → Bool) (k : ℕ)
    {g : YangMills.GaugeGroup} {Y : YangMills.WilsonFamily g}
    (P : YangMills.Hierarchy Y) (order : ℕ → ℕ)
    (matchTrace : ∀ᶠ r : ℝ in 𝓝[>] 0, P.traceTwo r = paired R D h k 0 (timeStep r)) :
    ¬ P.Properties order := by
  intro props
  refine trace_test D P (jointWeight R h k) ?_ props.nonfree
  filter_upwards [matchTrace,self_mem_nhdsWithin] with r e hr
  exact e.trans (imaginary_axis R D h k hr)

theorem radial_form {a : ℝ} (ha : 0 < a)
    {ι : Type} [Fintype ι] (t c : ι → ℝ) (ht : ∀ i, 0 < t i) :
    0 ≤ ∑ i, ∑ j, c i * c j * (radial a (↑(t i + t j) : ℂ)).re := by
  let f (i j : ι) (p : Spatial) :=
    c i * c j * (1 / (2 * E a p) * Real.exp (-(t i + t j) * E a p))
  have int (i j : ι) : Integrable (f i j) := by
    have h := (mode_int ha (z := ↑(t i + t j)) (add_pos (ht i) (ht j))).re.const_mul (c i * c j)
    refine h.congr (Eventually.of_forall fun p => ?_)
    unfold f mode
    change _ * Complex.re _ = _
    rw [← Complex.ofReal_neg,← Complex.ofReal_mul,← Complex.ofReal_exp,← Complex.ofReal_mul,
      Complex.ofReal_re]
  have eq (i j : ι) :
      c i * c j * (radial a (↑(t i + t j) : ℂ)).re = ∫ p, f i j p := by
    rw [(radial_real ha (add_pos (ht i) (ht j))).1,Complex.ofReal_re,← integral_const_mul]
  simp_rw [eq]
  have sums (i : ι) : Integrable (fun p => ∑ j, f i j p) :=
    integrable_finsetSum _ (fun j _ => int i j)
  have inside (i : ι) : (∑ j, ∫ p, f i j p) = ∫ p, ∑ j, f i j p :=
    (integral_finsetSum _ (fun j _ => int i j)).symm
  simp_rw [inside]
  rw [← integral_finsetSum _ (fun i _ => sums i)]
  apply integral_nonneg
  intro p
  let w (i : ι) := c i * Real.exp (-t i * E a p)
  have formula : (∑ i, ∑ j, f i j p) = 1 / (2 * E a p) * (∑ i, w i)^2 := by
    rw [sq,Finset.sum_mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold f w
    rw [neg_add,add_mul,Real.exp_add]
    ring
  change 0 ≤ ∑ i, ∑ j, f i j p
  rw [formula]
  exact mul_nonneg
    (one_div_pos.mpr (mul_pos two_pos (ha.trans_le (e_low ha p)))).le (sq_nonneg _)


/-- Reflection positivity on the time axis for arbitrary finite real
linear combinations. The shell sum and the return coefficient are shared. -/
theorem time_form (len : σ.LengthVec β ℓ) (ex : 1 < β) (h : ℕ → Bool) (k : ℕ)
    {ι : Type} [Fintype ι] (t c : ι → ℝ) (ht : ∀ i, 0 < t i) :
    0 ≤ ∑ i, ∑ j, c i * c j * (paired R D h k 0 (timeStep (t i + t j))).re := by
  let W := jointWeight R h k * (Fintype.card D.NC : ℝ)⁻¹
  let B (a : D.NC) (i j : ι) := c i * c j *
    (radial (masses D a) (↑(t i + t j) : ℂ)).re
  have factor (i j : ι) :
      c i * c j * (paired R D h k 0 (timeStep (t i + t j))).re =
        W * ∑ a ∈ positive D, B a i j := by
    rw [imaginary_axis R D h k (add_pos (ht i) (ht j)),packetRead,
      ← Complex.ofReal_natCast,← Complex.ofReal_inv,← mul_assoc,← Complex.ofReal_mul,
      Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re,Complex.re_sum]
    unfold W B
    rw [← Finset.mul_sum,mul_left_comm]
  simp_rw [factor,← Finset.mul_sum]
  have nonneg : 0 ≤ W := mul_nonneg (weight_pos R len ex h k).le
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  apply mul_nonneg nonneg
  have reorder (i : ι) : (∑ j, ∑ a ∈ positive D, B a i j) =
      ∑ a ∈ positive D, ∑ j, B a i j := Finset.sum_comm
  simp_rw [reorder]
  rw [Finset.sum_comm]
  exact Finset.sum_nonneg fun a ha => radial_form (Finset.mem_filter.mp ha).2 t c ht

/-- The same trap supplies all coefficients and every mode. -/
theorem joint_packet (len : σ.LengthVec β ℓ) (ex : 1 < β)
    (singular : ATGConclusions.SingularPacket len ex) :
    ∃ (S : Finset (Overlap n)) (tr : σ.IsTrapSet β ℓ S)
      (paths : ReturnPair σ β ℓ S),
      (∀ o ∈ S, σ.RealOverlap β ℓ o) ∧
      let C := SourceMassBudget.Native.packet σ β ℓ ex.le len S tr.closed
      ∃ _ : Nonempty C.NC, massGap C = 0 ∧ GroundSpectrum C ∧
      ∀ (h : ℕ → Bool) (k : ℕ),
        (∀ side j, k ≤ j → residue σ.mat k (counts σ side (walk paths h j)) =
          AdelicSadic.read σ.mat k (address paths h side)) ∧
        jointWeight paths h k = (gain paths false false)^2 ∧
        (∀ (g : Motion) (x x' y : Momentum),
          let M := g.frame.val.val
          paired paths C h k ((M x + g.shift) - (M x' + g.shift)) (M y) =
            paired paths C h k (x-x') y) ∧
        (∀ (s : ℕ) (t c : Fin s → ℝ), (∀ i, 0 < t i) →
          0 ≤ ∑ i, ∑ j, c i * c j * (paired paths C h k 0 (timeStep (t i + t j))).re) ∧
        (velocity C ≠ 0 → ∀ h' l x, square x < 0 → ∃ value : ℝ, 0 < value ∧
          Tendsto (paired paths C h k x) (𝓝 0) (𝓝 (value : ℂ)) ∧
          Tendsto (paired paths C h' l (-x)) (𝓝 0) (𝓝 (value : ℂ))) := by
  obtain ⟨S,tr,paths,actual,nc,_,zero,gs,reads⟩ := direct_packet len ex singular
  refine ⟨S,tr,paths,actual,nc,zero,gs,?_⟩
  intro h k
  exact ⟨(reads h k).1,weight_exact paths len ex h k,paired_frame paths _ h k,
    fun _ => time_form paths _ len ex h k,
    fun moving h' l _ sp => paired_spacelike paths _ len ex moving h h' k l sp⟩

end JointSpectral
end
end NativePisotInterface.Singular
#print axioms NativePisotInterface.Singular.JointSpectral.joint_packet
#print axioms NativePisotInterface.Singular.JointSpectral.paired_tests
#print axioms NativePisotInterface.Singular.JointSpectral.no_trace_identification
