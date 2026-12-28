import research.CausalCylinderCollisionDiscriminant
namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull.Tangent
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open scoped Classical InnerProductSpace ENNReal
noncomputable section

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B) (hs : 0 < slope)
local notation "G" => native B Q
local notation "R" => SpaceTime.translations G
local notation "X" => TraceSpace S.spectrum
local notation "E" => CrossTime.sectorSpace B

open UV.Recut (radius radius_positive radius_small radius_anti)
variable (hg : g.IsSimple)
def sizeAt (i : ℕ) := zoomWeight (radius i) * ‖rest B Q 0 (states B.E.cut (2*i))‖^2

include hs in
theorem balance_at (i : ℕ) :
    price S i + sizeAt B Q i = axis S i := by
  rw [price,sizeAt,axis,← mul_add,modal B Q hs i,← gap B Q i]
  rfl

theorem size_nonneg (i : ℕ) : 0 ≤ sizeAt B Q i :=
  mul_nonneg (mul_nonneg (pow_nonneg (radius_positive _).le _) (sq_nonneg _)) (sq_nonneg _)

theorem size_omitted (i : ℕ) :
    sizeAt B Q i = zoomWeight (radius i) * Source.omitted B Q hg hs (radius i) := by
  have eq := tendsto_nhds_unique (diagonal_jump B Q hs i) (jump_formula B Q hs hg i)
  exact congrArg (fun v => zoomWeight (radius i) * v) eq

theorem size_limit :
    Tendsto (sizeAt B Q) atTop (𝓝 0) ↔ UVRead (Source.omitted B Q hg hs) 0 := by
  have sub := hidden_le B Q hg hs
  have int {t : ℝ} (p : 0 < t) := (energyRead_integrable B.E.cut p).mono_measure sub
  have anti : AntitoneOn (Source.omitted B Q hg hs) (Set.Ioi 0) := by
    intro s sp t tp le
    apply integral_mono_ae (int tp) (int sp)
    have pos : ∀ᵐ e ∂hidden B Q hg hs, 0 ≤ e := by
      rw [ae_iff,show {e : ℝ | ¬ 0 ≤ e} = Set.Iio 0 from Set.ext fun _ => not_le]
      exact le_antisymm ((sub _).trans_eq B.E.hn) bot_le
    filter_upwards [pos] with e he
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg le) he)
  constructor
  · intro h
    exact short_distance_of_scales _ anti (fun _ _ => integral_nonneg fun _ =>
      (Real.exp_pos _).le) radius radius_positive (fun i => radius_anti (Nat.le_succ i))
      radius_small steps (h.congr (size_omitted B Q hs hg))
  intro h
  have rd : Tendsto radius atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨radius_small,Eventually.of_forall radius_positive⟩
  exact (h.comp rd).congr fun i => (size_omitted B Q hs hg i).symm

def testDet (d i : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) :=
  zoomWeight (radius i)^d * M.det.re

theorem test_cont (d i : ℕ) : Continuous (testDet d i) :=
  continuous_const.mul (Complex.continuous_re.comp continuous_id.matrix_det)

def priceDet (d i : ℕ) :=
  testDet d i (collision B Q d (states B.E.cut (2*i)))

def relative (i : ℕ) :=
  let x := states B.E.cut (2*i)
  ‖kept B Q 0 x‖^2 / ‖rest B Q 0 x‖^2

theorem formula {i : ℕ} (pos : 0 < sizeAt B Q i) (d : ℕ) :
    priceDet B Q d i = sizeAt B Q i ^ d * (1 + (d:ℝ)*relative B Q i) := by
  let x := states B.E.cut (2*i)
  have nz : rest B Q 0 x ≠ 0 := by
    intro h
    change 0 < zoomWeight (radius i) * ‖rest B Q 0 x‖^2 at pos
    simp [h] at pos
  have eq : (collision B Q d x).det.re =
      (‖rest B Q 0 x‖^2)^d * (1 + (d:ℝ)*(‖kept B Q 0 x‖^2/‖rest B Q 0 x‖^2)) := by
    rw [determinant B Q x nz]
    conv_rhs => rw [← Complex.ofReal_re ((‖rest B Q 0 x‖^2)^d * (1 + (d:ℝ)*(‖kept B Q 0 x‖^2/‖rest B Q 0 x‖^2)))]
    push_cast
    rfl
  change zoomWeight (radius i)^d * (collision B Q d x).det.re = _
  rw [eq,← mul_assoc,← mul_pow]
  rfl

theorem positive_pressure {i : ℕ} (pos : 0 < sizeAt B Q i) (d : ℕ) :
    sizeAt B Q i ^ d ≤ priceDet B Q d i := by
  rw [formula B Q pos]
  have nn : 0 ≤ relative B Q i := div_nonneg (sq_nonneg _) (sq_nonneg _)
  exact le_mul_of_one_le_right (pow_nonneg pos.le _) (le_add_of_nonneg_right (by positivity))

def Pressure (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (i : ℕ) (δ : ℝ) :=
  ∀ d : ℕ, 2 ≤ d → ∀ᶠ n in atTop, ∀ᶠ z in CloverSplit.nested,
    δ^d < testDet d i (finiteGrid g slope m o d n (2*i) z)

include hs in
theorem grid_pressure {i : ℕ} {δ : ℝ} (dp : 0 < δ) (lt : δ < sizeAt B Q i) :
    Pressure g slope m o i δ := by
  intro d hd
  have cmp := (pow_lt_pow_left₀ lt dp.le (by omega : d ≠ 0)).trans_le
    (positive_pressure B Q (dp.trans lt) d)
  have rows := ((test_cont d i).tendsto _).comp (collision_limit B Q hs d (states B.E.cut (2*i)))
  filter_upwards [rows.eventually (lt_mem_nhds cmp)] with n hn
  exact (((test_cont d i).tendsto _).comp (on_grid B hs d n (2*i))).eventually (lt_mem_nhds hn)

include hs in
theorem pressure_lower {i : ℕ} {δ : ℝ} (pressure : Pressure g slope m o i δ)
    (d : ℕ) (hd : 2 ≤ d) : δ^d ≤ priceDet B Q d i := by
  apply ge_of_tendsto (((test_cont d i).tendsto _).comp
    (collision_limit B Q hs d (states B.E.cut (2*i))))
  filter_upwards [pressure d hd] with n hn
  exact ge_of_tendsto (((test_cont d i).tendsto _).comp (on_grid B hs d n (2*i)))
    (hn.mono fun _ h => h.le)


private theorem exact_rate {x y r : ℝ} (xp : 0 < x) (yp : 0 < y)
    (all : ∀ d : ℕ, 2 ≤ d → y^d ≤ x^d * (1+(d:ℝ)*r)) : y ≤ x := by
  by_contra! lt
  have small : ‖x/y‖ < 1 := by
    rw [Real.norm_of_nonneg (div_pos xp yp).le]
    exact (div_lt_one yp).mpr lt
  have decay := (summable_pow_mul_geometric_of_norm_lt_one 1 small).tendsto_atTop_zero
  have lim := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one small).add (decay.mul_const r)
  rw [zero_mul,add_zero] at lim
  have bad : 1 ≤ (0:ℝ) := by
    apply ge_of_tendsto lim
    filter_upwards [eventually_ge_atTop (2:ℕ)] with d hd
    change 1 ≤ (x/y)^d + (d:ℝ)^1 * (x/y)^d * r
    rw [pow_one,show (x/y)^d + (d:ℝ)*(x/y)^d*r = (x^d * (1+(d:ℝ)*r))/y^d by
      rw [div_pow];ring,one_le_div (pow_pos yp d)]
    exact all d hd
  exact one_pos.not_ge bad

include hs in
theorem forced {i : ℕ} {δ : ℝ} (dp : 0 < δ) (h : Pressure g slope m o i δ) :
    δ ≤ sizeAt B Q i := by
  rcases (size_nonneg B Q i).eq_or_lt with z|pos
  · have large := pressure_lower B Q hs h 2 le_rfl
    have nil : priceDet B Q 2 i = 0 := by
      rw [priceDet,testDet]
      rcases mul_eq_zero.mp z.symm with left|right
      · rw [left,zero_pow (by decide : 2 ≠ 0),zero_mul]
      have loss := norm_eq_zero.mp (sq_eq_zero_iff.mp right)
      rw [(determinant_zero B Q 2 _).mpr loss,Complex.zero_re,mul_zero]
    exact ((pow_pos dp 2).not_ge (large.trans_eq nil)).elim
  refine exact_rate (r := relative B Q i) pos dp fun d hd => ?_
  rw [← formula B Q pos]
  exact pressure_lower B Q hs h d hd

def Fades (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, ¬ Pressure g slope m o i δ

include hs in
theorem fades_iff : Fades g slope m o ↔ UVRead (Source.omitted B Q hg hs) 0 := by
  rw [← size_limit]
  constructor
  · intro fades
    apply tendsto_order.mpr
    refine ⟨fun l hl => Eventually.of_forall fun i => hl.trans_le (size_nonneg B Q i),?_⟩
    intro u hu
    filter_upwards [fades _ (half_pos hu)] with i clear
    exact lt_of_not_ge fun ge => clear (grid_pressure B Q hs (half_pos hu)
      ((half_lt_self hu).trans_le ge))
  intro lim δ dp
  filter_upwards [lim.eventually (gt_mem_nhds dp)] with i small
  exact fun h => small.not_ge (forced B Q hs dp h)

theorem preserves {c : ℝ} (cal : S.Calibrated c) :
    Fades g slope m o ↔ UVRead (fun t => c^2 * Source.observed B Q hg hs t) (target g) :=
  (fades_iff B Q hs hg).trans (Source.coefficient B Q hg hs cal).symm

#print axioms forced
#print axioms preserves

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull.Tangent

