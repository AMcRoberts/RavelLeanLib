import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVOrderedPrice

/-! # The signed spectral moment and the common positive remainder

At two successive radii the two reads are integrals against a single
measure. Center the exponential at the old tilted mean before taking
the difference. Its constant and linear terms cancel exactly. The
residual is nonnegative, so there is no absolute error to pay for it.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ}
  {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {s t : ℝ} {ρ : Measure ℝ}

namespace SpectralBalance

def first (ρ : Measure ℝ) (s : ℝ) := ∫ E, E * Real.exp (-s*E) ∂ρ
def mean (ρ : Measure ℝ) (s : ℝ) := first ρ s / energyRead ρ s

theorem read_pos (cut : HasEnergyCutoffs ρ) (nz : ρ ≠ 0) (sp : 0 < s) :
    0 < energyRead ρ s := by
  apply (integral_pos_iff_support_of_nonneg (fun E => (Real.exp_pos (-s*E)).le)
    (energyRead_integrable cut sp)).mpr
  rw [show Function.support (fun E => Real.exp (-s*E)) = univ from
    Set.eq_univ_of_forall (fun _ => Real.exp_ne_zero _)]
  exact Measure.measure_univ_pos.mpr nz

theorem first_integrable (cut : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0) (sp : 0 < s) :
    Integrable (fun E => E*Real.exp (-s*E)) ρ := by
  have pos : ∀ᵐ E : ℝ ∂ρ, 0 ≤ E := by
    apply ae_iff.mpr
    rw [show {E : ℝ | ¬ 0 ≤ E} = Iio 0 from Set.ext fun E => not_le]
    exact hn
  apply ((energyRead_integrable cut (half_pos sp)).const_mul (s/2)⁻¹).mono'
    (by fun_prop : Continuous (fun E : ℝ => E*Real.exp (-s*E))).aestronglyMeasurable
  filter_upwards [pos] with E ep
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ E * Real.exp (-s*E))]
  have b := (Real.mul_exp_neg_le_exp_neg_one (s/2*E)).trans
    (Real.exp_le_one_iff.mpr (by norm_num))
  rw [show -s*E = -(s/2*E) + -(s/2)*E by ring,Real.exp_add,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [← one_div,le_div_iff₀ (half_pos sp)]
  linarith only [b]

/-- Both slopes use the original measure. The integrated linear term
vanishes by the definition of the mean, for either direction of the step. -/
theorem tangent (cut : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0)
    (nz : ρ ≠ 0) (sp : 0 < s) (tp : 0 < t) :
    (s-t)*mean ρ s ≤ Real.log (energyRead ρ t) - Real.log (energyRead ρ s) := by
  let a := (s-t)*mean ρ s
  let f := fun E => Real.exp (-s*E)
  let k := fun E => E*Real.exp (-s*E)
  have i : Integrable f ρ := energyRead_integrable cut sp
  have j : Integrable k ρ := first_integrable cut hn sp
  have mp := read_pos cut nz sp
  have z : (1-a)*energyRead ρ s + (s-t)*first ρ s = energyRead ρ s := by
    unfold a mean
    field_simp
    ring
  have step (E : ℝ) :
      Real.exp a * ((1-a)*f E + (s-t)*k E) ≤ Real.exp (-t*E) := by
    have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((s-t)*E-a))
      (Real.exp_pos (a + -s*E)).le
    rw [← Real.exp_add,show (s-t)*E-a+(a + -s*E) = -t*E by ring,Real.exp_add] at e
    unfold f k
    linarith only [e]
  have bound := integral_mono (((i.const_mul (1-a)).add (j.const_mul (s-t))).const_mul
    (Real.exp a)) (energyRead_integrable cut tp) step
  simp only [Pi.add_apply] at bound
  rw [integral_const_mul,integral_add (i.const_mul (1-a)) (j.const_mul (s-t)),
    integral_const_mul,integral_const_mul] at bound
  change Real.exp a * ((1-a)*energyRead ρ s+(s-t)*first ρ s) ≤ energyRead ρ t at bound
  rw [z] at bound
  have h := Real.log_le_log (mul_pos (Real.exp_pos _) mp) bound
  rw [Real.log_mul (Real.exp_pos _).ne' mp.ne',Real.log_exp] at h
  exact le_sub_iff_add_le.mpr h

theorem mean_order (cut : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0)
    (nz : ρ ≠ 0) (tp : 0 < t) (ts : t ≤ s) : mean ρ s ≤ mean ρ t := by
  rcases ts.eq_or_lt with rfl|lt
  · exact le_rfl
  apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
  linarith only [tangent cut hn nz (tp.trans lt) tp,tangent cut hn nz tp (tp.trans lt)]

def clockPrice (i : ℕ) :=
  Real.log (zoomWeight (radius i)) - Real.log (zoomWeight (radius (i+1)))

def signed (ρ : Measure ℝ) (i : ℕ) :=
  (radius i-radius (i+1))*mean ρ (radius i) - clockPrice i

def tilt (ρ : Measure ℝ) (i : ℕ) :=
  zoomWeight (radius i)*energyRead ρ (radius i)

def reserve (ρ : Measure ℝ) (i : ℕ) :=
  Real.log (tilt ρ (i+1)) - Real.log (tilt ρ i) - signed ρ i

theorem tilt_pos (cut : HasEnergyCutoffs ρ) (nz : ρ ≠ 0)
    {i : ℕ} (fit : radius i ≤ traceRadius) : 0 < tilt ρ i :=
  mul_pos (zoomWeight_pos (radius_positive i) (fit.trans_lt radius_lt))
    (read_pos cut nz (radius_positive i))

theorem reserve_bounds (cut : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0)
    (nz : ρ ≠ 0) {i : ℕ} (fit : radius i ≤ traceRadius) :
    0 ≤ reserve ρ i ∧ reserve ρ i ≤ (radius i-radius (i+1))*
      (mean ρ (radius (i+1))-mean ρ (radius i)) := by
  have le := radius_anti (Nat.le_succ i)
  have p := radius_positive i
  have q := radius_positive (i+1)
  unfold reserve tilt signed clockPrice
  rw [Real.log_mul (zoomWeight_pos q (le.trans_lt (fit.trans_lt radius_lt))).ne'
    (read_pos cut nz q).ne',Real.log_mul (zoomWeight_pos p (fit.trans_lt radius_lt)).ne'
    (read_pos cut nz p).ne']
  constructor
  · linarith only [tangent cut hn nz p q]
  linarith only [tangent cut hn nz q p]

def signedTotal (ρ : Measure ℝ) (i k : ℕ) :=
  ∑ j ∈ Finset.range k, signed ρ (i+j)

theorem zero_cannot_balance (i : ℕ) :
    Tendsto (signedTotal 0 i) atTop atBot := by
  have z := radius_small.comp (show Tendsto (fun k : ℕ => i+k) atTop atTop from
    tendsto_atTop_mono (fun k => Nat.le_add_left k i) tendsto_id)
  have f : Tendsto (fun k => radius (i+k)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨z,Eventually.of_forall fun k => radius_positive _⟩
  have h : Tendsto (fun k => zoomWeight (radius (i+k))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨weight_zero.comp f,?_⟩
    filter_upwards [z.eventually (gt_mem_nhds zero_lt_one)] with k hk
    exact zoomWeight_pos (radius_positive _) hk
  have a : Tendsto (fun k => Real.log (zoomWeight (radius (i+k))) -
      Real.log (zoomWeight (radius i))) atTop atBot := by
    apply tendsto_atBot.2
    intro b
    filter_upwards [(Real.tendsto_log_nhdsGT_zero.comp h).eventually_le_atBot
      (b+Real.log (zoomWeight (radius i)))] with k hk
    exact sub_le_iff_le_add.mpr hk
  refine a.congr fun k => ?_
  unfold signedTotal
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,← Nat.add_assoc,signed,clockPrice]
    simp only [mean,energyRead,integral_zero_measure,div_zero,mul_zero]
    linarith only [ih]

/-- Subtract the first moments before summing. The sum of all remainders
is monotone. The physical cap bounds it as soon as the signed budget
has a finite floor. -/
def retained (ρ : Measure ℝ) (i k : ℕ) :=
  Real.log (tilt ρ (i+k)) - signedTotal ρ i k

theorem retained_mono (cut : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0)
    (nz : ρ ≠ 0) {i : ℕ} (fit : radius i ≤ traceRadius) : Monotone (retained ρ i) := by
  apply monotone_nat_of_le_succ
  intro k
  have b := (reserve_bounds cut hn nz ((radius_anti (Nat.le_add_right i k)).trans fit)).1
  unfold reserve at b
  unfold retained signedTotal
  rw [Finset.sum_range_succ,← Nat.add_assoc]
  linarith only [b]

theorem positive_of_balance (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) {i : ℕ} (fit : radius i ≤ traceRadius) {B : ℝ}
    (h : Tendsto (signedTotal ρ i) atTop (𝓝 B)) :
    ∃ A : ℝ, 0 < A ∧ UVRead G A ∧
      tilt ρ i * Real.exp B ≤ A := by
  have nz : ρ ≠ 0 := by
    rintro rfl
    exact not_tendsto_atBot_of_tendsto_nhds h (zero_cannot_balance i)
  obtain ⟨cut,hn,_,_,eq,cap,_⟩ := R
  have mono := retained_mono cut hn nz fit
  have bd : BddAbove (range (retained ρ i)) := by
    have lower : BddBelow (range (signedTotal ρ i)) := h.bddBelow_range
    obtain ⟨b,lb⟩ := lower
    refine ⟨-b,?_⟩
    rintro _ ⟨k,rfl⟩
    have f := (radius_anti (Nat.le_add_right i k)).trans fit
    have a : Real.log (tilt ρ (i+k)) ≤ 0 :=
      Real.log_nonpos (tilt_pos cut nz f).le (cap _ (radius_positive _) f)
    have c := lb (mem_range_self k)
    unfold retained
    linarith
  let D := ⨆ k, retained ρ i k
  have v : Tendsto (retained ρ i) atTop (𝓝 D) := tendsto_atTop_ciSup mono bd
  refine ⟨Real.exp (D+B),Real.exp_pos _,(all_times hg hs L).mpr ?_,?_⟩
  · apply (tendsto_add_atTop_iff_nat i).mp
    refine ((Real.continuous_exp.tendsto _).comp (v.add h)).congr fun k => ?_
    simp only [Function.comp_apply]
    rw [retained,sub_add_cancel,Real.exp_log
      (tilt_pos cut nz ((radius_anti (Nat.le_add_right i k)).trans fit)),Nat.add_comm i k,
      tilt,eq _ (radius_positive _)]
  have start : Real.log (tilt ρ i) ≤ D := by
    simpa only [retained,signedTotal,Finset.range_zero,Finset.sum_empty,sub_zero,Nat.add_zero]
      using (le_ciSup bd 0 : retained ρ i 0 ≤ D)
  rw [Real.exp_add]
  exact mul_le_mul_of_nonneg_right
    ((Real.log_le_iff_le_exp (tilt_pos cut nz fit)).mp start) (Real.exp_pos _).le

/-- Only a local shortfall of the tilted energy relative to the
normalizing clock is charged. A surplus is never charged. -/
def shortfall (ρ : Measure ℝ) (i : ℕ) :=
  max 0 (clockPrice i - (radius i - radius (i+1))*mean ρ (radius i))

theorem positive_of_shortfall (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) {i : ℕ} (fit : radius i ≤ traceRadius)
    (h : Summable (fun j => shortfall ρ (i+j))) :
    ∃ A : ℝ, 0 < A ∧ UVRead G A ∧
      0 < tilt ρ i * Real.exp (-(∑' j, shortfall ρ (i+j))) ∧
      tilt ρ i * Real.exp (-(∑' j, shortfall ρ (i+j))) ≤ A := by
  let bill := fun k => ∑ j ∈ Finset.range k, shortfall ρ (i+j)
  let D := ∑' j, shortfall ρ (i+j)
  have cost : Tendsto bill atTop (𝓝 D) := h.hasSum.tendsto_sum_nat
  have pay (k) : -signed ρ k ≤ shortfall ρ k := by
    rw [signed,neg_sub]
    exact le_max_right _ _
  have credit : Monotone (fun k => signedTotal ρ i k + bill k) := by
    apply monotone_nat_of_le_succ
    intro k
    simp only [signedTotal,bill,Finset.sum_range_succ]
    linarith only [pay (i+k)]
  have budget (k) : bill k ≤ D :=
    h.sum_le_tsum _ (fun _ _ => le_max_left _ _)
  have positive (k) : 0 ≤ signedTotal ρ i k + bill k := by
    simpa only [signedTotal,bill,Finset.range_zero,Finset.sum_empty,zero_add] using
      credit (Nat.zero_le k)
  have nz : ρ ≠ 0 := by
    intro e
    have z : Tendsto (signedTotal ρ i) atTop atBot := e.symm ▸ zero_cannot_balance i
    obtain ⟨k,hk⟩ := (z.eventually_lt_atBot (-D)).exists
    linarith only [positive k,budget k,hk]
  have H := R
  obtain ⟨cut,hn,_,_,_,cap,_⟩ := H
  have mono := retained_mono cut hn nz fit
  let X := fun k => signedTotal ρ i k + bill k
  have bd : BddAbove (range X) := by
    refine ⟨D - Real.log (tilt ρ i),?_⟩
    rintro _ ⟨k,rfl⟩
    have f := (radius_anti (Nat.le_add_right i k)).trans fit
    have up := Real.log_nonpos (tilt_pos cut nz f).le (cap _ (radius_positive _) f)
    have b := mono (Nat.zero_le k)
    rw [retained,Nat.add_zero,show signedTotal ρ i 0 = 0 by simp [signedTotal],
      sub_zero,retained] at b
    unfold X
    linarith only [up,budget k,b]
  let C := ⨆ k, X k
  have c : Tendsto X atTop (𝓝 C) := tendsto_atTop_ciSup credit bd
  have cp : 0 ≤ C := (positive 0).trans (le_ciSup bd 0)
  have s : Tendsto (signedTotal ρ i) atTop (𝓝 (C-D)) :=
    (c.sub cost).congr fun _ => add_sub_cancel_right _ _
  obtain ⟨A,ap,law,lower⟩ := positive_of_balance hg hs L R fit s
  have tp := tilt_pos cut nz fit
  exact ⟨A,ap,law,mul_pos tp (Real.exp_pos _),
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [cp] : -D ≤ C-D)) tp.le).trans lower⟩

end SpectralBalance
end
end Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.SpectralBalance.positive_of_balance
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.SpectralBalance.positive_of_shortfall

