import Foundations.Substitutions.WilsonTick.RavelCloverGate
import Foundations.Substitutions.WilsonTick.RavelCloverGram
import Foundations.Substitutions.WilsonTick.RavelSpatialTransmission
import Foundations.Substitutions.WilsonTick.RavelWilsonSlotLaw
import Mathlib.MeasureTheory.Integral.Pi

/-! Detect the first odd clover address directly by the reflected cap. -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills
noncomputable section
variable {g : GaugeGroup} {l : ℕ+} {h : ℕ} {β : ℝ}

def placed (μ : Measure (Configuration g l)) (x : Site l) (X : PosLink (l := l) h → g.image) :=
  cloverEnergy x (recon X 1 1) - sliceMean μ

theorem placed_cont (μ : Measure (Configuration g l)) (x : Site l) :
    Continuous (placed (h := h) μ x) :=
  ((clover_cont _).comp (recon_continuous.comp
    ((continuous_id.prodMk continuous_const).prodMk continuous_const))).sub continuous_const

theorem placed_pair (hl : l.val = 2*h) (μ : Measure (Configuration g l))
    (x y : Site l) (hx : 1 ≤ siteTime x) (hx' : siteTime x+2 ≤ h)
    (hy : 1 ≤ siteTime y) (hy' : siteTime y+2 ≤ h) :
    reflForm μ (placed (h := h) μ x) (placed μ y) = cloverPair μ x (reflSite y) := by
  simp only [reflForm,placed,clover_pos hl hx hx',clover_mir hl hy hy',cloverPair]

theorem placed_diagonal (haar : Measure g.image) [IsProbabilityMeasure haar] (x : Site l) :
    cloverPair (wilsonLaw g l β haar) x (reflSite x) =
      cloverF (wilsonLaw g l β haar) (2*siteTime x+1) := by
  have e : tsite l (2*siteTime x+1) + reflSite x = x := by
    funext i
    by_cases hi : i = timeAxis
    · subst i
      simp only [tsite,Pi.add_apply,Pi.single_eq_same,reflSite,Function.update_self,siteTime]
      push_cast
      simp only [ZMod.natCast_zmod_val]
      ring
    · simp [tsite,reflSite,hi]
  rw [clover_comm]
  simpa only [zero_add,e,cloverF] using
    clover_pair_shift (β := β) haar 0 (tsite l (2*siteTime x+1)) (reflSite x)

namespace Activation
variable (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
  (hl : l.val = 2*h) (hh : 3 ≤ h)
include hl hh in
private theorem cap_time (i : Fin 3) : siteTime (capSite l i + eT l) = 1 := by
  have z : siteTime (capSite l i) = 0 := by
    fin_cases i <;> simp [capSite,siteTime,timeAxis]
  rw [siteTime_add_time,z,Nat.mod_eq_of_lt (by omega)]

include hl hh in
private theorem cap_invariant (i : Fin 3) (μ : Measure (Configuration g l))
    (W : CrossLink (l := l) h → g.image) (X : PosLink (l := l) h → g.image) :
    placed μ (capSite l i + eT l) (gam W X) = placed μ (capSite l i + eT l) X := by
  let x := capSite l i + eT l
  have ht : siteTime x = 1 := cap_time hl hh i
  have eq (A Y : PosLink (l := l) h → g.image) (V : CrossLink (l := l) h → g.image) :
      cloverEnergy x (recon A 1 1) = cloverEnergy x (recon A Y V) := by
    have e : posPart (h := h) (recon A Y V) = A := funext fun j => recon_posLink j.property
    have a := clover_pos hl (x := x) (by omega) (by omega) (recon A Y V)
    rwa [e] at a
  unfold placed
  rw [eq _ (gam 1 1) (W * 1⁻¹),recon_gauge hl (by omega) W 1 X 1]
  simp only [cloverEnergy,cornerAction,plaqEnergy_gauge,x]

include hl hh in
private theorem cap_positive (hb : 0 < β) (u : g.image)
    (small : 1200 * sliceMean (wilsonLaw g l β haar) < holonomyEnergy u) :
    0 < cloverF (wilsonLaw g l β haar) 3 := by
  let μ := wilsonLaw g l β haar
  let A (i : Fin 3) := placed (h := h) μ (capSite l i + eT l)
  let F (X : PosLink (l := l) h → g.image) := ∑ i, A i X
  have ca (i) : Continuous (A i) := placed_cont _ _
  have cf : Continuous F := continuous_finsetSum _ fun i _ => ca i
  have inv (W X) : F (gam W X) = F X :=
    Finset.sum_congr rfl fun i _ => cap_invariant hl hh i μ W X
  obtain ⟨z,hz⟩ := peak_config_price hl (by omega) u
  have pos (X) (he : feat X = feat z) : 0 < F X := by
    let U := recon X 1 1
    have total := (small.trans_eq (hz X he)).trans_le (cube_pays_boundary U)
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      slice_le_clover (capSite l i + eT l) U
    rw [← Finset.mul_sum] at hsum
    have ht := total.trans_le (mul_le_mul_of_nonneg_left hsum (by norm_num))
    rw [show (1200:ℝ) = 25 * (16 * 3) by norm_num,mul_assoc,mul_assoc,
      mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ) < 25),
      mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ) < 16)] at ht
    unfold F A placed
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat,sub_pos]
    exact ht
  have hp : 0 < reflForm μ F F := strict_reflection hl (by omega) hb haar F cf inv z pos
  have diag (i) : reflForm μ (A i) (A i) = cloverF μ 3 := by
    have ht := cap_time hl hh i
    unfold A μ
    rw [placed_pair hl _ _ _ (by omega) (by omega) (by omega) (by omega),
      placed_diagonal haar,ht]
  apply lt_of_not_ge
  intro bad
  have zero : cloverF μ 3 = 0 :=
    le_antisymm bad ((reflForm_self_nonneg hl (by omega) hb.le haar (ca 0)).trans_eq (diag 0))
  have vanish (i j) : reflForm μ (A i) (A j) = 0 := by
    have e := reflForm_cs hl (by omega) hb.le haar (ca i) (ca j)
    rw [wilson_reflForm_symm hl (by omega) haar (ca j) (ca i)] at e
    change (reflForm μ (A i) (A j) + reflForm μ (A i) (A j))^2 ≤
      4 * reflForm μ (A j) (A j) * reflForm μ (A i) (A i) at e
    rw [diag,diag,zero,mul_zero,← two_mul] at e
    have sq := le_antisymm e (sq_nonneg _)
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp sq)).resolve_left two_ne_zero
  have hi (i j) := reflForm_integrable μ (ca i) (ca j)
  have eq : reflForm μ F F = ∑ i, ∑ j, reflForm μ (A i) (A j) := by
    unfold reflForm F
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
    simp_rw [integral_finsetSum _ fun j _ => hi _ j]
  simp only [eq,vanish,Finset.sum_const_zero,lt_self_iff_false] at hp

/-- A shared local test for all four link directions. -/
private def gate (r : ℝ) (x : g.image) : ℝ :=
  min 1 (max 0 (r - (gaugeCore g).price x))

private theorem gate_cont (r : ℝ) : Continuous (gate (g := g) r) :=
  continuous_const.min (continuous_const.max (continuous_const.sub (gaugeCore g).continuous_price))

omit [IsProbabilityMeasure haar] in
private theorem gate_mass {r : ℝ} (hr : 0 < r) : 0 < ∫ x, gate r x ∂haar := by
  have h : 0 < gate r (1 : g.image) := by
    unfold gate
    rw [show (gaugeCore g).price (1 : g.image) = 0 from (gaugeCore g).price_one,sub_zero]
    exact lt_min zero_lt_one (hr.trans_le (le_max_right _ _))
  exact integral_pos_of_integrable_nonneg_nonzero (gate_cont r)
    ((gate_cont r).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun _ => le_min zero_le_one (le_max_left _ _)) h.ne'

private def cell (r : ℝ) (U : Configuration g l) := ∏ e, gate r (U e)

omit [IsProbabilityMeasure haar] in
private theorem cell_exact (r : ℝ) :
    (∫ U, cell r U ∂(Measure.pi fun _ : Site l × Axis => haar)) =
      ((∫ x, gate r x ∂haar)^4)^Fintype.card (Site l) := by
  unfold cell
  rw [integral_fintype_prod_eq_prod (fun _ : Site l × Axis => gate r),
    Finset.prod_const,Finset.card_univ,Fintype.card_prod,show Fintype.card Axis = 4 by decide,
    mul_comm, pow_mul]

private theorem inside {r : ℝ} (U : Configuration g l) (live : cell r U ≠ 0) :
    wilsonEnergy U ≤ (Fintype.card (Site l) : ℝ) * (120*r) := by
  let G := gaugeCore g
  have hit (e) : G.price (U e) ≤ r := by
    apply le_of_not_gt
    intro h
    apply live
    refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
    unfold gate
    rw [max_eq_left (sub_nonpos.mpr h.le),min_eq_right zero_le_one]
  have face (x : Site l) (d : Directions) : plaqEnergy x d U ≤ 20*r := by
    let i := d.val.1
    let j := d.val.2
    have h := five_faces G (plaquette U x i j) (U (x,j)) (U (x + Pi.single j 1,i))
      (U (x,i)) (U (x + Pi.single i 1,j)) 1 (by
        change plaquette U x i j * U (x,j) * U (x + Pi.single j 1,i) =
          U (x,i) * U (x + Pi.single i 1,j) * (1 : g.image)
        simp only [plaquette,mul_assoc,inv_mul_cancel,mul_one])
    rw [G.price_one,add_zero] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add
      (hit _) (hit _)) (hit _)) (hit _)) (by norm_num : (0:ℝ) ≤ 5)).trans_eq ?_)
    ring
  rw [wilsonEnergy_eq_sum]
  apply (Finset.sum_le_sum (fun p _ => face p.1 p.2)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,
    show Fintype.card Directions = 6 by decide,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  ring

/-- Pointwise separation of the four-link product from a centered
action column. The same coordinate test is used at every site. -/
private theorem contrast {b r m β : ℝ} (bp : 0 < b) (rp : 0 < r)
    (coupling : 1 < β * (120*r)) (activated : 1 < Real.exp (β * (120*r)) * b)
    (high : 240*r ≤ m) (U : Configuration g l) :
    let V := Fintype.card (Site l)
    let x := β * ((V:ℝ)*m - wilsonEnergy U)
    cell r U < (1 + x * Real.exp x) * b^V := by
  intro V x
  by_cases cold : cell r U = 0
  · rw [cold]
    have pos : 0 < 1 + x * Real.exp x := by
      rw [← neg_lt_iff_pos_add', ← div_lt_iff₀ (Real.exp_pos x),
        neg_div,one_div,← Real.exp_neg,neg_lt]
      exact (lt_add_one _).trans_le (Real.add_one_le_exp _)
    exact mul_pos pos (pow_pos bp _)
  have count : 1 ≤ (V : ℝ) := by exact_mod_cast (Fintype.card_pos (α := Site l))
  have price : (V : ℝ) * (120*r) ≤ V*m - wilsonEnergy U := by
    rw [le_sub_iff_add_le]
    refine (add_le_add le_rfl (inside U cold)).trans ?_
    rw [← mul_add,← add_mul,show (120:ℝ)+120 = 240 by norm_num]
    exact mul_le_mul_of_nonneg_left high (Nat.cast_nonneg _)
  have βp : 0 < β := pos_of_mul_pos_left (zero_lt_one.trans coupling)
    (mul_nonneg (by norm_num) rp.le)
  have pay : V * (β * (120*r)) ≤ x := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left price βp.le
  have xp : 1 ≤ x := (one_le_mul_of_one_le_of_one_le count coupling.le).trans pay
  have full : 1 < Real.exp x * b^V := by
    have gt := one_lt_pow₀ activated (show V ≠ 0 from Fintype.card_ne_zero)
    rw [mul_pow,← Real.exp_nat_mul] at gt
    exact gt.trans_le (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr pay) (pow_pos bp _).le)
  have cap : cell r U ≤ 1 :=
    Finset.prod_le_one (fun _ _ => le_min zero_le_one (le_max_left _ _)) (fun _ _ => min_le_left _ _)
  exact (cap.trans_lt full).trans_le (mul_le_mul_of_nonneg_right
    ((le_mul_of_one_le_left (Real.exp_pos x).le xp).trans (le_add_of_nonneg_left zero_le_one))
    (pow_pos bp _).le)

private def tilt (m β : ℝ) (U : Configuration g l) :=
  let x := β * ((Fintype.card (Site l) : ℝ)*m - wilsonEnergy U)
  x * Real.exp x

private theorem tilt_cont (m β : ℝ) : Continuous (tilt (g := g) (l := l) m β) := by
  have h : Continuous (fun U : Configuration g l =>
      β * ((Fintype.card (Site l) : ℝ)*m - wilsonEnergy U)) :=
    (continuous_const.sub wilsonEnergy_continuous).const_mul _
  exact h.mul (Real.continuous_exp.comp h)

include hl hh in
private theorem centered_tilt (β : ℝ) :
    let m := sliceMean (wilsonLaw g l β haar)
    (∫ U, tilt m β U ∂(Measure.pi fun _ : Site l × Axis => haar)) = 0 := by
  intro m
  let μ := wilsonLaw g l β haar
  let t := (Fintype.card (Site l) : ℝ) * m
  let Z := wilsonPartition l β haar
  have zn : Z ≠ 0 := (wilsonPartition_pos l β haar).ne'
  have avg : (∫ U, wilsonEnergy U ∂μ) = t := by
    simp_rw [← clover_total]
    rw [integral_finsetSum _ (fun x _ => (clover_cont x).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    simp only [μ,clover_mean haar hl (show 2 ≤ h by omega),Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul]
    rfl
  have zero : (∫ U, t - wilsonEnergy U ∂μ) = 0 := by
    rw [integral_sub (integrable_const _) (wilsonEnergy_continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)),integral_const,probReal_univ,one_smul,avg,sub_self]
  unfold μ at zero
  rw [integral_wilsonLaw] at zero
  have point (U : Configuration g l) :
      tilt m β U = (β * Real.exp (β*t) * Z) *
      (Real.exp (-β * wilsonEnergy U) / Z * (t - wilsonEnergy U)) := by
    change β * (t - wilsonEnergy U) * Real.exp (β * (t - wilsonEnergy U)) = _
    rw [mul_sub β t,Real.exp_sub,neg_mul,Real.exp_neg,mul_assoc (β * _),
      ← mul_assoc Z,mul_div_cancel₀ _ zn,div_eq_mul_inv]
    ring
  simp_rw [point]
  rw [integral_const_mul,zero,mul_zero]

include hl hh in
private theorem mean_cut {r : ℝ} (rp : 0 < r) (coupling : 1 < β * (120*r))
    (activated : 1 < Real.exp (β * (120*r)) * (∫ x, gate r x ∂haar)^4) :
    sliceMean (wilsonLaw g l β haar) < 240*r := by
  let m := sliceMean (wilsonLaw g l β haar)
  let b := (∫ x, gate r x ∂haar)^4
  let V := Fintype.card (Site l)
  let prior := Measure.pi fun _ : Site l × Axis => haar
  let f := fun U : Configuration g l => (1 + tilt m β U) * b^V - cell r U
  have cf : Continuous (cell (g := g) (l := l) r) :=
    continuous_finsetProd _ fun i _ => (gate_cont _).comp (continuous_apply i)
  have ca : Continuous (fun U : Configuration g l => (1:ℝ) + tilt m β U) :=
    continuous_const.add (tilt_cont (g := g) (l := l) m β)
  have cont : Continuous f := (ca.mul continuous_const).sub cf
  have avg : (∫ U, f U ∂prior) = 0 := by
    have good : Integrable (fun U : Configuration g l => (1 + tilt m β U) * b^V) prior :=
      (ca.mul_const (b^V)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold f
    unfold prior at good ⊢
    rw [integral_sub good (cf.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)),integral_mul_const,integral_add (integrable_const _)
      ((tilt_cont m β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      integral_const,probReal_univ,one_smul,cell_exact haar,centered_tilt haar hl hh,
      add_zero,one_mul,sub_self]
  obtain ⟨U,_,upper⟩ := Foundations.Logic.Survival.SlotBalance.signed_witness prior f cont
  apply lt_of_not_ge
  intro high
  have bp : 0 < b := pow_pos (gate_mass haar rp) _
  exact (sub_pos.mpr (contrast bp rp coupling activated high U)).not_ge (upper.trans_eq avg)

/-- The same gate and the same cutoff work for every volume. The
cutoff is a direct comparison of the four-link share with the cap. -/
theorem first_odd (hg : g.IsSimple) {s : ℝ} (hs : 0 < s) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ p : ℕ,
      let W := ravelWilsonFamily g s
      0 < cloverF (wilsonLaw g (ravelLattice g s N p) (W.beta N p) W.haar) 3 := by
  let W := ravelWilsonFamily g s
  let : IsProbabilityMeasure W.haar := W.probability
  let : W.haar.IsHaarMeasure := W.invariantHaar
  obtain ⟨u,hu⟩ := positive_price (gaugeCore g) (gaugeCore_simple hg)
  have cost : 0 < holonomyEnergy (g := g) u := hu
  let r := holonomyEnergy (g := g) u / (1200 * 240)
  have rp : 0 < r := div_pos cost (by norm_num)
  let b := (∫ x, gate r x ∂W.haar)^4
  have bp : 0 < b := pow_pos (gate_mass W.haar rp) _
  let d := 120*r
  have dp : 0 < d := mul_pos (by norm_num) rp
  let c := max 1 (Real.log b⁻¹)
  let cut := Real.exp (c/(s*d))
  refine ⟨⌈cut⌉₊,fun N hn p => ?_⟩
  have fit := (Nat.le_ceil cut).trans (Nat.cast_le.mpr hn)
  have room : 0 < N := Nat.cast_pos.mp ((Real.exp_pos _).trans_le fit)
  have hpos : 3 ≤ (p+1)*(N+2) := (show 3 ≤ N+2 by omega).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  let β := W.beta N p
  have high : c < β*d := by
    have log := (Real.exp_lt_exp.mp ((fit.trans_lt (lt_add_of_pos_right (N:ℝ) zero_lt_two)).trans_eq
      (Real.exp_log (show 0 < (N:ℝ)+2 by positivity)).symm))
    have q := (div_lt_iff₀ (mul_pos hs dp)).mp log
    rw [← mul_assoc,mul_comm _ s] at q
    exact q
  have first := (le_max_left _ _).trans_lt high
  have second : 1 < Real.exp (β*d) * b := by
    rw [← div_lt_iff₀ bp,one_div]
    exact (Real.log_lt_iff_lt_exp (inv_pos.mpr bp)).mp ((le_max_right _ _).trans_lt high)
  have small := mean_cut W.haar (ravel_lattice_even (g := g) s N p) hpos rp first second
  have price : 1200 * (240*r) = holonomyEnergy (g := g) u := by
    rw [← mul_assoc]
    exact mul_div_cancel₀ _ (by norm_num : (1200:ℝ)*240 ≠ 0)
  have βp := pos_of_mul_pos_left (zero_lt_one.trans first) dp.le
  exact cap_positive W.haar (ravel_lattice_even (g := g) s N p) hpos βp u
    ((mul_lt_mul_of_pos_left small (by norm_num : (0:ℝ) < 1200)).trans_eq price)

end Activation
end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Activation.first_odd
