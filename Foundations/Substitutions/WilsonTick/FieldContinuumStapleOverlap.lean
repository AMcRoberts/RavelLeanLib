import Foundations.Substitutions.WilsonTick.FieldContinuumShellThermal
import Foundations.Substitutions.WilsonTick.BridgeVariance
import Foundations.Substitutions.WilsonTick.ReturnFibre
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! A midpoint partition estimate for the actual conditional Wilson link.
Angular disagreement and concentration imbalance enter separately,
including at weak or vanishing staples. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Real Doeblin YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open Foundations.Substitutions.WilsonTick.Sphere (σ)
open Foundations.Substitutions.WilsonTick.Bridge (S3)
open scoped Quaternion BigOperators

noncomputable section

private theorem radial_partition_antitone : Antitone Radial.A := by
  intro r s hrs
  unfold Radial.A
  apply intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 2)
    ((Radial.rad_cont s).intervalIntegrable _ _) ((Radial.rad_cont r).intervalIntegrable _ _)
  intro u hu
  unfold Radial.rad
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right hrs hu.1))) (Real.sqrt_nonneg _)

private theorem radial_partition_pos (s : ℝ) : 0 < Radial.A s :=
  (Radial.A_pos (le_max_right s 1)).trans_le (radial_partition_antitone (le_max_left s 1))

private def staplePartition (s : ℍ[ℝ]) : ℝ :=
  ∫ y : S3, Real.exp (inner ℝ (y : ℍ[ℝ]) s) ∂σ

private theorem staple_partition_radial (s : ℍ[ℝ]) :
    staplePartition s = (σ Set.univ).toReal*(2/Real.pi)*(Real.exp ‖s‖ * Radial.A ‖s‖) := by
  let r := ‖s‖
  by_cases hs : s = 0
  · have eq : staplePartition s = ∫ y : S3, Real.exp (r*inner ℝ (y : ℍ[ℝ]) (1:ℍ[ℝ])) ∂σ := by
      simp [staplePartition,hs,r]
    rw [eq]
    exact Orient.cond_norm 1 (by simp) r
  · let c := r⁻¹ • s
    have r0 : r ≠ 0 := norm_ne_zero_iff.mpr hs
    have hc : ‖c‖ = 1 := by
      rw [show c = r⁻¹ • s from rfl,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ r0]
    have same : r • c = s := by
      rw [show c = r⁻¹ • s from rfl,smul_smul,mul_inv_cancel₀ r0,one_smul]
    unfold staplePartition
    conv_lhs => rw [← same]
    simp only [real_inner_smul_right]
    exact Orient.cond_norm c hc r

private theorem staple_partition_pos (s : ℍ[ℝ]) : 0 < staplePartition s := by
  rw [staple_partition_radial]
  exact mul_pos Orient.C_pos (mul_pos (Real.exp_pos _) (radial_partition_pos _))

private def normalizedStaple (s : ℍ[ℝ]) (u : S3) : ℝ :=
  Real.exp (inner ℝ (u : ℍ[ℝ]) s) / staplePartition s

private theorem continuous_normalized_staple (s : ℍ[ℝ]) : Continuous (normalizedStaple s) :=
  (Real.continuous_exp.comp (continuous_subtype_val.inner continuous_const)).div_const _

private theorem normalized_staple_mass (s : ℍ[ℝ]) : ∫ u, normalizedStaple s u ∂σ = 1 := by
  unfold normalizedStaple
  rw [integral_div]
  exact div_self (staple_partition_pos s).ne'

private theorem staple_affinity_eq_midpoint (s t : ℍ[ℝ]) :
    (∫ u, √(normalizedStaple s u*normalizedStaple t u) ∂σ) =
      staplePartition ((1/2:ℝ) • (s+t)) /
        (Real.sqrt (staplePartition s)*Real.sqrt (staplePartition t)) := by
  let m := (1/2:ℝ) • (s+t)
  have p0 (u : S3) : 0 ≤ normalizedStaple s u :=
    div_nonneg (Real.exp_pos _).le (staple_partition_pos s).le
  have e (u : S3) : √(normalizedStaple s u*normalizedStaple t u) =
      Real.exp (inner ℝ (u : ℍ[ℝ]) m) /
        (Real.sqrt (staplePartition s)*Real.sqrt (staplePartition t)) := by
    rw [Real.sqrt_mul (p0 u)]
    unfold normalizedStaple m
    rw [Real.sqrt_div (Real.exp_pos _).le,Real.sqrt_div (Real.exp_pos _).le,
      ← Real.exp_half,← Real.exp_half,div_mul_div_comm,← Real.exp_add,
      inner_smul_right,inner_add_right]
    congr 2
    ring
  simp_rw [e,integral_div]
  rfl

private theorem staple_affinity_sq_lower (s t : ℍ[ℝ]) :
    Real.exp (-(‖s‖+‖t‖-‖s+t‖)) *
      (Radial.A (max ‖s‖ ‖t‖) / Radial.A (min ‖s‖ ‖t‖)) ≤
        (∫ u, Real.sqrt (normalizedStaple s u*normalizedStaple t u) ∂σ)^2 := by
  let m := (1/2:ℝ) • (s+t)
  let a := staplePartition m / (Real.sqrt (staplePartition s) * Real.sqrt (staplePartition t))
  have aff : (∫ u, √(normalizedStaple s u*normalizedStaple t u) ∂σ) = a :=
    staple_affinity_eq_midpoint s t
  have time : ‖m‖ = ‖s+t‖/2 := by
    unfold m
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
    ring
  have midpoint : ‖m‖ ≤ max ‖s‖ ‖t‖ := by
    rw [time]
    have h := norm_add_le s t
    linarith only [h, le_max_left ‖s‖ ‖t‖,le_max_right ‖s‖ ‖t‖]
  have square :
      a^2 = Real.exp (-(‖s‖+‖t‖-‖s+t‖)) *
        (Radial.A ‖m‖ ^ 2 / (Radial.A ‖s‖ * Radial.A ‖t‖)) := by
    unfold a
    rw [div_pow,mul_pow,Real.sq_sqrt (staple_partition_pos s).le,
      Real.sq_sqrt (staple_partition_pos t).le]
    rw [staple_partition_radial m,staple_partition_radial s,staple_partition_radial t]
    let C := (σ Set.univ).toReal*(2/Real.pi)
    change (C*(Real.exp ‖m‖*Radial.A ‖m‖))^2 /
      ((C*(Real.exp ‖s‖*Radial.A ‖s‖))*(C*(Real.exp ‖t‖*Radial.A ‖t‖))) = _
    rw [mul_pow C (Real.exp ‖m‖*Radial.A ‖m‖) 2,
      mul_pow (Real.exp ‖m‖) (Radial.A ‖m‖) 2,pow_two (Real.exp ‖m‖),← Real.exp_add, time,
      show ‖s+t‖/2+‖s+t‖/2 = ‖s+t‖ by ring,
      show -(‖s‖+‖t‖-‖s+t‖) = ‖s+t‖-(‖s‖+‖t‖) by ring,
      Real.exp_sub,Real.exp_add]
    have c0 : C ≠ 0 := Orient.C_pos.ne'
    have r0 := (radial_partition_pos ‖s‖).ne'
    have s0 := (radial_partition_pos ‖t‖).ne'
    field_simp [c0,r0,s0,(Real.exp_pos ‖s‖).ne',(Real.exp_pos ‖t‖).ne']

  have rad : Radial.A (max ‖s‖ ‖t‖) / Radial.A (min ‖s‖ ‖t‖) ≤
      Radial.A ‖m‖ ^ 2/(Radial.A ‖s‖ * Radial.A ‖t‖) := by
    have h := pow_le_pow_left₀ (radial_partition_pos _).le
      (radial_partition_antitone midpoint) 2
    have pos := mul_pos (radial_partition_pos ‖s‖) (radial_partition_pos ‖t‖)
    apply (le_div_iff₀ pos).mpr
    rcases le_total ‖s‖ ‖t‖ with order|order
    · simp only [max_eq_right order,min_eq_left order] at h ⊢
      rw [show Radial.A ‖t‖/Radial.A ‖s‖*(Radial.A ‖s‖*Radial.A ‖t‖) =
        Radial.A ‖t‖^2 by field_simp [(radial_partition_pos ‖s‖).ne']]
      exact h
    · simp only [max_eq_left order,min_eq_right order] at h ⊢
      rw [show Radial.A ‖s‖/Radial.A ‖t‖*(Radial.A ‖s‖*Radial.A ‖t‖) =
        Radial.A ‖s‖^2 by field_simp [(radial_partition_pos ‖t‖).ne']]
      exact h
  rw [aff,square]
  exact mul_le_mul_of_nonneg_left rad (Real.exp_pos _).le

/-- The overlap of two one-link Gibbs laws pays the midpoint norm
deficit and the ratio of their radial partition factors. No nonzero
or comparable-strength condition is needed on the staples. -/
theorem wilson_staple_overlap_from_midpoint (s t : ℍ[ℝ]) :
    Real.exp (-(‖s‖+‖t‖-‖s+t‖)) *
      (Radial.A (max ‖s‖ ‖t‖) / Radial.A (min ‖s‖ ‖t‖))/2 ≤
        ∫ u, min (normalizedStaple s u) (normalizedStaple t u) ∂σ := by
  let p := normalizedStaple s
  let q := normalizedStaple t
  let a := ∫ u, √(p u*q u) ∂σ
  have p0 (u) : 0 ≤ p u := div_nonneg (Real.exp_pos _).le (staple_partition_pos s).le
  have q0 (u) : 0 ≤ q u := div_nonneg (Real.exp_pos _).le (staple_partition_pos t).le
  have pc := continuous_normalized_staple s
  have qc := continuous_normalized_staple t
  have pi : Integrable p σ := pc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have qi : Integrable q σ := qc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ai : Integrable (fun u => √(p u*q u)) σ :=
    ((pc.mul qc).sqrt).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have a0 : 0 < a := by
    apply (integral_pos_iff_support_of_nonneg (fun u => Real.sqrt_nonneg (p u*q u)) ai).mpr
    have pp (u) : 0 < p u*q u :=
      mul_pos (div_pos (Real.exp_pos _) (staple_partition_pos s))
        (div_pos (Real.exp_pos _) (staple_partition_pos t))
    rw [show Function.support (fun u => √(p u*q u)) = Set.univ from
      Set.eq_univ_of_forall fun u => (Real.sqrt_pos.mpr (pp u)).ne']
    exact ENNReal.toReal_pos_iff.mp Bridge.σ_univ_pos |>.1.bot_lt
  have lower := common_mass_of_affinity p q a0 p0 q0 pi qi ai
    (normalized_staple_mass s) (normalized_staple_mass t) (by rw [mul_one])
  simp only [mul_one] at lower
  exact (div_le_div_of_nonneg_right (staple_affinity_sq_lower s t) (by norm_num)).trans lower

/-- The midpoint loss is quadratic in the difference of the two unit
centers. Its coefficient is the smaller staple strength. -/
theorem staple_midpoint_deficit_le_chord (r s : ℝ) (r0 : 0 ≤ r) (s0 : 0 ≤ s)
    (u v : ℍ[ℝ]) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    r+s-‖r • u+s • v‖ ≤ min r s * ‖u-v‖^2 := by
  have eu : ‖r • u‖ = r := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg r0,hu,mul_one]
  have ev : ‖s • v‖ = s := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg s0,hv,mul_one]
  let b := ‖r • u+s • v‖
  have b0 : 0 ≤ b := norm_nonneg _
  have bnd : b ≤ r+s := by
    dsimp [b]
    exact (norm_add_le _ _).trans_eq (by rw [eu,ev])
  have identity : (r+s-b)*(r+s+b) = r*s*‖u-v‖^2 := by
    have e : b^2 = r^2+s^2+2*(r*s)*inner ℝ u v := by
      dsimp [b]
      rw [norm_add_sq_real,eu,ev,real_inner_smul_left,real_inner_smul_right]
      ring
    rw [norm_sub_sq_real,hu,hv]
    linear_combination -e
  by_cases zero : r+s = 0
  · have br : r = 0 := by linarith
    have bs : s = 0 := by linarith
    simp [br,bs]
  · have pos : 0 < r+s+b := add_pos_of_pos_of_nonneg
      (lt_of_le_of_ne (add_nonneg r0 s0) (fun h => zero h.symm)) b0
    apply (le_of_mul_le_mul_right _ pos)
    rw [identity]
    rcases le_total r s with h|h
    · rw [min_eq_left h]
      have e : r*s ≤ r*(r+s+b) :=
        mul_le_mul_of_nonneg_left (by linarith only [r0,b0]) r0
      have e' := mul_le_mul_of_nonneg_right e (sq_nonneg ‖u-v‖)
      nlinarith only [e']
    · rw [min_eq_right h]
      have e : s*r ≤ s*(r+s+b) :=
        mul_le_mul_of_nonneg_left (by linarith only [s0,b0]) s0
      have e' := mul_le_mul_of_nonneg_right e (sq_nonneg ‖u-v‖)
      nlinarith only [e']


variable {a : Axis} {n : Side}

/-- The native history weight after substituting the one free link
expressed in its endpoint frames. -/
def middleLinkFrameWeight {N : ℕ} (β : ℝ) (p : Leaf SUtwo a n)
    (q : Fin N → Leaf SUtwo a n) (j : Fin N) (e : Tile a n)
    (A B : SUtwo.El) (u : SUtwo.El) : ℝ :=
  wilsonHistoryDensity (temporalRow β) p
    (Function.update q j (Function.update (q j) e (A⁻¹*u*B)))

/-- The actual density of an interior link of a Wilson history in
the coordinate \(u\mapsto A u B^{-1}\), relative to Haar. -/
def middleLinkFrameDensity {N : ℕ} (β : ℝ) (p : Leaf SUtwo a n)
    (q : Fin N → Leaf SUtwo a n) (j : Fin N) (e : Tile a n)
    (A B : SUtwo.El) (u : SUtwo.El) : ℝ :=
  let d := middleLinkFrameWeight β p q j e A B
  d u / ∫ z,d z ∂SUtwo.probHaar

/-- The score vector of the actual Wilson staple in the two fixed
endpoint frames. It includes the physical inverse coupling. -/
def middleLinkTransportedStaple (β : ℝ) (W : Config SUtwo n)
    (l : Edge (Site n)) (A B : SUtwo.El) : ℍ[ℝ] :=
  β • ((Orient.lift A : ℍ[ℝ]) * star (Orient.sq W l) * star (Orient.lift B : ℍ[ℝ]))

private theorem transported_staple_inner (A B : SUtwo.El) (x : S3) (s : ℍ[ℝ]) :
    inner ℝ (Orient.lift (A⁻¹*Bridge.Φ x*B) : ℍ[ℝ]) s =
      inner ℝ (x : ℍ[ℝ]) ((Orient.lift A : ℍ[ℝ])*s*star (Orient.lift B : ℍ[ℝ])) := by
  let L := (Orient.lift A : ℍ[ℝ])
  let R := star (Orient.lift B : ℍ[ℝ])
  let I := (Sphere.mulLeftIso L (Orient.lift_norm A)).trans
    (Sphere.mulRightIso R (by rw [_root_.norm_star,Orient.lift_norm]))
  have h := I.inner_map_map (Orient.lift (A⁻¹*Bridge.Φ x*B) : ℍ[ℝ]) s
  change inner ℝ (L * (Orient.lift (A⁻¹*Bridge.Φ x*B) : ℍ[ℝ]) * R) (L*s*R) = _ at h
  have eq : L * (Orient.lift (A⁻¹*Bridge.Φ x*B) : ℍ[ℝ]) * R = x := by
    unfold L R
    rw [← Orient.lift_inv,← Orient.lift_mul,← Orient.lift_mul]
    rw [show A*(A⁻¹*Bridge.Φ x*B)*B⁻¹ = Bridge.Φ x by group,Orient.lift_Φ]
  rw [eq] at h
  exact h.symm

set_option maxHeartbeats 1100000 in
/-- Coordinate identification of the native Wilson history heat bath
with the sphere staple law. No approximation to a Gaussian is used. -/
theorem wilson_middle_link_frame_density_eq {N : ℕ} (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (p : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n) (j : Fin N)
    (room : j.val+1 < N) (e : Tile a n) (A B : SUtwo.El) (x : S3) :
    let X := Fin.cons (α := fun _ => Leaf SUtwo a n) p q j.castSucc
    let Z := q (nextHistoryRow j room)
    let W := wilsonMiddleWindow X (q j) Z
    let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
    middleLinkFrameDensity β p q j e A B (Bridge.Φ x) =
      (σ Set.univ).toReal * normalizedStaple (middleLinkTransportedStaple β W l A B) x := by
  intro X Z W l
  let d := fun z => wilsonHistoryDensity (temporalRow β) p
    (Function.update q j (Function.update (q j) e (A⁻¹*z*B)))
  let K := wilsonHistoryDensity (temporalRow β) p q / bare β W
  let s := middleLinkTransportedStaple β W l A B
  let B₀ := K*Real.exp (-β*(Orient.Eout W l+(Orient.through l).card))
  have wpos : 0 < bare β W := Real.exp_pos _
  have D0 : 0 < wilsonHistoryDensity (temporalRow β) p q := by
    unfold wilsonHistoryDensity
    apply Finset.prod_pos
    intro i _
    rw [temporal_row_ground_density]
    unfold rowDensity
    have kk := temporal_kernel_bounds (a := a) (n := n) hβ
    have G := temporal_kernel_ground (a := a) (n := n) hβ
    exact div_pos (mul_pos (kk.pos.trans_le (kk.low _ _)) (G.weight.pos _)) (kk.op_pos G.weight _)
  have b0 : 0 < B₀ := mul_pos (div_pos D0 wpos) (Real.exp_pos _)
  have density (z : S3) : d (Bridge.Φ z) = B₀*Real.exp (inner ℝ (z : ℍ[ℝ]) s) := by
    let u := A⁻¹*Bridge.Φ z*B
    have h := wilson_middle_link_gibbs_ratio hn hβ p q j room e u
    change d (Bridge.Φ z)*bare β W = wilsonHistoryDensity (temporalRow β) p q *
      bare β (Function.update W l u) at h
    have eq : d (Bridge.Φ z) = K*bare β (Function.update W l u) := by
      apply mul_right_cancel₀ wpos.ne'
      rw [h]
      unfold K
      field_simp [wpos.ne']
    rw [eq,Orient.bare_update (show 2 ≤ n.val by omega)]
    have prod := Orient.pairing_Φ (Orient.lift u) (Orient.sq W l)
      (Orient.stapleSum W l) (Orient.stapleSum_q W l)
    rw [Orient.Φ_lift,Bridge.repDim_two] at prod
    rw [Bridge.repDim_two,prod,show (u : SUtwo.El) = A⁻¹*Bridge.Φ z*B from rfl,transported_staple_inner]
    unfold B₀ s middleLinkTransportedStaple
    rw [real_inner_smul_right,mul_assoc]
    ring
  have norm : (∫ u,d u ∂SUtwo.probHaar) = (σ Set.univ).toReal⁻¹ * (B₀*staplePartition s) := by
    rw [Bridge.haar_integral]
    simp_rw [density,integral_const_mul]
    rfl
  change d (Bridge.Φ x)/(∫ u,d u ∂SUtwo.probHaar) = (σ Set.univ).toReal*normalizedStaple s x
  rw [density,norm]
  unfold normalizedStaple
  field_simp [Bridge.σ_univ_pos.ne',b0.ne',(staple_partition_pos s).ne']

/-- The actual one-link exterior laws, read in their respective
forest endpoint frames, have a common-mass fraction given by the
midpoint and radial estimate. The histories and their earlier
survival weights enter only through their frozen exterior data. -/
private theorem wilson_middle_link_common_mass_eq
    {N : ℕ} (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (p p' : Leaf SUtwo a n) (q q' : Fin N → Leaf SUtwo a n) (j : Fin N)
    (room : j.val+1 < N) (e : Tile a n) (A B C D : SUtwo.El) :
    let X := Fin.cons (α := fun _ => Leaf SUtwo a n) p q j.castSucc
    let Z := q (nextHistoryRow j room)
    let X' := Fin.cons (α := fun _ => Leaf SUtwo a n) p' q' j.castSucc
    let Z' := q' (nextHistoryRow j room)
    let W := wilsonMiddleWindow X (q j) Z
    let V := wilsonMiddleWindow X' (q' j) Z'
    let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
    let s := middleLinkTransportedStaple β W l A B
    let t := middleLinkTransportedStaple β V l C D
    (∫ u, min (middleLinkFrameDensity β p q j e A B u)
      (middleLinkFrameDensity β p' q' j e C D u) ∂SUtwo.probHaar) =
      ∫ u, min (normalizedStaple s u) (normalizedStaple t u) ∂σ := by
  intro X Z X' Z' W V l s t
  rw [Bridge.haar_integral]
  have eq (u : S3) :
      min (middleLinkFrameDensity β p q j e A B (Bridge.Φ u))
        (middleLinkFrameDensity β p' q' j e C D (Bridge.Φ u)) =
      (σ Set.univ).toReal*min (normalizedStaple s u) (normalizedStaple t u) := by
    rw [wilson_middle_link_frame_density_eq hn hβ p q j room e A B u,
      wilson_middle_link_frame_density_eq hn hβ p' q' j room e C D u]
    exact (mul_min_of_nonneg _ _ Bridge.σ_univ_pos.le).symm
  simp_rw [eq,integral_const_mul,← mul_assoc,inv_mul_cancel₀ Bridge.σ_univ_pos.ne',one_mul]


theorem wilson_middle_link_frame_overlap
    {N : ℕ} (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (p p' : Leaf SUtwo a n) (q q' : Fin N → Leaf SUtwo a n) (j : Fin N)
    (room : j.val+1 < N) (e : Tile a n) (A B C D : SUtwo.El) :
    let X := Fin.cons (α := fun _ => Leaf SUtwo a n) p q j.castSucc
    let Z := q (nextHistoryRow j room)
    let X' := Fin.cons (α := fun _ => Leaf SUtwo a n) p' q' j.castSucc
    let Z' := q' (nextHistoryRow j room)
    let W := wilsonMiddleWindow X (q j) Z
    let V := wilsonMiddleWindow X' (q' j) Z'
    let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
    let s := middleLinkTransportedStaple β W l A B
    let t := middleLinkTransportedStaple β V l C D
    Real.exp (-(‖s‖+‖t‖-‖s+t‖)) *
      (Radial.A (max ‖s‖ ‖t‖) / Radial.A (min ‖s‖ ‖t‖))/2 ≤
      ∫ u, min (middleLinkFrameDensity β p q j e A B u)
        (middleLinkFrameDensity β p' q' j e C D u) ∂SUtwo.probHaar := by
  intro X Z X' Z' W V l s t
  rw [wilson_middle_link_common_mass_eq hn hβ p p' q q' j room e A B C D]
  exact wilson_staple_overlap_from_midpoint s t

private theorem radial_partition_shift_lower (r d : ℝ) (d0 : 0 ≤ d) :
    Real.exp (-2*d)*Radial.A r ≤ Radial.A (r+d) := by
  unfold Radial.A
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 2)
    ((continuous_const.mul (Radial.rad_cont r)).intervalIntegrable _ _)
    ((Radial.rad_cont (r+d)).intervalIntegrable _ _)
  intro x hx
  change Real.exp (-2*d)*(Real.exp (-(r*x))*√(x*(2-x))) ≤
    Real.exp (-((r+d)*x))*√(x*(2-x))
  rw [← mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg d0 (sub_nonneg.mpr hx.2)]))
    (Real.sqrt_nonneg _)

private theorem radial_partition_double_lower (r : ℝ) (r0 : 0 ≤ r) :
    Real.exp (-2)*Radial.A r / max 1 Radial.K ≤ Radial.A (2*r) := by
  have kp : 0 < max 1 Radial.K := zero_lt_one.trans_le (le_max_left _ _)
  by_cases h : 1 ≤ 2*r
  · have m := Radial.moment_bound h
    have eq : (∫ v in (0:ℝ)..2,
        Real.exp (2*r*v/2)*Radial.rad (2*r) v) = Radial.A r := by
      unfold Radial.A
      congr 1
      funext v
      unfold Radial.rad
      rw [← mul_assoc,← Real.exp_add]
      congr 2
      ring
    rw [eq] at m
    have a := (div_le_iff₀ (radial_partition_pos _)).mp m
    apply (div_le_iff₀ kp).mpr
    calc
      _ ≤ Radial.A r := (mul_le_mul_of_nonneg_right
        (Real.exp_le_one_iff.mpr (by norm_num)) (radial_partition_pos _).le).trans_eq (one_mul _)
      _ ≤ _ := a.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (radial_partition_pos _).le)
        |>.trans_eq (mul_comm _ _)
  · have hr : r ≤ 1 := by linarith
    have lo := radial_partition_shift_lower r r r0
    rw [← two_mul] at lo
    have left := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
      (radial_partition_pos r).le : Real.exp (-2)*Radial.A r ≤ Real.exp (-2*r)*Radial.A r)
    exact ((div_le_self (mul_nonneg (Real.exp_pos _).le (radial_partition_pos _).le)
      (le_max_left _ _)).trans left).trans lo

private theorem staple_strengths_close (s t : ℍ[ℝ]) {C : ℝ} (C0 : 0 ≤ C)
    (slow : ‖s-t‖^2 ≤ C*(1+‖s‖+‖t‖)) :
    max ‖s‖ ‖t‖ ≤ 2*min ‖s‖ ‖t‖+2*C+1 := by
  let r := ‖s‖
  let q := ‖t‖
  let low := min r q
  let high := max r q
  have r0 : 0 ≤ r := norm_nonneg _
  have q0 : 0 ≤ q := norm_nonneg _
  have chord : ‖r-q‖ ≤ ‖s-t‖ := abs_norm_sub_norm_le s t
  have h := pow_le_pow_left₀ (norm_nonneg _) chord 2
  have b : |r-q| ≤ (1+r+q)/4+C := by
    have ss : |r-q| ^ 2 ≤ C*(1+r+q) :=
      (by simpa only [Real.norm_eq_abs] using h.trans slow)
    have c := sq_nonneg (|r-q| - (1+r+q)/2)
    have pos : 0 < 1+r+q := by linarith
    apply le_of_mul_le_mul_right _ pos
    nlinarith only [c,ss]
  change high ≤ 2*low+2*C+1
  rcases le_total r q with ord|ord
  · unfold high low
    rw [max_eq_right ord,min_eq_left ord]
    rw [abs_of_nonpos (sub_nonpos.mpr ord)] at b
    linarith only [b,C0,r0]
  · unfold high low
    rw [max_eq_left ord,min_eq_right ord]
    rw [abs_of_nonneg (sub_nonneg.mpr ord)] at b
    linarith only [b,C0,q0]

/-- One constant controls the actual Gibbs overlap when the squared
transported staple contrast is bounded by that constant times one
plus the two strengths. This includes weak and zero staples and
requires no uniform lower bound on either individual strength. -/
theorem wilson_staple_overlap_from_thermal_contrast (s t : ℍ[ℝ]) {C : ℝ}
    (C0 : 0 ≤ C) (slow : ‖s-t‖^2 ≤ C*(1+‖s‖+‖t‖)) :
    Real.exp (-(6*C+5))/(2*max 1 Radial.K) ≤
      ∫ u, min (normalizedStaple s u) (normalizedStaple t u) ∂σ := by
  let r := ‖s‖
  let q := ‖t‖
  let low := min r q
  let high := max r q
  have r0 : 0 ≤ r := norm_nonneg _
  have q0 : 0 ≤ q := norm_nonneg _
  have low0 : 0 ≤ low := le_min r0 q0
  have hi : high ≤ 2*low+2*C+1 := staple_strengths_close s t C0 slow
  have deficit : r+q-‖s+t‖ ≤ 1+2*C := by
    let d := r+q-‖s+t‖
    have d0 : 0 ≤ d := sub_nonneg.mpr (norm_add_le s t)
    have id : d*(r+q+‖s+t‖) ≤ ‖s-t‖^2 := by
      unfold d
      rw [norm_sub_sq_real]
      have h := norm_add_sq_real s t
      change ‖s+t‖^2 = r^2+2*inner ℝ s t+q^2 at h
      nlinarith only [h,sq_nonneg (r-q)]
    by_cases big : 1 ≤ r+q
    · have mul := (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (norm_nonneg (s+t))) d0).trans id
      have eq : d ≤ 2*C := by
        apply le_of_mul_le_mul_right _ (by linarith only [big] : 0 < r+q)
        have h := mul_le_mul_of_nonneg_left (show 1+r+q ≤ 2*(r+q) by linarith only [big]) C0
        nlinarith only [mul,slow,h]
      linarith only [eq]
    · dsimp [d] at *
      linarith only [C0,norm_nonneg (s+t),lt_of_not_ge big]
  have rad : Real.exp (-(4*C+4))/max 1 Radial.K ≤ Radial.A high / Radial.A low := by
    apply (le_div_iff₀ (radial_partition_pos low)).mpr
    have ratio := radial_partition_double_lower low low0
    have shift := radial_partition_shift_lower (2*low) (2*C+1) (by positivity)
    have mult := mul_le_mul_of_nonneg_left ratio (Real.exp_pos (-(2*(2*C+1)))).le
    have shift' : Real.exp (-(2*(2*C+1)))*Radial.A (2*low) ≤ Radial.A (2*low+(2*C+1)) := by
      simpa only [neg_mul] using shift
    have order : high ≤ 2*low+(2*C+1) := by linarith only [hi]
    calc
      _ = Real.exp (-(2*(2*C+1)))*(Real.exp (-2)*Radial.A low / max 1 Radial.K) := by
        rw [show -(4*C+4) = -(2*(2*C+1)) + -2 by ring,Real.exp_add]
        ring
      _ ≤ _ := mult.trans (shift'.trans (radial_partition_antitone order))
  have pay := wilson_staple_overlap_from_midpoint s t
  refine le_trans ?_ pay
  have exp := Real.exp_le_exp.mpr (neg_le_neg deficit)
  have prod := mul_le_mul exp rad (div_nonneg (Real.exp_pos _).le
    (zero_le_one.trans (le_max_left _ _))) (Real.exp_pos _).le
  calc
    _ = (Real.exp (-(1+2*C))*(Real.exp (-(4*C+4))/max 1 Radial.K))/2 := by
      rw [← mul_div_assoc,← Real.exp_add]
      ring_nf
    _ ≤ _ := div_le_div_of_nonneg_right prod (by norm_num)


/-- The sum of the discrepancies of the actual open three-link
staples, each expressed in the two prescribed endpoint frames. -/
def incidentStapleChordSum (W V : Config SUtwo n) (l : Edge (Site n))
    (A B C D : SUtwo.El) : ℝ :=
  ∑ p ∈ Orient.through l,
    ‖(Orient.lift A : ℍ[ℝ])*star (Orient.squat W p (Orient.pos l p))*star (Orient.lift B : ℍ[ℝ]) -
      (Orient.lift C : ℍ[ℝ])*star (Orient.squat V p (Orient.pos l p))*star (Orient.lift D : ℍ[ℝ])‖

theorem middleLinkTransportedStaple_sub_le_incident_chords {β : ℝ} (hβ : 0 ≤ β)
    (W V : Config SUtwo n) (l : Edge (Site n)) (A B C D : SUtwo.El) :
    ‖middleLinkTransportedStaple β W l A B - middleLinkTransportedStaple β V l C D‖ ≤
      β * incidentStapleChordSum W V l A B C D := by
  unfold middleLinkTransportedStaple
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hβ]
  apply mul_le_mul_of_nonneg_left _ hβ
  unfold Orient.sq incidentStapleChordSum
  simp_rw [star_sum,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  exact norm_sum_le _ _

/-- The buffered one-link payment uses the squared transported
incident-path discrepancy at its thermal scale. The formula charges
weak staples by their true strength and remains valid at zero. -/
theorem wilson_middle_link_frame_overlap_from_incident_chords
    {N : ℕ} (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (p p' : Leaf SUtwo a n) (q q' : Fin N → Leaf SUtwo a n) (j : Fin N)
    (room : j.val+1 < N) (e : Tile a n) (A B C D : SUtwo.El) :
    let X := Fin.cons (α := fun _ => Leaf SUtwo a n) p q j.castSucc
    let Z := q (nextHistoryRow j room)
    let X' := Fin.cons (α := fun _ => Leaf SUtwo a n) p' q' j.castSucc
    let Z' := q' (nextHistoryRow j room)
    let W := wilsonMiddleWindow X (q j) Z
    let V := wilsonMiddleWindow X' (q' j) Z'
    let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
    let s := middleLinkTransportedStaple β W l A B
    let t := middleLinkTransportedStaple β V l C D
    let price := (β*incidentStapleChordSum W V l A B C D)^2/(1+‖s‖+‖t‖)
    Real.exp (-(6*price+5))/(2*max 1 Radial.K) ≤
      ∫ u, min (middleLinkFrameDensity β p q j e A B u)
        (middleLinkFrameDensity β p' q' j e C D u) ∂SUtwo.probHaar := by
  intro X Z X' Z' W V l s t price
  have norm := middleLinkTransportedStaple_sub_le_incident_chords hβ W V l A B C D
  have slow : ‖s-t‖^2 ≤ price*(1+‖s‖+‖t‖) := by
    have pos : 0 < 1+‖s‖+‖t‖ := by positivity
    unfold price
    rw [div_mul_cancel₀ _ pos.ne']
    exact pow_le_pow_left₀ (norm_nonneg _) norm 2
  have price0 : 0 ≤ price := by unfold price; positivity
  have amount := wilson_staple_overlap_from_thermal_contrast s t price0 slow
  rw [wilson_middle_link_common_mass_eq hn hβ p p' q q' j room e A B C D]
  exact amount

/-- The sharp affinity-to-overlap inequality. It retains near-total
common mass when the two conditional scores approach each other. -/
private theorem staple_overlap_ge_one_sub_sqrt (s t : ℍ[ℝ]) :
    1-√(1-(∫ u, √(normalizedStaple s u*normalizedStaple t u) ∂σ)^2) ≤
      ∫ u,min (normalizedStaple s u) (normalizedStaple t u) ∂σ := by
  let p := normalizedStaple s
  let q := normalizedStaple t
  let a := ∫ u, √(p u*q u) ∂σ
  let E := fun u => |√(p u)-√(q u)|
  let F := fun u => √(p u)+√(q u)
  have p0 (u) : 0 ≤ p u := div_nonneg (Real.exp_pos _).le (staple_partition_pos s).le
  have q0 (u) : 0 ≤ q u := div_nonneg (Real.exp_pos _).le (staple_partition_pos t).le
  have pc := continuous_normalized_staple s
  have qc := continuous_normalized_staple t
  have ec : Continuous E := (pc.sqrt.sub qc.sqrt).abs
  have fc : Continuous F := pc.sqrt.add qc.sqrt
  have pi : Integrable p σ := pc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have qi : Integrable q σ := qc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ai : Integrable (fun u => √(p u*q u)) σ :=
    ((pc.mul qc).sqrt).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have squareE (u) : E u^2 = p u+q u-2*√(p u*q u) := by
    dsimp [E]
    rw [sq_abs,Real.sqrt_mul (p0 u)]
    nlinarith only [Real.sq_sqrt (p0 u),Real.sq_sqrt (q0 u)]
  have squareF (u) : F u^2 = p u+q u+2*√(p u*q u) := by
    dsimp [F]
    rw [Real.sqrt_mul (p0 u)]
    nlinarith only [Real.sq_sqrt (p0 u),Real.sq_sqrt (q0 u)]
  have e : (∫ u, E u^2 ∂σ) = 2-2*a := by
    simp_rw [squareE]
    rw [integral_sub (f := fun u => p u+q u) (g := fun u => 2*√(p u*q u))
      (pi.add qi) (ai.const_mul 2),integral_add pi qi,integral_const_mul,
      normalized_staple_mass s,normalized_staple_mass t]
    norm_num [a]
  have f : (∫ u, F u^2 ∂σ) = 2+2*a := by
    simp_rw [squareF]
    rw [integral_add (f := fun u => p u+q u) (g := fun u => 2*√(p u*q u))
      (pi.add qi) (ai.const_mul 2),integral_add pi qi,integral_const_mul,
      normalized_staple_mass s,normalized_staple_mass t]
    norm_num [a]
  have ef (u) : E u*F u = p u+q u-2*min (p u) (q u) := by
    have h : (√(p u)-√(q u))*(√(p u)+√(q u)) = p u-q u := by
      nlinarith only [Real.sq_sqrt (p0 u),Real.sq_sqrt (q0 u)]
    unfold E F
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      ← abs_mul,h]
    rcases le_total (p u) (q u) with order|order
    · rw [abs_of_nonpos (sub_nonpos.mpr order),min_eq_left order]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr order),min_eq_right order]
      ring
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := σ) Real.HolderConjugate.two_two
    (Eventually.of_forall fun u => abs_nonneg _) (Eventually.of_forall fun u =>
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (ec.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hh : (∫ u, E u*F u ∂σ) ≤ √(∫ u,E u^2 ∂σ) * √(∫ u,F u^2 ∂σ) := by
    simpa only [E,F,Real.rpow_two,Real.sqrt_eq_rpow] using h
  rw [e,f] at hh
  have e0 : 0 ≤ 2-2*a := e ▸ integral_nonneg (fun u => sq_nonneg (E u))
  rw [← Real.sqrt_mul e0,show (2-2*a)*(2+2*a) = 4*(1-a^2) by ring,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num] at hh
  simp_rw [ef] at hh
  rw [integral_sub (f := fun u => p u+q u) (g := fun u => 2*min (p u) (q u))
    (pi.add qi) ((pi.inf qi).const_mul _),integral_add pi qi,integral_const_mul,
    normalized_staple_mass s,normalized_staple_mass t] at hh
  change 1-√(1-a^2) ≤ _
  linarith only [hh]

/-- A near-match bound with no fixed loss at identical scores. Both
the angular loss and the ratio of radial partition factors are exact
inputs to the bound. -/
theorem wilson_staple_overlap_near_match (s t : ℍ[ℝ]) :
    1-√(1-Real.exp (-(‖s‖+‖t‖-‖s+t‖)) *
      (Radial.A (max ‖s‖ ‖t‖) / Radial.A (min ‖s‖ ‖t‖))) ≤
        ∫ u, min (normalizedStaple s u) (normalizedStaple t u) ∂σ := by
  refine (sub_le_sub_left (Real.sqrt_le_sqrt (sub_le_sub_left
    (staple_affinity_sq_lower s t) 1)) 1).trans (staple_overlap_ge_one_sub_sqrt s t)


private theorem radial_mean_uniform_scaled (r : ℝ) (_r0 : 0 ≤ r) :
    (1+r)*(∫ v in (0:ℝ)..2, v*Radial.rad r v) ≤
      4*max 1 Radial.K*Radial.A r := by
  let M := ∫ v in (0:ℝ)..2, v*Radial.rad r v
  let A := Radial.A r
  have mi : IntervalIntegrable (fun v => v*Radial.rad r v) volume 0 2 :=
    (continuous_id.mul (Radial.rad_cont r)).intervalIntegrable _ _
  have M0 : 0 ≤ M := by
    apply intervalIntegral.integral_nonneg (by norm_num : (0:ℝ) ≤ 2)
    intro v hv
    exact mul_nonneg hv.1 (Radial.rad_nonneg r v)
  have A0 : 0 ≤ A := (radial_partition_pos _).le
  by_cases strong : 1 ≤ r
  · have h := Radial.mean_bound strong
    simp_rw [mul_assoc,intervalIntegral.integral_const_mul] at h
    have h' := (div_le_iff₀ (radial_partition_pos r)).mp h
    change r*M ≤ (2*Radial.K)*A at h'
    change (1+r)*M ≤ _
    have rr := mul_le_mul_of_nonneg_right (show 1+r ≤ 2*r by linarith only [strong]) M0
    have KK := mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) Radial.K) A0
    linarith only [rr,h',KK]
  · have h := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 2) mi
      ((Radial.rad_cont r).const_mul 2 |>.intervalIntegrable 0 2) (fun v hv =>
        mul_le_mul_of_nonneg_right hv.2 (Radial.rad_nonneg r v))
    rw [intervalIntegral.integral_const_mul] at h
    change M ≤ 2*A at h
    change (1+r)*M ≤ _
    have rr := mul_le_mul_of_nonneg_right (show 1+r ≤ 2 by linarith only [lt_of_not_ge strong]) M0
    have KK := mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) Radial.K) A0
    linarith only [rr,h,KK]

/-- Changing the concentration has a cost in relative strength,
uniform from zero strength through the thermal regime. -/
theorem radial_partition_relative_shift (r s : ℝ) (r0 : 0 ≤ r) (le : r ≤ s) :
    Real.exp (-(4*max 1 Radial.K*(s-r)/(1+r))) * Radial.A r ≤ Radial.A s := by
  let K := 4*max 1 Radial.K/(1+r)
  let d := s-r
  let A := Radial.A r
  let M := ∫ v in (0:ℝ)..2, v*Radial.rad r v
  have h := radial_mean_uniform_scaled r r0
  have den : 0 < 1+r := by positivity
  have avg : M ≤ K*A := by
    unfold K
    rw [div_mul_eq_mul_div, le_div_iff₀ den]
    linarith only [h]
  have d0 : 0 ≤ d := sub_nonneg.mpr le
  let c := Real.exp (-d*K)
  have pt (v : ℝ) (_ : v ∈ Set.Icc (0:ℝ) 2) :
      c * ((1+d*K)*Radial.rad r v - d*(v*Radial.rad r v)) ≤ Radial.rad s v := by
    have e := Real.add_one_le_exp (d*(K-v))
    have b := mul_le_mul_of_nonneg_right e (mul_nonneg (Real.exp_pos (-d*K)).le
      (Radial.rad_nonneg r v))
    have exp : Real.exp (d*(K-v)) * c * Radial.rad r v = Radial.rad s v := by
      unfold c Radial.rad d
      rw [← mul_assoc,← Real.exp_add,← Real.exp_add]
      congr 2
      ring
    calc
      _ = (d*(K-v)+1)*(c*Radial.rad r v) := by ring
      _ ≤ Real.exp (d*(K-v))*(c*Radial.rad r v) := b
      _ = _ := by rw [← mul_assoc,exp]
  have ai := (Radial.rad_cont r).intervalIntegrable (μ := volume) 0 2
  have mi : IntervalIntegrable (fun v => v*Radial.rad r v) volume 0 2 :=
    (continuous_id.mul (Radial.rad_cont r)).intervalIntegrable (μ := volume) 0 2
  have integ := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 2)
    (((ai.const_mul (1+d*K)).sub (mi.const_mul d)).const_mul c)
    ((Radial.rad_cont s).intervalIntegrable (μ := volume) 0 2) pt
  change (∫ v in (0:ℝ)..2, c*((1+d*K)*Radial.rad r v-d*(v*Radial.rad r v))) ≤ Radial.A s at integ
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (f := fun v => (1+d*K)*Radial.rad r v)
    (g := fun v => d*(v*Radial.rad r v)) (ai.const_mul _) (mi.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at integ
  change c*((1+d*K)*A-d*M) ≤ Radial.A s at integ
  have hc : 0 ≤ c := (Real.exp_pos _).le
  have e := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left avg d0) hc
  have last : c*A ≤ Radial.A s := by nlinarith only [integ,e]
  change Real.exp (-(4*max 1 Radial.K*(s-r)/(1+r)))*A ≤ _
  have ce : Real.exp (-(4*max 1 Radial.K*(s-r)/(1+r))) = c := by
    unfold c K d
    congr 1
    ring
  rwa [ce]

/-- Native single-link overlap tends to one with the midpoint
angular deficit and relative strength imbalance. In particular the
estimate has unity payment for identical staples, at any strength. -/
theorem wilson_staple_overlap_from_angle_and_relative_strength (s t : ℍ[ℝ]) :
    let d := ‖s‖+‖t‖-‖s+t‖
    let h := 4*max 1 Radial.K*(max ‖s‖ ‖t‖-min ‖s‖ ‖t‖)/(1+min ‖s‖ ‖t‖)
    1-√(1-Real.exp (-(d+h))) ≤ ∫ u,min (normalizedStaple s u) (normalizedStaple t u) ∂σ := by
  intro d h
  have r :=
    radial_partition_relative_shift (min ‖s‖ ‖t‖) (max ‖s‖ ‖t‖)
      (le_min (norm_nonneg _) (norm_nonneg _)) (min_le_max ..)
  have e : Real.exp (-h) ≤ Radial.A (max ‖s‖ ‖t‖) / Radial.A (min ‖s‖ ‖t‖) :=
    (le_div_iff₀ (radial_partition_pos _)).mpr r
  have lower : Real.exp (-(d+h)) ≤ Real.exp (-d) *
      (Radial.A (max ‖s‖ ‖t‖)/Radial.A (min ‖s‖ ‖t‖)) := by
    rw [neg_add,Real.exp_add]
    exact mul_le_mul_of_nonneg_left e (Real.exp_pos _).le
  exact (sub_le_sub_left (Real.sqrt_le_sqrt (sub_le_sub_left lower 1)) 1).trans
    (wilson_staple_overlap_near_match s t)


private theorem staple_integrable {f : S3 → ℝ} (hf : Continuous f) : Integrable f σ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem staple_affinity_ge_of_centered_cosh (m d c : ℍ[ℝ]) (B : ℝ) (Bpos : 0 < B)
    (pay : (∫ u : S3, normalizedStaple m u *
      Real.cosh (inner ℝ ((u : ℍ[ℝ])-c) d) ∂σ) ≤ B) :
    B⁻¹ ≤ ∫ u, √(normalizedStaple (m+d) u*normalizedStaple (m-d) u) ∂σ := by
  let f := normalizedStaple m
  let X := fun u : S3 => inner ℝ ((u : ℍ[ℝ])-c) d
  let a := fun u => f u * Real.exp (X u)
  let b := fun u => f u * Real.exp (-X u)
  have fc := continuous_normalized_staple m
  have Xc : Continuous X := (continuous_subtype_val.sub continuous_const).inner continuous_const
  have ai : Integrable a σ := staple_integrable (fc.mul (Real.continuous_exp.comp Xc))
  have bi : Integrable b σ := staple_integrable (fc.mul (Real.continuous_exp.comp Xc.neg))
  let S := staplePartition (m+d)
  let T := staplePartition (m-d)
  let M := staplePartition m
  have S0 : 0 < S := staple_partition_pos _
  have T0 : 0 < T := staple_partition_pos _
  have M0 : 0 < M := staple_partition_pos _
  let k := inner ℝ c d
  have aeq (u : S3) : a u = (Real.exp (-k)/M)*Real.exp (inner ℝ (u : ℍ[ℝ]) (m+d)) := by
    unfold a f normalizedStaple X k M
    rw [inner_add_right,inner_sub_left,Real.exp_sub,Real.exp_add,Real.exp_neg]
    ring
  have beq (u : S3) : b u = (Real.exp k/M)*Real.exp (inner ℝ (u : ℍ[ℝ]) (m-d)) := by
    unfold b f normalizedStaple X k M
    rw [inner_sub_right,inner_sub_left,neg_sub,Real.exp_sub,Real.exp_sub]
    ring
  have an : ∫ u,a u ∂σ = (Real.exp (-k)/M)*S := by simp_rw [aeq,integral_const_mul]; rfl
  have bn : ∫ u,b u ∂σ = (Real.exp k/M)*T := by simp_rw [beq,integral_const_mul]; rfl
  have cosh_eq (u : S3) : f u * Real.cosh (X u) = (a u+b u)/2 := by
    unfold a b
    rw [Real.cosh_eq]
    ring
  change (∫ u, f u * Real.cosh (X u) ∂σ) ≤ B at pay
  simp_rw [cosh_eq] at pay
  rw [integral_div,integral_add ai bi,an,bn] at pay
  have prodEq : ((Real.exp (-k)/M)*S)*((Real.exp k/M)*T) = (S*T)/M^2 := by
    rw [show ((Real.exp (-k)/M)*S)*((Real.exp k/M)*T) =
      (Real.exp (-k)*Real.exp k)*(S*T)/M^2 by ring, ← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
  have prodLe : (S*T)/M^2 ≤ B^2 := by
    let u := (Real.exp (-k)/M)*S
    let v := (Real.exp k/M)*T
    have u0 : 0 ≤ u := by dsimp [u]; positivity
    have v0 : 0 ≤ v := by dsimp [v]; positivity
    have Q : ((u+v)/2)^2 ≤ B^2 := pow_le_pow_left₀ (by positivity) pay 2
    rw [← prodEq]
    change u*v ≤ _
    nlinarith only [sq_nonneg (u-v),Q]
  have root : √S*√T ≤ B*M := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt S0.le,Real.sq_sqrt T0.le]
    exact (div_le_iff₀ (sq_pos_of_pos M0)).mp prodLe
  have aff (u : S3) :
      √(normalizedStaple (m+d) u*normalizedStaple (m-d) u) =
        Real.exp (inner ℝ (u : ℍ[ℝ]) m)/(√S*√T) := by
    change √((Real.exp (inner ℝ (u : ℍ[ℝ]) (m+d))/S) *
      (Real.exp (inner ℝ (u : ℍ[ℝ]) (m-d))/T)) = _
    rw [Real.sqrt_mul (div_nonneg (Real.exp_pos _).le S0.le)]
    rw [Real.sqrt_div (Real.exp_pos _).le,Real.sqrt_div (Real.exp_pos _).le,
      ← Real.exp_half,← Real.exp_half,div_mul_div_comm,← Real.exp_add,inner_add_right,inner_sub_right]
    congr 2
    ring
  simp_rw [aff,integral_div]
  change B⁻¹ ≤ M/(√S*√T)
  rw [inv_eq_one_div, div_le_div_iff₀ Bpos (mul_pos (Real.sqrt_pos.2 S0) (Real.sqrt_pos.2 T0)),one_mul]
  simpa only [mul_comm M B] using root

set_option maxHeartbeats 900000 in
/-- A centered midpoint calculation charges affinity by the squared
staple discrepancy at the thermal scale, including weak midpoints. -/
theorem wilson_staple_affinity_from_midpoint_contrast (m d : ℍ[ℝ]) :
    let C := ‖d‖^2/(1+‖m‖)
    C ≤ 1/4 →
    Real.exp (-(4*max 1 Radial.K)*C) ≤
      ∫ u, √(normalizedStaple (m+d) u*normalizedStaple (m-d) u) ∂σ := by
  intro C small
  let κ := ‖m‖
  let L := 4*max 1 Radial.K
  let B := Real.exp (L*C)
  have C0 : 0 ≤ C := by dsimp [C]; positivity
  have L1 : 1 ≤ L := by dsimp [L]; linarith [le_max_left (1:ℝ) Radial.K]
  have Bp : 0 < B := Real.exp_pos _
  change Real.exp ((-L)*C) ≤ _
  rw [neg_mul,Real.exp_neg]
  change B⁻¹ ≤ _
  by_cases strong : 1 ≤ κ
  · let c := κ⁻¹ • m
    have κp : 0 < κ := by linarith
    have hc : ‖c‖ = 1 := by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ κp.ne']
    have hm : κ • c = m := by dsimp [c]; rw [smul_smul,mul_inv_cancel₀ κp.ne',one_smul]
    let q := ‖d‖^2/κ
    have q0 : 0 ≤ q := by dsimp [q]; positivity
    have qC : q ≤ 2*C := by
      rw [show q = ‖d‖^2/κ from rfl,show C = ‖d‖^2/(1+κ) from rfl,
        ← mul_div_assoc,div_le_div_iff₀ κp (by positivity)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr strong) (sq_nonneg ‖d‖)]
    have weight0 : 0 ≤ 2*q := by positivity
    have weight1 : 2*q ≤ 1 := by linarith only [qC,small]
    let f := normalizedStaple m
    let V := fun u : S3 => 1-inner ℝ (u : ℍ[ℝ]) c
    let g := fun u : S3 => Real.exp (κ*V u/2)
    let X := fun u : S3 => inner ℝ ((u : ℍ[ℝ])-c) d
    have fc := continuous_normalized_staple m
    have gc : Continuous g := Real.continuous_exp.comp ((continuous_const.mul
      (continuous_const.sub (continuous_subtype_val.inner continuous_const))).div_const _)
    have Xc : Continuous X := (continuous_subtype_val.sub continuous_const).inner continuous_const
    have gm : (∫ u,f u*g u ∂σ) ≤ Radial.K := by
      have h := Orient.cond_moment c hc strong
      have eq (u : S3) : f u*g u =
        (g u*Real.exp (κ*inner ℝ (u : ℍ[ℝ]) c))/staplePartition m := by
        unfold f normalizedStaple
        rw [← hm,real_inner_smul_right]
        ring
      simp_rw [eq,integral_div]
      apply (div_le_iff₀ (staple_partition_pos m)).mpr
      have Z : staplePartition m =
        ∫ u : S3, Real.exp (κ*inner ℝ (u : ℍ[ℝ]) c) ∂σ := by
        unfold staplePartition
        rw [← hm]
        simp_rw [real_inner_smul_right]
      rw [Z]
      exact h
    have point (u : S3) : Real.cosh (X u) ≤ (1-2*q)+(2*q)*g u := by
      have s := pow_le_pow_left₀ (abs_nonneg (X u))
        (abs_real_inner_le_norm ((u : ℍ[ℝ])-c) d) 2
      rw [sq_abs,mul_pow,Radial.dist_center _ _ (by simp) hc] at s
      have s' : X u^2/2 ≤ (2*q)*(κ*V u/2) := by
        have id : (2*q)*(κ*V u/2) = V u*‖d‖^2 := by
          dsimp [q]
          field_simp [κp.ne']
        rw [id]
        exact (div_le_iff₀ (by norm_num)).mpr (by simpa [V,mul_assoc,mul_comm,mul_left_comm] using s)
      have t := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (κ*V u/2))
        (sub_nonneg.mpr weight1) weight0 (by ring : 1-2*q+2*q = 1)
      simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at t
      exact (Real.cosh_le_exp_half_sq _).trans ((Real.exp_le_exp.mpr s').trans t)
    apply staple_affinity_ge_of_centered_cosh m d c B Bp
    calc
      _ ≤ ∫ u,f u*((1-2*q)+(2*q)*g u) ∂σ := integral_mono
        (staple_integrable (fc.mul (Real.continuous_cosh.comp Xc)))
        (staple_integrable (fc.mul (continuous_const.add (continuous_const.mul gc))))
        (fun u => mul_le_mul_of_nonneg_left (point u)
          (div_nonneg (Real.exp_pos _).le (staple_partition_pos _).le))
      _ = (1-2*q)+(2*q)*(∫ u,f u*g u ∂σ) := by
        have h (u : S3) : f u*((1-2*q)+(2*q)*g u) =
            (1-2*q)*f u+(2*q)*(f u*g u) := by ring
        simp_rw [h]
        have fi : Integrable f σ := staple_integrable fc
        have gi : Integrable (fun u => f u*g u) σ := staple_integrable (fc.mul gc)
        rw [integral_add (fi.const_mul _) (gi.const_mul _)]
        rw [integral_const_mul,integral_const_mul]
        change (1-2*q)*(∫ u,normalizedStaple m u ∂σ)+_ = _
        rw [normalized_staple_mass m,mul_one]
      _ ≤ 1+L*C := by
        have hd := mul_le_mul_of_nonneg_left gm weight0
        have q' := mul_le_mul_of_nonneg_right qC (show 0 ≤ max 1 Radial.K by positivity)
        have hK := mul_le_mul_of_nonneg_left (le_max_right 1 Radial.K) weight0
        dsimp [L]
        linarith only [hd,q',hK,q0]
      _ ≤ B := by simpa only [add_comm] using Real.add_one_le_exp (L*C)
  · apply staple_affinity_ge_of_centered_cosh m d 0 B Bp
    let f := normalizedStaple m
    have fc := continuous_normalized_staple m
    let X := fun u : S3 => inner ℝ ((u : ℍ[ℝ])-0) d
    have Xc : Continuous X := (continuous_subtype_val.sub continuous_const).inner continuous_const
    have point (u : S3) : Real.cosh (X u) ≤ B := by
      have h : |X u| ≤ ‖d‖ := by
        simpa [X] using (abs_real_inner_le_norm (u : ℍ[ℝ]) d)
      have sq := pow_le_pow_left₀ (abs_nonneg (X u)) h 2
      rw [sq_abs] at sq
      have wide : ‖d‖^2/2 ≤ C := by
        dsimp [C]
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith only [mul_nonneg (sq_nonneg ‖d‖) (sub_nonneg.mpr (le_of_lt (lt_of_not_ge strong)))]
      exact (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr
        ((by linarith only [sq] : X u^2/2 ≤ ‖d‖^2/2).trans (wide.trans (le_mul_of_one_le_left C0 L1))))
    calc
      _ ≤ ∫ u,f u*B ∂σ := integral_mono
        (staple_integrable (fc.mul (Real.continuous_cosh.comp Xc)))
        ((staple_integrable fc).mul_const _)
        (fun u => mul_le_mul_of_nonneg_left (point u)
          (div_nonneg (Real.exp_pos _).le (staple_partition_pos _).le))
      _ = B := by rw [integral_mul_const,normalized_staple_mass m,one_mul]

/-- The midpoint cost is at most the endpoint-normalized score
discrepancy throughout the small-contrast regime. -/
theorem wilson_staple_midpoint_contrast_le (s t : ℍ[ℝ])
    (small : ‖s-t‖^2/(1+‖s‖+‖t‖) ≤ 1) :
    ‖(1/2:ℝ) • (s-t)‖^2/(1+‖(1/2:ℝ) • (s+t)‖) ≤ ‖s-t‖^2/(1+‖s‖+‖t‖) := by
  let m := (1/2:ℝ) • (s+t)
  let d := (1/2:ℝ) • (s-t)
  have hsum : m+d = s := by dsimp [m,d]; module
  have hsub : m-d = t := by dsimp [m,d]; module
  have two : ‖s-t‖ = 2*‖d‖ := by
    dsimp [d]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    ring
  have ends : ‖s‖+‖t‖ ≤ 2*‖m‖+2*‖d‖ := by
    rw [← hsum,← hsub]
    linarith only [norm_add_le m d,norm_sub_le m d]
  have small' := (div_le_iff₀ (by positivity : 0 < 1+‖s‖+‖t‖)).mp small
  rw [two,one_mul] at small'
  have dlim : ‖d‖ ≤ 1+‖m‖ := by
    by_contra! h
    have hd : 0 ≤ ‖d‖-1 := by linarith only [h,norm_nonneg m]
    have hm : 0 ≤ ‖d‖-(1+‖m‖) := by linarith only [h]
    nlinarith only [ends,small',hm,mul_nonneg (norm_nonneg d) hd]
  have scale : 1+‖s‖+‖t‖ ≤ 4*(1+‖m‖) := by linarith only [ends,dlim]
  change ‖d‖^2/(1+‖m‖) ≤ _
  rw [two,div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_le_mul_of_nonneg_left scale (sq_nonneg ‖d‖)
  nlinarith only [h]

/-- The affinity exponent pays the normalized squared contrast itself.
It is therefore additive across a sequence of common refreshes. -/
theorem wilson_staple_affinity_from_squared_contrast (s t : ℍ[ℝ]) :
    let C := ‖s-t‖^2/(1+‖s‖+‖t‖)
    C ≤ 1/4 →
    Real.exp (-(4*max 1 Radial.K)*C) ≤
      ∫ u, √(normalizedStaple s u*normalizedStaple t u) ∂σ := by
  intro C small
  let m := (1/2:ℝ) • (s+t)
  let d := (1/2:ℝ) • (s-t)
  have hsum : m+d = s := by dsimp [m,d]; module
  have hsub : m-d = t := by dsimp [m,d]; module
  have h := wilson_staple_midpoint_contrast_le s t (small.trans (by norm_num))
  have pay := wilson_staple_affinity_from_midpoint_contrast m d (h.trans small)
  rw [hsum,hsub] at pay
  have negL : -(4*max 1 Radial.K) ≤ 0 := neg_nonpos.mpr (by positivity)
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h negL)).trans pay

private theorem staple_affinity_ge_of_uncentered_cosh (m d : ℍ[ℝ]) (B : ℝ) (Bpos : 0 < B)
    (pay : ∀ u : S3, Real.cosh (inner ℝ (u : ℍ[ℝ]) d) ≤ B) :
    B⁻¹ ≤ ∫ u, √(normalizedStaple (m+d) u*normalizedStaple (m-d) u) ∂σ := by
  apply staple_affinity_ge_of_centered_cosh m d 0 B Bpos
  let f := normalizedStaple m
  have fc := continuous_normalized_staple m
  simp only [sub_zero]
  calc
    _ ≤ ∫ u,f u*B ∂σ := integral_mono
      (staple_integrable (fc.mul (Real.continuous_cosh.comp
        (continuous_subtype_val.inner continuous_const))))
      ((staple_integrable fc).mul_const _)
      (fun u => mul_le_mul_of_nonneg_left (pay u)
        (div_nonneg (Real.exp_pos _).le (staple_partition_pos _).le))
    _ = B := by rw [integral_mul_const,normalized_staple_mass m,one_mul]

private theorem staple_centered_cosh_moment (m d c : ℍ[ℝ]) {κ : ℝ}
    (hc : ‖c‖ = 1) (strong : 1 ≤ κ) (hm : κ • c = m) :
    (∫ u : S3, normalizedStaple m u * Real.cosh (inner ℝ ((u : ℍ[ℝ])-c) d) ∂σ) ≤
      Radial.K * Real.exp (‖d‖^2/κ) := by
  let f := normalizedStaple m
  have fc := continuous_normalized_staple m
  have moment (b : ℍ[ℝ]) :
      (∫ u : S3, f u * Real.exp (inner ℝ ((u : ℍ[ℝ])-c) b) ∂σ) ≤
        Radial.K * Real.exp (‖b‖^2/κ) := by
    have eq (u : S3) : f u * Real.exp (inner ℝ ((u : ℍ[ℝ])-c) b) =
        (Real.exp (inner ℝ ((u : ℍ[ℝ])-c) b) * Real.exp (κ*inner ℝ (u : ℍ[ℝ]) c)) /
          staplePartition m := by
      unfold f normalizedStaple
      rw [← hm,real_inner_smul_right]
      ring
    simp_rw [eq,integral_div]
    apply (div_le_iff₀ (staple_partition_pos m)).mpr
    have Z : staplePartition m = ∫ u : S3, Real.exp (κ*inner ℝ (u : ℍ[ℝ]) c) ∂σ := by
      unfold staplePartition
      rw [← hm]
      simp_rw [real_inner_smul_right]
    rw [Z]
    exact Orient.centered_staple_moment c hc strong b
  let a := fun u : S3 => f u * Real.exp (inner ℝ ((u : ℍ[ℝ])-c) d)
  let b := fun u : S3 => f u * Real.exp (inner ℝ ((u : ℍ[ℝ])-c) (-d))
  have ai : Integrable a σ := staple_integrable (fc.mul
    (Real.continuous_exp.comp ((continuous_subtype_val.sub continuous_const).inner continuous_const)))
  have bi : Integrable b σ := staple_integrable (fc.mul
    (Real.continuous_exp.comp ((continuous_subtype_val.sub continuous_const).inner continuous_const)))
  have eq (u : S3) : f u*Real.cosh (inner ℝ ((u : ℍ[ℝ])-c) d) = (a u+b u)/2 := by
    unfold a b
    rw [Real.cosh_eq,inner_neg_right]
    ring
  simp_rw [show normalizedStaple m = f from rfl,eq,integral_div]
  rw [integral_add ai bi]
  have h := moment d
  have h' := moment (-d)
  rw [norm_neg] at h'
  change (∫ u,a u ∂σ) ≤ _ at h
  change (∫ u,b u ∂σ) ≤ _ at h'
  linarith only [h,h']

set_option maxHeartbeats 1000000 in
/-- An all-contrast bound. Large discrepancies take a finite
quadratic payment in the same normalization as small discrepancies. -/
theorem wilson_staple_affinity_quadratic (s t : ℍ[ℝ]) :
    let C := ‖s-t‖^2/(1+‖s‖+‖t‖)
    Real.exp (-(8*max 1 Radial.K)*C) ≤
      ∫ u, √(normalizedStaple s u*normalizedStaple t u) ∂σ := by
  intro C
  let L := 8*max 1 Radial.K
  have L8 : 8 ≤ L := by dsimp [L]; linarith [le_max_left (1:ℝ) Radial.K]
  have C0 : 0 ≤ C := by dsimp [C]; positivity
  by_cases small : C ≤ 1/4
  · have pay := wilson_staple_affinity_from_squared_contrast s t small
    change Real.exp ((-L)*C) ≤ _
    refine (Real.exp_le_exp.mpr ?_).trans pay
    apply mul_le_mul_of_nonneg_right _ C0
    dsimp [L]
    linarith [le_max_left (1:ℝ) Radial.K]
  let m := (1/2:ℝ) • (s+t)
  let d := (1/2:ℝ) • (s-t)
  let κ := ‖m‖
  let δ := ‖d‖
  let B := Real.exp (L*C)
  have hsum : m+d = s := by dsimp [m,d]; module
  have hsub : m-d = t := by dsimp [m,d]; module
  have twice : ‖s-t‖ = 2*δ := by
    dsimp [δ,d]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    ring
  have ends : 1+‖s‖+‖t‖ ≤ 1+2*κ+2*δ := by
    rw [← hsum,← hsub]
    linarith only [norm_add_le m d,norm_sub_le m d]
  have prod : C*(1+‖s‖+‖t‖) = 4*δ^2 := by
    dsimp only [C]
    rw [div_mul_cancel₀ _ (by positivity),twice]
    ring
  have Bp : 0 < B := Real.exp_pos _
  change Real.exp ((-L)*C) ≤ _
  rw [neg_mul,Real.exp_neg,← hsum,← hsub]
  change B⁻¹ ≤ _
  by_cases cancellation : 1+κ ≤ 2*δ
  · have δp : 0 < δ := by linarith only [cancellation,norm_nonneg m]
    have scale : 1+‖s‖+‖t‖ ≤ 6*δ := by linarith only [ends,cancellation]
    have h := mul_le_mul_of_nonneg_left scale C0
    rw [prod] at h
    have dC : δ ≤ 2*C := by
      apply le_of_mul_le_mul_right _ δp
      nlinarith only [h,mul_nonneg C0 δp.le]
    have Bge : Real.exp δ ≤ B :=
      Real.exp_le_exp.mpr (dC.trans (mul_le_mul_of_nonneg_right (by linarith) C0))
    apply staple_affinity_ge_of_uncentered_cosh m d B Bp
    intro u
    have h : |inner ℝ (u : ℍ[ℝ]) d| ≤ δ := by
      simpa [δ] using abs_real_inner_le_norm (u : ℍ[ℝ]) d
    rw [Real.cosh_eq]
    have hl := Real.exp_le_exp.mpr ((le_abs_self _).trans h)
    have hr := Real.exp_le_exp.mpr ((neg_le_abs _).trans h)
    linarith only [hl,hr,Bge]
  · have scale : 1+‖s‖+‖t‖ ≤ 3*(1+κ) := by linarith only [ends,lt_of_not_ge cancellation]
    have h := mul_le_mul_of_nonneg_left scale C0
    rw [prod] at h
    have r : δ^2/(1+κ) ≤ C := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [h,mul_nonneg C0 (show 0 ≤ 1+κ by positivity)]
    by_cases strong : 1 ≤ κ
    · let c := κ⁻¹ • m
      have κp : 0 < κ := by linarith
      have hc : ‖c‖ = 1 := by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ κp.ne']
      have hm : κ • c = m := by dsimp [c]; rw [smul_smul,mul_inv_cancel₀ κp.ne',one_smul]
      have qC : δ^2/κ ≤ 2*C := by
        apply (div_le_iff₀ κp).mpr
        have r' := (div_le_iff₀ (show 0 < 1+κ by positivity)).mp r
        nlinarith only [r',mul_nonneg C0 (sub_nonneg.mpr strong)]
      have K' : Radial.K ≤ Real.exp ((L-2)*C) := by
        have hK : Radial.K ≤ max 1 Radial.K := le_max_right _ _
        have LK : 4*max 1 Radial.K ≤ L-2 := by dsimp [L]; linarith [le_max_left (1:ℝ) Radial.K]
        have hc' := mul_le_mul_of_nonneg_left (show 1/4 ≤ C by linarith) (show 0 ≤ L-2 by linarith)
        have kC : Radial.K ≤ (L-2)*C := by linarith only [hc',LK,hK]
        linarith only [kC, Real.add_one_le_exp ((L-2)*C)]
      apply staple_affinity_ge_of_centered_cosh m d c B Bp
      refine (staple_centered_cosh_moment m d c hc strong hm).trans ?_
      calc
        _ ≤ Real.exp ((L-2)*C)*Real.exp (2*C) :=
          mul_le_mul K' (Real.exp_le_exp.mpr qC) (Real.exp_pos _).le (Real.exp_pos _).le
        _ = B := by rw [← Real.exp_add]; unfold B; congr 1; ring
    · have dC : δ^2/2 ≤ C := by
        have r' := (div_le_iff₀ (show 0 < 1+κ by positivity)).mp r
        nlinarith only [r',mul_nonneg C0 (sub_nonneg.mpr (le_of_lt (lt_of_not_ge strong)))]
      apply staple_affinity_ge_of_uncentered_cosh m d B Bp
      intro u
      have h : |inner ℝ (u : ℍ[ℝ]) d| ≤ δ := by
        simpa [δ] using abs_real_inner_le_norm (u : ℍ[ℝ]) d
      have sq := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs] at sq
      apply (Real.cosh_le_exp_half_sq _).trans
      apply Real.exp_le_exp.mpr
      exact (by linarith only [sq] : (inner ℝ (u : ℍ[ℝ]) d)^2/2 ≤ δ^2/2).trans
        (dC.trans (le_mul_of_one_le_left C0 (by linarith)))

/-- A one-sided likelihood moment under the first physical staple
law. Its logarithm is paid by the same quadratic thermal contrast
as the symmetric affinity. -/
theorem wilson_staple_inverse_likelihood_moment (s t : ℍ[ℝ]) :
    let C := ‖s-t‖^2/(1+‖s‖+‖t‖)
    (∫ u, (normalizedStaple s u)^2/normalizedStaple t u ∂σ) ≤
      Real.exp ((96*max 1 Radial.K)*C) := by
  intro C
  let v := (2:ℝ) • s-t
  let A := ∫ u, √(normalizedStaple t u*normalizedStaple v u) ∂σ
  let M := ∫ u,(normalizedStaple s u)^2/normalizedStaple t u ∂σ
  have mid : (1/2:ℝ) • (t+v) = s := by dsimp [v]; module
  have sq : A^2 = staplePartition s ^ 2/(staplePartition t*staplePartition v) := by
    unfold A
    rw [staple_affinity_eq_midpoint,mid,div_pow,mul_pow,Real.sq_sqrt (staple_partition_pos t).le,
      Real.sq_sqrt (staple_partition_pos v).le]
  have inner_eq (u : S3) :
      2*inner ℝ (u : ℍ[ℝ]) s - inner ℝ (u : ℍ[ℝ]) t = inner ℝ (u : ℍ[ℝ]) v := by
    simp [v,inner_sub_right,real_inner_smul_right]
  have w (u : S3) : (normalizedStaple s u)^2/normalizedStaple t u =
      (staplePartition t / staplePartition s^2) * Real.exp (inner ℝ (u : ℍ[ℝ]) v) := by
    unfold normalizedStaple
    rw [div_pow,pow_two (Real.exp _),← Real.exp_add,← two_mul]
    have ee : Real.exp (inner ℝ (u : ℍ[ℝ]) v) =
        Real.exp (2*inner ℝ (u : ℍ[ℝ]) s) / Real.exp (inner ℝ (u : ℍ[ℝ]) t) := by
      rw [← inner_eq,Real.exp_sub]
    rw [ee]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  have norm : M = (staplePartition t*staplePartition v)/staplePartition s^2 := by
    unfold M
    simp_rw [w,integral_const_mul]
    change staplePartition t / staplePartition s^2 * staplePartition v = _
    ring
  have id : A^2*M = 1 := by
    rw [sq,norm]
    field_simp [(staple_partition_pos s).ne',(staple_partition_pos t).ne',(staple_partition_pos v).ne']
  let C' := ‖t-v‖^2/(1+‖t‖+‖v‖)
  have hmid := norm_add_le t v
  have ht : t+v = (2:ℝ) • s := by dsimp [v]; abel
  rw [ht,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hmid
  have scale : 2*(1+‖s‖+‖t‖) ≤ 3*(1+‖t‖+‖v‖) :=
    by linarith only [hmid,norm_nonneg v]
  have delta : t-v = (-2:ℝ) • (s-t) := by dsimp [v]; module
  have compare : C' ≤ 6*C := by
    dsimp [C',C]
    rw [delta,norm_smul,Real.norm_eq_abs,show |(-2:ℝ)| = 2 by norm_num,
      mul_pow, ← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left scale (sq_nonneg ‖s-t‖)]
  let D := (48*max 1 Radial.K)*C
  have lower : Real.exp (-D) ≤ A := by
    have h := wilson_staple_affinity_quadratic t v
    refine (Real.exp_le_exp.mpr ?_).trans h
    have e := mul_le_mul_of_nonneg_left compare (show 0 ≤ 8*max 1 Radial.K by positivity)
    dsimp [D]
    linarith only [e]
  have M0 : 0 ≤ M := by
    rw [norm]
    exact div_nonneg (mul_nonneg (staple_partition_pos t).le (staple_partition_pos v).le) (sq_nonneg _)
  have sq' := pow_le_pow_left₀ (Real.exp_pos (-D)).le lower 2
  have prod := mul_le_mul_of_nonneg_right sq' M0
  rw [id,← Real.exp_nat_mul] at prod
  have fin : M ≤ Real.exp (2*D) := by
    apply le_of_mul_le_mul_right _ (Real.exp_pos ((2:ℝ)*(-D)))
    rw [← Real.exp_add,show 2*D+(2:ℝ)*(-D) = 0 by ring,Real.exp_zero]
    simpa only [Nat.cast_ofNat,mul_comm M] using prod
  exact fin.trans_eq (by dsimp [D]; congr 1; ring)

set_option maxHeartbeats 800000 in
/-- The expected logarithmic loss in the first staple law is bounded
by the squared normalized score difference. -/
theorem wilson_staple_relative_entropy_le_contrast (s t : ℍ[ℝ]) :
    (∫ u, normalizedStaple s u *
      Real.log (normalizedStaple s u/normalizedStaple t u) ∂σ) ≤
      (96*max 1 Radial.K)*(‖s-t‖^2/(1+‖s‖+‖t‖)) := by
  let p := normalizedStaple s
  let q := normalizedStaple t
  let R := fun u => p u/q u
  let M := ∫ u, p u*R u ∂σ
  have pp (u) : 0 < p u := div_pos (Real.exp_pos _) (staple_partition_pos _)
  have qp (u) : 0 < q u := div_pos (Real.exp_pos _) (staple_partition_pos _)
  have rp (u) : 0 < R u := div_pos (pp u) (qp u)
  have pc := continuous_normalized_staple s
  have rc : Continuous R := pc.div (continuous_normalized_staple t) (fun u => (qp u).ne')
  have Mp : 0 < M := by
    apply (integral_pos_iff_support_of_nonneg (fun u => (mul_pos (pp u) (rp u)).le)
      (staple_integrable (pc.mul rc))).mpr
    rw [show Function.support (fun u => p u*R u) = Set.univ from
      Set.eq_univ_of_forall (fun u => (mul_pos (pp u) (rp u)).ne')]
    exact ENNReal.toReal_pos_iff.mp Bridge.σ_univ_pos |>.1
  have point (u) : p u*Real.log (R u) ≤ p u*(Real.log M-1)+(p u*R u)/M := by
    have h := Real.log_le_sub_one_of_pos (div_pos (rp u) Mp)
    rw [Real.log_div (rp u).ne' Mp.ne'] at h
    have h' : Real.log (R u) ≤ Real.log M-1+R u/M := by linarith only [h]
    calc
      _ ≤ p u*(Real.log M-1+R u/M) := mul_le_mul_of_nonneg_left h' (pp u).le
      _ = _ := by ring
  have pi : Integrable p σ := staple_integrable pc
  have ri : Integrable (fun u => p u*R u) σ := staple_integrable (pc.mul rc)
  have I : (∫ u,p u*Real.log (R u) ∂σ) ≤
      ∫ u,p u*(Real.log M-1)+(p u*R u)/M ∂σ :=
    integral_mono (staple_integrable (pc.mul (rc.log (fun u => (rp u).ne'))))
      ((pi.mul_const _).add (ri.div_const _)) point
  rw [integral_add (pi.mul_const _) (ri.div_const _),integral_mul_const,integral_div] at I
  change _ ≤ (∫ u,normalizedStaple s u ∂σ)*(Real.log M-1)+M/M at I
  rw [normalized_staple_mass s,one_mul,div_self Mp.ne',sub_add_cancel] at I
  refine I.trans ?_
  have hM : M ≤ Real.exp ((96*max 1 Radial.K)*(‖s-t‖^2/(1+‖s‖+‖t‖))) := by
    have eq (u) : p u*R u = p u^2/q u := by dsimp [R]; ring
    unfold M
    simp_rw [eq]
    exact wilson_staple_inverse_likelihood_moment s t
  have h := Real.log_le_log Mp hM
  rwa [Real.log_exp] at h

/-- Small normalized transported contrast gives an overlap tending
to one, uniformly even when the individual staple strengths diverge
or vanish. This is the local estimate needed when an earlier branch
requires an almost completely matched update. -/
theorem wilson_staple_overlap_near_thermal_contrast (s t : ℍ[ℝ]) {C : ℝ}
    (C0 : 0 ≤ C) (C1 : C ≤ 1) (slow : ‖s-t‖^2 ≤ C*(1+‖s‖+‖t‖)) :
    1-√(1-Real.exp (-((8*max 1 Radial.K+2)*√C))) ≤
      ∫ u,min (normalizedStaple s u) (normalizedStaple t u) ∂σ := by
  let r := ‖s‖
  let q := ‖t‖
  let low := min r q
  let high := max r q
  let d := r+q-‖s+t‖
  let a := 4*max 1 Radial.K
  have r0 : 0 ≤ r := norm_nonneg _
  have q0 : 0 ≤ q := norm_nonneg _
  have low0 : 0 ≤ low := le_min r0 q0
  have un : 0 < 1+low := by linarith
  have roots : √C^2 = C := Real.sq_sqrt C0
  have sq0 : 0 ≤ √C := Real.sqrt_nonneg _
  have root1 : √C ≤ 1 := by
    have ee := Real.sqrt_le_sqrt C1
    rwa [Real.sqrt_one] at ee
  have rc : C ≤ √C := by nlinarith only [roots,mul_le_mul_of_nonneg_left root1 sq0]
  have hi : high ≤ 2*low+3 :=
    (staple_strengths_close s t C0 slow).trans (by linarith only [C1])
  have balance : high+low = r+q := max_add_min r q
  have chord : high-low ≤ ‖s-t‖ := by
    have h : |r-q| ≤ ‖s-t‖ := abs_norm_sub_norm_le s t
    rcases le_total r q with order|order
    · unfold high low
      rw [max_eq_right order,min_eq_left order]
      exact (by simpa only [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr order),neg_sub] using h)
    · unfold high low
      rw [max_eq_left order,min_eq_right order]
      exact (by simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr order)] using h)
  have scale : (high-low)/(1+low) ≤ 2*√C := by
    apply (div_le_iff₀ un).mpr
    have hh := pow_le_pow_left₀ (sub_nonneg.mpr (min_le_max ..)) chord 2
    have tt : (high-low)^2 ≤ (2*√C*(1+low))^2 := by
      have scale := mul_le_mul_of_nonneg_left
        (show 1+r+q ≤ 4*(1+low) by linarith only [hi,balance,low0]) C0
      have sq : 1+low ≤ (1+low)^2 := by nlinarith only [low0,sq_nonneg low]
      calc
        _ ≤ C*(4*(1+low)) := hh.trans (slow.trans scale)
        _ = (4*C)*(1+low) := by ring
        _ ≤ (4*C)*(1+low)^2 := mul_le_mul_of_nonneg_left sq (by positivity)
        _ = _ := by rw [mul_pow,mul_pow,roots]; ring
    exact (sq_le_sq₀ (sub_nonneg.mpr (min_le_max ..)) (by positivity)).mp tt
  have angle : d ≤ 2*√C := by
    by_cases big : 1 ≤ r+q
    · have identity : d*(r+q+‖s+t‖) ≤ ‖s-t‖^2 := by
        unfold d r q
        rw [norm_sub_sq_real]
        nlinarith only [norm_add_sq_real s t,sq_nonneg (‖s‖-‖t‖)]
      have d0 : 0 ≤ d := sub_nonneg.mpr (norm_add_le s t)
      have s1 := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg (s+t))) d0).trans identity
      have s2 := mul_le_mul_of_nonneg_left (show 1+r+q ≤ 2*(r+q) by linarith only [big]) C0
      have dC : d ≤ 2*C := by
        apply le_of_mul_le_mul_right _ (by linarith only [big] : 0 < r+q)
        nlinarith only [s1,s2,slow]
      linarith only [dC,rc]
    · have da : d ≤ ‖s-t‖ := by
        have k := norm_add_le (s+t) (s-t)
        rw [show (s+t)+(s-t) = (2:ℝ) • s by rw [two_smul]; abel,
          norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at k
        have h := norm_sub_le (s+t) (s-t)
        rw [show (s+t)-(s-t) = (2:ℝ) • t by rw [two_smul]; abel,
          norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
        dsimp [d,r,q]
        linarith only [k,h]
      have hh := mul_le_mul_of_nonneg_left (show 1+r+q ≤ 2 by linarith only [lt_of_not_ge big]) C0
      exact da.trans ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
        (by nlinarith only [slow,hh,roots,C0]))
  have bound : d + a*(high-low)/(1+low) ≤ (8*max 1 Radial.K+2)*√C := by
    have h := mul_le_mul_of_nonneg_left scale (show 0 ≤ a by dsimp [a]; positivity)
    rw [← mul_div_assoc] at h
    dsimp [a] at h
    nlinarith only [angle,h]
  exact (sub_le_sub_left (Real.sqrt_le_sqrt (sub_le_sub_left
    (Real.exp_le_exp.mpr (neg_le_neg bound)) 1)) 1).trans
      (wilson_staple_overlap_from_angle_and_relative_strength s t)

/-- As the incident path discrepancy falls below the thermal scale,
the actual buffered one-link common mass tends to one. -/
theorem wilson_middle_link_frame_near_overlap_from_incident_chords
    {N : ℕ} (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (p p' : Leaf SUtwo a n) (q q' : Fin N → Leaf SUtwo a n) (j : Fin N)
    (room : j.val+1 < N) (e : Tile a n) (A B C D : SUtwo.El) :
    let X := Fin.cons (α := fun _ => Leaf SUtwo a n) p q j.castSucc
    let Z := q (nextHistoryRow j room)
    let X' := Fin.cons (α := fun _ => Leaf SUtwo a n) p' q' j.castSucc
    let Z' := q' (nextHistoryRow j room)
    let W := wilsonMiddleWindow X (q j) Z
    let V := wilsonMiddleWindow X' (q' j) Z'
    let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
    let s := middleLinkTransportedStaple β W l A B
    let t := middleLinkTransportedStaple β V l C D
    let price := (β*incidentStapleChordSum W V l A B C D)^2/(1+‖s‖+‖t‖)
    price ≤ 1 →
    1 - √(1-Real.exp (-((8*max 1 Radial.K+2)*√price))) ≤
      ∫ u, min (middleLinkFrameDensity β p q j e A B u)
        (middleLinkFrameDensity β p' q' j e C D u) ∂SUtwo.probHaar := by
  intro X Z X' Z' W V l s t price small
  have norm := middleLinkTransportedStaple_sub_le_incident_chords hβ W V l A B C D
  have slow : ‖s-t‖^2 ≤ price*(1+‖s‖+‖t‖) := by
    have pos : 0 < 1+‖s‖+‖t‖ := by positivity
    unfold price
    rw [div_mul_cancel₀ _ pos.ne']
    exact pow_le_pow_left₀ (norm_nonneg _) norm 2
  have price0 : 0 ≤ price := by unfold price; positivity
  have amount := wilson_staple_overlap_near_thermal_contrast s t price0 small slow
  rw [wilson_middle_link_common_mass_eq hn hβ p p' q q' j room e A B C D]
  exact amount


/-- The quadratic payment for the exact buffered Wilson scores. -/
theorem wilson_middle_link_affinity_from_scores
    {N : ℕ} (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (p p' : Leaf SUtwo a n) (q q' : Fin N → Leaf SUtwo a n) (j : Fin N)
    (room : j.val+1 < N) (e : Tile a n) (A B C D : SUtwo.El) :
    let X := Fin.cons (α := fun _ => Leaf SUtwo a n) p q j.castSucc
    let Z := q (nextHistoryRow j room)
    let X' := Fin.cons (α := fun _ => Leaf SUtwo a n) p' q' j.castSucc
    let Z' := q' (nextHistoryRow j room)
    let W := wilsonMiddleWindow X (q j) Z
    let V := wilsonMiddleWindow X' (q' j) Z'
    let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
    let s := middleLinkTransportedStaple β W l A B
    let t := middleLinkTransportedStaple β V l C D
    let price := ‖s-t‖^2/(1+‖s‖+‖t‖)
    Real.exp (-(8*max 1 Radial.K)*price) ≤
      ∫ u, √(middleLinkFrameDensity β p q j e A B u *
        middleLinkFrameDensity β p' q' j e C D u) ∂SUtwo.probHaar := by
  intro X Z X' Z' W V l s t price
  refine (wilson_staple_affinity_quadratic s t).trans_eq ?_
  symm
  rw [Bridge.haar_integral]
  let k := (σ Set.univ).toReal
  have k0 : 0 < k := Bridge.σ_univ_pos
  have eq (u : S3) :
      √(middleLinkFrameDensity β p q j e A B (Bridge.Φ u) *
        middleLinkFrameDensity β p' q' j e C D (Bridge.Φ u)) =
        k*√(normalizedStaple s u*normalizedStaple t u) := by
    rw [wilson_middle_link_frame_density_eq hn hβ p q j room e A B u,
      wilson_middle_link_frame_density_eq hn hβ p' q' j room e C D u]
    change √((k*normalizedStaple s u)*(k*normalizedStaple t u)) = _
    rw [show (k*normalizedStaple s u)*(k*normalizedStaple t u) =
      k^2*(normalizedStaple s u*normalizedStaple t u) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq k0.le]
  simp_rw [eq,integral_const_mul,← mul_assoc]
  change k⁻¹*k*_ = _
  rw [inv_mul_cancel₀ k0.ne',one_mul]

/-- The first-replica expected log likelihood for the actual
buffered Wilson refresh has the same geometric score budget. -/
theorem wilson_middle_link_relative_entropy_from_scores
    {N : ℕ} (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (p p' : Leaf SUtwo a n) (q q' : Fin N → Leaf SUtwo a n) (j : Fin N)
    (room : j.val+1 < N) (e : Tile a n) (A B C D : SUtwo.El) :
    let X := Fin.cons (α := fun _ => Leaf SUtwo a n) p q j.castSucc
    let Z := q (nextHistoryRow j room)
    let X' := Fin.cons (α := fun _ => Leaf SUtwo a n) p' q' j.castSucc
    let Z' := q' (nextHistoryRow j room)
    let W := wilsonMiddleWindow X (q j) Z
    let V := wilsonMiddleWindow X' (q' j) Z'
    let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
    let s := middleLinkTransportedStaple β W l A B
    let t := middleLinkTransportedStaple β V l C D
    let f := middleLinkFrameDensity β p q j e A B
    let g := middleLinkFrameDensity β p' q' j e C D
    (∫ u, f u*Real.log (f u/g u) ∂SUtwo.probHaar) ≤
      (96*max 1 Radial.K)*(‖s-t‖^2/(1+‖s‖+‖t‖)) := by
  intro X Z X' Z' W V l s t f g
  rw [Bridge.haar_integral]
  let k := (σ Set.univ).toReal
  have k0 : 0 < k := Bridge.σ_univ_pos
  have eq (u : S3) : f (Bridge.Φ u)*Real.log (f (Bridge.Φ u)/g (Bridge.Φ u)) =
      k*(normalizedStaple s u*Real.log (normalizedStaple s u/normalizedStaple t u)) := by
    unfold f g
    rw [wilson_middle_link_frame_density_eq hn hβ p q j room e A B u,
      wilson_middle_link_frame_density_eq hn hβ p' q' j room e C D u]
    change (k*normalizedStaple s u)*Real.log
      ((k*normalizedStaple s u)/(k*normalizedStaple t u)) = _
    rw [mul_div_mul_left _ _ k0.ne',mul_assoc]
  simp_rw [eq,integral_const_mul,← mul_assoc]
  change k⁻¹*k*_ ≤ _
  rw [inv_mul_cancel₀ k0.ne',one_mul]
  exact wilson_staple_relative_entropy_le_contrast s t

/-- The quadratic payment belongs to the actual Wilson heat bath in
the chosen endpoint frames. The score difference is bounded by its
incident paths, with every incident occurrence retained. -/
theorem wilson_middle_link_affinity_from_incident_chords
    {N : ℕ} (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (p p' : Leaf SUtwo a n) (q q' : Fin N → Leaf SUtwo a n) (j : Fin N)
    (room : j.val+1 < N) (e : Tile a n) (A B C D : SUtwo.El) :
    let X := Fin.cons (α := fun _ => Leaf SUtwo a n) p q j.castSucc
    let Z := q (nextHistoryRow j room)
    let X' := Fin.cons (α := fun _ => Leaf SUtwo a n) p' q' j.castSucc
    let Z' := q' (nextHistoryRow j room)
    let W := wilsonMiddleWindow X (q j) Z
    let V := wilsonMiddleWindow X' (q' j) Z'
    let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
    let s := middleLinkTransportedStaple β W l A B
    let t := middleLinkTransportedStaple β V l C D
    let price := (β*incidentStapleChordSum W V l A B C D)^2/(1+‖s‖+‖t‖)
    Real.exp (-(8*max 1 Radial.K)*price) ≤
      ∫ u, √(middleLinkFrameDensity β p q j e A B u *
        middleLinkFrameDensity β p' q' j e C D u) ∂SUtwo.probHaar := by
  intro X Z X' Z' W V l s t price
  have norm := middleLinkTransportedStaple_sub_le_incident_chords hβ W V l A B C D
  have score : ‖s-t‖^2/(1+‖s‖+‖t‖) ≤ price :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) norm 2) (by positivity)
  have negL : -(8*max 1 Radial.K) ≤ 0 := neg_nonpos.mpr (by positivity)
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left score negL)).trans
    (wilson_middle_link_affinity_from_scores hn hβ p p' q q' j room e A B C D)

theorem middle_link_frame_weight_bm {N : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (p : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n) (j : Fin N) (e : Tile a n) (A B : SUtwo.El) :
    BM (middleLinkFrameWeight β p q j e A B) :=
  Replica.bm_comp (history_density_joint_bm _ (temporal_row_bm_joint hβ) N)
    (measurable_const.prodMk ((measurable_update q).comp
      ((measurable_update (q j)).comp ((measurable_const.mul measurable_id).mul measurable_const))))

/-- Reading the literal ordered return after a native history link
refresh gives the buffered Wilson heat bath in its actual return
coordinate. The rest of the recorded history is held fixed. -/
theorem wilson_stationary_return_pivot_integral {N : ℕ} {β : ℝ}
    (p : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n) (j : Fin N)
    (inside : j.val+1 < n.val) (e : Tile a n)
    (r : OrderedReturnOccurrence n)
    (pivot : r.pivot = (plane a ((j.val+1 : ℕ) : Per n) e.1,e.2.val))
    (positive : r.step.neg = false)
    (lead_free : r.pivot ∉ returnReadLinks r.base r.lead)
    (trail_free : r.pivot ∉ returnReadLinks (stop r.base r.lead+r.step.vec) r.trail)
    (g : SUtwo.El → ℝ) :
    let U := stationaryHistoryTorusField p q
    let A := r.before U
    let B := (r.after U)⁻¹
    (∫ u,
        let Q := Function.update q j (Function.update (q j) e u)
        g (travel (stationaryHistoryTorusField p Q) r.base r.word) *
          wilsonHistoryDensity (temporalRow β) p Q ∂SUtwo.probHaar) =
      ∫ z,g z * middleLinkFrameWeight β p q j e A B z ∂SUtwo.probHaar := by
  intro U A B
  let T := (MeasurableEquiv.mulLeft A).trans (MeasurableEquiv.mulRight B⁻¹)
  let P (u : SUtwo.El) := Function.update q j (Function.update (q j) e u)
  have pres : MeasurePreserving T SUtwo.probHaar SUtwo.probHaar :=
    (measurePreserving_mul_right SUtwo.probHaar B⁻¹).comp
      (measurePreserving_mul_left SUtwo.probHaar A)
  have read (u : SUtwo.El) : travel (stationaryHistoryTorusField p (P u)) r.base r.word = T u := by
    unfold P
    rw [stationary_history_torus_field_update p q j inside e u,← pivot]
    change travel (Function.update U r.pivot u) r.base r.word = T u
    rw [r.read_update U lead_free trail_free u]
    change A * (if r.step.neg then u⁻¹ else u) * r.after U = A*u*B⁻¹
    simp only [positive,B,Bool.false_eq_true,ite_false,inv_inv]
  have weight (u : SUtwo.El) : wilsonHistoryDensity (temporalRow β) p (P u) =
      middleLinkFrameWeight β p q j e A B (T u) := by
    have eq : A⁻¹*T u*B = u := by
      change A⁻¹ * (A*u*B⁻¹) * B = u
      group
    rw [middleLinkFrameWeight,eq]
  change (∫ u,g (travel (stationaryHistoryTorusField p (P u)) r.base r.word) *
    wilsonHistoryDensity (temporalRow β) p (P u) ∂SUtwo.probHaar) = _
  simp_rw [read,weight]
  exact pres.integral_comp' (fun z => g z * middleLinkFrameWeight β p q j e A B z)

/-- The normalized native one-link conditional law, expressed in
the literal return coordinate. -/
theorem wilson_stationary_return_pivot_conditional {N : ℕ} {β : ℝ}
    (p : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n) (j : Fin N)
    (inside : j.val+1 < n.val) (e : Tile a n)
    (r : OrderedReturnOccurrence n)
    (pivot : r.pivot = (plane a ((j.val+1 : ℕ) : Per n) e.1,e.2.val))
    (positive : r.step.neg = false)
    (lead_free : r.pivot ∉ returnReadLinks r.base r.lead)
    (trail_free : r.pivot ∉ returnReadLinks (stop r.base r.lead+r.step.vec) r.trail)
    (g : SUtwo.El → ℝ) :
    let U := stationaryHistoryTorusField p q
    let A := r.before U
    let B := (r.after U)⁻¹
    let Q := fun u => Function.update q j (Function.update (q j) e u)
    let D := fun u => wilsonHistoryDensity (temporalRow β) p (Q u)
    (∫ u,g (travel (stationaryHistoryTorusField p (Q u)) r.base r.word) * D u ∂SUtwo.probHaar) /
      (∫ u,D u ∂SUtwo.probHaar) =
        ∫ z,g z * middleLinkFrameDensity β p q j e A B z ∂SUtwo.probHaar := by
  intro U A B Q D
  have numerator := wilson_stationary_return_pivot_integral (β := β) p q j inside e r
    pivot positive lead_free trail_free g
  have denominator := wilson_stationary_return_pivot_integral (β := β) p q j inside e r
    pivot positive lead_free trail_free (fun _ => 1)
  simp only [one_mul] at denominator
  change (∫ u, g (travel (stationaryHistoryTorusField p (Q u)) r.base r.word) * D u ∂SUtwo.probHaar) =
    (∫ z, g z * middleLinkFrameWeight β p q j e A B z ∂SUtwo.probHaar) at numerator
  change (∫ u, D u ∂SUtwo.probHaar) =
    (∫ z, middleLinkFrameWeight β p q j e A B z ∂SUtwo.probHaar) at denominator
  rw [numerator,denominator]
  simp_rw [middleLinkFrameDensity,← mul_div_assoc,integral_div]

theorem middle_link_frame_weight_pos {N : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (p : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n) (j : Fin N) (e : Tile a n)
    (A B : SUtwo.El) (u : SUtwo.El) : 0 < middleLinkFrameWeight β p q j e A B u := by
  unfold middleLinkFrameWeight wilsonHistoryDensity
  apply Finset.prod_pos
  intro i _
  rw [temporal_row_ground_density]
  unfold rowDensity
  let kk := temporal_kernel_bounds (a := a) (n := n) hβ
  let G := temporal_kernel_ground (a := a) (n := n) hβ
  exact div_pos (mul_pos (kk.pos.trans_le (kk.low _ _)) (G.weight.pos _)) (kk.op_pos G.weight _)

private theorem middle_link_frame_weight_integral_pos {N : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (p : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n) (j : Fin N) (e : Tile a n) (A B : SUtwo.El) :
    0 < ∫ u,middleLinkFrameWeight β p q j e A B u ∂SUtwo.probHaar := by
  have pos := middle_link_frame_weight_pos hβ p q j e A B
  apply (integral_pos_iff_support_of_nonneg (fun u => (pos u).le)
    (middle_link_frame_weight_bm hβ p q j e A B).int).mpr
  rw [show Function.support (middleLinkFrameWeight β p q j e A B) = Set.univ from
    Set.eq_univ_of_forall fun u => (pos u).ne',measure_univ]
  exact zero_lt_one

/-- Refresh the same free link of both histories, leaving every other
field coordinate at the original value. -/
def updateBothHistoryLinks {N : ℕ} (q : Fin N → WilsonSlicePair a n)
    (j : Fin N) (e : Tile a n) (u v : SUtwo.El) : Fin N → WilsonSlicePair a n :=
  Function.update q j (Function.update (q j).1 e u,Function.update (q j).2 e v)

private theorem update_both_history_links_projections {N : ℕ}
    (q : Fin N → WilsonSlicePair a n) (j : Fin N) (e : Tile a n) (u v : SUtwo.El) :
    (fun i => (updateBothHistoryLinks q j e u v i).1) =
      Function.update (fun i => (q i).1) j (Function.update (q j).1 e u) ∧
    (fun i => (updateBothHistoryLinks q j e u v i).2) =
      Function.update (fun i => (q i).2) j (Function.update (q j).2 e v) := by
  constructor <;> funext i <;> by_cases h : i = j <;> simp [updateBothHistoryLinks,h]

private theorem update_both_history_links_elsewhere {N : ℕ}
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (j : Fin N) (e : Tile a n) (u v : SUtwo.El) (w : PinnedLink N a n)
    (ne : w ≠ (j.succ,e)) :
    pinnedHistoryLink p (updateBothHistoryLinks q j e u v) w = pinnedHistoryLink p q w := by
  rcases w with ⟨t,l⟩
  induction t using Fin.cases with
  | zero => rfl
  | succ k =>
    by_cases h : k = j
    · subst k
      have hl : l ≠ e := fun h => ne (by rw [h])
      simp [pinnedHistoryLink,updateBothHistoryLinks,hl]
    · simp [pinnedHistoryLink,updateBothHistoryLinks,h]

set_option maxHeartbeats 1200000 in
/-- The local near-match estimate pays a paired refresh in the original
surviving law. Its common mass is at least γ² times the conditional
incoming mass, with γ tending to one at small thermal contrast. -/
theorem buffered_paired_link_overlap_from_incident_chords
    {N : ℕ} (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (i : Fin (N+1)) (S : Finset (Tile a n))
    (U : ∀ r : ℕ, ShellInteriorField (pinnedStencilShell i S r) → Thread SUtwo a n)
    (radius : ℕ → ℕ) (k r : ℕ) (buffer : ∀ j < k, radius j+1 < r)
    (l : PinnedInteraction N a n) (cut : l ∈ pinnedCutInteractions (pinnedStencilShell i S r))
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) (he : (j.succ,e) ∈ pinnedInteractionSupport l)
    (A B C D : SUtwo.El) :
    let prior := Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.castSucc
    let next := q (nextHistoryRow j room)
    let W := wilsonMiddleWindow prior.1 (q j).1 next.1
    let V := wilsonMiddleWindow prior.2 (q j).2 next.2
    let edge : Edge (Site n) := (plane a 1 e.1,e.2.val)
    let s := middleLinkTransportedStaple β W edge A B
    let t := middleLinkTransportedStaple β V edge C D
    let price := (β*incidentStapleChordSum W V edge A B C D)^2/(1+‖s‖+‖t‖)
    let γ := 1 - √(1-Real.exp (-((8*max 1 Radial.K+2)*√price)))
    let m := SUtwo.probHaar.prod SUtwo.probHaar
    let d := fun z : SUtwo.El × SUtwo.El =>
      let fresh := updateBothHistoryLinks q j e (A⁻¹*z.1*B) (C⁻¹*z.2*D)
      contourSurvival (selectedStencilCharge β i S U ∘ radius) k (p,fresh) *
        wilsonHistoryDensity (wilsonDirectPairRow β) p fresh
    price ≤ 1 →
    γ^2*(∫ z,d z ∂m) ≤ ∫ z, min (d z) (d z.swap) ∂m := by
  intro prior next W V edge s t price γ m d small
  let P := middleLinkFrameWeight β p.1 (fun j => (q j).1) j e A B
  let Q := middleLinkFrameWeight β p.2 (fun j => (q j).2) j e C D
  let w := contourSurvival (selectedStencilCharge β i S U ∘ radius) k (p,q)
  have pb := middle_link_frame_weight_bm hβ p.1 (fun j => (q j).1) j e A B
  have qb := middle_link_frame_weight_bm hβ p.2 (fun j => (q j).2) j e C D
  have pp := middle_link_frame_weight_integral_pos hβ p.1 (fun j => (q j).1) j e A B
  have qp := middle_link_frame_weight_integral_pos hβ p.2 (fun j => (q j).2) j e C D
  have γ0 : 0 ≤ γ := by
    change 0 ≤ 1 - √(1-Real.exp (-((8*max 1 Radial.K+2)*√price)))
    exact sub_nonneg.mpr ((Real.sqrt_le_sqrt
      (sub_le_self 1 (Real.exp_pos _).le)).trans_eq Real.sqrt_one)
  have paid := wilson_middle_link_frame_near_overlap_from_incident_chords hn hβ p.1 p.2
    (fun j => (q j).1) (fun j => (q j).2) j room e A B C D
  have eq (j' : Fin (N+1)) :
      (Fin.cons (α := fun _ => WilsonSlicePair a n) p q j').1 =
      Fin.cons (α := fun _ => Leaf SUtwo a n) p.1 (fun j => (q j).1) j' ∧
      (Fin.cons (α := fun _ => WilsonSlicePair a n) p q j').2 =
      Fin.cons (α := fun _ => Leaf SUtwo a n) p.2 (fun j => (q j).2) j' := by
    induction j' using Fin.cases <;> exact ⟨rfl,rfl⟩
  simp only [← (eq j.castSucc).1,← (eq j.castSucc).2] at paid
  have localPay : γ ≤ ∫ u,min (P u/(∫ v,P v ∂SUtwo.probHaar))
      (Q u/(∫ v,Q v ∂SUtwo.probHaar)) ∂SUtwo.probHaar := paid small
  have swapPay := normalized_pair_swap_overlap_sq P Q pb qb
    (fun u => (middle_link_frame_weight_pos hβ _ _ _ _ _ _ u).le)
    (fun u => (middle_link_frame_weight_pos hβ _ _ _ _ _ _ u).le) pp qp γ0 localPay
  have w0 : 0 ≤ w := by
    unfold w contourSurvival
    apply Finset.prod_nonneg
    intro j _
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (selected_stencil_charge_nonneg β i S U (radius j) (p,q))))
  have dlaw (z : SUtwo.El × SUtwo.El) : d z = w*(P z.1*Q z.2) := by
    let fresh := updateBothHistoryLinks q j e (A⁻¹*z.1*B) (C⁻¹*z.2*D)
    have frozen := buffered_shell_preserves_survival_of_one_link β i S U radius k r buffer l cut p q fresh j e he
      (fun v hv => update_both_history_links_elsewhere p q j e _ _ v hv)
    have proj := update_both_history_links_projections q j e (A⁻¹*z.1*B) (C⁻¹*z.2*D)
    change contourSurvival (selectedStencilCharge β i S U ∘ radius) k (p,fresh) *
      wilsonHistoryDensity (wilsonDirectPairRow β) p fresh = _
    rw [frozen,paired_history_density_product β p fresh,proj.1,proj.2]
    rfl
  simp_rw [dlaw,← mul_min_of_nonneg _ _ w0,integral_const_mul,Prod.fst_swap,Prod.snd_swap]
  rw [integral_prod_mul]
  have h := mul_le_mul_of_nonneg_left swapPay w0
  exact (by rwa [mul_left_comm] at h)


end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Real Doeblin YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open Foundations.Substitutions.WilsonTick.Sphere (σ)
open Foundations.Substitutions.WilsonTick.Bridge (S3)
open scoped Quaternion BigOperators

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

/-- The exact native affinity is its angular midpoint deficit
plus the normalized radial change. The latter uses the radial
partition at the norm of the actual midpoint score. -/
theorem wilson_middle_link_log_affinity_split
    (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (p p' : Leaf SUtwo a n) (q q' : Fin N → Leaf SUtwo a n)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) (A B C D : SUtwo.El) :
    let W := wilsonMiddleWindow (Fin.cons (α := fun _ => Leaf SUtwo a n) p q j.castSucc)
      (q j) (q (nextHistoryRow j room))
    let V := wilsonMiddleWindow (Fin.cons (α := fun _ => Leaf SUtwo a n) p' q' j.castSucc)
      (q' j) (q' (nextHistoryRow j room))
    let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
    let s := middleLinkTransportedStaple β W l A B
    let t := middleLinkTransportedStaple β V l C D
    let m := (1/2:ℝ) • (s+t)
    let aff := ∫ u, Real.sqrt (middleLinkFrameDensity β p q j e A B u*
      middleLinkFrameDensity β p' q' j e C D u) ∂SUtwo.probHaar
    0 < aff ∧ -Real.log aff =
      (‖s‖+‖t‖)/2-‖m‖ +
        Real.log (Real.sqrt (Radial.A ‖s‖*Radial.A ‖t‖)/Radial.A ‖m‖) := by
  intro W V l s t m aff
  have first : aff = staplePartition m/(Real.sqrt (staplePartition s)*Real.sqrt (staplePartition t)) := by
    unfold aff
    rw [Bridge.haar_integral]
    let k := (σ Set.univ).toReal
    have k0 : 0 < k := Bridge.σ_univ_pos
    have eq (u : S3) :
        Real.sqrt (middleLinkFrameDensity β p q j e A B (Bridge.Φ u) *
          middleLinkFrameDensity β p' q' j e C D (Bridge.Φ u)) =
          k*Real.sqrt (normalizedStaple s u*normalizedStaple t u) := by
      rw [wilson_middle_link_frame_density_eq hn hβ p q j room e A B u,
        wilson_middle_link_frame_density_eq hn hβ p' q' j room e C D u]
      change √((k*normalizedStaple s u)*(k*normalizedStaple t u)) = _
      rw [show (k*normalizedStaple s u)*(k*normalizedStaple t u) =
        k^2*(normalizedStaple s u*normalizedStaple t u) by ring,
        Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq k0.le]
    simp_rw [eq,integral_const_mul,← mul_assoc]
    change k⁻¹*k*_ = _
    rw [inv_mul_cancel₀ k0.ne',one_mul]
    exact staple_affinity_eq_midpoint s t
  have S := staple_partition_pos s
  have T := staple_partition_pos t
  have M := staple_partition_pos m
  refine ⟨first ▸ div_pos M (mul_pos (Real.sqrt_pos.2 S) (Real.sqrt_pos.2 T)),?_⟩
  rw [first,Real.log_div M.ne' (mul_pos (Real.sqrt_pos.2 S) (Real.sqrt_pos.2 T)).ne',
    Real.log_mul (Real.sqrt_pos.2 S).ne' (Real.sqrt_pos.2 T).ne',
    Real.log_sqrt S.le,Real.log_sqrt T.le]
  let cap := (σ Set.univ).toReal*(2/Real.pi)
  have cap0 : 0 < cap := mul_pos Bridge.σ_univ_pos (by positivity)
  have logs (x : ℍ[ℝ]) :
      Real.log (staplePartition x) = Real.log cap + ‖x‖ + Real.log (Radial.A ‖x‖) := by
    rw [staple_partition_radial x]
    change Real.log (cap*(Real.exp ‖x‖*Radial.A ‖x‖)) = _
    rw [Real.log_mul cap0.ne' (mul_pos (Real.exp_pos _) (radial_partition_pos _)).ne',
      Real.log_mul (Real.exp_pos _).ne' (radial_partition_pos _).ne',Real.log_exp]
    ring
  rw [logs m,logs s,logs t,
    Real.log_div (Real.sqrt_pos.2 (mul_pos (radial_partition_pos _) (radial_partition_pos _))).ne'
      (radial_partition_pos _).ne',
    Real.log_sqrt (mul_nonneg (radial_partition_pos _).le (radial_partition_pos _).le),
    Real.log_mul (radial_partition_pos _).ne' (radial_partition_pos _).ne']
  ring

end
end Foundations.Substitutions.WilsonTick
