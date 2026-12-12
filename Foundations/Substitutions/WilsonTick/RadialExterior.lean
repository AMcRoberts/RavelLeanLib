import Foundations.Substitutions.WilsonTick.Radial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Set Real
open scoped BigOperators

noncomputable section

private theorem cosh_le_one_add_sq_exp_abs (x : ℝ) :
    Real.cosh x ≤ 1+x^2*Real.exp |x| := by
  have bound (t : ℝ) (ht : |t| ≤ 1) : Real.exp t ≤ 1+t+t^2 := by
    have h := Real.norm_exp_sub_one_sub_id_le (by simpa only [Real.norm_eq_abs] using ht)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,sq_abs] at h
    linarith only [(le_abs_self _).trans h]
  by_cases h : |x| ≤ 1
  · have xp := bound x h
    have xn := bound (-x) (by simpa only [abs_neg] using h)
    have high := mul_le_mul_of_nonneg_left (Real.one_le_exp (abs_nonneg x)) (sq_nonneg x)
    rw [Real.cosh_eq]
    nlinarith only [xp,xn,high]
  · have x2 : 1 ≤ x^2 := by
      rw [← sq_abs x]
      exact (by norm_num : (1:ℝ) ≤ 1^2).trans
        (pow_le_pow_left₀ zero_le_one (le_of_not_ge h) 2)
    have p := Real.exp_le_exp.mpr (le_abs_self x)
    have q := Real.exp_le_exp.mpr (neg_le_abs x)
    have h := mul_le_mul_of_nonneg_right x2 (Real.exp_nonneg |x|)
    rw [Real.cosh_eq]
    nlinarith only [p,q,h]

private theorem radial_exp_half_moment (k : ℝ) (hk : 1 ≤ k) :
    (∫ v in (0:ℝ)..2,Real.exp (k*v/2)*Radial.rad k v) ≤ Radial.K*Radial.A k :=
  (div_le_iff₀ (Radial.A_pos hk)).mp (Radial.moment_bound hk)

/-- At a strong common center the native concentration contributes
quadratically at the relative-strength scale to the log-affinity. -/
theorem radial_midpoint_affinity_le_relative_square
    (k d : ℝ) (hk : 1 ≤ k) (hd : |d| ≤ k/4) :
    Real.sqrt (Radial.A (k+d)*Radial.A (k-d)) ≤
      Real.exp (32*Radial.K*(d/k)^2)*Radial.A k := by
  have kp : 0 < k := zero_lt_one.trans_le hk
  have hd₁ : d ≤ k/4 := (le_abs_self _).trans hd
  have hd₂ : -d ≤ k/4 := (neg_le_abs _).trans hd
  have p (v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 2) :
      Real.cosh (d*v)*Radial.rad k v ≤
        (1+32*(d/k)^2*Real.exp (k*v/2))*Radial.rad k v := by
    refine mul_le_mul_of_nonneg_right ((cosh_le_one_add_sq_exp_abs (d*v)).trans ?_)
      (Radial.rad_nonneg k v)
    have he : |d*v| ≤ k*v/4 := by
      rw [abs_mul,abs_of_nonneg hv.1]
      exact (mul_le_mul_of_nonneg_right hd hv.1).trans_eq (by ring)
    have p2 := Real.pow_div_factorial_le_exp (x := k*v/4) (div_nonneg (mul_nonneg kp.le hv.1) (by norm_num)) 2
    norm_num at p2
    have u : (d*v)^2 ≤ 32*(d/k)^2*Real.exp (k*v/4) := by
      have h := mul_le_mul_of_nonneg_left p2 (show 0 ≤ 32*(d/k)^2 by positivity)
      refine le_trans ?_ h
      apply le_of_eq
      field_simp [kp.ne']
      ring
    have first : (d*v)^2*Real.exp |d*v| ≤ 32*(d/k)^2*Real.exp (k*v/2) := by
      calc
        _ ≤ (32*(d/k)^2*Real.exp (k*v/4))*Real.exp (k*v/4) :=
          mul_le_mul u (Real.exp_le_exp.2 he) (Real.exp_nonneg _) (by positivity)
        _ = _ := by
          rw [mul_assoc,← Real.exp_add]; congr 2; ring
    linarith only [first]
  have lo (v : ℝ) :
      Real.cosh (d*v)*Radial.rad k v =
        (Radial.rad (k+d) v+Radial.rad (k-d) v)/2 := by
    unfold Radial.rad
    rw [Real.cosh_eq]
    simp only [show -((k+d)*v) = -(k*v)+-(d*v) by ring,
      show -((k-d)*v) = -(k*v)+d*v by ring,Real.exp_add]
    ring
  have ai (s : ℝ) := (Radial.rad_cont s).intervalIntegrable (μ := volume) 0 2
  have h := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 2)
    (Radial.rad_int k _ (by fun_prop))
    (Radial.rad_int k _ (by fun_prop)) p
  have arith : (Radial.A (k+d)+Radial.A (k-d))/2 ≤
      (1+32*Radial.K*(d/k)^2)*Radial.A k := by
    have ev (v : ℝ) : (1+32*(d/k)^2*Real.exp (k*v/2))*Radial.rad k v =
        Radial.rad k v+32*(d/k)^2*(Real.exp (k*v/2)*Radial.rad k v) := by ring
    simp_rw [lo,ev] at h
    rw [intervalIntegral.integral_div,intervalIntegral.integral_add (ai _) (ai _),
      intervalIntegral.integral_add (ai _) ((Radial.rad_int k _ (by fun_prop)).const_mul _),
      intervalIntegral.integral_const_mul] at h
    change (Radial.A (k+d)+Radial.A (k-d))/2 ≤
      Radial.A k+32*(d/k)^2*(∫ v in (0:ℝ)..2,Real.exp (k*v/2)*Radial.rad k v) at h
    have bound := mul_le_mul_of_nonneg_left (radial_exp_half_moment k hk)
      (show 0 ≤ 32*(d/k)^2 by positivity)
    exact h.trans ((add_le_add_right bound (Radial.A k)).trans_eq (by ring))
  have apos (s : ℝ) : 0 ≤ Radial.A s := intervalIntegral.integral_nonneg
    (by norm_num : (0:ℝ) ≤ 2) (fun v _ => Radial.rad_nonneg s v)
  have geometric : Real.sqrt (Radial.A (k+d)*Radial.A (k-d)) ≤
      (Radial.A (k+d)+Radial.A (k-d))/2 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (div_nonneg (add_nonneg (apos _) (apos _)) (by norm_num))).mp
    rw [Real.sq_sqrt (mul_nonneg (apos _) (apos _))]
    nlinarith only [sq_nonneg (Radial.A (k+d)-Radial.A (k-d))]
  refine geometric.trans (arith.trans ?_)
  have e := Real.add_one_le_exp (32*Radial.K*(d/k)^2)
  exact mul_le_mul_of_nonneg_right (by linarith only [e]) (apos k)

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Set Real
open scoped BigOperators

noncomputable section

theorem exterior_radial_partition_antitone : Antitone Radial.A := by
  intro r s hrs
  unfold Radial.A
  apply intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 2)
    ((Radial.rad_cont s).intervalIntegrable _ _) ((Radial.rad_cont r).intervalIntegrable _ _)
  intro u hu
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hrs hu.1])) (Real.sqrt_nonneg _)

theorem exterior_radial_partition_pos (s : ℝ) : 0 < Radial.A s :=
  (Radial.A_pos (le_max_right s 1)).trans_le (exterior_radial_partition_antitone (le_max_left s 1))

private theorem radial_exterior_partition_at_zero : Radial.A 0 ≤ 2 := by
  unfold Radial.A
  have b := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 2)
    ((Radial.rad_cont 0).intervalIntegrable _ _) ((continuous_const : Continuous (fun _ : ℝ => (1:ℝ))).intervalIntegrable (μ := volume) 0 2) (fun v hv => by
      simp only [Radial.rad,neg_zero,zero_mul,Real.exp_zero,one_mul]
      apply Real.sqrt_le_iff.mpr
      exact ⟨zero_le_one,by nlinarith only [sq_nonneg (v-1)]⟩)
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] using b

private theorem radial_exterior_partition_floor (s : ℝ) (s0 : 0 ≤ s) :
    Real.exp (-1)/(4*(1+s)^2) ≤ Radial.A s := by
  let r := max s 1
  have r1 : 1 ≤ r := le_max_right _ _
  have r0 : 0 < r := zero_lt_one.trans_le r1
  have rcap : r ≤ 1+s := max_le (by linarith) (by linarith)
  let δ := 1/(2*r)
  have d0 : 0 ≤ δ := by unfold δ; positivity
  have d1 : δ ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2*r)).mpr (by linarith)
  have droot : δ ≤ Real.sqrt δ := by
    apply (sq_le_sq₀ d0 (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt d0,pow_two]
    exact (mul_le_mul_of_nonneg_left d1 d0).trans_eq (mul_one _)
  have low := Radial.A_lower r1
  change Real.exp (-1)*δ*Real.sqrt δ ≤ Radial.A r at low
  have value : Real.exp (-1)/(4*r^2) = Real.exp (-1)*δ*δ := by
    unfold δ
    field_simp [r0.ne']
    ring
  calc
    _ ≤ Real.exp (-1)/(4*r^2) := div_le_div_of_nonneg_left (Real.exp_nonneg _)
      (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r0.le rcap 2) (by norm_num))
    _ ≤ Real.exp (-1)*δ*Real.sqrt δ :=
      value.le.trans (mul_le_mul_of_nonneg_left droot (by positivity))
    _ ≤ _ := low.trans (exterior_radial_partition_antitone (le_max_left _ _))

theorem continuous_exterior_radial_partition : Continuous Radial.A := by
  have hf : Continuous (Function.uncurry Radial.rad) := by
    unfold Function.uncurry Radial.rad
    fun_prop
  have hc := continuous_parametric_integral_of_continuous (μ := (volume : Measure ℝ))
    hf (isCompact_Icc (a := (0:ℝ)) (b := 2))
  convert hc using 1
  funext r
  unfold Radial.A
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2)]
  have eq : (∫ v in Set.Ioc (0:ℝ) 2,Radial.rad r v) =
      ∫ v in Set.Icc (0:ℝ) 2,Radial.rad r v :=
    integral_Icc_eq_integral_Ioc.symm
  exact eq

/-- Concentration loss at a common center. The angular change of an
actual staple is charged separately by its midpoint norm deficit. -/
def wilsonExteriorRadialLoss (s t : ℝ) : ℝ :=
  Real.log (Real.sqrt (Radial.A s*Radial.A t)/Radial.A ((s+t)/2))

private theorem radial_loss_le_weak_envelope (β s t : ℝ) (β0 : 0 ≤ β)
    (s0 : 0 ≤ s) (t0 : 0 ≤ t) (sb : s ≤ 6*β) (tb : t ≤ 6*β) :
    wilsonExteriorRadialLoss s t ≤ Real.log 8+1+2*Real.log (1+6*β) := by
  let m := (s+t)/2
  have m0 : 0 ≤ m := by unfold m; positivity
  have mB : m ≤ 6*β := by unfold m; linarith only [sb,tb]
  have mP : 0 < Radial.A m := exterior_radial_partition_pos m
  have top (r : ℝ) (r0 : 0 ≤ r) : Radial.A r ≤ 2 :=
    (exterior_radial_partition_antitone r0).trans radial_exterior_partition_at_zero
  have upper : Real.sqrt (Radial.A s*Radial.A t) ≤ 2 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).mp
    rw [Real.sq_sqrt (by
      exact mul_nonneg (exterior_radial_partition_pos _).le (exterior_radial_partition_pos _).le)]
    have h : Radial.A s*Radial.A t ≤ (2:ℝ)*2 :=
      mul_le_mul (top s s0) (top t t0) (exterior_radial_partition_pos _).le (by norm_num)
    simpa only [pow_two] using h
  have lower : Real.exp (-1)/(4*(1+6*β)^2) ≤ Radial.A m :=
    (div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith only [mB]) 2)
        (by norm_num))).trans (radial_exterior_partition_floor m m0)
  let C := Real.log 8+1+2*Real.log (1+6*β)
  have den : 0 < 1+6*β := by positivity
  have ex : Real.exp C = 8*Real.exp 1*(1+6*β)^2 := by
    unfold C
    rw [Real.exp_add,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 8),
      show 2*Real.log (1+6*β) = Real.log (1+6*β)+Real.log (1+6*β) by ring,
      Real.exp_add,Real.exp_log den,pow_two]
  have ratio : Real.sqrt (Radial.A s*Radial.A t)/Radial.A m ≤ Real.exp C := by
    rw [div_le_iff₀ mP]
    refine upper.trans ?_
    have h := mul_le_mul_of_nonneg_left lower (Real.exp_nonneg C)
    refine le_trans ?_ h
    rw [ex,Real.exp_neg]
    field_simp [den.ne']
    norm_num
  exact (Real.log_le_log (div_pos (Real.sqrt_pos.2
    (mul_pos (exterior_radial_partition_pos _) (exterior_radial_partition_pos _))) mP) ratio).trans_eq
      (Real.log_exp _)

/-- The radial price is quadratic on strong nearby staples. On weak
staples it grows logarithmically with the bare coupling. Both cases
are paid by the original sum of native plaquette deficits. -/
theorem radial_loss_le_native_price
    (β r s D P Q : ℝ) (β2 : 2 ≤ β) (D1 : 1 ≤ D) (D6 : D ≤ 6)
    (r0 : 0 ≤ r) (s0 : 0 ≤ s) (rB : r ≤ β*D) (sB : s ≤ β*D)
    (P0 : 0 ≤ P) (Q0 : 0 ≤ Q)
    (rDef : β*D-r ≤ β*P) (sDef : β*D-s ≤ β*Q) :
    wilsonExteriorRadialLoss r s ≤
      (32*Radial.K + 4*(Real.log 8+1+2*Real.log (1+6*β)))*(P+Q) := by
  let v := P+Q
  let C := Real.log 8+1+2*Real.log (1+6*β)
  let k := (r+s)/2
  let d := (r-s)/2
  have β0 : 0 ≤ β := by linarith only [β2]
  have v0 : 0 ≤ v := add_nonneg P0 Q0
  have K0 : 0 ≤ Radial.K := by unfold Radial.K; positivity
  have C0 : 0 ≤ C := by
    unfold C
    have h := Real.log_nonneg (by linarith only [β0] : 1 ≤ 1+6*β)
    linarith only [h,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 8)]
  by_cases hv : v ≤ 1/4
  · have km : β/2 ≤ k := by
      have scale := mul_le_mul_of_nonneg_left hv β0
      have d := mul_le_mul_of_nonneg_left D1 β0
      unfold k
      dsimp only [v] at scale
      nlinarith only [scale,rDef,sDef,d,β0]
    have k1 : 1 ≤ k := by linarith only [km,β2]
    have delta : |d| ≤ β*v/2 := by
      apply abs_le.mpr
      have p := mul_nonneg β0 P0
      have q := mul_nonneg β0 Q0
      unfold d v
      constructor <;> nlinarith only [rB,sB,rDef,sDef,p,q]
    have dK : |d| ≤ k/4 := by
      have stronger : 7*β/8 ≤ k := by
        have scale := mul_le_mul_of_nonneg_left hv β0
        have d := mul_le_mul_of_nonneg_left D1 β0
        unfold k
        dsimp only [v] at scale
        nlinarith only [scale,rDef,sDef,d,β0]
      have t := mul_le_mul_of_nonneg_left hv β0
      linarith only [delta,t,stronger,β0]
    have cost : (d/k)^2 ≤ v := by
      have kp : 0 < k := by linarith only [k1]
      have le : |d/k| ≤ v := by
        rw [abs_div,abs_of_pos kp]
        apply (div_le_iff₀ kp).mpr
        exact delta.trans (by nlinarith only [mul_le_mul_of_nonneg_left km v0])
      have sq := pow_le_pow_left₀ (abs_nonneg _) le 2
      rw [sq_abs] at sq
      exact sq.trans (by nlinarith only [mul_nonneg v0 (show 0 ≤ 1-v by linarith)])
    have radial := radial_midpoint_affinity_le_relative_square k d k1 dK
    have sume : k+d = r := by unfold k d; ring
    have diffe : k-d = s := by unfold k d; ring
    rw [sume,diffe] at radial
    have pos : 0 < Real.sqrt (Radial.A r*Radial.A s) / Radial.A k :=
      div_pos (Real.sqrt_pos.2 (mul_pos (exterior_radial_partition_pos _)
        (exterior_radial_partition_pos _))) (exterior_radial_partition_pos k)
    have loss : wilsonExteriorRadialLoss r s ≤ 32*Radial.K*(d/k)^2 := by
      exact (Real.log_le_log pos
        ((div_le_iff₀ (exterior_radial_partition_pos k)).mpr radial)).trans_eq (Real.log_exp _)
    refine loss.trans ((mul_le_mul_of_nonneg_left cost (by positivity)).trans ?_)
    change 32*Radial.K*v ≤ (32*Radial.K+4*C)*v
    nlinarith only [mul_nonneg (show 0 ≤ 4*C by positivity) v0]
  · have rcap := rB.trans ((mul_le_mul_of_nonneg_left D6 β0).trans_eq (mul_comm _ _))
    have scap := sB.trans ((mul_le_mul_of_nonneg_left D6 β0).trans_eq (mul_comm _ _))
    have loose : wilsonExteriorRadialLoss r s ≤ C :=
      radial_loss_le_weak_envelope β r s β0 r0 s0 rcap scap
    have h := mul_le_mul_of_nonneg_left (le_of_not_ge hv) C0
    refine loose.trans ?_
    change C ≤ (32*Radial.K+4*C)*v
    nlinarith only [h,mul_nonneg K0 v0]

end
end Foundations.Substitutions.WilsonTick
