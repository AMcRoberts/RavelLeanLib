import Foundations.Substitutions.WilsonTick.RavelNearParallel
import Foundations.Substitutions.WilsonTick.RavelWilsonSolenoidSpectrum

/-! # Simultaneous loop transport in the full lattice L² norm -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Module
noncomputable section

private theorem loop_dist {K V : Type} [Group K] [MetricSpace V] (act : K → V → V)
    (mul : ∀ a b v, act (a*b) v = act a (act b v)) (one : ∀ v, act 1 v = v)
    (iso : ∀ a v w, dist (act a v) (act a w) = dist v w)
    (a b c d T : K) (v p q r s : V) (e t : ℝ)
    (ha : dist (act a p) v ≤ e) (hb : dist (act b q) p ≤ e)
    (hc : dist (act c q) r ≤ e) (hd : dist (act d r) v ≤ e)
    (ht : dist (act T v) s ≤ t) :
    dist (act (T * (a*(b*(c⁻¹*d⁻¹))) * T⁻¹) s) s ≤ 2*t + 4*e := by
  have inv (u : K) (x y : V) : dist (act u⁻¹ y) x = dist (act u x) y := by
    rw [← iso u,← mul,mul_inv_cancel,one,dist_comm]
  have step (u : K) (x y z : V) :
      dist (act u x) z ≤ dist x y + dist (act u y) z :=
    (dist_triangle _ (act u y) _).trans_eq (by rw [iso])
  simp only [mul]
  refine (step T _ v _).trans ?_
  refine (add_le_add ((step a _ p _).trans (add_le_add
    ((step b _ q _).trans (add_le_add
      ((step c⁻¹ _ r _).trans (add_le_add
        ((step d⁻¹ _ v _).trans (add_le_add ((inv T v s).trans_le ht)
          ((inv d r v).trans_le hd))) ((inv c q r).trans_le hc))) hb)) ha)) ht).trans_eq ?_
  ring

variable {g : GaugeGroup} {l : ℕ+}
private def rotateAll (a : Site l → g.image) (F : ColorL2 g l) : ColorL2 g l :=
  WithLp.toLp 2 fun y => (gaugeCore g).adjoint (a y) (F y)

private theorem rot_mul (a b : Site l → g.image) (F : ColorL2 g l) :
    rotateAll (a*b) F = rotateAll a (rotateAll b F) := by
  apply WithLp.ofLp_injective
  funext y
  exact (gaugeCore g).adjoint_mul (a y) (b y) (F y)

private theorem rot_one (F : ColorL2 g l) : rotateAll 1 F = F := by
  apply WithLp.ofLp_injective
  funext y
  exact (gaugeCore g).adjoint_one (F y)

private theorem rot_dist (a : Site l → g.image) (F H : ColorL2 g l) :
    dist (rotateAll a F) (rotateAll a H) = dist F H := by
  rw [dist_eq_norm,dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro y _
  let G := gaugeCore g
  change ‖G.adjoint (a y) (F y) - G.adjoint (a y) (H y)‖ ^ 2 = ‖F y - H y‖ ^ 2
  rw [← map_sub]
  exact congrArg (fun r : ℝ => r^2) (G.norm_adjoint (a y) (F y - H y))

private def atOffset (F : ColorL2 g l) (x : Site l) : ColorL2 g l :=
  WithLp.toLp 2 fun y => F (x+y)

private def rowLink (U : Configuration g l) (x : Site l) (i : Axis) :=
  fun y => U (x+y,i)

private theorem step_dist (U : Configuration g l) (F : ColorL2 g l) (x : Site l) (i : Axis) :
    dist (rotateAll (rowLink U x i) (atOffset F (x + Pi.single i 1))) (atOffset F x) ≤
      ‖colorGradient U F‖ := by
  apply le_trans _ (PiLp.norm_apply_le (colorGradient U F) i)
  rw [dist_eq_norm]
  apply le_of_eq
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  apply Fintype.sum_equiv (Equiv.addLeft x)
  intro y
  let G := gaugeCore g
  change ‖G.adjoint (U (x+y,i)) (F (x + Pi.single i 1 + y)) - F (x+y)‖ ^ 2 =
    ‖G.adjoint (U (x+y,i)) (F (x+y + Pi.single i 1)) - F (x+y)‖ ^ 2
  rw [add_right_comm x (Pi.single i 1) y]

private theorem path_dist (U : Configuration g l) (F : ColorL2 g l) (x : Site l) (p : List Axis) :
    dist (rotateAll (fun y => orderedTransport (shiftConf y U) x p)
      (atOffset F (x + pathOffset l p))) (atOffset F x) ≤ p.length * ‖colorGradient U F‖ := by
  induction p generalizing x with
  | nil =>
    have h : x + pathOffset l [] = x := by simp [pathOffset]
    rw [h]
    change dist (rotateAll 1 (atOffset F x)) (atOffset F x) ≤ _
    simp [rot_one]
  | cons i p ih =>
    let z := x + Pi.single i 1
    let b := fun y => orderedTransport (shiftConf y U) z p
    have eq : x + pathOffset l (i::p) = z + pathOffset l p := by
      unfold z
      rw [add_assoc]; rfl
    rw [eq]
    change dist (rotateAll (rowLink U x i * b) (atOffset F (z + pathOffset l p))) _ ≤ _
    rw [rot_mul,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    apply (dist_triangle _ (rotateAll (rowLink U x i) (atOffset F z)) _).trans
    rw [rot_dist]
    exact add_le_add (ih z) (step_dist U F x i)

/-- All basepoints at once, charging each passage down the spine twice. -/
theorem spine_loop_energy (U : Configuration g l) (F : ColorL2 g l) (j : Fin l.val) :
    (∑ y : Site l, ‖(gaugeCore g).adjoint (spineHolonomies (shiftConf y U) j) (F y) - F y‖ ^ 2)
      ≤ (2*(j.val:ℝ)+4)^2 * ‖colorGradient U F‖^2 := by
  let x := tsite l j.val
  let T := fun y => spineTransport (shiftConf y U) j.val
  have start : dist (rotateAll T (atOffset F x)) F ≤ j.val * ‖colorGradient U F‖ := by
    have ep (n : ℕ) : pathOffset l (List.replicate n timeAxis) = tsite l n := by
      induction n with
      | zero => simp [pathOffset,tsite]
      | succ n ih =>
        rw [List.replicate_succ]
        change (Pi.single timeAxis 1 : Site l) + pathOffset l (List.replicate n timeAxis) = _
        rw [ih,tsite,tsite,← Pi.single_add,Nat.cast_succ,add_comm]
    have z : atOffset F 0 = F := by
      apply WithLp.ofLp_injective
      funext y
      change F (0+y) = F y
      rw [zero_add]
    have h := path_dist U F 0 (List.replicate j.val timeAxis)
    rw [ep,zero_add,z,List.length_replicate] at h
    exact h
  have hc := step_dist U F (x + Pi.single timeAxis 1) 0
  rw [add_right_comm x (Pi.single timeAxis 1) (Pi.single (0:Axis) 1)] at hc
  have h := loop_dist (K := Site l → g.image) (V := ColorL2 g l)
    rotateAll rot_mul rot_one rot_dist (rowLink U x 0)
    (rowLink U (x + Pi.single (0:Axis) 1) timeAxis)
    (rowLink U (x + Pi.single timeAxis 1) 0) (rowLink U x timeAxis) T
    (atOffset F x) _ _ _ F _ _ (step_dist U F x 0) (step_dist U F _ timeAxis)
    hc (step_dist U F x timeAxis) start
  rw [dist_eq_norm,← mul_assoc (2:ℝ) (j.val:ℝ),← add_mul] at h
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [PiLp.norm_sq_eq_of_L2,mul_pow] at h2
  exact h2

def spineCost {l : ℕ+} (I : Finset (Fin l.val)) : ℝ :=
  ∑ j ∈ I, (2*(j.val:ℝ)+4)^2

private theorem detect_color (G : YM.Gauge) {ι : Type} (W : ι → G.El)
    (I : Finset ι) {ε : ℝ} (he : 0 < ε)
    (h : ¬ ∃ v : G.Color, ‖v‖ = 1 ∧ ∀ j ∈ I, dist (G.adjoint (W j) v) v < ε)
    (v : G.Color) :
    ε^2 * ‖v‖^2 ≤ ∑ j ∈ I, ‖G.adjoint (W j) v - v‖^2 := by
  by_cases hz : v = 0
  · simp [hz]
  have hv := norm_pos_iff.mpr hz
  push Not at h
  obtain ⟨j,hj,b⟩ := h (‖v‖⁻¹ • v)
    (by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hv.ne'])
  rw [dist_eq_norm,map_smul,← smul_sub,norm_smul,norm_inv,norm_norm,
    inv_mul_eq_div,le_div_iff₀ hv] at b
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) b 2).trans
    (Finset.single_le_sum (f := fun i => ‖G.adjoint (W i) v - v‖^2)
      (fun _ _ => sq_nonneg _) hj)

/-- Only the sites with a near-parallel direction are excluded from this
coercivity estimate. No restriction on the field at those sites is imposed. -/
theorem local_coercivity (U : Configuration g l) (F : ColorL2 g l)
    (I : Finset (Fin l.val)) {ε : ℝ} (he : 0 < ε)
    (S : Finset (Site l)) (hs : ∀ y ∈ S, shiftConf y U ∉ nearParallel g l I ε) :
    ε^2 * (∑ y ∈ S, ‖F y‖^2) ≤ spineCost (l := l) I * ‖colorGradient U F‖^2 := by
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun y hy =>
    detect_color (gaugeCore g) (spineHolonomies (shiftConf y U)) I he (hs y hy) (F y))).trans ?_
  rw [Finset.sum_comm,spineCost,Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun _ _ _ => sq_nonneg _)).trans (spine_loop_energy U F j)

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.local_coercivity
