import Foundations.Substitutions.WilsonTick.RavelCriticalStrip

/-! # Clock-weighted Wilson smears and their uniform integral estimate -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set CompactlySupported
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

abbrev PairTest := C_c(Points 2, ℂ)

def inBox (p : ℕ) (t : PairTest) :=
  ∀ x ∈ tsupport t, ∀ i d, -((p:ℝ)+1) < x i d ∧ x i d < (p:ℝ)+1

theorem box_eventually (t : PairTest) {p : ℕ → ℕ} (hp : StrictMono p) :
    ∀ᶠ j in atTop, inBox (p j) t := by
  have a (i : Fin 2) (d : Axis) : ∀ᶠ j in atTop, ∀ x ∈ tsupport t,
      -((p j:ℝ)+1) < x i d ∧ x i d < (p j:ℝ)+1 := by
    obtain ⟨B,b⟩ := t.hasCompactSupport.isCompact.exists_bound_of_continuousOn
      (show Continuous (fun x : Points 2 => x i d) by fun_prop).continuousOn
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hp.tendsto_atTop).eventually_gt_atTop B]
      with j hj x hx
    change B < (p j:ℝ) at hj
    have h := b x hx
    rw [Real.norm_eq_abs] at h
    exact abs_lt.mp (h.trans_lt (by linarith))
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (a i))] with j h
  exact fun x hx i d => h i d x hx

abbrev PairKernel (g : GaugeGroup) (slope : ℝ) :=
  ∀ N p, (Fin 2 → Site (ravelLattice g slope N p)) → ℂ

def PairBound {g : GaugeGroup} {slope : ℝ} (A : PairKernel g slope) : Prop :=
  ∃ K > 0, ∀ᶠ N in atTop, ∀ p x, ‖A N p x‖ ≤ K

def clockKernel (g : GaugeGroup) (slope : ℝ) : PairKernel g slope :=
  fun N p x => let C := criticalFamily g slope
               clockWeight p (pairPlace C N p x) * C.finiteMoment N p traceLabels x

variable (A : PairKernel g slope)

def kernelSmear (A : PairKernel g slope) (N p : ℕ) (t : PairTest) :=
  let C := criticalFamily g slope
  (C.mesh N : ℂ) ^ (4*2) * ∑ x : Fin 2 → Site (C.period p * C.denominator N),
    t (pairPlace C N p x) * (A N p x)

theorem pairKernel_control (bd : PairBound A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (t : PairTest) (p : ℕ), inBox p t → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, ‖kernelSmear A N p t‖ ≤
        (‖∫ x, ((‖t x‖ : ℝ) : ℂ)‖ + ε) * K := by
  obtain ⟨K,kp,hK⟩ := bd
  refine ⟨K,kp.le,fun t p hp ε hε => ?_⟩
  let P : ℕ+ := ⟨2*p + 2, by omega⟩
  let C := criticalFamily g slope
  have htc : Continuous t := t.continuous
  have hsupp : ∀ x, ((‖t x‖ : ℝ) : ℂ) ≠ 0 → ∀ i a,
      -((P : ℝ) / 2) < x i a ∧ x i a < (P : ℝ) / 2 := by
    intro x hx i d
    have e := hp x (subset_tsupport _ (show t x ≠ 0 by intro h; apply hx; simp [h])) i d
    have z : (P:ℝ)/2 = (p:ℝ)+1 := by
      change ((2*p+2:ℕ):ℝ)/2 = _
      push_cast
      ring
    rw [z]
    exact e
  let B (N : ℕ) := (C.mesh N : ℂ) ^ (4*2) * ∑ x : Fin 2 → Site (C.period p * C.denominator N),
    ((‖t (WithLp.toLp 2 fun i => C.place N p (x i))‖ : ℝ) : ℂ)
  have hB : Tendsto B atTop (𝓝 (∫ x, ((‖t x‖ : ℝ) : ℂ))) := by
    have a := (riemann_tendsto P (fun x => ((‖t x‖ : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp htc.norm) hsupp).comp (tendsto_add_atTop_nat 1)
    simp only [Complex.ofReal_pow] at a
    exact a
  filter_upwards [hK, hB.norm.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with N hN hb
  let f (x : Fin 2 → Site (C.period p * C.denominator N)) :=
    t (WithLp.toLp 2 fun i => C.place N p (x i))
  have e : ‖B N‖ = ‖(C.mesh N : ℂ) ^ (4*2)‖ * ∑ x, ‖f x‖ := by
    unfold B f
    rw [norm_mul, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  change ‖(C.mesh N : ℂ) ^ (4*2) * ∑ x, f x * (A N p x)‖ ≤ _
  rw [norm_mul]
  calc
    _ ≤ ‖(C.mesh N : ℂ) ^ (4*2)‖ * ∑ x, ‖f x‖ * K := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hN p x) (norm_nonneg _)
    _ = ‖B N‖ * K := by rw [e, ← Finset.sum_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hb.le kp.le



theorem kernel_sub (N p : ℕ) (t s : PairTest) :
    kernelSmear A N p (t-s) = kernelSmear A N p t - kernelSmear A N p s := by
  simp [kernelSmear,sub_mul,Finset.sum_sub_distrib,mul_sub]

theorem kernel_add (N p : ℕ) (t s : PairTest) :
    kernelSmear A N p (t+s) = kernelSmear A N p t + kernelSmear A N p s := by
  simp [kernelSmear,add_mul,Finset.sum_add_distrib,mul_add]

theorem kernel_smul (N p : ℕ) (c : ℂ) (t : PairTest) :
    kernelSmear A N p (c • t) = c • kernelSmear A N p t := by
  simp only [kernelSmear,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show (c • t) (pairPlace _ _ _ x) = c * t (pairPlace _ _ _ x) from rfl]
  ring

abbrev clockSmear (g : GaugeGroup) (slope : ℝ) := kernelSmear (clockKernel g slope)

theorem clock_control (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (t : PairTest) (p : ℕ), inBox p t → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, ‖clockSmear g slope N p t‖ ≤
        (‖∫ x, ((‖t x‖ : ℝ) : ℂ)‖ + ε) * K := by
  exact pairKernel_control (clockKernel g slope) (critical_pair_bound hg hs)

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.clock_control
