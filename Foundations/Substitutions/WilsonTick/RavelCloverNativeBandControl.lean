import Foundations.Substitutions.WilsonTick.RavelCloverNativeDenseConstruction

/-! # Four-dimensional Wilson quadrature for bounded kernels at every arity -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Bands
open CompactlySupported
open scoped InnerProductSpace
variable {d : ℕ}


abbrev Probe (d : ℕ) := C_c(Points d, ℂ)

def locate (C : WilsonFamily g) (N p : ℕ) (x : Fin d → Site (C.period p * C.denominator N)) :
    Points d := WithLp.toLp 2 fun i => C.place N p (x i)

def inBox (p : ℕ) (t : (Probe d)) :=
  ∀ x ∈ tsupport t, ∀ i ax, -((p:ℝ)+1) < x i ax ∧ x i ax < (p:ℝ)+1

theorem box_eventually (t : (Probe d)) {p : ℕ → ℕ} (hp : StrictMono p) :
    ∀ᶠ j in atTop, inBox (p j) t := by
  have a (i : Fin d) (ax : Axis) : ∀ᶠ j in atTop, ∀ x ∈ tsupport t,
      -((p j:ℝ)+1) < x i ax ∧ x i ax < (p j:ℝ)+1 := by
    obtain ⟨B,b⟩ := t.hasCompactSupport.isCompact.exists_bound_of_continuousOn
      (show Continuous (fun x : Points d => x i ax) by fun_prop).continuousOn
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hp.tendsto_atTop).eventually_gt_atTop B]
      with j hj x hx
    change B < (p j:ℝ) at hj
    have h := b x hx
    rw [Real.norm_eq_abs] at h
    exact abs_lt.mp (h.trans_lt (by linarith))
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (a i))] with j h
  exact fun x hx i ax => h i ax x hx

abbrev Kernel (g : GaugeGroup) (slope : ℝ) (d : ℕ) :=
  ∀ N p, (Fin d → Site (ravelLattice g slope N p)) → ℂ

def Bounded {g : GaugeGroup} {slope : ℝ} (A : Kernel g slope d) : Prop :=
  ∃ K > 0, ∀ᶠ N in atTop, ∀ p x, ‖A N p x‖ ≤ K

variable (A : Kernel g slope d)

def kernelSmear (A : Kernel g slope d) (N p : ℕ) (t : (Probe d)) :=
  let C := family g slope
  (C.mesh N : ℂ) ^ (4*d) * ∑ x : Fin d → Site (C.period p * C.denominator N),
    t (locate C N p x) * (A N p x)

theorem kernel_control (bd : Bounded A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (t : (Probe d)) (p : ℕ), inBox p t → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, ‖kernelSmear A N p t‖ ≤
        (‖∫ x, ((‖t x‖ : ℝ) : ℂ)‖ + ε) * K := by
  obtain ⟨K,kp,hK⟩ := bd
  refine ⟨K,kp.le,fun t p hp ε hε => ?_⟩
  let P : ℕ+ := ⟨2*p + 2, by omega⟩
  let C := family g slope
  have htc : Continuous t := t.continuous
  have hsupp : ∀ x, ((‖t x‖ : ℝ) : ℂ) ≠ 0 → ∀ i a,
      -((P : ℝ) / 2) < x i a ∧ x i a < (P : ℝ) / 2 := by
    intro x hx i ax
    have e := hp x (subset_tsupport _ (show t x ≠ 0 by intro h; apply hx; simp [h])) i ax
    have z : (P:ℝ)/2 = (p:ℝ)+1 := by
      change ((2*p+2:ℕ):ℝ)/2 = _
      push_cast
      ring
    rw [z]
    exact e
  let B (N : ℕ) := (C.mesh N : ℂ) ^ (4*d) * ∑ x : Fin d → Site (C.period p * C.denominator N),
    ((‖t (WithLp.toLp 2 fun i => C.place N p (x i))‖ : ℝ) : ℂ)
  have hB : Tendsto B atTop (𝓝 (∫ x, ((‖t x‖ : ℝ) : ℂ))) := by
    have a := (riemann_tendsto P (fun x => ((‖t x‖ : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp htc.norm) hsupp).comp (tendsto_add_atTop_nat 1)
    simp only [Complex.ofReal_pow] at a
    exact a
  filter_upwards [hK, hB.norm.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with N hN hb
  let f (x : Fin d → Site (C.period p * C.denominator N)) :=
    t (WithLp.toLp 2 fun i => C.place N p (x i))
  have e : ‖B N‖ = ‖(C.mesh N : ℂ) ^ (4*d)‖ * ∑ x, ‖f x‖ := by
    unfold B f
    rw [norm_mul, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  change ‖(C.mesh N : ℂ) ^ (4*d) * ∑ x, f x * (A N p x)‖ ≤ _
  rw [norm_mul]
  calc
    _ ≤ ‖(C.mesh N : ℂ) ^ (4*d)‖ * ∑ x, ‖f x‖ * K := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hN p x) (norm_nonneg _)
    _ = ‖B N‖ * K := by rw [e, ← Finset.sum_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hb.le kp.le



theorem kernel_sub (N p : ℕ) (t s : (Probe d)) :
    kernelSmear A N p (t-s) = kernelSmear A N p t - kernelSmear A N p s := by
  simp [kernelSmear,sub_mul,Finset.sum_sub_distrib,mul_sub]

theorem kernel_add (N p : ℕ) (t s : (Probe d)) :
    kernelSmear A N p (t+s) = kernelSmear A N p t + kernelSmear A N p s := by
  simp [kernelSmear,add_mul,Finset.sum_add_distrib,mul_add]

theorem kernel_smul (N p : ℕ) (c : ℂ) (t : (Probe d)) :
    kernelSmear A N p (c • t) = c • kernelSmear A N p t := by
  simp only [kernelSmear,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show (c • t) (locate _ _ _ x) = c * t (locate _ _ _ x) from rfl]
  ring


end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
