import Foundations.Substitutions.WilsonTick.RavelCloverNativeProbe

/-! # The optimal half-lattice constant converges to the continuum spectral norm -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

variable {ι : Type} [Fintype ι]
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

open scoped InnerProductSpace

def ticks (N : ℕ) (t : ι → ℝ) := fun i => oddAddress N (t i)

theorem ticks_fit (L : Joint g slope m o F G) {t : ι → ℝ} (ht : ∀ i, 0 < t i) :
    ∀ᶠ a in nested, ∀ i, ticks (m a.2) t i + 2 ≤ (o a.1+1)*(m a.2+2) := by
  rw [eventually_all]
  intro i
  have far := L.meshMono.tendsto_atTop.comp nested_mesh
  have big := (tendsto_natCast_atTop_atTop (R := ℝ)).comp
    (L.volumeMono.tendsto_atTop.comp nested_volume)
  have u : Tendsto (fun a : ℕ × ℕ => (ticks (m a.2) t i:ℝ) / ((m a.2:ℝ)+2))
      nested (𝓝 (t i)) := (oddScale_tendsto (ht i).le).comp far
  have inv : Tendsto (fun a : ℕ × ℕ => ((m a.2:ℝ)+2)⁻¹) nested (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop.comp far
  have c : Tendsto (fun a : ℕ × ℕ => ((ticks (m a.2) t i:ℝ)+2) / ((m a.2:ℝ)+2))
      nested (𝓝 (t i)) := by
    simpa only [add_div, div_eq_mul_inv (2 : ℝ), mul_zero, add_zero] using u.add (inv.const_mul 2)
  filter_upwards [c.eventually (gt_mem_nhds (lt_add_one (t i))),big.eventually_ge_atTop (t i)]
    with a h b
  change t i ≤ (o a.1:ℝ) at b
  have d := (div_lt_iff₀ (by positivity : 0 < (m a.2:ℝ)+2)).mp
    (h.trans_le (add_le_add_left b 1))
  exact_mod_cast d.le

theorem entry_limit (L : Joint g slope m o F G) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun a : ℕ × ℕ => read g slope (m a.2) (o a.1)
      (oddAddress (m a.2) s + oddAddress (m a.2) t + 1)) nested (𝓝 (G (s+t))) := by
  apply CloverSplit.nested_limit (X := fun i j => read g slope (m j) (o i)
    (oddAddress (m j) s + oddAddress (m j) t + 1)) _ (L.volume _ (add_pos hs ht))
  filter_upwards [(tendsto_natCast_atTop_atTop.comp L.volumeMono.tendsto_atTop).eventually_gt_atTop
    (s+t)] with i hi
  change s+t < (o i:ℝ) at hi
  let J := fun j => oddScale s (m j) + oddScale t (m j) + 1
  have eq (j) : oddAddress (m j) s + oddAddress (m j) t + 1 = 2*J j+1 := by
    unfold oddAddress J
    omega
  simp_rw [eq]
  apply L.mesh (o i) (s+t) ⟨add_pos hs ht,by linarith⟩ J
  have inv : Tendsto (fun j => ((m j:ℝ)+2)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop.comp
      L.meshMono.tendsto_atTop
  have h := (((oddScale_tendsto hs.le).add (oddScale_tendsto ht.le)).comp
    L.meshMono.tendsto_atTop).add inv
  rw [add_zero] at h
  refine h.congr fun j => ?_
  simp only [Function.comp_apply,oddTraceTime,J]
  push_cast
  ring

def probeCost (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (t v : ι → ℝ) :=
  reflectedSum (read g slope N p) (ticks N t) v

theorem cost_limit (L : Joint g slope m o F G) (R : CloverSplit.Represents G ρ)
    (cut : HasEnergyCutoffs ρ) (t v : ι → ℝ) (ht : ∀ i, 0 < t i) :
    Tendsto (fun a : ℕ × ℕ => probeCost g slope (m a.2) (o a.1) t v) nested
      (𝓝 (‖∑ i, (v i : ℂ) • traceState cut (ht i)‖^2)) := by
  obtain ⟨_,_,_,_,e,_⟩ := R
  have eq : ‖∑ i, (v i : ℂ) • traceState cut (ht i)‖^2 =
      ∑ i, ∑ j, v i * v j * G (t i + t j) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow]
    refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ i, (v i : ℂ) • traceState cut (ht i))).symm.trans ?_
    simp only [sum_inner,inner_sum,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_smul_left,inner_smul_right,traceState_gram,e _ (add_pos (ht i) (ht j))]
    simp [mul_assoc,add_comm (t j) (t i),mul_left_comm]
  rw [eq]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (entry_limit L (ht i) (ht j)).const_mul (v i * v j)

theorem sharp_limit (hs : 0 ≤ slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (cut : HasEnergyCutoffs ρ)
    (t v : ι → ℝ) (ht : ∀ i, 0 < t i) :
    Tendsto (fun a : ℕ × ℕ => sInf (admissibleCost g slope (m a.2) (o a.1)
      (probe g slope (m a.2) (o a.1) (ticks (m a.2) t) v))) nested
      (𝓝 (‖∑ i, (v i : ℂ) • traceState cut (ht i)‖^2)) := by
  refine (cost_limit L R cut t v ht).congr' ?_
  filter_upwards [ticks_fit L ht] with a ha
  exact (sharp_probe (g := g) hs (m a.2) (o a.1) (ticks (m a.2) t) v
    (fun i => Nat.succ_pos _) ha).csInf_eq.symm

end
end Foundations.Substitutions.WilsonTick.CloverNative
