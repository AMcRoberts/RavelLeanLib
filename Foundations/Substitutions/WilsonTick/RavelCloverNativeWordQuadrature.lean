import Foundations.Substitutions.WilsonTick.RavelTraceQuadrature
import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordShift

/-! # Two interleaved reflection forms for an arbitrary translated Wilson word -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

variable {N p n : ℕ}

theorem word_form (hs : 0 ≤ slope) {x : Sites g slope N p n} {k : ℕ}
    (room : Room g slope N p x k) (d m : ℕ) (hd : 2 ≤ d)
    (fit : ∀ i : Fin m, 2*i.val+(d-2) ≤ k) :
    cutForm (fun j => costAt g slope N p x (j-2)) d m := by
  intro v
  let u := fun i : Fin m => 2*i.val+(d-2)
  let X := fun i => word g slope N p (advance x (u i))
  have cx (i) : Continuous (X i) := word_cont _ _ _ _ _
  let W := ravelWilsonFamily g slope
  let μ := law g slope N p
  have : IsFiniteMeasure μ := by
    have : IsProbabilityMeasure W.haar := W.probability
    change IsFiniteMeasure (wilsonLaw g (ravelLattice g slope N p) (W.beta N p) W.haar)
    infer_instance
  have eq (i j : Fin m) :
      reflForm μ (X i) (X j) = costAt g slope N p x (i.val+j.val+d-2) :=
    shifted_entry room (fit i) (fit j) (by unfold u; omega)
  have pos := pairing_nonneg (g := g) hs N p
    (Y := fun U => ∑ i, v i * X i U) (continuous_finsetSum _ fun i _ => (cx i).const_mul _)
  refine pos.trans_eq ((SlicePacket.weighted_form μ X X cx cx v).trans ?_)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [eq]
  ring

theorem word_quadrature (hs : 0 ≤ slope) {x : Sites g slope N p n} {m : ℕ}
    (room : Room g slope N p x (2*m+2)) :
    ∃ d : ℕ, ∃ r w : Fin d → ℝ, (∀ i, 0 ≤ r i) ∧ (∀ i, 0 ≤ w i) ∧
      ∀ k : ℕ, k ≤ 2*m → costAt g slope N p x (k+1) = ∑ i, w i * r i^k := by
  obtain ⟨d,r,w,hr,hw,e⟩ := cut_quadrature (m := m+1) (by omega)
    (word_form hs room 2 _ le_rfl (fun i => by omega))
    (word_form hs room 3 _ (by decide) (fun i => by omega))
  refine ⟨d,r,fun i => w i * r i,hr,fun i => mul_nonneg (hw i) (hr i),fun k hk => ?_⟩
  have b := e k (by omega)
  rw [show k+3-2=k+1 by omega] at b
  exact b.trans (Finset.sum_congr rfl fun i _ => by rw [pow_succ',mul_assoc])

theorem cost_bound (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (x : Sites g slope N p n) (k : ℕ) :
    costAt g slope N p x k ≤ (24^2 * scale g slope N p ^ 2)^n := by
  let μ := law g slope N p
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure μ := by
    have : IsProbabilityMeasure W.haar := W.probability
    change IsProbabilityMeasure (wilsonLaw g (ravelLattice g slope N p) (W.beta N p) W.haar)
    infer_instance
  have mn : 0 ≤ sliceMean μ := integral_nonneg fun U => symE_nonnegative _ _
  have mean : sliceMean μ ≤ 24 := by
    have q := integral_mono (μ := μ)
      ((symE_continuous 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const (24:ℝ)) (symE_bounded _)
    simpa [sliceMean] using q
  let X := word g slope N p (advance x k)
  have b (Z) : |X Z| ≤ (24 * |scale g slope N p|)^n := by
    unfold X word
    rw [Finset.abs_prod]
    refine le_trans (b := ∏ _ : Fin n, 24 * |scale g slope N p|) ?_ (by simp)
    apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
    intro i _
    rw [abs_mul,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    let y := advance x k i
    change |cloverEnergy y (recon Z 1 1) - sliceMean μ| ≤ 24
    obtain ⟨lo,hi⟩ := clover_range y (recon Z 1 1)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h (U : Configuration g (ravelLattice g slope N p)) :
      ‖X (posPart U) * X (mirPart U)‖ ≤ (24^2 * scale g slope N p ^ 2)^n := by
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (b _) (b _) (abs_nonneg _) (by positivity)).trans_eq
      (by rw [← sq,← pow_mul,mul_comm n,pow_mul,mul_pow,sq_abs])
  have q := norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall h)
  rw [Real.norm_eq_abs] at q
  simp at q
  exact (le_abs_self _).trans q

end
end Foundations.Substitutions.WilsonTick.CloverNative
