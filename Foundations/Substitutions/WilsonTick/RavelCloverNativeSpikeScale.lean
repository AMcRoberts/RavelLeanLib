import Foundations.Substitutions.WilsonTick.RavelCloverNativeSpikeRecovery

/-! # Selecting the averaging width from the observed mass -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}

variable {d H k : ℕ}


theorem spike_scale (k : ℕ) {A U : ℝ} (ha : 0 ≤ A) (up : 0 < U) :
    ∃ C : ℝ, 0 < C ∧ ∃ J : ℝ, 0 < J ∧
    ∀ (N W L : ℕ) (f : ℕ → ℝ) (E : ℝ), 6 ≤ N → L ≤ W → W ≤ N+2 →
      (N:ℝ)+2 ≤ U*L → J < f 0 →
      (∀ i t : ℕ, i+t ≤ W → 8*t ≤ N+2 → i+t ≤ N+2 →
       |prefixSum f i t| ≤ 2*((N:ℝ)+2)*A*Real.sqrt (f 0)) →
      (∀ j ≤ W, (L:ℝ)^(2*k) * (traceDiff f k j)^2 ≤ E) →
      (f 0)^(k+2) ≤ C*E := by
  let P := 4*2^k*A+1
  let C := (P+2*A)*U
  let J := 8*((k:ℝ)+1)*C
  have pp : 0 < P := by unfold P; positivity
  have cp : 0 < C := by unfold C; positivity
  have jp : 0 < J := by unfold J; positivity
  refine ⟨4*C^(2*k),by positivity,J^2,by positivity,?_⟩
  intro N W L f E hn lw hw du high prim jet
  let X := Real.sqrt (f 0)
  let D := (N:ℝ)+2
  have dp : 0 < D := by unfold D; positivity
  have pos := (sq_nonneg J).trans_lt high
  have xp : 0 < X := Real.sqrt_pos.mpr pos
  have eq : X^2 = f 0 := Real.sq_sqrt pos.le
  have jx : J < X := by nlinarith only [high,eq,xp,jp]
  have lp : 0 < L := Nat.pos_of_ne_zero (by intro h; simp [h] at du; linarith)
  have unit := prim 0 1 (by omega) (by omega) (by omega)
  simp only [prefixSum,Finset.range_one,Finset.sum_singleton,zero_add,abs_of_pos pos] at unit
  have cap : X ≤ 2*D*A := by
    apply le_of_mul_le_mul_right _ xp
    rw [← sq,eq]
    exact unit
  let t := ⌈P*D/X⌉₊
  have tp : 0 < t := Nat.ceil_pos.mpr (by positivity)
  have lo : P*D ≤ t*X := (div_le_iff₀ xp).mp (Nat.le_ceil _)
  have hi : (t:ℝ)*X ≤ C*L := by
    have h : (t:ℝ)-1 < P*D/X := by linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ P*D/X)]
    have u := (lt_div_iff₀ xp).mp h
    unfold C
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left du (by positivity : 0 ≤ P+2*A))
    change _ ≤ _*D
    linarith only [u,cap]
  have fit : 8*((k+1)*t) ≤ W := by
    apply le_trans _ lw
    have h : 8*(((k:ℝ)+1)*t) ≤ L := by
      apply le_of_mul_le_mul_right _ xp
      have u := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 8*((k:ℝ)+1))
      have v := mul_le_mul_of_nonneg_left jx.le (Nat.cast_nonneg (α := ℝ) L)
      unfold J at v
      linarith only [u,v]
    exact_mod_cast h
  have reach : 4*2^k*A*D ≤ t*X := by unfold P at lo; linarith only [lo,dp]
  obtain ⟨j,hj,recov⟩ := spike_recovery ha tp hw fit prim reach pos
  rw [← eq] at recov ⊢
  exact (spike_power xp (by positivity) hi recov).trans
    (mul_le_mul_of_nonneg_left (jet j hj) (by positivity))

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
