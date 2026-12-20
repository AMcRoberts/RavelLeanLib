import Foundations.Substitutions.WilsonTick.RavelCloverNativeCommonTest

/-! # An arity reduction for loss of unnormalized histories -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {T : Family g slope} {i n : ℕ}


/-- The obstruction involves only the lower-arity Gram entries. The family
of comparison words and all its real coefficients may depend on both cutoffs. -/
theorem before_loss (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) {row base : ℕ → Law} {ν P : Law}
    (v : Built T m o row base ν P) (sep : Function.Injective (T i).time)
    (lost : slack ν (i+1) = 0) :
    ∃ r, 1 ≤ r ∧ 1+r ≤ (T i).arity ∧
      (∀ j ≤ r, ControlledArity g slope m o j) ∧ PreObstruction g slope m o r := by
  obtain ⟨r,rp,sz,lower,col⟩ := history_column hg hs L v sep lost
  exact ⟨r,rp,sz,lower,obstructed hg hs L lower (amplify_column hg hs L lower col)⟩

theorem thermal_small (hg : g.IsSimple) (hs : 0 < slope) (C : ℝ) :
    ∀ᶠ N in atTop, ∀ p : ℕ, unitCost g slope C N p ^ 2 ≤ ((N:ℝ)+2)^8 := by
  obtain ⟨K,kp,bd⟩ := scale_bounds hg hs
  have top : Tendsto (fun N : ℕ => (N:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have big := (Real.tendsto_log_atTop.comp top).const_mul_atTop hs
  filter_upwards [bd,big.eventually_ge_atTop (Real.sqrt (C^2*K))] with N cap large p
  have bp : 0 < slope * Real.log ((N:ℝ)+2) :=
    mul_pos hs (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) N]))
  have e := pow_le_pow_left₀ (Real.sqrt_nonneg _) large 2
  rw [Real.sq_sqrt (by positivity : 0 ≤ C^2*K)] at e
  rw [unitCost,div_pow,mul_pow,sq_abs]
  apply (div_le_iff₀ (sq_pos_of_pos bp)).mpr
  exact (mul_le_mul_of_nonneg_left (cap p).2.2.2 (sq_nonneg C)).trans
    (by rw [← mul_assoc,mul_comm _ (((N:ℝ)+2)^8)]
        exact mul_le_mul_of_nonneg_left e (by positivity))

theorem pre_mesh {r : ℕ} (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) (h : PreObstruction g slope m o r) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∃ R : ℕ, ∃ A : ℝ, 1 ≤ A ∧
      ∀ M : ℝ, 0 < M →
      ∃ᶠ a in nested, let N := m a.2; let p := o a.1; let H := R*(N+2); let d := oddScale s N;
        ∃ y : Chain (ravelLattice g slope N p),
          y.count = r ∧ Strip d H y.sites ∧ Apart (2*d+1) y.sites ∧ diag g slope N p y.sites ≤ A ∧
          ∀ (J : Type) [Fintype J] (Y : J → Chain (ravelLattice g slope N p)),
            (∀ i, Strip d H (Y i).sites) → ∀ i, Y i = y →
            ∀ v : J → ℝ, (∀ j, v j ≠ 0 → (Y j).count < r ∧ Apart (2*d+1) (Y j).sites) →
            (∑ j, |v j|) ≤ M → M < ((N:ℝ)+2)^9 * before g slope N p Y i v := by
  obtain ⟨s,sp,sm,R,A,ap,C,_,bad⟩ := h
  refine ⟨s,sp,sm,R,A,ap,fun M mp => ?_⟩
  apply (bad 8 M mp).mp
  filter_upwards [(L.meshMono.tendsto_atTop.comp nested_mesh).eventually
    (thermal_small hg hs C)] with a cap ev
  obtain ⟨y,sz,strip,apart,small,sep⟩ := ev
  refine ⟨y,sz,strip,apart,small,fun J inst Y st i eq v h coeff => ?_⟩
  exact sep J Y st i eq v (by rw [sz]; exact h) coeff ((m a.2:ℝ)+2)
    (by positivity) (cap _)

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.before_loss
