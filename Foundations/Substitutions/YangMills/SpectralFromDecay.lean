import Mathlib

/-! From decay of correlations to a spectral gap, with no control of constants.

Let `T` be a self-adjoint time step. If `‖Tᵏ f‖ ≤ C κᵏ` for some `C` depending on `f`, then
`‖T f‖ ≤ κ ‖f‖`. So a decay rate on a dense set of states orthogonal to the vacuum is a gap on the
whole orthogonal complement, and the gap passes to limits of correlations. -/

namespace Foundations.Substitutions.YangMills

open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem step_convex {T : H →L[ℂ] H} (sa : IsSelfAdjoint T) (f : H) (k : ℕ) :
    ‖(T^(k+1)) f‖^2 ≤ ‖(T^k) f‖ * ‖(T^(k+2)) f‖ := by
  have sym (a b : H) : inner ℂ (T a) b = inner ℂ a (T b) := by
    have := sa.isSymmetric a b
    exact this
  have e₁ : (T^(k+1)) f = T ((T^k) f) := by rw [pow_succ']; rfl
  have e₂ : (T^(k+2)) f = T ((T^(k+1)) f) := by rw [pow_succ']; rfl
  have h : ‖(T^(k+1)) f‖^2 = ‖inner ℂ ((T^k) f) ((T^(k+2)) f)‖ := by
    rw [e₂,← sym,← e₁,inner_self_eq_norm_sq_to_K]
    simp
  rw [h]
  exact norm_inner_le_norm _ _

/-- The decay rate bounds one step, whatever the constant. -/
theorem contraction_of_decay {T : H →L[ℂ] H} (sa : IsSelfAdjoint T) {κ C : ℝ} (κ0 : 0 ≤ κ) {f : H}
    (decay : ∀ k : ℕ, ‖(T^k) f‖ ≤ C*κ^k) : ‖T f‖ ≤ κ*‖f‖ := by
  by_contra! big
  have a₁ : (T^1) f = T f := by rw [pow_one]
  have f0 : 0 < ‖f‖ := by
    rw [norm_pos_iff]
    rintro rfl
    simp at big
  have Tf0 : 0 < ‖T f‖ := lt_of_le_of_lt (mul_nonneg κ0 f0.le) big
  let r := ‖T f‖/‖f‖
  have r0 : 0 < r := div_pos Tf0 f0
  have rκ : κ < r := by rwa [lt_div_iff₀ f0]
  have grow (k : ℕ) : 0 < ‖(T^k) f‖ ∧ r*‖(T^k) f‖ ≤ ‖(T^(k+1)) f‖ := by
    induction k with
    | zero =>
      refine ⟨by simpa using f0,?_⟩
      rw [zero_add,a₁]
      simp only [pow_zero,ContinuousLinearMap.one_apply,r]
      rw [div_mul_cancel₀ _ f0.ne']
    | succ k ih =>
      have p : 0 < ‖(T^(k+1)) f‖ := lt_of_lt_of_le (mul_pos r0 ih.1) ih.2
      refine ⟨p,?_⟩
      have c := step_convex sa f k
      have : ‖(T^(k+1)) f‖ * (r*‖(T^(k+1)) f‖) ≤ ‖(T^(k+1)) f‖ * ‖(T^(k+2)) f‖ := by
        have b := mul_le_mul_of_nonneg_right ih.2 (norm_nonneg ((T^(k+2)) f))
        have d := mul_le_mul_of_nonneg_left c r0.le
        nlinarith
      exact le_of_mul_le_mul_left this p
  have lower (k : ℕ) : r^k*‖f‖ ≤ ‖(T^k) f‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc r^(k+1)*‖f‖ = r*(r^k*‖f‖) := by ring
        _ ≤ r*‖(T^k) f‖ := mul_le_mul_of_nonneg_left ih r0.le
        _ ≤ _ := (grow k).2
  rcases κ0.eq_or_lt with z | pos
  · have := decay 1
    rw [a₁,← z] at this
    simp at this
    rw [this] at Tf0
    simp at Tf0
  · have ratio : 1 < r/κ := by rwa [one_lt_div pos]
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (C/‖f‖) ratio
    rw [div_pow,div_lt_div_iff₀ f0 (pow_pos pos k)] at hk
    linarith [lower k,decay k]

/-- The states with decay rate `κ`. -/
def decaying (T : H →L[ℂ] H) (κ : ℝ) : Submodule ℂ H where
  carrier := {f | ∃ C : ℝ, ∀ k : ℕ, ‖(T^k) f‖ ≤ C*κ^k}
  zero_mem' := ⟨0,fun k => by simp⟩
  add_mem' := by
    rintro f g ⟨C,hC⟩ ⟨D,hD⟩
    refine ⟨C+D,fun k => ?_⟩
    rw [map_add,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hC k) (hD k))
  smul_mem' := by
    rintro c f ⟨C,hC⟩
    refine ⟨‖c‖*C,fun k => ?_⟩
    rw [map_smul,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC k) (norm_nonneg c)

/-- A decay rate on a dense set of states is a gap on the whole space they span. -/
theorem gap_of_dense {T : H →L[ℂ] H} (sa : IsSelfAdjoint T) {κ : ℝ} (κ0 : 0 ≤ κ) (K : Set H)
    (dense : K ⊆ closure (decaying T κ : Set H)) : ∀ f ∈ K, ‖T f‖ ≤ κ*‖f‖ := by
  intro f hf
  have closed : IsClosed {f : H | ‖T f‖ ≤ κ*‖f‖} := isClosed_le (by fun_prop) (by fun_prop)
  have sub : (decaying T κ : Set H) ⊆ {f : H | ‖T f‖ ≤ κ*‖f‖} := by
    rintro g ⟨C,hC⟩
    exact contraction_of_decay sa κ0 hC
  exact closed.closure_subset_iff.mpr sub (dense hf)

/-- Contraction over many steps, on an invariant set. -/
theorem contraction_steps {T : H →L[ℂ] H} {κ : ℝ} (κ0 : 0 ≤ κ) {K : Set H} (stay : ∀ f ∈ K, T f ∈ K)
    (gap : ∀ f ∈ K, ‖T f‖ ≤ κ*‖f‖) (n : ℕ) : ∀ f ∈ K, (T^n) f ∈ K ∧ ‖(T^n) f‖ ≤ κ^n*‖f‖ := by
  induction n with
  | zero => intro f hf; simpa using hf
  | succ n ih =>
    intro f hf
    obtain ⟨a,b⟩ := ih f hf
    have e : (T^(n+1)) f = T ((T^n) f) := by rw [pow_succ']; rfl
    rw [e]
    refine ⟨stay _ a,(gap _ a).trans ?_⟩
    calc κ*‖(T^n) f‖ ≤ κ*(κ^n*‖f‖) := mul_le_mul_of_nonneg_left b κ0
      _ = _ := by ring

/-- A gap `m` in physical units, uniform along a sequence of lattices, passes to the limit of the norms. -/
theorem continuum_gap {m t : ℝ} {start finish steps : ℕ → ℝ} {a b : ℝ} (hs : Tendsto steps atTop (𝓝 t))
    (h₀ : Tendsto start atTop (𝓝 a)) (h₁ : Tendsto finish atTop (𝓝 b))
    (gap : ∀ N, finish N ≤ Real.exp (-m*steps N)*start N) : b ≤ Real.exp (-m*t)*a :=
  le_of_tendsto_of_tendsto h₁ (((Real.continuous_exp.tendsto _).comp (hs.const_mul (-m))).mul h₀)
    (Eventually.of_forall gap)

/-- A decay rate below one per lattice step, uniform along a continuum limit, kills every positive-time norm. -/
theorem fixed_rate_trivial {κ B b : ℝ} (κ0 : 0 ≤ κ) (κ1 : κ < 1) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {finish : ℕ → ℝ} (nonneg : ∀ N, 0 ≤ finish N) (bound : ∀ N, finish N ≤ κ^(n N)*B)
    (limit : Tendsto finish atTop (𝓝 b)) : b = 0 := by
  have z : Tendsto (fun N => κ^(n N)*B) atTop (𝓝 (0*B)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one κ0 κ1).comp hn).mul_const B
  rw [zero_mul] at z
  exact tendsto_nhds_unique limit (squeeze_zero nonneg bound z)

end Foundations.Substitutions.YangMills
