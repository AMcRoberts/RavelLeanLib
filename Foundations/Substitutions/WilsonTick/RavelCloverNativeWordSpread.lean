import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordSplit

/-! # An absolute mesh error for all reflected Wilson words -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

variable {N p n : ℕ}

def sourceCap (C : ℝ) (N n : ℕ) := (C * ((N:ℝ)+2)^8)^n

def spreadCap (C : ℝ) (N n : ℕ) := 2*((N:ℝ)+2)*sourceCap C N n

theorem cap_one {C : ℝ} (hc : 1 ≤ C) (N n : ℕ) : 1 ≤ spreadCap C N n := by
  have hd : 1 ≤ (N:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  exact one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ 2*((N:ℝ)+2))
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hd)))

theorem cap_eq {C : ℝ} (hc : 1 ≤ C) (N n : ℕ) :
    Real.log (spreadCap C N n) =
      Real.log 2 + n * Real.log C + (8*(n:ℝ)+1)*Real.log ((N:ℝ)+2) := by
  have cp := zero_lt_one.trans_le hc
  unfold spreadCap sourceCap
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
    Real.log_pow,Real.log_mul cp.ne' (by positivity),Real.log_pow]
  push_cast
  ring

theorem costs_capped (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N in atTop, ∀ p n, ∀ x : Sites g slope N p n, ∀ k,
      costAt g slope N p x k ≤ sourceCap C N n := by
  obtain ⟨K,hK,b⟩ := scale_bounds hg hs
  refine ⟨max 1 (24^2*K),le_max_left _ _,?_⟩
  filter_upwards [b] with N h p n x k
  refine (cost_bound g slope N p x k).trans (pow_le_pow_left₀ (by positivity) ?_ _)
  calc
    _ ≤ 24^2 * (K*((N:ℝ)+2)^8) :=
      mul_le_mul_of_nonneg_left (h p).2.2.2 (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem word_spread (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N in atTop, ∀ p n, ∀ x : Sites g slope N p n,
      ∀ m : ℕ, 0 < m → Room g slope N p x (4*m+2) →
      ∃ d : ℕ, ∃ r w : Fin d → ℝ, (∀ i, 0 ≤ r i) ∧ (∀ i, 0 ≤ w i) ∧
        (∀ k : ℕ, k ≤ 4*m → costAt g slope N p x (k+1) = ∑ i, w i * r i^k) ∧
        (∀ i, Slow m (spreadCap C N n) (r i) → 0 < r i ∧
          (m:ℝ)*|Real.log (r i)| ≤ Real.log 2 + n * Real.log C +
            (8*(n:ℝ)+1)*Real.log ((N:ℝ)+2)) ∧
        ∀ k : ℕ, m ≤ k → k ≤ 3*m →
          let E := (moment g slope N p (join (advance x (k+1)) (advance x (k+1)))).re -
            retainedSum m (spreadCap C N n) r w k
          0 ≤ E ∧ E ≤ (family g slope).mesh N := by
  obtain ⟨C,hc,cap⟩ := costs_capped hg hs
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  refine ⟨C,hc,?_⟩
  filter_upwards [cap,env] with N bound h p n x m hm room
  obtain ⟨d,r,w,hr,hw,e⟩ := word_quadrature hs.le (m := 2*m)
    (by rw [show 2*(2*m)+2 = 4*m+2 by omega]; exact room : Room g slope N p x (2*(2*m)+2))
  rw [show 2*(2*m) = 4*m by omega] at e
  have ha := cap_one hc N n
  refine ⟨d,r,w,hr,hw,e,fun i hi => ?_,fun k hk hk' => ?_⟩
  · rw [← cap_eq hc]
    exact slow_log ha (hr i) hm hi
  · have fit := room.fits (show k+1 ≤ 4*m+2 by omega)
    have iden : (moment g slope N p (join (advance x (k+1)) (advance x (k+1)))).re =
        costAt g slope N p x (k+1) :=
      (congrArg Complex.re (joined_moment h.2.2.1 fit fit)).trans (Complex.ofReal_re _)
    dsimp only
    rw [iden,e k (by omega)]
    obtain ⟨pos,low⟩ := discarded ha hr hw hk hk'
    have zero := e 0 (Nat.zero_le _)
    simp only [pow_zero,mul_one] at zero
    rw [← zero,← e (4*m) le_rfl] at low
    refine ⟨pos,le_of_mul_le_mul_left ?_ (zero_lt_one.trans_le ha)⟩
    exact low.trans ((add_le_add (bound p n x _) (bound p n x _)).trans_eq (by
      change _ = spreadCap C N n * (((N+2:ℕ):ℝ))⁻¹
      push_cast
      unfold spreadCap
      field_simp
      ring))

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.word_spread
