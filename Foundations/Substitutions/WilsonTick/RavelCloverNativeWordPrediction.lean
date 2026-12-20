import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordExpansion

/-! # Uniform prediction from the original Wilson samples -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

variable {N p n : ℕ}

open scoped InnerProductSpace
variable {b m : ℕ}

def sweep (g : GaugeGroup) (slope : ℝ) (N p m : ℕ)
    (x : Sites g slope N p n) (y : Sites g slope N p b) (k : ℕ) :=
  moment g slope N p (join (advance x (2*(2*m+k)+1)) y)

theorem predict_exact (J k : ℕ) (f : ℕ → ℝ) (h : k < J) : predict J f k = f k := by
  induction J generalizing k f with
  | zero => omega
  | succ J ih =>
    rw [predict,Finset.sum_congr (s₂ := Finset.range k) (g := forward f) rfl
      (fun i hi => ih i _ (by have := Finset.mem_range.mp hi; omega))]
    unfold forward
    rw [Finset.sum_range_sub]
    ring

theorem predict_sweep (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N in atTop, ∀ p n b m, ∀ x : Sites g slope N p n,
      Room g slope N p x (8*m+2) → ∀ y : Sites g slope N p b, Fits g slope N p y →
      ∀ J : ℕ, ∀ k ≤ m, let f := sweep g slope N p m x y;
        ‖f k - (predict J (fun i => (f i).re) k : ℂ)‖ * 2^J ≤ 2*sourceCap C N (n+b) := by
  obtain ⟨C,hc,cap⟩ := costs_capped hg hs
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  refine ⟨C,hc,?_⟩
  filter_upwards [cap,env] with N bound h p n b m x room y hy J k hk
  let f := sweep g slope N p m x y
  let B := sourceCap C N (n+b)
  have rm : Room g slope N p x (4*(2*m)+2) := by
    rw [show 4*(2*m)+2 = 8*m+2 by omega]
    exact room
  obtain ⟨d,r,w,hr,hw,e⟩ := word_quadrature hs.le (m := 4*m)
    (by rw [show 2*(4*m)+2 = 8*m+2 by omega]; exact room : Room g slope N p x (2*(4*m)+2))
  rw [show 2*(4*m) = 4*(2*m) by omega] at e
  obtain ⟨u,un,id⟩ := word_feature hs.le rm r w hw e
    (word g slope N p y) (word_cont _ _ _ _ _)
  let c := fun i => u i * Real.sqrt (w i)
  have v (j : ℕ) (hj : j ≤ m) : f j = ((∑ i, c i * r i^(2*m+j) : ℝ) : ℂ) := by
    unfold f sweep
    rw [joined_moment h.2.2.1 (room.fits (by omega)) hy,← id _ (by omega),PiLp.inner_apply]
    apply congrArg Complex.ofReal
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.inner_apply]
    exact (mul_assoc _ _ _).symm
  have E (j : ℕ) (hj : j ≤ m) : (f j).re = ∑ i, c i * r i^(2*m+j) :=
    (congrArg Complex.re (v j hj)).trans (Complex.ofReal_re _)
  change ‖f k - (predict J (fun i => (f i).re) k : ℂ)‖ * 2^J ≤ 2*B
  have real : f k = ((f k).re : ℂ) := by rw [v k hk,Complex.ofReal_re]
  conv_lhs => lhs; arg 1; lhs; rw [real]
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,mul_comm]
  have mono : sourceCap C N n ≤ B := source_mono hc (by omega)
  have up : ‖u‖^2 ≤ B := un.trans (((source_cost g slope N p y).trans_le
    (bound p b y 0)).trans (source_mono hc (by omega)))
  by_cases hJ : J ≤ m+1
  · have zero := e 0 (Nat.zero_le _)
    simp only [pow_zero,mul_one] at zero
    have first := (zero.symm.trans_le (bound p n x _)).trans mono
    have last : (∑ i, w i * r i^(8*m)) ≤ B := by
      rw [show 8*m = 4*(2*m) by omega,← e _ le_rfl]
      exact (bound p n x _).trans mono
    exact (exponential_prediction r c hr (f := fun j => (f j).re) E hJ hk).trans
      (weighted_error hw first last up)
  rw [predict_exact J k _ (by omega),sub_self,abs_zero,mul_zero]
  exact mul_nonneg (by norm_num) ((sq_nonneg _).trans up)

end
end Foundations.Substitutions.WilsonTick.CloverNative
