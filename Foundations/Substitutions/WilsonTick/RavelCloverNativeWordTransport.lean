import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordAbsolute

/-! # A common set of slow modes for the original mixed Wilson moments -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

variable {N p n : ℕ}

open scoped InnerProductSpace Classical

theorem mixed_word_transport (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N in atTop, ∀ p n, ∀ x : Sites g slope N p n,
      ∀ m : ℕ, 0 < m → Room g slope N p x (4*m+2) →
      ∃ d : ℕ, ∃ r w : Fin d → ℝ, (∀ i, 0 ≤ r i) ∧ (∀ i, 0 ≤ w i) ∧
      (∀ k : ℕ, k ≤ 4*m → costAt g slope N p x (k+1) = ∑ i, w i*r i^k) ∧
      ∀ b : ℕ, ∃ S : Finset (Fin d),
        (∀ i ∈ S, 0 < r i ∧ (m:ℝ)*|Real.log (r i)| ≤ Real.log 2 +
          ((n+b:ℕ):ℝ) * Real.log C + (8*((n+b:ℕ):ℝ)+2)*Real.log ((N:ℝ)+2)) ∧
        ∀ y : Sites g slope N p b, Fits g slope N p y →
        ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖^2 ≤ (moment g slope N p (join y y)).re ∧
        (∀ j : ℕ, j ≤ 2*m → moment g slope N p (join (advance x (2*j+1)) y) =
          ((∑ i, u i * Real.sqrt (w i) * r i^j : ℝ) : ℂ)) ∧
        ∀ j : ℕ, m ≤ 2*j → 2*j ≤ 3*m →
          ‖moment g slope N p (join (advance x (2*j+1)) y) -
            ((∑ i ∈ S, u i * Real.sqrt (w i) * r i^j : ℝ) : ℂ)‖ ≤
            (family g slope).mesh N := by
  obtain ⟨C,hc,cap⟩ := costs_capped hg hs
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  refine ⟨C,hc,?_⟩
  filter_upwards [cap,env] with N bound h p n x m hm room
  have hz := h.2.2.1
  obtain ⟨d,r,w,hr,hw,e⟩ := word_quadrature hs.le (m := 2*m)
    (by rw [show 2*(2*m)+2 = 4*m+2 by omega]; exact room : Room g slope N p x (2*(2*m)+2))
  rw [show 2*(2*m) = 4*m by omega] at e
  refine ⟨d,r,w,hr,hw,e,fun b => ?_⟩
  let A := mixedCap C N (n+b)
  let S := Finset.univ.filter (fun i => Slow m A (r i))
  refine ⟨S,fun i hi => ?_,fun y hy => ?_⟩
  · rw [← mixed_log hc]
    exact slow_log (mixed_one hc _ _) (hr i) hm (Finset.mem_filter.mp hi).2
  obtain ⟨u,un,id⟩ := word_feature hs.le room r w hw e
    (word g slope N p y) (word_cont _ _ _ _ _)
  refine ⟨u,by rw [joined_moment hz hy hy,Complex.ofReal_re]; exact un,?_,?_⟩
  · intro j hj
    rw [joined_moment hz (room.fits (by omega)) hy,← id j hj,PiLp.inner_apply]
    apply congrArg Complex.ofReal
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.inner_apply]
    exact (mul_assoc _ _ _).symm
  · intro j lo hi
    have zero := e 0 (Nat.zero_le _)
    simp only [pow_zero,mul_one] at zero
    have first := zero.symm.trans_le (bound p n x _)
    have last := (e _ le_rfl).symm.trans_le (bound p n x _)
    have price := un.trans ((source_cost g slope N p y).trans_le (bound p b y 0))
    have f := fast_payment hc hr hw first last price lo hi
    rw [joined_moment hz (room.fits (by omega)) hy,← id j (by omega),
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    change |⟪u,feature r w j⟫_ℝ - (∑ i ∈ S, u i * Real.sqrt (w i) * r i^j)| ≤
      (((N+2:ℕ):ℝ))⁻¹
    unfold S A
    rw [slow_value]
    push_cast
    exact f

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.mixed_word_transport
