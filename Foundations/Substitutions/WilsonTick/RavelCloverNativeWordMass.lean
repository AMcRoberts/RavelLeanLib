import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordDilation

/-! # An absolute power gain per difference across a Wilson word cut -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

variable {N p n b : ℕ}


variable {m t k L i j : ℕ}

theorem self_cross (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (x : Sites g slope N p n) :
    cross g slope N p x x = residual g slope N p x := by
  funext a
  rw [cross,residual,pow_two]

theorem residual_diagonal (hz : 0 < traceNormalization g slope N)
    {x : Sites g slope N p n} (rx : Room g slope N p x m) (hi : i ≤ m) :
    residual g slope N p x (2*i) = costAt g slope N p x i - (moment g slope N p x).re^2 := by
  rw [two_mul,recut_value hz,joined_moment hz (rx.fits hi) (rx.fits hi),Complex.ofReal_re]
  rfl

theorem difference_mass (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    (big : 3 ≤ (p+1)*(N+2)) {x : Sites g slope N p n}
    (rx : Room g slope N p x m) (hL : 1 ≤ L) (lo : L*k < i) (hi : i+L*k < m) :
    let Z := traceDiff (movingHalf g slope N p x) k i
    (L:ℝ)^(2*k) * pairing g slope N p Z Z ≤
      costAt g slope N p x (i-L*k) + costAt g slope N p x (i+L*k) -
        2 * (moment g slope N p x).re^2 := by
  have lk := Nat.le_mul_of_pos_left k hL
  have fit : i+k ≤ m := by omega
  obtain ⟨d,r,w,hr,hw,e⟩ := connected_quadrature hs hz big (by omega) rx
  have a := spectral_gain (f := residual g slope N p x) (k := 2*k) (a := 2*i)
    hL (by rw [mul_left_comm]; omega) hw hr (fun v l h => e v
      (by rw [mul_left_comm L 2 k] at l; omega)
      (by rw [mul_left_comm L 2 k] at h; omega))
  rw [mul_left_comm L 2 k,← Nat.mul_sub,← Nat.mul_add,
    residual_diagonal hz rx (by omega),residual_diagonal hz rx (by omega)] at a
  dsimp only
  rw [mixed_difference hz rx rx fit fit,self_cross,← two_mul,← two_mul]
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans ?_
  exact a.trans_eq (by ring)

theorem mixed_gain (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N in atTop, ∀ p n b m t, ∀ x : Sites g slope N p n,
      ∀ y : Sites g slope N p b, Room g slope N p x m → Room g slope N p y t →
      ∀ L k i j : ℕ, 1 ≤ L → L*k < i → i+L*k < m → j ≤ t →
      (L:ℝ)^(2*k) * (traceDiff (cross g slope N p x y) k (i+j))^2 ≤
        2 * sourceCap C N (n+b) := by
  obtain ⟨C,hc,cap⟩ := costs_capped hg hs
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  refine ⟨C,hc,?_⟩
  filter_upwards [cap,env,eventually_ge_atTop (1:ℕ)] with N bound h hn p n b m t x y rx ry
    L k i j hL lo hi hj
  have big : 3 ≤ (p+1)*(N+2) :=
    (show 3 ≤ N+2 by omega).trans (le_mul_of_one_le_left (by omega) (by omega))
  have hz := h.2.2.1
  have lk := Nat.le_mul_of_pos_left k hL
  let X := traceDiff (movingHalf g slope N p x) k i
  let Y := traceDiff (movingHalf g slope N p y) 0 j
  have cx : Continuous X := diff_continuous (moving_cont _ _ _ _ _) _ _
  have cy : Continuous Y := diff_continuous (moving_cont _ _ _ _ _) _ _
  have left : (L:ℝ)^(2*k) * pairing g slope N p X X ≤ 2 * sourceCap C N n := by
    refine (difference_mass hs.le hz big rx hL lo hi).trans ?_
    linarith only [sq_nonneg (moment g slope N p x).re,
      bound p n x (i-L*k),bound p n x (i+L*k)]
  have right : pairing g slope N p Y Y ≤ sourceCap C N b := by
    change pairing g slope N p (movingHalf g slope N p y j) (movingHalf g slope N p y j) ≤ _
    rw [moving_entry hz ry ry hj hj,self_cross,← two_mul,residual_diagonal hz ry hj]
    exact (sub_le_self _ (sq_nonneg _)).trans (bound p b y j)
  have e : pairing g slope N p X Y = traceDiff (cross g slope N p x y) k (i+j) :=
    mixed_difference hz rx ry (k := k) (l := 0) (by omega) (by omega)
  rw [← e]
  have bnd := (optimal_cost hs.le N p cx).1.2 _ cy
  refine (mul_le_mul_of_nonneg_left bnd (by positivity : (0:ℝ) ≤ (L:ℝ)^(2*k))).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul left right (pairing_nonneg hs.le N p cy)
    ((mul_nonneg (by positivity) (pairing_nonneg hs.le N p cx)).trans left)).trans_eq ?_
  unfold sourceCap
  rw [pow_add,mul_assoc]

end
end Foundations.Substitutions.WilsonTick.CloverNative
