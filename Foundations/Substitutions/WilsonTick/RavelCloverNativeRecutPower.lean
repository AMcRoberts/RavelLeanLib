import Foundations.Substitutions.WilsonTick.RavelCloverNativeRecutPlacement

/-! # Arbitrary repeated recuts using the very same tail -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}

variable {d : ℕ}

abbrev half (N p : ℕ) := (p+1)*(N+2)


theorem strip_fit {x : Sites g slope N p n} (hd : 1 ≤ d)
    (h : Strip d (half N p) x) : Fits g slope N p x := by
  intro i
  have := h i
  unfold half at *
  omega

theorem diag_nn (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    {x : Sites g slope N p n} (hx : Fits g slope N p x) : 0 ≤ diag g slope N p x := by
  rw [diag_eq hz hx]
  exact pairing_nonneg hs _ _ (word_cont _ _ _ _ _)

theorem square_step (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    {x : Sites g slope N p n} {y : Sites g slope N p b}
    (hy : Fits g slope N p y)
    (h : Fits g slope N p (attach (c+c) (foldBack c x) y)) :
    diag g slope N p (attach c x y) ^ 2 ≤
      diag g slope N p y * diag g slope N p (attach (c+c) (foldBack c x) y) := by
  rw [diag_eq hz hy,diag_eq hz h]
  unfold diag
  rw [exchange hz,joined_moment hz hy h,Complex.ofReal_re]
  exact (optimal_cost hs N p (word_cont _ _ _ _ y)).1.2 _ (word_cont _ _ _ _ _)

theorem strip_mono {x : Fin n → Site l} {a b : ℕ} (h : Strip d a x) (ab : a ≤ b) :
    Strip d b x := fun i => ⟨(h i).1,(h i).2.trans ab⟩

/-- The recurrence records the exact word at every fold, including all spatial coordinates. -/
inductive Copies {l : ℕ+} : {n : ℕ} → ℕ → ℕ → (Fin n → Site l) →
    {a : ℕ} → (Fin a → Site l) → Prop where
  | start {n c : ℕ} (x : Fin n → Site l) : Copies c 0 x x
  | fold {n c k a : ℕ} {x : Fin n → Site l} {z : Fin a → Site l}
      (next : Copies (c+c) k (foldBack c x) z) : Copies c (k+1) x z

theorem repeated_pattern (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    {x : Sites g slope N p n} {y : Sites g slope N p b}
    (hd : 1 ≤ d) (hx : Strip d c x) (ax : Apart d x)
    (k : ℕ) (fit : 2^k*c ≤ half N p) (hy : Strip d (half N p - 2^k*c) y) :
    ∃ a : ℕ, a = 2^k*n ∧ ∃ z : Sites g slope N p a,
      Strip d (2^k*c) z ∧ Apart d z ∧ Copies c k x z ∧
      diag g slope N p (attach c x y) ^ (2^k) ≤
        diag g slope N p y ^ (2^k-1:ℕ) *
        diag g slope N p (attach (2^k*c) z y) := by
  have hl : half N p ≤ (ravelLattice g slope N p).val := by
    rw [show (ravelLattice g slope N p).val = _ from ravel_lattice_even slope N p]
    unfold half
    omega
  have fy := strip_fit (g := g) (slope := slope) (N := N) (p := p) hd
    (strip_mono hy (Nat.sub_le _ _))
  have nn := diag_nn hs hz fy
  induction k generalizing n c with
  | zero =>
    refine ⟨n,by simp,x,by simpa using hx,ax,.start _,?_⟩
    simp
  | succ k ih =>
    have eq : 2^(k+1)*c = 2^k*(c+c) := by rw [pow_succ]; ring
    rw [eq] at fit hy
    have cc : c+c ≤ half N p :=
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^k)).trans fit
    have hx' := hx.fold (cc.trans hl)
    have ax' := ax.fold hx (cc.trans hl)
    have hy' := strip_mono hy (Nat.sub_le_sub_left
      (Nat.le_mul_of_pos_left (c+c) (by positivity : 0 < 2^k)) _)
    have f := strip_fit hd (hx'.attach hy' cc hl)
    have a := square_step hs hz fy f
    obtain ⟨j,je,z,zs,za,pattern,bound⟩ := ih hx' ax' fit hy
    refine ⟨j,by rw [je,pow_succ]; ring,z,by rw [eq]; exact zs,za,.fold pattern,?_⟩
    rw [eq,show 2^(k+1) = 2*2^k by rw [pow_succ'],pow_mul]
    refine (pow_le_pow_left₀ (sq_nonneg _) a (2^k)).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left bound (pow_nonneg nn _)).trans_eq ?_
    rw [← mul_assoc,← pow_add,show 2^k+(2^k-1) = 2*2^k-1 by
      have : 0 < 2^k := by positivity
      omega]

theorem repeated (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    {x : Sites g slope N p n} {y : Sites g slope N p b}
    (hd : 1 ≤ d) (hx : Strip d c x) (ax : Apart d x)
    (k : ℕ) (fit : 2^k*c ≤ half N p) (hy : Strip d (half N p - 2^k*c) y) :
    ∃ a : ℕ, a = 2^k*n ∧ ∃ z : Sites g slope N p a,
      Strip d (2^k*c) z ∧ Apart d z ∧
      diag g slope N p (attach c x y) ^ (2^k) ≤
        diag g slope N p y ^ (2^k-1:ℕ) *
        diag g slope N p (attach (2^k*c) z y) := by
  obtain ⟨a,e,z,j,q,_,b⟩ := repeated_pattern hs hz hd hx ax k fit hy
  exact ⟨a,e,z,j,q,b⟩

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.repeated
