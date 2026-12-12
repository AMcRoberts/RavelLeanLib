import Foundations.Substitutions.SpectralBridge.PisotMismatch

/-! A right-moving and a left-moving amplitude that turn into each other at the cells of a ring.

At a cell with cosine `c` and sine `s` the pair is rotated, then each amplitude moves one cell. Two
combinations of the amplitudes are multiplied by `(1-s)/c` from cell to cell, one in each direction.
If every window of `W` cells multiplies by at most `q < 1`, the step differs from the identity by a
fixed amount on every state, whatever the size of the ring. -/

namespace Foundations.Substitutions.Evolution

open PisotSpec PisotSpec.Subst

/-- A contraction that shrinks after `W` steps is far from fixing any vector. -/
theorem window_bound {E : Type*} [SeminormedAddCommGroup E] (T : E → E) (add : ∀ x y, T (x-y) = T x - T y)
    (contract : ∀ x, ‖T x‖ ≤ ‖x‖) (W : ℕ) {q : ℝ} (P : E) (shrink : ‖T^[W] P‖ ≤ q*‖P‖) :
    (1-q)*‖P‖ ≤ W*‖P - T P‖ := by
  have sub (k : ℕ) : T^[k] P - T^[k+1] P = T^[k] (P - T P) := by
    have : ∀ x y, T^[k] (x-y) = T^[k] x - T^[k] y := by
      induction k with
      | zero => intro x y; rfl
      | succ k ih => intro x y; simp only [Function.iterate_succ_apply',ih,add]
    rw [this,Function.iterate_succ_apply]
  have small (k : ℕ) (x : E) : ‖T^[k] x‖ ≤ ‖x‖ := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact (contract _).trans ih
  have tel (k : ℕ) : ‖P - T^[k] P‖ ≤ k*‖P - T P‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have e : P - T^[k+1] P = (P - T^[k] P) + (T^[k] P - T^[k+1] P) := by abel
      rw [e,sub]
      refine (norm_add_le _ _).trans ?_
      push_cast
      linarith [small k (P - T P)]
  have a : ‖P‖ ≤ ‖P - T^[W] P‖ + ‖T^[W] P‖ := by
    calc ‖P‖ = ‖(P - T^[W] P) + T^[W] P‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  linarith [tel W]

section Ring

variable {N : ℕ} [NeZero N]

abbrev Amp (N : ℕ) := EuclideanSpace ℝ (ZMod N)

/-- Move one cell to the right with a weight. -/
def fwd (ρ : ZMod N → ℝ) (f : Amp N) : Amp N := WithLp.toLp 2 fun x => ρ (x-1) * f (x-1)

theorem fwd_sub (ρ : ZMod N → ℝ) (f g : Amp N) : fwd ρ (f-g) = fwd ρ f - fwd ρ g := by
  ext x
  simp [fwd,mul_sub]

theorem fwd_iterate (ρ : ZMod N → ℝ) (f : Amp N) (k : ℕ) (x : ZMod N) :
    ((fwd ρ)^[k] f) x = (∏ j ∈ Finset.range k, ρ (x-1-j)) * f (x-k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change ρ (x-1) * ((fwd ρ)^[k] f) (x-1) = _
    rw [ih,Finset.prod_range_succ']
    push_cast
    have e₁ : ∀ j : ℕ, x-1-((j:ZMod N)+1) = x-1-1-j := fun j => by ring
    have e₂ : x-((k:ZMod N)+1) = x-1-k := by ring
    simp only [e₁,e₂,Nat.cast_zero,sub_zero]
    ring

theorem shift_norm_le (f : Amp N) (a : ZMod N → ℝ) (d : ZMod N) {q : ℝ} (q0 : 0 ≤ q) (ha : ∀ x, 0 ≤ a x ∧ a x ≤ q) (g : Amp N)
    (hg : ∀ x, g x = a x * f (x-d)) : ‖g‖ ≤ q*‖f‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq,← Real.sqrt_sq q0,← Real.sqrt_mul (sq_nonneg q)]
  apply Real.sqrt_le_sqrt
  rw [← Equiv.sum_comp (Equiv.subRight d) (fun x => ‖f x‖^2),Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [hg,norm_mul,mul_pow,Real.norm_eq_abs,sq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha x).1 (ha x).2 2) (sq_nonneg _)

/-- The window bound for a weighted move on a ring of any size. -/
theorem ring_window (ρ : ZMod N → ℝ) (h : ∀ x, 0 ≤ ρ x ∧ ρ x ≤ 1) (W : ℕ) {q : ℝ} (q0 : 0 ≤ q)
    (window : ∀ x : ZMod N, ∏ j ∈ Finset.range W, ρ (x-j) ≤ q) (P : Amp N) : (1-q)*‖P‖ ≤ W*‖P - fwd ρ P‖ := by
  refine window_bound (fwd ρ) (fwd_sub ρ) (fun f => ?_) W P ?_
  · have := shift_norm_le f (fun x => ρ (x-1)) 1 zero_le_one (fun x => h _) (fwd ρ f) fun x => rfl
    rwa [one_mul] at this
  · exact shift_norm_le P (fun x => ∏ j ∈ Finset.range W, ρ (x-1-j)) W q0
      (fun x => ⟨Finset.prod_nonneg fun j _ => (h _).1,window (x-1)⟩) _ fun x => fwd_iterate ρ P W x

/-- One step of the pair: rotate at each cell, then move. -/
def stepR (c s : ZMod N → ℝ) (R L : ZMod N → ℝ) (x : ZMod N) : ℝ := c (x-1) * R (x-1) - s (x-1) * L (x-1)
def stepL (c s : ZMod N → ℝ) (R L : ZMod N → ℝ) (x : ZMod N) : ℝ := s (x+1) * R (x+1) + c (x+1) * L (x+1)

/-- The step keeps the total square. -/
theorem step_norm (c s R L : ZMod N → ℝ) (circle : ∀ x, c x^2 + s x^2 = 1) :
    ∑ x, (stepR c s R L x^2 + stepL c s R L x^2) = ∑ x, (R x^2 + L x^2) := by
  simp only [Finset.sum_add_distrib]
  have a : ∑ x, stepR c s R L x^2 = ∑ x, (c x * R x - s x * L x)^2 :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) fun x => (c x * R x - s x * L x)^2
  have b : ∑ x, stepL c s R L x^2 = ∑ x, (s x * R x + c x * L x)^2 :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) fun x => (s x * R x + c x * L x)^2
  rw [a,b,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  linear_combination (R x^2 + L x^2) * circle x

def amp (f : ZMod N → ℝ) : Amp N := WithLp.toLp 2 f

theorem amp_shift (f : ZMod N → ℝ) (d : ZMod N) : ‖amp fun x => f (x+d)‖ = ‖amp f‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  congr 1
  exact Equiv.sum_comp (Equiv.addRight d) fun x => ‖f x‖^2

theorem amp_le (a f : ZMod N → ℝ) (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1) : ‖amp fun x => a x * f x‖ ≤ ‖amp f‖ := by
  have := shift_norm_le (amp f) a 0 zero_le_one ha (amp fun x => a x * f x) fun x => by simp [amp]
  rwa [one_mul] at this

/-- The gap of the pair step: it moves every state by a fixed proportion, for every size of the ring. -/
theorem pair_gap (c s : ZMod N → ℝ) (circle : ∀ x, c x^2 + s x^2 = 1) (c0 : ∀ x, 0 < c x) (s0 : ∀ x, 0 ≤ s x) (W : ℕ) {q : ℝ}
    (q0 : 0 ≤ q) (window : ∀ x : ZMod N, ∏ j ∈ Finset.range W, ((1 - s (x-j))/c (x-j)) ≤ q) (R L : ZMod N → ℝ) :
    (1-q)*(‖amp R‖ + ‖amp L‖) ≤
      2*W*(‖amp fun x => stepR c s R L x - R x‖ + ‖amp fun x => stepL c s R L x - L x‖) := by
  let ρ : ZMod N → ℝ := fun x => (1 - s x)/c x
  let gR : ZMod N → ℝ := fun x => stepR c s R L x - R x
  let gL : ZMod N → ℝ := fun x => stepL c s R L x - L x
  have hρ (x : ZMod N) : 0 ≤ ρ x ∧ ρ x ≤ 1 := by
    have s1 : s x ≤ 1 := by nlinarith [circle x,sq_nonneg (c x),s0 x]
    refine ⟨div_nonneg (by linarith) (c0 x).le,?_⟩
    rw [div_le_one (c0 x)]
    have := circle x
    have h1 : 1 - s x ≤ 1 := by linarith [s0 x]
    nlinarith [c0 x,s0 x]
  let P : ZMod N → ℝ := fun x => R x + L (x-1)
  let Q : ZMod N → ℝ := fun x => R x - L (x-1)
  have h₁ (x : ZMod N) : ρ x * (1 + s x) = c x := by
    have k := (c0 x).ne'
    simp only [ρ]
    field_simp
    linear_combination -(circle x)
  have h₂ (x : ZMod N) : ρ x * c x = 1 - s x := div_mul_cancel₀ _ (c0 x).ne'
  have eP (x : ZMod N) : P (x+1) = ρ x * (P x + gL (x-1)) - gR (x+1) := by
    simp only [P,gL,gR,stepR,stepL,add_sub_cancel_right,sub_add_cancel]
    linear_combination (-(R x)) * h₁ x - (L x) * h₂ x
  have eQ (x : ZMod N) : Q x = ρ x * (Q (x+1) + gR (x+1)) + gL (x-1) := by
    simp only [Q,gL,gR,stepR,stepL,add_sub_cancel_right,sub_add_cancel]
    linear_combination (-(R x)) * h₂ x + (L x) * h₁ x
  -- the forward combination
  have hP : (1-q)*‖amp P‖ ≤ W*(‖amp gL‖ + ‖amp gR‖) := by
    refine (ring_window ρ hρ W q0 window (amp P)).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg W))
    have e : amp P - fwd ρ (amp P) = fwd ρ (amp fun x => gL (x-1)) - amp gR := by
      ext x
      have := eP (x-1)
      rw [sub_add_cancel] at this
      simp only [amp,fwd,PiLp.sub_apply]
      rw [this]
      ring
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    have a := shift_norm_le (amp fun x => gL (x-1)) (fun x => ρ (x-1)) 1 zero_le_one (fun x => hρ _)
      (fwd ρ (amp fun x => gL (x-1))) fun x => rfl
    rw [one_mul] at a
    refine a.trans (le_of_eq ?_)
    simpa [sub_eq_add_neg] using amp_shift gL (-1)
  -- the backward combination, read in the opposite direction
  have hQ : (1-q)*‖amp Q‖ ≤ W*(‖amp gL‖ + ‖amp gR‖) := by
    let ρ' : ZMod N → ℝ := fun x => ρ (-x-1)
    let Q' : ZMod N → ℝ := fun x => Q (-x)
    have neg (f : ZMod N → ℝ) : ‖amp fun x => f (-x)‖ = ‖amp f‖ := by
      rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
      congr 1
      exact Equiv.sum_comp (Equiv.neg (ZMod N)) fun x => ‖f x‖^2
    have w' : ∀ x : ZMod N, ∏ j ∈ Finset.range W, ρ' (x-j) ≤ q := by
      intro x
      rw [← Finset.prod_range_reflect]
      have := window (-x-1+(W-1 : ℕ))
      refine le_trans (le_of_eq (Finset.prod_congr rfl fun j hj => ?_)) this
      have hj := Finset.mem_range.mp hj
      change ρ (-(x-((W-1-j : ℕ) : ZMod N))-1) = ρ (-x-1+((W-1 : ℕ) : ZMod N)-(j : ZMod N))
      congr 1
      have : ((W-1 : ℕ) : ZMod N) = ((W-1-j : ℕ) : ZMod N) + (j : ZMod N) := by
        rw [← Nat.cast_add]
        congr 1
        omega
      rw [this]
      ring
    have b := ring_window ρ' (fun x => hρ _) W q0 w' (amp Q')
    rw [show ‖amp Q'‖ = ‖amp Q‖ from neg Q] at b
    refine b.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg W))
    have e : amp Q' - fwd ρ' (amp Q') = (amp fun x => ρ (-x) * gR (-x+1)) + amp fun x => gL (-x-1) := by
      ext x
      have k := eQ (-x)
      simp only [amp,fwd,PiLp.sub_apply,PiLp.add_apply,Q',ρ']
      rw [show -(x-1)-1 = -x by ring,show -(x-1) = -x+1 by ring,k]
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have a₁ : ‖amp fun x => ρ (-x) * gR (-x+1)‖ ≤ ‖amp gR‖ := by
      refine (amp_le (fun x => ρ (-x)) (fun x => gR (-x+1)) fun x => hρ _).trans (le_of_eq ?_)
      rw [neg (fun x => gR (x+1)),amp_shift]
    have a₂ : ‖amp fun x => gL (-x-1)‖ = ‖amp gL‖ := by
      rw [neg (fun x => gL (x-1))]
      simpa [sub_eq_add_neg] using amp_shift gL (-1)
    rw [a₂]
    linarith
  -- recover the two amplitudes
  have fromR : ‖amp R‖ ≤ (‖amp P‖ + ‖amp Q‖)/2 := by
    have e : amp R = (1/2:ℝ) • (amp P + amp Q) := by ext x; simp [amp,P,Q]; ring
    rw [e,norm_smul]
    have := norm_add_le (amp P) (amp Q)
    norm_num
    linarith
  have fromL : ‖amp L‖ ≤ (‖amp P‖ + ‖amp Q‖)/2 := by
    have e : (amp fun x => L (x-1)) = (1/2:ℝ) • (amp P - amp Q) := by ext x; simp [amp,P,Q]; ring
    have sh : ‖amp fun x => L (x-1)‖ = ‖amp L‖ := by simpa [sub_eq_add_neg] using amp_shift L (-1)
    rw [← sh,e,norm_smul]
    have := norm_sub_le (amp P) (amp Q)
    norm_num
    linarith
  by_cases q1 : q ≤ 1
  · have := mul_le_mul_of_nonneg_left (add_le_add fromR fromL) (by linarith : 0 ≤ 1-q)
    change (1-q)*(‖amp R‖ + ‖amp L‖) ≤ 2*W*(‖amp gR‖ + ‖amp gL‖)
    linarith
  · have neg : (1-q)*(‖amp R‖ + ‖amp L‖) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    exact neg.trans (by positivity)

end Ring

/-- The two-frame recursion that replaces the failed semigroup. -/
theorem two_frame {A : Type*} [Ring A] [Algebra ℝ A] (U V : A) (h : U*V = 1) (h' : V*U = 1) (k : ℕ) :
    (U^(k+2) + V^(k+2)) = (U + V)*(U^(k+1) + V^(k+1)) - (U^k + V^k) := by
  have a : V*U^(k+1) = U^k := by rw [pow_succ',← mul_assoc,h',one_mul]
  have b : U*V^(k+1) = V^k := by rw [pow_succ',← mul_assoc,h,one_mul]
  rw [add_mul,mul_add,mul_add,a,b,← pow_succ',← pow_succ']
  abel

/-- Every long legal window contains every letter. -/
theorem letter_in_window {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ} (pisot : IsPisotPoly σ.mat.charpoly β)
    (det : σ.mat.det ≠ 0) (lengths : σ.LengthVec β ℓ) (a : Fin n) :
    ∃ W, ∀ w, σ.LegalWord w → W ≤ w.length → a ∈ w := by
  obtain ⟨W,h⟩ := SpectralBridge.PisotMismatch.recurs pisot det lengths (z := [a]) ⟨0,a,by simp [Subst.iter]⟩
  exact ⟨W,fun w hw long => (h w hw long).subset (List.mem_singleton_self a)⟩

end Foundations.Substitutions.Evolution
