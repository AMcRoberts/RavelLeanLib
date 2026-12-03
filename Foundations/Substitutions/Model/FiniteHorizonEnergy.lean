import Foundations.Substitutions.Model.FiniteEscapeGap

/-! A finite-horizon escape certificate bounds the squared boundary
energy, without numerical eigenvalues or an assumed Neumann series. -/
namespace Foundations.Substitutions.Model

open Foundations.Substitutions.Dynamics.SurvivalMass

variable {Node Act Edge : Type*} [Fintype Node] [Nonempty Node] [Fintype Edge]

noncomputable def maxAbs (f : Node → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun s => |f s|)

theorem abs_le_maxAbs (f : Node → ℝ) (s : Node) : |f s| ≤ maxAbs f :=
  Finset.le_sup' (fun t => |f t|) (Finset.mem_univ s)

theorem maxAbs_nonnegative (f : Node → ℝ) : 0 ≤ maxAbs f := by
  let s := Classical.choice (inferInstance : Nonempty Node)
  exact (abs_nonneg (f s)).trans (abs_le_maxAbs f s)

theorem transfer_iterate_neg (K : Kernel Node Act Edge) (a : Act) (f : Node → ℝ) (n : ℕ) :
    ((K.transfer a)^[n]) (fun s => -f s)=fun s => -((K.transfer a)^[n] f) s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply',ih]
    funext s
    simpa using K.transfer_mul_const a (-1) ((K.transfer a)^[n] f) s

theorem transfer_iterate_abs_bound (K : Kernel Node Act Edge) (a : Act)
    (f : Node → ℝ) (n : ℕ) (s : Node) :
    |((K.transfer a)^[n] f) s| ≤ maxAbs f*K.survival a n s := by
  have upper (t : Node) : f t ≤ maxAbs f := (le_abs_self _).trans (abs_le_maxAbs f t)
  have lower (t : Node) : -f t ≤ maxAbs f := (neg_le_abs _).trans (abs_le_maxAbs f t)
  have up := K.transfer_iterate_le_survival a n (maxAbs f) f upper s
  have down := K.transfer_iterate_le_survival a n (maxAbs f) (fun t => -f t) lower s
  rw [transfer_iterate_neg] at down
  exact abs_le.mpr ⟨by linarith,up⟩

theorem kernel_telescoping (K : Kernel Node Act Edge) (a : Act) (f : Node → ℝ) (n : ℕ) :
    let T := kernelLinearTransfer K a
    let g := f-T f
    f=(∑ k∈Finset.range n, (T^k) g)+(T^n) f := by
  dsimp only
  let T := kernelLinearTransfer K a
  let g := f-T f
  change f=(∑ k∈Finset.range n, (T^k) g)+(T^n) f
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,pow_succ,Module.End.mul_apply]
    have difference : (T^n) g=(T^n) f-(T^n) (T f) := by
      change (T^n) (f-T f)=_
      exact map_sub _ _ _
    calc
      f=(∑ k∈Finset.range n, (T^k) g)+(T^n) f := ih
      _=((∑ k∈Finset.range n, (T^k) g)+(T^n) g)+(T^n) (T f) := by rw [difference]; abel

theorem kernel_horizon_max_bound (K : Kernel Node Act Edge) (a : Act)
    (h : ℕ) (q : ℝ) (qnonnegative : 0≤q) (escape : ∀ s, K.survival a h s≤q)
    (f : Node → ℝ) :
    (1-q)*maxAbs f ≤ (h:ℝ)*maxAbs (f-kernelLinearTransfer K a f) := by
  classical
  let T := kernelLinearTransfer K a
  let g := f-T f
  obtain ⟨s,_,largest⟩ := Finset.exists_max_image Finset.univ (fun s => |f s|) Finset.univ_nonempty
  have eqMax : maxAbs f=|f s| := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro t ht
      exact largest t ht
    · exact abs_le_maxAbs f s
  have iter (u : Node → ℝ) (n : ℕ) (t : Node) :
      |(T^n) u t| ≤ maxAbs u*K.survival a n t := by
    rw [Module.End.pow_apply]
    exact transfer_iterate_abs_bound K a u n t
  have short (k : ℕ) : |(T^k) g s| ≤ maxAbs g := by
    calc
      _ ≤ maxAbs g*K.survival a k s := iter g k s
      _ ≤ maxAbs g*1 := mul_le_mul_of_nonneg_left (K.survival_le_one a k s) (maxAbs_nonnegative g)
      _ = _ := mul_one _
  have sumBound : |∑ k∈Finset.range h, (T^k) g s|≤(h:ℝ)*maxAbs g := by
    calc
      _ ≤ ∑ k∈Finset.range h, |(T^k) g s| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k∈Finset.range h, maxAbs g := Finset.sum_le_sum (fun k _ => short k)
      _ = _ := by simp
  have tail : |(T^h) f s| ≤ maxAbs f*q :=
    (iter f h s).trans (mul_le_mul_of_nonneg_left (escape s) (maxAbs_nonnegative f))
  have equation := congrFun (kernel_telescoping K a f h) s
  change f s=(∑ k∈Finset.range h, (T^k) g) s+(T^h) f s at equation
  simp only [Finset.sum_apply] at equation
  have total : |f s| ≤ (h:ℝ)*maxAbs g+maxAbs f*q := by
    rw [equation]
    exact (abs_add_le _ _).trans (add_le_add sumBound tail)
  rw [← eqMax] at total
  change (1-q)*maxAbs f ≤ (h:ℝ)*maxAbs g
  nlinarith

theorem kernel_horizon_quadratic (K : Kernel Node Act Edge) (a : Act)
    (h : ℕ) (q : ℝ) (qnonnegative : 0≤q) (strict : q<1)
    (escape : ∀ s, K.survival a h s≤q) (f : Node → ℝ) :
    (1-q)^2*(∑ s, (f s)^2) ≤
      (Fintype.card Node:ℝ)*(h:ℝ)^2*(∑ s, (f s-kernelLinearTransfer K a f s)^2) := by
  classical
  let g := f-kernelLinearTransfer K a f
  have upper := kernel_horizon_max_bound K a h q qnonnegative escape f
  have square := pow_le_pow_left₀ (mul_nonneg (by linarith) (maxAbs_nonnegative f)) upper 2
  have fsum : (∑ s, (f s)^2) ≤ (Fintype.card Node:ℝ)*(maxAbs f)^2 := by
    calc
      _ ≤ ∑ _s : Node, (maxAbs f)^2 := by
        apply Finset.sum_le_sum
        intro s _
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (f s)) (abs_le_maxAbs f s) 2
      _ = _ := by simp
  obtain ⟨t,_,maximum⟩ := Finset.exists_max_image Finset.univ (fun t => |g t|) Finset.univ_nonempty
  have maxEq : maxAbs g=|g t| := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun j hj => maximum j hj)
    · exact abs_le_maxAbs g t
  have gsum : (maxAbs g)^2 ≤ ∑ s, (g s)^2 := by
    rw [maxEq,sq_abs]
    exact Finset.single_le_sum (fun s _ => sq_nonneg (g s)) (Finset.mem_univ t)
  calc
    (1-q)^2*(∑ s, (f s)^2) ≤ (1-q)^2*((Fintype.card Node:ℝ)*(maxAbs f)^2) :=
      mul_le_mul_of_nonneg_left fsum (sq_nonneg _)
    _ = (Fintype.card Node:ℝ)*((1-q)*maxAbs f)^2 := by ring
    _ ≤ (Fintype.card Node:ℝ)*((h:ℝ)*maxAbs g)^2 :=
      mul_le_mul_of_nonneg_left square (Nat.cast_nonneg _)
    _ = (Fintype.card Node:ℝ)*(h:ℝ)^2*(maxAbs g)^2 := by ring
    _ ≤ (Fintype.card Node:ℝ)*(h:ℝ)^2*(∑ s, (g s)^2) :=
      mul_le_mul_of_nonneg_left gsum (by positivity)

end Foundations.Substitutions.Model
