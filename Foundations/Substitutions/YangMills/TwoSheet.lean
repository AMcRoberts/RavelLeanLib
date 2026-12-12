import Mathlib

/-! Two copies of a stationary time step, compared by exchanging them.

The difference of a function on two copies vanishes when the copies agree, loses exactly the
constants, and evolves under any coupling by the difference of the time steps. For a reversible
step the contraction on functions of mean zero equals the contraction of the doubled step on
functions that change sign under exchange. -/

namespace Foundations.Substitutions.YangMills

open MeasureTheory ProbabilityTheory

section Coupling

variable {X : Type*} [MeasurableSpace X]

/-- One time step of a function. -/
noncomputable def evolve (M : Kernel X X) (f : X → ℝ) (x : X) : ℝ := ∫ y, f y ∂(M x)

/-- A coupling moves each copy by the given step. -/
structure Couples (M : Kernel X X) (Γ : Kernel (X×X) (X×X)) : Prop where
  first : ∀ p, (Γ p).map Prod.fst = M p.1
  second : ∀ p, (Γ p).map Prod.snd = M p.2

theorem integrable_bounded {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] {f : Y → ℝ}
    (meas : Measurable f) {B : ℝ} (bound : ∀ y, |f y| ≤ B) : Integrable f μ :=
  Integrable.of_bound meas.aestronglyMeasurable B (Filter.Eventually.of_forall bound)

/-- The difference of the copies is carried to the difference of the evolved copies. -/
theorem difference_intertwines {M : Kernel X X} {Γ : Kernel (X×X) (X×X)} [IsMarkovKernel Γ] (c : Couples M Γ)
    {f : X → ℝ} (meas : Measurable f) {B : ℝ} (bound : ∀ x, |f x| ≤ B) (p : X×X) :
    ∫ q, (f q.1 - f q.2) ∂(Γ p) = evolve M f p.1 - evolve M f p.2 := by
  have i₁ : Integrable (fun q : X×X => f q.1) (Γ p) := integrable_bounded (Γ p) (meas.comp measurable_fst) fun q => bound q.1
  have i₂ : Integrable (fun q : X×X => f q.2) (Γ p) := integrable_bounded (Γ p) (meas.comp measurable_snd) fun q => bound q.2
  rw [integral_sub i₁ i₂]
  simp only [evolve]
  rw [← c.first p,← c.second p,integral_map measurable_fst.aemeasurable meas.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable meas.aestronglyMeasurable]

theorem evolve_measurable (M : Kernel X X) [IsMarkovKernel M] {f : X → ℝ} (meas : Measurable f) :
    Measurable (evolve M f) := (meas.stronglyMeasurable.integral_kernel (κ := M)).measurable

theorem evolve_bounded (M : Kernel X X) [IsMarkovKernel M] {f : X → ℝ} {B : ℝ} (bound : ∀ x, |f x| ≤ B) (x : X) :
    |evolve M f x| ≤ B := by
  have := norm_integral_le_of_norm_le_const (μ := M x) (f := f) (C := B) (Filter.Eventually.of_forall fun y => by simpa using bound y)
  simpa [evolve] using this

/-- If the unmatched weight shrinks by `κ` in each step, so do all differences. The weight may be unbounded. -/
theorem unmatched_decay {M : Kernel X X} [IsMarkovKernel M] {Γ : Kernel (X×X) (X×X)} [IsMarkovKernel Γ] (c : Couples M Γ)
    {w : X×X → ℝ} {κ : ℝ} (κ0 : 0 ≤ κ) (integrable : ∀ p, Integrable w (Γ p)) (shrink : ∀ p, ∫ q, w q ∂(Γ p) ≤ κ*w p)
    {f : X → ℝ} (meas : Measurable f) {B A : ℝ} (A0 : 0 ≤ A) (bound : ∀ x, |f x| ≤ B)
    (control : ∀ x y, |f x - f y| ≤ A*w (x,y)) (k : ℕ) :
    Measurable ((evolve M)^[k] f) ∧ (∀ x, |(evolve M)^[k] f x| ≤ B) ∧
      ∀ x y, |(evolve M)^[k] f x - (evolve M)^[k] f y| ≤ A*κ^k*w (x,y) := by
  induction k with
  | zero => exact ⟨meas,bound,fun x y => by simpa using control x y⟩
  | succ k ih =>
    obtain ⟨m,b,d⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨evolve_measurable M m,evolve_bounded M b,fun x y => ?_⟩
    rw [← difference_intertwines c m b (x,y)]
    calc |∫ q, ((evolve M)^[k] f q.1 - (evolve M)^[k] f q.2) ∂(Γ (x,y))|
        ≤ ∫ q, |(evolve M)^[k] f q.1 - (evolve M)^[k] f q.2| ∂(Γ (x,y)) := abs_integral_le_integral_abs
      _ ≤ ∫ q, A*κ^k*w q ∂(Γ (x,y)) := by
        refine integral_mono ?_ ((integrable (x,y)).const_mul _) fun q => d q.1 q.2
        exact (integrable_bounded (Γ (x,y)) ((m.comp measurable_fst).sub (m.comp measurable_snd)) (B := B+B) fun q =>
          (abs_sub _ _).trans (add_le_add (b q.1) (b q.2))).abs
      _ = A*κ^k*∫ q, w q ∂(Γ (x,y)) := integral_const_mul _ _
      _ ≤ A*κ^k*(κ*w (x,y)) := mul_le_mul_of_nonneg_left (shrink (x,y)) (mul_nonneg A0 (pow_nonneg κ0 k))
      _ = A*κ^(k+1)*w (x,y) := by ring

end Coupling

section Exchange

variable {V : Type*} [Fintype V] (π : V → ℝ) (M : V → V → ℝ)

def mean (f : V → ℝ) : ℝ := ∑ x, π x * f x
def sq (f : V → ℝ) : ℝ := ∑ x, π x * f x^2
def sq₂ (F : V → V → ℝ) : ℝ := ∑ x, ∑ y, π x * π y * F x y^2
def one (f : V → ℝ) (x : V) : ℝ := ∑ y, M x y * f y
/-- Both copies move independently. -/
def both (F : V → V → ℝ) (x y : V) : ℝ := one M (fun b => one M (fun a => F a b) x) y

/-- A reversible step with a stationary probability. -/
structure Reversible : Prop where
  weight : ∀ x, 0 ≤ π x
  total : ∑ x, π x = 1
  nonneg : ∀ x y, 0 ≤ M x y
  rows : ∀ x, ∑ y, M x y = 1
  balance : ∀ x y, π x * M x y = π y * M y x

variable {π M} (r : Reversible π M)
include r

theorem mean_one (f : V → ℝ) : mean π (one M f) = mean π f := by
  simp only [mean,one,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  calc ∑ x, π x * (M x y * f y) = ∑ x, (π y * M y x) * f y := Finset.sum_congr rfl fun x _ => by rw [← r.balance x y]; ring
    _ = π y * f y := by rw [← Finset.sum_mul,← Finset.mul_sum,r.rows,mul_one]

theorem one_sq_le (f : V → ℝ) : sq π (one M f) ≤ sq π f := by
  rw [show sq π f = mean π (fun x => f x^2) from rfl,← mean_one r]
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (r.weight x)
  have h : 0 ≤ ∑ y, M x y * (f y - one M f x)^2 := Finset.sum_nonneg fun y _ => mul_nonneg (r.nonneg x y) (sq_nonneg _)
  have e : ∑ y, M x y * (f y - one M f x)^2 = one M (fun x => f x^2) x - one M f x^2 := by
    have : ∀ y, M x y * (f y - one M f x)^2 = M x y * f y^2 - 2*one M f x*(M x y * f y) + one M f x^2*M x y := fun y => by ring
    simp only [this,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,r.rows]
    simp only [one]
    ring
  linarith

theorem one_const (c : ℝ) (x : V) : one M (fun _ => c) x = c := by
  rw [one,← Finset.sum_mul,r.rows,one_mul]

theorem one_sub (f g : V → ℝ) (x : V) : one M (fun y => f y - g y) x = one M f x - one M g x := by
  simp only [one,mul_sub,Finset.sum_sub_distrib]

theorem both_difference (f : V → ℝ) : both M (fun a b => f a - f b) = fun x y => one M f x - one M f y := by
  funext x y
  have : (fun b => one M (fun a => f a - f b) x) = fun b => one M f x - f b := by
    funext b
    rw [one_sub r,one_const r]
  rw [both,this,one_sub r,one_const r]

theorem sq₂_difference (f : V → ℝ) : sq₂ π (fun x y => f x - f y) = 2*sq π f - 2*mean π f^2 := by
  have e : ∀ x, ∑ y, π x * π y * (f x - f y)^2 = π x * f x^2 - 2*(π x * f x)*mean π f + π x * sq π f := by
    intro x
    have : ∀ y, π x * π y * (f x - f y)^2 = (π x * f x^2)*π y - 2*(π x * f x)*(π y * f y) + π x*(π y * f y^2) := fun y => by ring
    simp only [this,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,r.total]
    simp only [mean,sq]
    ring
  simp only [sq₂,e,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,r.total]
  simp only [mean,sq]
  ring

/-- The contraction on functions of mean zero is the contraction of the doubled step on odd functions. -/
theorem odd_gap_iff (κ : ℝ) : (∀ f, mean π f = 0 → sq π (one M f) ≤ κ^2*sq π f) ↔
    ∀ F, (∀ x y, F y x = -F x y) → sq₂ π (both M F) ≤ κ^2*sq₂ π F := by
  constructor
  · intro gap F odd
    let E : V → ℝ := fun x => mean π (F x)
    let G : V → V → ℝ := fun x y => F x y - E x
    have E0 : mean π E = 0 := by
      have s : mean π E = -mean π E := by
        simp only [mean,E,Finset.mul_sum]
        rw [← Finset.sum_neg_distrib,Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun x _ => by rw [odd y x]; ring
      linarith
    have G0 (x : V) : mean π (G x) = 0 := by
      have : mean π (G x) = mean π (F x) - E x*∑ y, π y := by
        simp only [mean,G,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [this,r.total,mul_one,sub_self]
    -- splitting a function into a row of mean zero and a function of the first copy
    have split (A : V → V → ℝ) (e : V → ℝ) (A0 : ∀ x, mean π (A x) = 0) :
        sq₂ π (fun x y => A x y + e x) = sq₂ π A + sq π e := by
      have row : ∀ x, ∑ y, π x * π y * (A x y + e x)^2 = (∑ y, π x * π y * A x y^2) + π x * e x^2 := by
        intro x
        have : ∀ y, π x * π y * (A x y + e x)^2 = π x * π y * A x y^2 + 2*π x*e x*(π y * A x y) + (π x * e x^2)*π y :=
          fun y => by ring
        simp only [this,Finset.sum_add_distrib,← Finset.mul_sum,r.total]
        have z : ∑ y, π y * A x y = 0 := A0 x
        rw [z]
        ring
      simp only [sq₂,sq,row,Finset.sum_add_distrib]
    have FG : F = fun x y => G x y + E x := by funext x y; simp [G]
    have bothF : both M F = fun x y => both M G x y + one M E x := by
      funext x y
      have : ∀ b, one M (fun a => F a b) x = one M (fun a => G a b) x + one M E x := by
        intro b
        have : (fun a => G a b) = fun a => F a b - E a := rfl
        rw [this,one_sub r]
        ring
      simp only [both,one] at this ⊢
      simp only [this,mul_add,Finset.sum_add_distrib]
      rw [← Finset.sum_mul,r.rows,one_mul]
    have row0 (x : V) : mean π (fun b => one M (fun a => G a b) x) = 0 := by
      have : mean π (fun b => one M (fun a => G a b) x) = one M (fun a => mean π (G a)) x := by
        simp only [mean,one,Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [this]
      simp only [G0]
      exact one_const r 0 x
    have both0 (x : V) : mean π (both M G x) = 0 := (mean_one r _).trans (row0 x)
    have low : sq₂ π (both M G) ≤ κ^2*sq₂ π G := by
      have a : sq₂ π (both M G) ≤ ∑ x, π x*(κ^2*sq π fun b => one M (fun a => G a b) x) := by
        simp only [sq₂]
        refine Finset.sum_le_sum fun x _ => ?_
        have : ∑ y, π x * π y * both M G x y^2 = π x*sq π (both M G x) := by
          simp only [sq,Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (gap _ (row0 x)) (r.weight x)
      have b : ∑ x, π x*(κ^2*sq π fun b => one M (fun a => G a b) x) =
          κ^2*∑ b, π b*sq π (one M fun a => G a b) := by
        simp only [sq,Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => by ring
      have d : ∑ b, π b*sq π (one M fun a => G a b) ≤ sq₂ π G := by
        have : sq₂ π G = ∑ b, π b*sq π fun a => G a b := by
          simp only [sq₂,sq,Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => by ring
        rw [this]
        exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (one_sq_le r _) (r.weight b)
      rw [b] at a
      exact a.trans (mul_le_mul_of_nonneg_left d (sq_nonneg κ))
    rw [bothF,split _ _ both0]
    conv_rhs => rw [FG,split _ _ G0]
    linarith [gap E E0]
  · intro gap f f0
    have g := gap (fun x y => f x - f y) (fun x y => by ring)
    rw [both_difference r,sq₂_difference r,sq₂_difference r,mean_one r,f0] at g
    linarith

end Exchange

end Foundations.Substitutions.YangMills
