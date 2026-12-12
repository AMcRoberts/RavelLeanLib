import Mathlib

/-! Blocked parity weights: exact averaging over interior orientation bits.

Orientation bits live in `ZMod 2`. A row `a` is a parity character, split into an interior part
`u a` and a boundary part `v a`, with real (signed) coefficient `J a`. With `t a = tanh (J a)`:

* `blocked`: summing `exp (∑ₐ J a χ_{u a}(x) χ_{v a}(y))` over all interior bits `x` gives
  `2^{|I|} (∏ₐ cosh J a) Z(y)`, where
  `Z(y) = ∑_{S : ∑_{a∈S} u a = 0} (∏_{a∈S} t a) χ_{∑_{a∈S} v a}(y)`.
  Only closed interior chains transmit a boundary parity.
* `factor` (with `split_of_indep`): if the rows are split into components whose interior spans form
  a direct sum, `Z` is the product of the component weights.
* `circuit_factor`: a component with exactly one nonzero dependency `C` contributes
  `1 + (∏_{a∈C} t a) χ_{v_C}(y)`; `one_add_eff` writes this as `exp (K χ) / cosh K` with
  `tanh K = ∏_{a∈C} t a` (series multiplication), and `parallel` adds the strengths of components
  with the same boundary character (signed, so they can cancel).
* `onesided`: a component whose charges all sit on the left boundary depends only on the left bits;
  `product_cov`: a product law has zero mixed covariance.
* `straddle_cov`: the exact mixed covariance through one straddling circuit, denominator kept:
  `N = τ (a·aFχ - aF·aχ) (b·bGψ - bG·bψ)`, with the normalized law dividing by `(a b + τ aχ bψ)²`.
-/

namespace Foundations.Substitutions.WilsonTick.Parity

open Finset

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- The sign character of `ZMod 2`. -/
def sg (z : ZMod 2) : ℝ := if z = 0 then 1 else -1

@[simp] lemma sg_zero : sg 0 = 1 := by simp [sg]

@[simp] lemma sg_one : sg 1 = -1 := by
  have : (1 : ZMod 2) ≠ 0 := by decide
  simp [sg, this]

lemma z2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

lemma z2_one_ne : (1 : ZMod 2) ≠ 0 := by decide

lemma z2_one_add : (1 : ZMod 2) + 1 = 0 := by decide

lemma z2_add_self2 (a : ZMod 2) : a + a = 0 := by revert a; decide

lemma sg_add (a b : ZMod 2) : sg (a + b) = sg a * sg b := by
  rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl <;>
    simp [z2_one_add]

lemma sg_sum {α : Type*} (s : Finset α) (f : α → ZMod 2) : sg (∑ i ∈ s, f i) = ∏ i ∈ s, sg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, sg_add, ih]

lemma sg_pm (a : ZMod 2) : sg a = 1 ∨ sg a = -1 := by unfold sg; split_ifs <;> simp

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The character `x ↦ (-1)^{u·x}`. -/
def chi (u x : I → ZMod 2) : ℝ := sg (∑ i, u i * x i)

lemma chi_comm (u x : I → ZMod 2) : chi u x = chi x u := by simp only [chi, mul_comm]

@[simp] lemma chi_zero (x : I → ZMod 2) : chi 0 x = 1 := by simp [chi]

@[simp] lemma chi_zero_right (u : I → ZMod 2) : chi u 0 = 1 := by simp [chi]

lemma chi_add (u u' x : I → ZMod 2) : chi (u + u') x = chi u x * chi u' x := by
  simp only [chi, Pi.add_apply, add_mul, sum_add_distrib, sg_add]

lemma chi_add_right (u x x' : I → ZMod 2) : chi u (x + x') = chi u x * chi u x' := by
  rw [chi_comm, chi_add, chi_comm x, chi_comm x']

lemma chi_pm (u x : I → ZMod 2) : chi u x = 1 ∨ chi u x = -1 := sg_pm _

lemma chi_sq (u x : I → ZMod 2) : chi u x * chi u x = 1 := by
  rcases chi_pm u x with h | h <;> rw [h] <;> norm_num

lemma chi_sum {α : Type*} (s : Finset α) (f : α → I → ZMod 2) (x : I → ZMod 2) :
    chi (∑ a ∈ s, f a) x = ∏ a ∈ s, chi (f a) x := by
  unfold chi
  rw [← sg_sum]
  congr 1
  simp only [Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

lemma chi_smul (s : ZMod 2) (u x : I → ZMod 2) : chi (s • u) x = if s = 0 then 1 else chi u x := by
  rcases z2_cases s with rfl | rfl
  · simp
  · simp [z2_one_ne]

lemma sum_sg_mul (c : ZMod 2) : ∑ z : ZMod 2, sg (c * z) = if c = 0 then 2 else 0 := by
  have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [hu, Finset.sum_pair z2_one_ne.symm]
  rcases z2_cases c with rfl | rfl <;> simp [z2_one_ne]; norm_num

/-- Character orthogonality. -/
theorem sum_chi (u : I → ZMod 2) :
    ∑ x : I → ZMod 2, chi u x = if u = 0 then (2 : ℝ) ^ Fintype.card I else 0 := by
  classical
  have h1 : ∀ x, chi u x = ∏ i, sg (u i * x i) := fun x => sg_sum _ _
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i z => sg (u i * z))]
  simp_rw [sum_sg_mul]
  split_ifs with hu
  · subst hu; simp
  · obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra h; push Not at h; exact hu (funext h)
    exact prod_eq_zero (mem_univ i) (if_neg hi)

/-! ### Rows and the blocked boundary weight -/

variable {ι B : Type*} [Fintype ι] [Fintype B] [DecidableEq ι] [DecidableEq B]

/-- The combination `∑_{a ∈ S} u a` of rows selected by `S`. -/
def comb {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (u : ι → V) (S : ι → ZMod 2) : V :=
  ∑ a, S a • u a

/-- The product of `t a` over the rows selected by `S`. -/
def tw (t : ι → ℝ) (S : ι → ZMod 2) : ℝ := ∏ a, if S a = 0 then 1 else t a

@[simp] lemma comb_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (u : ι → V) :
    comb u 0 = 0 := by simp [comb]

@[simp] lemma tw_zero (t : ι → ℝ) : tw t 0 = 1 := by simp [tw]

/-- The boundary weight `Z(y)`: closed interior chains, signed products of `tanh`,
boundary character of the chain. -/
def bw (u : ι → I → ZMod 2) (v : ι → B → ZMod 2) (t : ι → ℝ) (y : B → ZMod 2) : ℝ :=
  ∑ S : ι → ZMod 2, if comb u S = 0 then tw t S * chi (comb v S) y else 0

lemma exp_pm (J c : ℝ) (hc : c = 1 ∨ c = -1) :
    Real.exp (J * c) = Real.cosh J * (1 + Real.tanh J * c) := by
  rw [Real.tanh_eq_sinh_div_cosh, mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ (Real.cosh_pos J).ne']
  rcases hc with rfl | rfl
  · rw [mul_one, mul_one, Real.cosh_add_sinh]
  · rw [mul_neg_one, mul_neg_one, ← sub_eq_add_neg, Real.cosh_sub_sinh]

lemma prod_one_add (c : ι → ℝ) :
    ∏ a, (1 + c a) = ∑ S : ι → ZMod 2, ∏ a, (if S a = 0 then 1 else c a) := by
  have : ∀ a, 1 + c a = ∑ z : ZMod 2, (if z = 0 then 1 else c a) := fun a => by
    have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [hu, Finset.sum_pair z2_one_ne.symm]; simp [z2_one_ne]
  simp_rw [this]
  exact Fintype.prod_sum _

lemma term_split (t : ι → ℝ) (u : ι → I → ZMod 2) (v : ι → B → ZMod 2) (S : ι → ZMod 2)
    (x : I → ZMod 2) (y : B → ZMod 2) :
    ∏ a, (if S a = 0 then 1 else t a * (chi (u a) x * chi (v a) y)) =
      tw t S * chi (comb u S) x * chi (comb v S) y := by
  have hu : chi (comb u S) x = ∏ a, (if S a = 0 then 1 else chi (u a) x) := by
    unfold comb; rw [chi_sum]; simp_rw [chi_smul]
  have hv : chi (comb v S) y = ∏ a, (if S a = 0 then 1 else chi (v a) y) := by
    unfold comb; rw [chi_sum]; simp_rw [chi_smul]
  rw [hu, hv, tw, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun a _ => ?_
  split_ifs <;> ring

/-- **Blocked identity**: exact averaging over interior bits, by character orthogonality. -/
theorem blocked (u : ι → I → ZMod 2) (v : ι → B → ZMod 2) (J : ι → ℝ)
    (y : B → ZMod 2) :
    ∑ x : I → ZMod 2, Real.exp (∑ a, J a * (chi (u a) x * chi (v a) y)) =
      2 ^ Fintype.card I * (∏ a, Real.cosh (J a)) * bw u v (fun a => Real.tanh (J a)) y := by
  set t : ι → ℝ := fun a => Real.tanh (J a)
  have h1 : ∀ x : I → ZMod 2, Real.exp (∑ a, J a * (chi (u a) x * chi (v a) y)) =
      (∏ a, Real.cosh (J a)) * ∑ S : ι → ZMod 2, tw t S * chi (comb u S) x * chi (comb v S) y := by
    intro x
    rw [Real.exp_sum]
    have hc : ∀ a, chi (u a) x * chi (v a) y = 1 ∨ chi (u a) x * chi (v a) y = -1 := fun a => by
      rcases chi_pm (u a) x with h | h <;> rcases chi_pm (v a) y with h' | h' <;> simp [h, h']
    simp_rw [fun a => exp_pm (J a) _ (hc a)]
    rw [prod_mul_distrib, prod_one_add]
    simp_rw [term_split]; rfl
  simp_rw [h1]
  rw [← mul_sum, Finset.sum_comm]
  have h2 : ∀ S : ι → ZMod 2, ∑ x : I → ZMod 2, tw t S * chi (comb u S) x * chi (comb v S) y =
      if comb u S = 0 then 2 ^ Fintype.card I * (tw t S * chi (comb v S) y) else 0 := by
    intro S
    have : ∀ x, tw t S * chi (comb u S) x * chi (comb v S) y =
        chi (comb u S) x * (tw t S * chi (comb v S) y) := fun x => by ring
    simp_rw [this]; rw [← sum_mul, sum_chi]; split_ifs <;> ring
  simp_rw [h2]
  unfold bw
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  split_ifs <;> ring

/-! ### Dependence components -/

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (c : ι → κ)

/-- Extend a selection inside component `k` by zero. -/
def ext (k : κ) (T : {a // c a = k} → ZMod 2) : ι → ZMod 2 :=
  fun a => if h : c a = k then T ⟨a, h⟩ else 0

/-- The weight of component `k`. -/
def cw (u : ι → I → ZMod 2) (v : ι → B → ZMod 2) (t : ι → ℝ) (k : κ) (y : B → ZMod 2) : ℝ :=
  ∑ T : {a // c a = k} → ZMod 2,
    if comb u (ext c k T) = 0 then tw t (ext c k T) * chi (comb v (ext c k T)) y else 0

/-- Splitting a selection into its components. -/
def split : (ι → ZMod 2) ≃ ((k : κ) → {a // c a = k} → ZMod 2) where
  toFun S _ T := S T.1
  invFun F a := F (c a) ⟨a, rfl⟩
  left_inv _ := rfl
  right_inv F := by funext k T; obtain ⟨a, rfl⟩ := T; rfl

lemma ext_split (S : ι → ZMod 2) (k : κ) :
    ext c k (split c S k) = fun a => if c a = k then S a else 0 := by
  funext a; simp only [ext, split, Equiv.coe_fn_mk]; split_ifs <;> rfl

lemma comb_split {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (w : ι → V) (S : ι → ZMod 2) :
    comb w S = ∑ k, comb w (ext c k (split c S k)) := by
  simp only [comb, ext_split]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp [ite_smul]

lemma tw_split (t : ι → ℝ) (S : ι → ZMod 2) : tw t S = ∏ k, tw t (ext c k (split c S k)) := by
  simp only [tw, ext_split]
  rw [Finset.prod_comm]
  refine prod_congr rfl fun a _ => ?_
  rw [Finset.prod_eq_single (c a)]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · simp

/-- **Factorization over components.** -/
theorem factor (u : ι → I → ZMod 2) (v : ι → B → ZMod 2) (t : ι → ℝ) (y : B → ZMod 2)
    (hsplit : ∀ S, comb u S = 0 ↔ ∀ k, comb u (ext c k (split c S k)) = 0) :
    bw u v t y = ∏ k, cw c u v t k y := by
  unfold cw
  rw [Fintype.prod_sum]
  rw [← (split c).sum_comp]
  unfold bw
  refine sum_congr rfl fun S _ => ?_
  by_cases h : comb u S = 0
  · have hk := (hsplit S).1 h
    simp only [h, hk, if_true]
    rw [prod_mul_distrib, ← tw_split, comb_split c v S, chi_sum]
  · rw [if_neg h]
    obtain ⟨k, hk⟩ : ∃ k, ¬ comb u (ext c k (split c S k)) = 0 := by
      by_contra hc; push Not at hc; exact h ((hsplit S).2 hc)
    exact (prod_eq_zero (mem_univ k) (if_neg hk)).symm

/-- Direct sum of the component spans gives the component splitting of closed chains. -/
theorem split_of_indep (u : ι → I → ZMod 2)
    (hind : ∀ w : κ → (I → ZMod 2),
      (∀ k, w k ∈ Submodule.span (ZMod 2) (Set.range fun a : {a // c a = k} => u a.1)) →
        ∑ k, w k = 0 → ∀ k, w k = 0) (S : ι → ZMod 2) :
    comb u S = 0 ↔ ∀ k, comb u (ext c k (split c S k)) = 0 := by
  constructor
  · intro h
    refine hind _ (fun k => ?_) (by rw [← comb_split c u S]; exact h)
    unfold comb
    refine Submodule.sum_mem _ fun a _ => ?_
    by_cases ha : c a = k
    · simp only [ext_split, ha, if_true]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩)
    · simp only [ext_split, ha, if_false, zero_smul]; exact Submodule.zero_mem _
  · intro h
    rw [comb_split c u S]
    exact sum_eq_zero fun k _ => h k

/-! ### Series, parallel, one-sided -/

/-- A component with exactly one nonzero dependency `C`. -/
theorem circuit_factor (u : ι → I → ZMod 2) (v : ι → B → ZMod 2) (t : ι → ℝ) (k : κ)
    (C : {a // c a = k} → ZMod 2) (hC : C ≠ 0)
    (hker : ∀ T, comb u (ext c k T) = 0 ↔ T = 0 ∨ T = C) (y : B → ZMod 2) :
    cw c u v t k y = 1 + tw t (ext c k C) * chi (comb v (ext c k C)) y := by
  unfold cw
  rw [Fintype.sum_eq_add 0 C (Ne.symm hC) fun T hT => if_neg (by rw [hker]; tauto)]
  have h0 : ext c k 0 = 0 := by funext a; simp [ext]
  rw [if_pos ((hker 0).2 (Or.inl rfl)), if_pos ((hker C).2 (Or.inr rfl)), h0]
  simp

/-- The effective strength of a transmitting factor `1 + τ χ`. -/
def eff (τ : ℝ) : ℝ := Real.log ((1 + τ) / (1 - τ)) / 2

lemma tanh_eff {τ : ℝ} (hτ : |τ| < 1) : Real.tanh (eff τ) = τ := by
  have h1 : 0 < 1 + τ := by linarith [neg_abs_le τ]
  have h2 : 0 < 1 - τ := by linarith [le_abs_self τ]
  have hq : Real.exp (2 * eff τ) = (1 + τ) / (1 - τ) := by
    rw [eff, mul_div_cancel₀ _ two_ne_zero, Real.exp_log (div_pos h1 h2)]
  have hK : Real.exp (eff τ) * Real.exp (eff τ) = (1 + τ) / (1 - τ) := by
    rw [← Real.exp_add, ← two_mul, hq]
  have hm : Real.exp (-eff τ) * Real.exp (eff τ) = 1 := by rw [← Real.exp_add]; simp
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have he : 0 < Real.exp (eff τ) := Real.exp_pos _
  rw [div_div_div_cancel_right₀ two_ne_zero]
  rw [← mul_div_mul_right _ _ he.ne']
  rw [sub_mul, add_mul, hK, hm]
  field_simp
  ring

/-- `1 + τ χ = exp (K χ) / cosh K` with `tanh K = τ`. -/
lemma one_add_eff {τ : ℝ} (hτ : |τ| < 1) {χ : ℝ} (hχ : χ = 1 ∨ χ = -1) :
    1 + τ * χ = Real.exp (eff τ * χ) / Real.cosh (eff τ) := by
  rw [exp_pm _ _ hχ, tanh_eff hτ, mul_div_cancel_left₀ _ (Real.cosh_pos _).ne']

/-- Parallel components with the same boundary character add their (signed) strengths. -/
lemma parallel (K₁ K₂ χ : ℝ) :
    Real.exp (K₁ * χ) / Real.cosh K₁ * (Real.exp (K₂ * χ) / Real.cosh K₂) =
      Real.cosh (K₁ + K₂) / (Real.cosh K₁ * Real.cosh K₂) *
        (Real.exp ((K₁ + K₂) * χ) / Real.cosh (K₁ + K₂)) := by
  have h1 := (Real.cosh_pos K₁).ne'
  have h2 := (Real.cosh_pos K₂).ne'
  have h3 := (Real.cosh_pos (K₁ + K₂)).ne'
  rw [add_mul, Real.exp_add]
  field_simp

lemma chi_sum_type {BL BR : Type*} [Fintype BL] [Fintype BR] [DecidableEq BL] [DecidableEq BR] (w y : BL ⊕ BR → ZMod 2) :
    chi w y = chi (w ∘ Sum.inl) (y ∘ Sum.inl) * chi (w ∘ Sum.inr) (y ∘ Sum.inr) := by
  simp [chi, Fintype.sum_sum_type, sg_add]

/-- A component whose closed chains carry only left charges depends only on the left bits. -/
theorem onesided {BL BR : Type*} [Fintype BL] [Fintype BR] [DecidableEq BL] [DecidableEq BR] (u : ι → I → ZMod 2)
    (v : ι → BL ⊕ BR → ZMod 2) (t : ι → ℝ) (k : κ)
    (hL : ∀ T, comb u (ext c k T) = 0 → comb v (ext c k T) ∘ Sum.inr = 0)
    (y y' : BL ⊕ BR → ZMod 2) (hy : y ∘ Sum.inl = y' ∘ Sum.inl) :
    cw c u v t k y = cw c u v t k y' := by
  unfold cw
  refine sum_congr rfl fun T _ => ?_
  split_ifs with h
  · rw [chi_sum_type, chi_sum_type, hL T h, hy]
    simp
  · rfl

/-- A product law has zero mixed covariance. -/
theorem product_cov {α β : Type*} [Fintype α] [Fintype β] (f F : α → ℝ) (g G : β → ℝ) :
    (∑ p : α × β, f p.1 * g p.2 * (F p.1 * G p.2)) * (∑ p : α × β, f p.1 * g p.2) =
      (∑ p : α × β, f p.1 * g p.2 * F p.1) * (∑ p : α × β, f p.1 * g p.2 * G p.2) := by
  simp only [Fintype.sum_prod_type]
  have e1 : ∀ x, ∑ y, f x * g y * (F x * G y) = (f x * F x) * ∑ y, g y * G y := fun x => by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have e2 : ∀ x, ∑ y, f x * g y = f x * ∑ y, g y := fun x => by rw [mul_sum]
  have e3 : ∀ x, ∑ y, f x * g y * F x = (f x * F x) * ∑ y, g y := fun x => by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have e4 : ∀ x, ∑ y, f x * g y * G y = f x * ∑ y, g y * G y := fun x => by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  simp_rw [e1, e2, e3, e4, ← sum_mul]
  ring

/-- **One straddling circuit**: exact mixed covariance, denominator kept.

The boundary law is `Z(x, y) = f x · g y · (1 + τ χ x ψ y)` (left law `f`, right law `g`, one
transmitting circuit with signed strength `τ` and boundary characters `χ`, `ψ`). Then
`(∑ Z F G)(∑ Z) - (∑ Z F)(∑ Z G) = τ (a aFχ - aF aχ)(b bGψ - bG bψ)`, so after normalizing by
`(∑ Z)² = (a b + τ aχ bψ)²` the covariance is `τ Cov_f(F, χ) Cov_g(G, ψ) / (1 + τ m_χ m_ψ)²`. -/
theorem straddle_cov {α β : Type*} [Fintype α] [Fintype β] (f F χ : α → ℝ) (g G ψ : β → ℝ)
    (τ : ℝ) :
    let Z : α × β → ℝ := fun p => f p.1 * g p.2 * (1 + τ * (χ p.1 * ψ p.2))
    (∑ p, Z p * (F p.1 * G p.2)) * (∑ p, Z p) - (∑ p, Z p * F p.1) * (∑ p, Z p * G p.2) =
      τ * ((∑ x, f x) * (∑ x, f x * F x * χ x) - (∑ x, f x * F x) * (∑ x, f x * χ x)) *
        ((∑ y, g y) * (∑ y, g y * G y * ψ y) - (∑ y, g y * G y) * (∑ y, g y * ψ y)) := by
  intro Z
  have hZ : ∀ (H : α → ℝ) (K : β → ℝ), ∑ p, Z p * (H p.1 * K p.2) =
      (∑ x, f x * H x) * (∑ y, g y * K y) +
        τ * ((∑ x, f x * H x * χ x) * (∑ y, g y * K y * ψ y)) := by
    intro H K
    simp only [Z, Fintype.sum_prod_type]
    rw [sum_mul_sum, sum_mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  have h1 := hZ F G
  have h2 := hZ (fun _ => 1) (fun _ => 1)
  have h3 := hZ F (fun _ => 1)
  have h4 := hZ (fun _ => 1) G
  simp only [mul_one, one_mul] at h2 h3 h4
  have e2 : ∑ p, Z p = ∑ p, Z p * (1 * 1) := by simp
  have e3 : ∑ p, Z p * F p.1 = ∑ p, Z p * (F p.1 * 1) := by simp
  have e4 : ∑ p, Z p * G p.2 = ∑ p, Z p * (1 * G p.2) := by simp
  rw [e2, e3, e4]
  simp only [mul_one, one_mul] at *
  rw [h1, h2, h3, h4]
  ring

/-! ### Two overlapping dependencies

A component whose closed chains are exactly `0, C, D, C + D`. Write `p` for the product of `t` over
rows only in `C`, `q` for rows only in `D`, `r` for rows shared by both. Then the boundary factor is
`1 + p r χ_C + q r χ_D + p q χ_C χ_D` (`two_cycle_factor`): the shared rows cancel in `C + D`.
Against independent factors `(1 + p r χ_C)(1 + q r χ_D)` the cross coefficient differs by
`p q (1 - r²)`; for independent uniform boundary characters this is exactly the normalized
covariance (`two_cycle_cov`), and `4 p q (1 - r²)` is the four-value cross-ratio difference
(`two_cycle_cross`). A strong shared row (`r² ≈ 1`) suppresses the defect through
`1 - tanh² J = sech² J ≤ 4 e^{-2|J|}` (`one_sub_tanh_sq_le`). -/

lemma ext_add (k : κ) (C D : {a // c a = k} → ZMod 2) : ext c k (C + D) = ext c k C + ext c k D := by
  funext a; simp only [ext, Pi.add_apply]; split_ifs <;> simp

lemma comb_add {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (w : ι → V) (S S' : ι → ZMod 2) :
    comb w (S + S') = comb w S + comb w S' := by
  simp [comb, add_smul, sum_add_distrib]

/-- Products over rows only in `C`, only in `D`, and in both. -/
def onlyL (t : ι → ℝ) (C D : ι → ZMod 2) : ℝ := ∏ a, if C a ≠ 0 ∧ D a = 0 then t a else 1

def both (t : ι → ℝ) (C D : ι → ZMod 2) : ℝ := ∏ a, if C a ≠ 0 ∧ D a ≠ 0 then t a else 1

lemma tw_split2 (t : ι → ℝ) (C D : ι → ZMod 2) :
    tw t C = onlyL t C D * both t C D ∧ tw t D = onlyL t D C * both t C D ∧
      tw t (C + D) = onlyL t C D * onlyL t D C := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [tw, onlyL, both, ← prod_mul_distrib]
    refine prod_congr rfl fun a _ => ?_
    rcases z2_cases (C a) with h | h <;> rcases z2_cases (D a) with h' | h' <;>
      simp [h, h', z2_one_ne, z2_one_add]

/-- **Two-dependency boundary factor.** -/
theorem two_cycle_factor (u : ι → I → ZMod 2) (v : ι → B → ZMod 2) (t : ι → ℝ) (k : κ)
    (C D : {a // c a = k} → ZMod 2) (hC : C ≠ 0) (hD : D ≠ 0) (hCD : C ≠ D)
    (hker : ∀ T, comb u (ext c k T) = 0 ↔ T = 0 ∨ T = C ∨ T = D ∨ T = C + D) (y : B → ZMod 2) :
    let C' := ext c k C
    let D' := ext c k D
    cw c u v t k y = 1 + onlyL t C' D' * both t C' D' * chi (comb v C') y +
      onlyL t D' C' * both t C' D' * chi (comb v D') y +
        onlyL t C' D' * onlyL t D' C' * (chi (comb v C') y * chi (comb v D') y) := by
  intro C' D'
  obtain ⟨h1, h2, h3⟩ := tw_split2 t C' D'
  have hCD0 : C + D ≠ 0 := fun h => hCD (by
    funext a; have := congrFun h a; simp only [Pi.add_apply, Pi.zero_apply] at this
    calc C a = C a + D a + D a := by rw [add_assoc, z2_add_self2, add_zero]
      _ = D a := by rw [this, zero_add])
  have hCDC : C + D ≠ C := fun h => hD (by simpa using h)
  have hCDD : C + D ≠ D := fun h => hC (by simpa using h)
  have hS : (univ.filter fun T => comb u (ext c k T) = 0) = {0, C, D, C + D} := by
    ext T; simp [hker]
  unfold cw
  rw [← sum_filter, hS, sum_insert (by simp [Ne.symm hC, Ne.symm hD, Ne.symm hCD0]),
    sum_insert (by simp [hCD, Ne.symm hCDC]), sum_insert (by simp [Ne.symm hCDD]), sum_singleton]
  have h0 : ext c k 0 = 0 := by funext a; simp [ext]
  simp only [h0, tw_zero, comb_zero, chi_zero, ext_add, comb_add, chi_add]
  change 1 * 1 + (tw t C' * chi (comb v C') y + (tw t D' * chi (comb v D') y +
    tw t (C' + D') * (chi (comb v C') y * chi (comb v D') y))) = _
  rw [h1, h2, h3]; ring

/-- Moments of a two-dependency factor under uniform boundary bits, when the two boundary charges
are independent (`wC ≠ 0`, `wD ≠ 0`, `wC ≠ wD`). -/
theorem two_cycle_moments (wC wD : B → ZMod 2) (hC : wC ≠ 0) (hD : wD ≠ 0) (hCD : wC ≠ wD)
    (a b e : ℝ) :
    let Z : (B → ZMod 2) → ℝ := fun y => 1 + a * chi wC y + b * chi wD y + e * (chi wC y * chi wD y)
    ∑ y, Z y = 2 ^ Fintype.card B ∧ ∑ y, Z y * chi wC y = 2 ^ Fintype.card B * a ∧
      ∑ y, Z y * chi wD y = 2 ^ Fintype.card B * b ∧
        ∑ y, Z y * (chi wC y * chi wD y) = 2 ^ Fintype.card B * e := by
  intro Z
  have s0 : ∑ y : B → ZMod 2, (1 : ℝ) = 2 ^ Fintype.card B := by
    rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul, mul_one]; push_cast; ring
  have sC : ∑ y, chi wC y = 0 := by rw [sum_chi, if_neg hC]
  have sD : ∑ y, chi wD y = 0 := by rw [sum_chi, if_neg hD]
  have sCD : ∑ y, chi wC y * chi wD y = 0 := by
    simp_rw [← chi_add]; rw [sum_chi, if_neg]
    intro h; apply hCD; funext i; have := congrFun h i
    simp only [Pi.add_apply, Pi.zero_apply] at this
    calc wC i = wC i + wD i + wD i := by rw [add_assoc, z2_add_self2, add_zero]
      _ = wD i := by rw [this, zero_add]
  have q1 : ∀ y, chi wC y * chi wC y = 1 := chi_sq wC
  have q2 : ∀ y, chi wD y * chi wD y = 1 := chi_sq wD
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Z, sum_add_distrib, ← mul_sum, sC, sD, sCD, s0]; ring
  · have : ∀ y, Z y * chi wC y = chi wC y + a + b * (chi wC y * chi wD y) + e * chi wD y := fun y => by
      simp only [Z]; linear_combination (a + e * chi wD y) * q1 y
    simp only [this, sum_add_distrib, ← mul_sum, sC, sD, sCD, sum_const, card_univ, nsmul_eq_mul, s0]
    rw [← s0]; simp
  · have : ∀ y, Z y * chi wD y = chi wD y + a * (chi wC y * chi wD y) + b + e * chi wC y := fun y => by
      simp only [Z]; linear_combination (b + e * chi wC y) * q2 y
    simp only [this, sum_add_distrib, ← mul_sum, sC, sD, sCD]
    rw [← s0]; simp
  · have : ∀ y, Z y * (chi wC y * chi wD y) = chi wC y * chi wD y + a * chi wD y + b * chi wC y + e := fun y => by
      simp only [Z]
      linear_combination (a * chi wD y + e * chi wD y * chi wD y) * q1 y + (b * chi wC y + e) * q2 y
    simp only [this, sum_add_distrib, ← mul_sum, sC, sD, sCD]
    rw [← s0]; simp

/-- **Two-dependency covariance**: normalized, exactly `p q (1 - r²)`. -/
theorem two_cycle_cov (wC wD : B → ZMod 2) (hC : wC ≠ 0) (hD : wD ≠ 0) (hCD : wC ≠ wD) (p q r : ℝ) :
    let Z : (B → ZMod 2) → ℝ := fun y =>
      1 + p * r * chi wC y + q * r * chi wD y + p * q * (chi wC y * chi wD y)
    (∑ y, Z y * (chi wC y * chi wD y)) / ∑ y, Z y -
        (∑ y, Z y * chi wC y) / (∑ y, Z y) * ((∑ y, Z y * chi wD y) / ∑ y, Z y) =
      p * q * (1 - r ^ 2) := by
  intro Z
  obtain ⟨m0, m1, m2, m3⟩ := two_cycle_moments wC wD hC hD hCD (p * r) (q * r) (p * q)
  simp only at m0 m1 m2 m3
  change (∑ y, Z y * (chi wC y * chi wD y)) / ∑ y, Z y - _ = _
  rw [m0, m1, m2, m3]
  have : (2 : ℝ) ^ Fintype.card B ≠ 0 := by positivity
  field_simp
  try ring

/-- The four-value cross-ratio difference: `4 p q (1 - r²)`. -/
theorem two_cycle_cross (p q r : ℝ) :
    let Z : ℝ → ℝ → ℝ := fun x y => 1 + p * r * x + q * r * y + p * q * (x * y)
    Z 1 1 * Z (-1) (-1) - Z 1 (-1) * Z (-1) 1 = 4 * (p * q * (1 - r ^ 2)) := by
  intro Z; simp only [Z]; ring

/-- Against independent factors, the cross coefficient differs by `p q (1 - r²)`. -/
theorem two_cycle_defect (p q r x y : ℝ) :
    (1 + p * r * x + q * r * y + p * q * (x * y)) - (1 + p * r * x) * (1 + q * r * y) =
      p * q * (1 - r ^ 2) * (x * y) := by ring

/-- **General cycle combinations**: with `s e` the number of selected basis cycles using row `e`,
the actual weight `∏ t^(s mod 2)` and the independent-cycle weight `∏ t^s` have the same sign,
and their difference factors as `∏ t^(s mod 2) · (1 - ∏ (t²)^(s / 2))`. -/
theorem cycle_combination {α : Type*} (u : Finset α) (t : α → ℝ) (s : α → ℕ) :
    ∏ e ∈ u, t e ^ s e = (∏ e ∈ u, t e ^ (s e % 2)) * ∏ e ∈ u, (t e ^ 2) ^ (s e / 2) ∧
      0 ≤ ∏ e ∈ u, (t e ^ 2) ^ (s e / 2) ∧
      ∏ e ∈ u, t e ^ (s e % 2) - ∏ e ∈ u, t e ^ s e =
        (∏ e ∈ u, t e ^ (s e % 2)) * (1 - ∏ e ∈ u, (t e ^ 2) ^ (s e / 2)) := by
  have h : ∏ e ∈ u, t e ^ s e = (∏ e ∈ u, t e ^ (s e % 2)) * ∏ e ∈ u, (t e ^ 2) ^ (s e / 2) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun e _ => ?_
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  refine ⟨h, prod_nonneg fun e _ => pow_nonneg (sq_nonneg _) _, ?_⟩
  rw [h]; ring

/-- The magnitude of the difference, for `|t| ≤ 1`. -/
theorem cycle_combination_abs {α : Type*} (u : Finset α) (t : α → ℝ) (s : α → ℕ)
    (ht : ∀ e ∈ u, |t e| ≤ 1) :
    |∏ e ∈ u, t e ^ (s e % 2) - ∏ e ∈ u, t e ^ s e| =
      (∏ e ∈ u, |t e| ^ (s e % 2)) * (1 - ∏ e ∈ u, |t e| ^ (2 * (s e / 2))) := by
  rw [(cycle_combination u t s).2.2, abs_mul, abs_prod]
  congr 1
  · exact prod_congr rfl fun e _ => abs_pow _ _
  · have h1 : ∏ e ∈ u, (t e ^ 2) ^ (s e / 2) = ∏ e ∈ u, |t e| ^ (2 * (s e / 2)) :=
      prod_congr rfl fun e _ => by rw [pow_mul, sq_abs]
    have h2 : ∏ e ∈ u, |t e| ^ (2 * (s e / 2)) ≤ 1 :=
      prod_le_one (fun e _ => by positivity) fun e he => pow_le_one₀ (abs_nonneg _) (ht e he)
    rw [h1, abs_of_nonneg (by linarith)]

/-- A strong shared row: `1 - tanh² J = 1 / cosh² J ≤ 4 e^{-2|J|}`. -/
theorem one_sub_tanh_sq_le (J : ℝ) : 1 - Real.tanh J ^ 2 ≤ 4 * Real.exp (-2 * |J|) := by
  have hc := Real.cosh_pos J
  have h1 : 1 - Real.tanh J ^ 2 = 1 / Real.cosh J ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow]
    field_simp
    linarith [Real.cosh_sq J]
  have h2 : Real.exp |J| / 2 ≤ Real.cosh J := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    linarith [Real.exp_pos (-|J|)]
  rw [h1, div_le_iff₀ (by positivity)]
  have h3 : Real.exp (-2 * |J|) * Real.exp |J| ^ 2 = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf; exact Real.exp_zero
  nlinarith [Real.exp_pos |J|, Real.exp_pos (-2 * |J|), mul_le_mul h2 h2 (by positivity) hc.le]

/-! ### Exterior-normalized two-dependency covariance (hidden sign)

The two-dependency factor is `E[(1 + p s X)(1 + q t X)]` for a hidden sign `X` with `E X = r`
(`hidden_factor`). Tilt by arbitrary positive one-sided exterior weights `F(s) = (a, b)` and
`G(t) = (c, d)`. Given `X`, the signs `s, t` stay independent, so (`hidden_cov`)
`Cov(s, t) = P(X=+) P(X=-) Δm_s Δm_t` exactly, with `|Δm_s| ≤ 2|p|`, `|Δm_t| ≤ 2|q|`
(`mean_shift`), and posterior odds of the sign opposite to `r` at most
`exp (-2 (atanh r - atanh |p| - atanh |q|))` (`hidden_odds`). Hence (`hidden_cov_bound`)
`|Cov(s, t)| ≤ 4 |p q| · min (1/4, odds)`. No global sup/inf of the exterior is used. -/

section Hidden

variable (a b c d p q r : ℝ)

/-- Summed over `X = ±1` with prior `(1 + r X)/2`. -/
theorem hidden_factor (s t : ℝ) (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) :
    (1 + r) / 2 * ((1 + p * s) * (1 + q * t)) + (1 - r) / 2 * ((1 - p * s) * (1 - q * t)) =
      1 + p * r * s + q * r * t + p * q * (s * t) := by ring

/-- Marginal and first moment of `s` given `X`. -/
def hA (X : ℝ) : ℝ := a * (1 + p * X) + b * (1 - p * X)
def hAs (X : ℝ) : ℝ := a * (1 + p * X) - b * (1 - p * X)
/-- The prior of `X`. -/
def hpi (X : ℝ) : ℝ := (1 + r * X) / 2

/-- **Mean shift**: the conditional mean of `s` moves by at most `2|p|` when `X` flips. -/
theorem mean_shift (ha : 0 < a) (hb : 0 < b) (hp : |p| < 1) :
    |hAs a b p 1 / hA a b p 1 - hAs a b p (-1) / hA a b p (-1)| ≤ 2 * |p| := by
  have hp1 : -1 < p := by linarith [neg_abs_le p]
  have hp2 : p < 1 := by linarith [le_abs_self p]
  have h1 : 0 < hA a b p 1 := by unfold hA; nlinarith
  have h2 : 0 < hA a b p (-1) := by unfold hA; nlinarith
  have hprod : hA a b p 1 * hA a b p (-1) = (a + b) ^ 2 - p ^ 2 * (a - b) ^ 2 := by unfold hA; ring
  have hge : 4 * a * b ≤ hA a b p 1 * hA a b p (-1) := by
    have hp2s : p ^ 2 ≤ 1 := by nlinarith
    rw [hprod]; nlinarith [mul_le_mul_of_nonneg_right hp2s (sq_nonneg (a - b))]
  rw [div_sub_div _ _ h1.ne' h2.ne']
  have hnum : hAs a b p 1 * hA a b p (-1) - hA a b p 1 * hAs a b p (-1) = 8 * a * b * p := by
    unfold hA hAs; ring
  rw [hnum, abs_div, abs_of_pos (mul_pos h1 h2), div_le_iff₀ (mul_pos h1 h2)]
  have : |8 * a * b * p| = 8 * a * b * |p| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 * a * b)]
  rw [this]
  nlinarith [abs_nonneg p, mul_pos ha hb]

/-- The likelihood ratio of `X = -1` against `X = +1` from one side is at most `(1+|p|)/(1-|p|)`. -/
theorem likelihood_ratio (ha : 0 < a) (hb : 0 < b) (hp : |p| < 1) :
    hA a b p (-1) / hA a b p 1 ≤ (1 + |p|) / (1 - |p|) ∧
      hA a b p 1 / hA a b p (-1) ≤ (1 + |p|) / (1 - |p|) := by
  have hl := neg_abs_le p
  have hu := le_abs_self p
  have h1 : 0 < hA a b p 1 := by unfold hA; nlinarith
  have h2 : 0 < hA a b p (-1) := by unfold hA; nlinarith
  have hd : 0 < 1 - |p| := by linarith
  constructor
  · rw [div_le_div_iff₀ h1 hd]; unfold hA; nlinarith
  · rw [div_le_div_iff₀ h2 hd]; unfold hA; nlinarith

/-- `(1 + x)/(1 - x) = exp (2 atanh x)`, with `atanh = eff`. -/
lemma ratio_eff {x : ℝ} (hx : |x| < 1) : (1 + x) / (1 - x) = Real.exp (2 * eff x) := by
  have h1 : 0 < 1 + x := by linarith [neg_abs_le x]
  have h2 : 0 < 1 - x := by linarith [le_abs_self x]
  rw [eff, mul_div_cancel₀ _ two_ne_zero, Real.exp_log (div_pos h1 h2)]

/-- **Exact exterior-normalized covariance** of the two boundary signs. -/
theorem hidden_cov (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hp : |p| < 1)
    (hq : |q| < 1) (hr : |r| < 1) :
    let wP := hpi r 1 * hA a b p 1 * hA c d q 1
    let wM := hpi r (-1) * hA a b p (-1) * hA c d q (-1)
    let Z := wP + wM
    let Es := (hpi r 1 * hAs a b p 1 * hA c d q 1 + hpi r (-1) * hAs a b p (-1) * hA c d q (-1)) / Z
    let Et := (hpi r 1 * hA a b p 1 * hAs c d q 1 + hpi r (-1) * hA a b p (-1) * hAs c d q (-1)) / Z
    let Est := (hpi r 1 * hAs a b p 1 * hAs c d q 1 + hpi r (-1) * hAs a b p (-1) * hAs c d q (-1)) / Z
    Est - Es * Et = wP / Z * (wM / Z) * (hAs a b p 1 / hA a b p 1 - hAs a b p (-1) / hA a b p (-1)) *
      (hAs c d q 1 / hA c d q 1 - hAs c d q (-1) / hA c d q (-1)) := by
  intro wP wM Z Es Et Est
  have hl := neg_abs_le p; have hu := le_abs_self p
  have hl' := neg_abs_le q; have hu' := le_abs_self q
  have hlr := neg_abs_le r; have hur := le_abs_self r
  have h1 : 0 < hA a b p 1 := by unfold hA; nlinarith
  have h2 : 0 < hA a b p (-1) := by unfold hA; nlinarith
  have h3 : 0 < hA c d q 1 := by unfold hA; nlinarith
  have h4 : 0 < hA c d q (-1) := by unfold hA; nlinarith
  have hπ1 : 0 < hpi r 1 := by unfold hpi; linarith
  have hπ2 : 0 < hpi r (-1) := by unfold hpi; linarith
  have hZ : 0 < Z := by positivity
  simp only [Es, Et, Est, Z, wP, wM] at hZ ⊢
  field_simp
  ring

/-- **Posterior odds** of the sign opposite to `r ≥ 0`. -/
theorem hidden_odds (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hp : |p| < 1)
    (hq : |q| < 1) (hr0 : 0 ≤ r) (hr : r < 1) :
    hpi r (-1) * hA a b p (-1) * hA c d q (-1) / (hpi r 1 * hA a b p 1 * hA c d q 1) ≤
      Real.exp (-2 * (eff r - eff |p| - eff |q|)) := by
  have hl := neg_abs_le p; have hu := le_abs_self p
  have hl' := neg_abs_le q; have hu' := le_abs_self q
  have h1 : 0 < hA a b p 1 := by unfold hA; nlinarith
  have h2 : 0 < hA a b p (-1) := by unfold hA; nlinarith
  have h3 : 0 < hA c d q 1 := by unfold hA; nlinarith
  have h4 : 0 < hA c d q (-1) := by unfold hA; nlinarith
  have hπ1 : 0 < hpi r 1 := by unfold hpi; linarith
  have hπ2 : 0 < hpi r (-1) := by unfold hpi; linarith
  have hrr : |r| < 1 := by rw [abs_of_nonneg hr0]; exact hr
  have hpa : |(|p|)| < 1 := by rw [abs_abs]; exact hp
  have hqa : |(|q|)| < 1 := by rw [abs_abs]; exact hq
  have e1 : Real.exp (-2 * (eff r - eff |p| - eff |q|)) =
      (1 + |p|) / (1 - |p|) * ((1 + |q|) / (1 - |q|)) / ((1 + r) / (1 - r)) := by
    rw [ratio_eff hpa, ratio_eff hqa, ratio_eff hrr, ← Real.exp_add, ← Real.exp_sub]; ring_nf
  rw [e1]
  have lp := (likelihood_ratio a b p ha hb hp).1
  have lq := (likelihood_ratio c d q hc hd hq).1
  have hpr : hpi r (-1) / hpi r 1 = 1 / ((1 + r) / (1 - r)) := by
    have r1 : (1 : ℝ) - r ≠ 0 := by linarith
    have r2 : (1 : ℝ) + r ≠ 0 := by linarith
    unfold hpi; field_simp; ring
  calc hpi r (-1) * hA a b p (-1) * hA c d q (-1) / (hpi r 1 * hA a b p 1 * hA c d q 1)
      = hpi r (-1) / hpi r 1 * (hA a b p (-1) / hA a b p 1) * (hA c d q (-1) / hA c d q 1) := by
        field_simp
    _ ≤ hpi r (-1) / hpi r 1 * ((1 + |p|) / (1 - |p|)) * ((1 + |q|) / (1 - |q|)) := by
        gcongr
    _ = _ := by rw [hpr]; ring

/-- **Exterior-normalized covariance bound**: `|Cov| ≤ 4|p q| min (1/4, odds)` (case `r ≥ 0`;
the case `r ≤ 0` is the same after `X ↦ -X`, `(p, q, r) ↦ (-p, -q, -r)`). -/
theorem hidden_cov_bound (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hp : |p| < 1)
    (hq : |q| < 1) (hr0 : 0 ≤ r) (hr : r < 1) :
    let wP := hpi r 1 * hA a b p 1 * hA c d q 1
    let wM := hpi r (-1) * hA a b p (-1) * hA c d q (-1)
    let Z := wP + wM
    let Es := (hpi r 1 * hAs a b p 1 * hA c d q 1 + hpi r (-1) * hAs a b p (-1) * hA c d q (-1)) / Z
    let Et := (hpi r 1 * hA a b p 1 * hAs c d q 1 + hpi r (-1) * hA a b p (-1) * hAs c d q (-1)) / Z
    let Est := (hpi r 1 * hAs a b p 1 * hAs c d q 1 + hpi r (-1) * hAs a b p (-1) * hAs c d q (-1)) / Z
    |Est - Es * Et| ≤ 4 * |p * q| * min (1 / 4) (Real.exp (-2 * (eff r - eff |p| - eff |q|))) := by
  intro wP wM Z Es Et Est
  have hrr : |r| < 1 := by rw [abs_of_nonneg hr0]; exact hr
  have hcov := hidden_cov a b c d p q r ha hb hc hd hp hq hrr
  simp only at hcov
  rw [hcov]
  have hl := neg_abs_le p; have hu := le_abs_self p
  have hl' := neg_abs_le q; have hu' := le_abs_self q
  have h1 : 0 < hA a b p 1 := by unfold hA; nlinarith
  have h2 : 0 < hA a b p (-1) := by unfold hA; nlinarith
  have h3 : 0 < hA c d q 1 := by unfold hA; nlinarith
  have h4 : 0 < hA c d q (-1) := by unfold hA; nlinarith
  have hπ1 : 0 < hpi r 1 := by unfold hpi; linarith
  have hπ2 : 0 < hpi r (-1) := by unfold hpi; linarith
  have hwP : 0 < wP := by positivity
  have hwM : 0 < wM := by positivity
  have hZ : 0 < Z := by positivity
  set x := wP / Z
  set y := wM / Z
  have hx : 0 < x := div_pos hwP hZ
  have hy : 0 < y := div_pos hwM hZ
  have hxy : x + y = 1 := by simp only [x, y]; rw [← add_div]; exact div_self hZ.ne'
  have hodds := hidden_odds a b c d p q r ha hb hc hd hp hq hr0 hr
  have hyx : y / x ≤ Real.exp (-2 * (eff r - eff |p| - eff |q|)) := by
    have : y / x = wM / wP := by simp only [x, y]; field_simp
    rw [this]; exact hodds
  have hm : x * y ≤ min (1 / 4) (Real.exp (-2 * (eff r - eff |p| - eff |q|))) := by
    refine le_min (by nlinarith [sq_nonneg (x - y)]) ?_
    calc x * y ≤ y / x := by
          rw [le_div_iff₀ hx]; nlinarith [mul_pos hx hy]
      _ ≤ _ := hyx
  have ms := mean_shift a b p ha hb hp
  have mt := mean_shift c d q hc hd hq
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos hx, abs_of_pos hy, abs_mul]
  calc x * y * |hAs a b p 1 / hA a b p 1 - hAs a b p (-1) / hA a b p (-1)| *
        |hAs c d q 1 / hA c d q 1 - hAs c d q (-1) / hA c d q (-1)|
      ≤ min (1 / 4) (Real.exp (-2 * (eff r - eff |p| - eff |q|))) * (2 * |p|) * (2 * |q|) := by
        gcongr
    _ = _ := by ring

end Hidden

end

end Foundations.Substitutions.WilsonTick.Parity
