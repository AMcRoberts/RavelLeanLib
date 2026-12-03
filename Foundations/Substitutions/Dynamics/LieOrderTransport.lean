import Foundations.Substitutions.Dynamics.OrderedSignatureTransport

/-! An order-dependent Pisot bound for EVERY nonzero bracket expression.
This is an induction on expressions, not a bounded-order experiment. It
does not assert that all actual relative sheet information is of this form. -/
namespace Foundations.Substitutions.Dynamics.LieOrderTransport

open OrderedSignatureTransport

inductive Expression (I : Type*) where
  | letter : I → Expression I
  | comm : Expression I → Expression I → Expression I

variable {I : Type*}

def leaves : Expression I → List I
  | .letter i => [i]
  | .comm p q => leaves p++leaves q

def degree (e : Expression I) : ℕ := (leaves e).length

theorem degree_pos (e : Expression I) : 0<degree e := by
  induction e with
  | letter i => simp [degree,leaves]
  | comm p q hp hq => simp only [degree,leaves,List.length_append] at *; omega

def evaluate {B : Type*} [Ring B] (letter : I → B) : Expression I → B
  | .letter i => letter i
  | .comm p q => bracket (evaluate letter p) (evaluate letter q)

def multiplier {K : Type*} [CommMonoid K] (value : I → K) (e : Expression I) : K :=
  ((leaves e).map value).prod

theorem evaluate_eigen {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (T : B →ₐ[R] B) (letter : I → B) (value : I → R)
    (eigen : ∀ i, T (letter i)=value i • letter i) (e : Expression I) :
    T (evaluate letter e)=multiplier value e • evaluate letter e := by
  induction e with
  | letter i => simpa [evaluate,multiplier,leaves] using eigen i
  | comm p q hp hq =>
    simpa [evaluate,multiplier,leaves,List.map_append,List.prod_append] using
      bracket_eigen T (evaluate letter p) (evaluate letter q) _ _ hp hq

theorem evaluate_congr {B : Type*} [Ring B] (f g : I → B) (e : Expression I)
    (same : ∀ i ∈ leaves e, f i=g i) : evaluate f e=evaluate g e := by
  induction e with
  | letter i => exact same i (by simp [leaves])
  | comm p q hp hq =>
    exact congrArg₂ bracket
      (hp (fun i hi => same i (by simp [leaves,hi])))
      (hq (fun i hi => same i (by simp [leaves,hi])))

theorem evaluate_constant {B : Type*} [Ring B] (x : B) (e : Expression I) :
    evaluate (fun _ => x) e=if degree e=1 then x else 0 := by
  induction e with
  | letter i => simp [evaluate,degree,leaves]
  | comm p q hp hq =>
    have hd : degree (.comm p q)≠1 := by
      have h1 := degree_pos p
      have h2 := degree_pos q
      simp only [degree,leaves,List.length_append] at *
      omega
    rw [if_neg hd]
    change bracket (evaluate (fun _ => x) p) (evaluate (fun _ => x) q)=0
    rw [hp,hq]
    split_ifs <;> simp [bracket]

theorem stable_leaf_of_nonzero {B : Type*} [Ring B]
    (letter : I → B) (perron : I) (e : Expression I) (higher : 2≤degree e)
    (nonzero : evaluate letter e≠0) : ∃ i ∈ leaves e, i≠perron := by
  classical
  by_contra absent
  have same : ∀ i ∈ leaves e, letter i=letter perron := by
    intro i hi
    have he : i=perron := by by_contra hn; exact absent ⟨i,hi,hn⟩
    rw [he]
  have he := evaluate_congr letter (fun _ => letter perron) e same
  rw [evaluate_constant,if_neg (by omega)] at he
  exact nonzero he

theorem norm_product_le {K : Type*} [NormedField K]
    (beta : ℝ) (positive : 0≤beta) (value : I → K)
    (bounded : ∀ i, ‖value i‖≤beta) (w : List I) :
    ‖(w.map value).prod‖≤beta^w.length := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons,List.prod_cons,norm_mul,List.length_cons,pow_succ]
    calc
      ‖value i‖*‖(List.map value w).prod‖ ≤ beta*beta^w.length :=
        mul_le_mul (bounded i) ih (norm_nonneg _) positive
      _ = _ := by ring

theorem norm_product_lt_order_scale {K : Type*} [NormedField K]
    (beta : ℝ) (positive : 0<beta)
    (value : I → K) (bounded : ∀ i, ‖value i‖≤beta) (w : List I)
    (stable : ∃ i ∈ w, ‖value i‖<1) :
    ‖(w.map value).prod‖<beta^(w.length-1) := by
  obtain ⟨i,member,small⟩ := stable
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp member
  have hu := norm_product_le beta positive.le value bounded u
  have hv := norm_product_le beta positive.le value bounded v
  simp only [List.map_append,List.prod_append,List.map_cons,List.prod_cons,norm_mul]
  calc
    ‖(List.map value u).prod‖*(‖value i‖*‖(List.map value v).prod‖)
      ≤ beta^u.length*(‖value i‖*beta^v.length) :=
        mul_le_mul hu (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (pow_nonneg positive.le _)
    _ < beta^u.length*(1*beta^v.length) :=
      mul_lt_mul_of_pos_left
        (mul_lt_mul_of_pos_right small (pow_pos positive _)) (pow_pos positive _)
    _ = beta^((u++i::v).length-1) := by
      rw [one_mul,← pow_add]
      congr 1
      simp

/-- In particular this retains adic unit directions. Local integral
eigenvalues give nonexpansion, not an invented strict adic contraction. -/
theorem integral_place_multiplier_le_one {K : Type*} [NormedField K]
    (value : I → K) (integral : ∀ i, ‖value i‖≤1) (e : Expression I) :
    ‖multiplier value e‖≤1 := by
  simpa [multiplier] using norm_product_le 1 (by norm_num) value integral (leaves e)

theorem place_multiplier_lt_one_of_stable_leaf {K : Type*} [NormedField K]
    (value : I → K) (integral : ∀ i, ‖value i‖≤1) (e : Expression I)
    (stable : ∃ i ∈ leaves e, ‖value i‖<1) : ‖multiplier value e‖<1 := by
  simpa [multiplier] using norm_product_lt_order_scale 1 (by norm_num)
    value integral (leaves e) stable

/-- Every nonzero order-k bracket has multiplier strictly below beta^(k-1).
The normalization depends on order; replacing it by beta would be false. -/
theorem normalized_multiplier_lt_one {B : Type*} [Ring B]
    (beta : ℝ) (expanding : 1<beta) (value : I → ℂ) (perron : I)
    (dominant : value perron=(beta : ℂ))
    (stable : ∀ i, i≠perron → ‖value i‖<1)
    (letter : I → B) (e : Expression I) (higher : 2≤degree e)
    (nonzero : evaluate letter e≠0) :
    ‖multiplier value e‖/beta^(degree e-1)<1 := by
  have positive : 0<beta := lt_trans zero_lt_one expanding
  have bound (i : I) : ‖value i‖≤beta := by
    by_cases hi : i=perron
    · rw [hi,dominant]
      simp [Complex.norm_real,abs_of_pos positive]
    · exact (stable i hi).le.trans expanding.le
  obtain ⟨i,member,hi⟩ := stable_leaf_of_nonzero letter perron e higher nonzero
  have hs := norm_product_lt_order_scale beta positive value bound (leaves e)
    ⟨i,member,stable i hi⟩
  exact (div_lt_one (pow_pos positive _)).mpr hs

/-- Repeated refinements make every fixed normalized bracket multiplier
tend to zero. This is a time limit at each finite order, not uniform control
as the order itself tends to infinity. -/
theorem normalized_multiplier_powers_tendsto_zero {B : Type*} [Ring B]
    (beta : ℝ) (expanding : 1<beta) (value : I → ℂ) (perron : I)
    (dominant : value perron=(beta : ℂ))
    (stable : ∀ i, i≠perron → ‖value i‖<1)
    (letter : I → B) (e : Expression I) (higher : 2≤degree e)
    (nonzero : evaluate letter e≠0) :
    Filter.Tendsto
      (fun n : ℕ => (multiplier value e/(beta : ℂ)^(degree e-1))^n)
      Filter.atTop (nhds 0) := by
  apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
  have positive : 0<beta := lt_trans zero_lt_one expanding
  simpa [norm_div,norm_pow,Complex.norm_real,abs_of_pos positive] using
    normalized_multiplier_lt_one beta expanding value perron dominant stable letter e higher nonzero

end Foundations.Substitutions.Dynamics.LieOrderTransport
