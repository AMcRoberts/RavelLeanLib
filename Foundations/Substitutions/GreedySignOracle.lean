import Foundations.Substitutions.GreedyScannerCorrect

/-!
# An exact sign oracle for power-basis vectors at `β`

The sign of `Σ vᵢ βⁱ` for an integer vector `v ≠ 0` is decided by bisection on a
rational bracket of the principal root `β` of the relation polynomial. Each bracket
is tested by an elementary exact Lipschitz bound: if `|q(mid)|` exceeds the
Lipschitz constant times the width, `q` has the sign of `q(mid)` on the whole
bracket. A nonzero vector has `q(β) ≠ 0` (evaluation is injective for an
irreducible relation), so the test eventually passes.
-/

namespace Foundations.Substitutions

open Foundations.RootIsolation

variable {n : ℕ}

/-- The rational value of a power-basis vector at `c`. -/
def vecEval (v : Fin n → ℤ) (c : ℚ) : ℚ := ∑ i : Fin n, (v i : ℚ) * c ^ (i : ℕ)

/-- A Lipschitz constant of `x ↦ Σ vᵢ xⁱ` on an interval of radius `R`. -/
def vecLip (v : Fin n → ℤ) (R : ℚ) : ℚ :=
  ∑ i : Fin n, |(v i : ℚ)| * (i : ℕ) * R ^ ((i : ℕ) - 1)

/-- One exact sign test on a bracket `[lo, hi]` (radius bound `R`). -/
def lipTest (v : Fin n → ℤ) (R lo hi : ℚ) : Option ℤ :=
  let val := vecEval v ((lo + hi) / 2)
  if vecLip v R * (hi - lo) < |val| then some (rationalSign val) else none

theorem vecLip_nonneg (v : Fin n → ℤ) {R : ℚ} (hR : 0 ≤ R) : 0 ≤ vecLip v R := by
  unfold vecLip
  exact Finset.sum_nonneg fun i _ => by positivity

/-- The Lipschitz estimate for the real value of a vector. -/
theorem vecEval_real_diff (v : Fin n → ℤ) {R : ℚ} (hR : 0 ≤ R) (x y : ℝ)
    (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |(∑ i : Fin n, (v i : ℝ) * x ^ (i : ℕ)) - ∑ i : Fin n, (v i : ℝ) * y ^ (i : ℕ)| ≤
      (vecLip v R : ℝ) * |x - y| := by
  rw [← Finset.sum_sub_distrib]
  calc |∑ i : Fin n, ((v i : ℝ) * x ^ (i : ℕ) - (v i : ℝ) * y ^ (i : ℕ))|
      ≤ ∑ i : Fin n, |(v i : ℝ) * x ^ (i : ℕ) - (v i : ℝ) * y ^ (i : ℕ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, |(v i : ℝ)| * (i : ℕ) * (R : ℝ) ^ ((i : ℕ) - 1) * |x - y| := by
        apply Finset.sum_le_sum
        intro i _
        rw [← mul_sub, abs_mul]
        have h := abs_pow_sub_pow_le (a := x) (b := y) (i : ℕ)
        have hmax : max |x| |y| ≤ (R : ℝ) := max_le hx hy
        have hpow : (max |x| |y|) ^ ((i : ℕ) - 1) ≤ (R : ℝ) ^ ((i : ℕ) - 1) :=
          pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg x)) hmax _
        calc |(v i : ℝ)| * |x ^ (i : ℕ) - y ^ (i : ℕ)|
            ≤ |(v i : ℝ)| * (|x - y| * (i : ℕ) * (max |x| |y|) ^ ((i : ℕ) - 1)) :=
              mul_le_mul_of_nonneg_left h (abs_nonneg _)
          _ ≤ |(v i : ℝ)| * (|x - y| * (i : ℕ) * (R : ℝ) ^ ((i : ℕ) - 1)) := by
              apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
              apply mul_le_mul_of_nonneg_left hpow
              positivity
          _ = |(v i : ℝ)| * (i : ℕ) * (R : ℝ) ^ ((i : ℕ) - 1) * |x - y| := by ring
    _ = (vecLip v R : ℝ) * |x - y| := by
        unfold vecLip
        push_cast
        rw [Finset.sum_mul]

/-- A passing test determines the sign of the real value at any point of the bracket. -/
theorem lipTest_sound (v : Fin n → ℤ) {R lo hi : ℚ} (hlo : 0 ≤ lo) (hR : hi ≤ R) (hle : lo ≤ hi)
    {s : ℤ} (h : lipTest v R lo hi = some s) (β : ℝ) (hb1 : (lo : ℝ) ≤ β) (hb2 : β ≤ (hi : ℝ)) :
    (s = 1 ∧ 0 < greedyRealEval v β) ∨ (s = -1 ∧ greedyRealEval v β < 0) := by
  unfold lipTest at h
  by_cases hc : vecLip v R * (hi - lo) < |vecEval v ((lo + hi) / 2)|
  · rw [if_pos hc] at h
    have hs : rationalSign (vecEval v ((lo + hi) / 2)) = s := Option.some.inj h
    have hR0 : 0 ≤ R := le_trans hlo (le_trans hle hR)
    set m : ℚ := (lo + hi) / 2 with hm
    have hmlo : lo ≤ m := by rw [hm]; linarith
    have hmhi : m ≤ hi := by rw [hm]; linarith
    have hbR : |β| ≤ (R : ℝ) := by
      rw [abs_of_nonneg (le_trans (by exact_mod_cast hlo) hb1)]
      exact le_trans hb2 (by exact_mod_cast hR)
    have hmR : |(m : ℝ)| ≤ (R : ℝ) := by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans hlo hmlo
      have hmR' : (m : ℝ) ≤ (R : ℝ) := by exact_mod_cast le_trans hmhi hR
      rw [abs_of_nonneg hm0]; exact hmR'
    have hdiff := vecEval_real_diff v hR0 β (m : ℝ) hbR hmR
    have hmv : (∑ i : Fin n, (v i : ℝ) * (m : ℝ) ^ (i : ℕ)) = (vecEval v m : ℝ) := by
      unfold vecEval; push_cast; rfl
    rw [hmv] at hdiff
    have hm' : (m : ℝ) = ((lo : ℝ) + hi) / 2 := by rw [hm]; push_cast; ring
    have hwidth : |β - (m : ℝ)| ≤ ((hi - lo : ℚ) : ℝ) := by
      rw [abs_le, hm']
      push_cast
      constructor <;> linarith
    have hLip : (vecLip v R : ℝ) * |β - (m : ℝ)| ≤ (vecLip v R : ℝ) * ((hi - lo : ℚ) : ℝ) :=
      mul_le_mul_of_nonneg_left hwidth (by exact_mod_cast vecLip_nonneg v hR0)
    have hc' : (vecLip v R : ℝ) * ((hi - lo : ℚ) : ℝ) < |(vecEval v m : ℝ)| := by
      rw [← Rat.cast_abs, ← Rat.cast_mul]; exact_mod_cast hc
    have hval : |greedyRealEval v β - (vecEval v m : ℝ)| < |(vecEval v m : ℝ)| := by
      have : greedyRealEval v β = ∑ i : Fin n, (v i : ℝ) * β ^ (i : ℕ) := rfl
      rw [this]; linarith
    unfold rationalSign at hs
    by_cases h1 : vecEval v m < 0
    · rw [if_pos h1] at hs
      right
      refine ⟨hs.symm, ?_⟩
      have h1' : (vecEval v m : ℝ) < 0 := by exact_mod_cast h1
      rw [abs_of_neg h1'] at hval
      have := (abs_lt.mp hval).2
      linarith
    · rw [if_neg h1] at hs
      by_cases h2 : 0 < vecEval v m
      · rw [if_pos h2] at hs
        left
        refine ⟨hs.symm, ?_⟩
        have h2' : (0 : ℝ) < (vecEval v m : ℝ) := by exact_mod_cast h2
        rw [abs_of_pos h2'] at hval
        have := (abs_lt.mp hval).1
        linarith
      · exfalso
        have : vecEval v m = 0 := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
        rw [this, abs_zero] at hc
        exact absurd hc (not_lt.mpr (mul_nonneg (vecLip_nonneg v hR0) (by linarith)))
  · rw [if_neg hc] at h; exact absurd h (by simp)

/-- A narrow bracket around a root where the value is nonzero passes the test. -/
theorem lipTest_some (v : Fin n → ℤ) {R lo hi : ℚ} (hlo : 0 ≤ lo) (hR : hi ≤ R) (hle : lo ≤ hi)
    (β : ℝ) (hb1 : (lo : ℝ) ≤ β) (hb2 : β ≤ (hi : ℝ))
    (hw : ((hi - lo : ℚ) : ℝ) * 2 * ((vecLip v R : ℝ) + 1) < |greedyRealEval v β|) :
    ∃ s, lipTest v R lo hi = some s := by
  have hR0 : 0 ≤ R := le_trans hlo (le_trans hle hR)
  set m : ℚ := (lo + hi) / 2 with hm
  have hmlo : lo ≤ m := by rw [hm]; linarith
  have hmhi : m ≤ hi := by rw [hm]; linarith
  have hbR : |β| ≤ (R : ℝ) := by
    rw [abs_of_nonneg (le_trans (by exact_mod_cast hlo) hb1)]
    exact le_trans hb2 (by exact_mod_cast hR)
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans hlo hmlo
  have hmR' : (m : ℝ) ≤ (R : ℝ) := by exact_mod_cast le_trans hmhi hR
  have hmR : |(m : ℝ)| ≤ (R : ℝ) := by rw [abs_of_nonneg hm0]; exact hmR'
  have hdiff := vecEval_real_diff v hR0 β (m : ℝ) hbR hmR
  have hmv : (∑ i : Fin n, (v i : ℝ) * (m : ℝ) ^ (i : ℕ)) = (vecEval v m : ℝ) := by
    unfold vecEval; push_cast; rfl
  rw [hmv] at hdiff
  have hm' : (m : ℝ) = ((lo : ℝ) + hi) / 2 := by rw [hm]; push_cast; ring
  have hwidth : |β - (m : ℝ)| ≤ ((hi - lo : ℚ) : ℝ) := by
    rw [abs_le, hm']; push_cast; constructor <;> linarith
  have hLip : (vecLip v R : ℝ) * |β - (m : ℝ)| ≤ (vecLip v R : ℝ) * ((hi - lo : ℚ) : ℝ) :=
    mul_le_mul_of_nonneg_left hwidth (by exact_mod_cast vecLip_nonneg v hR0)
  have hLn : (0 : ℝ) ≤ (vecLip v R : ℝ) := by exact_mod_cast vecLip_nonneg v hR0
  have hwd : (0 : ℝ) ≤ ((hi - lo : ℚ) : ℝ) := by push_cast; linarith [(by exact_mod_cast hle : (lo:ℝ) ≤ hi)]
  have hV : greedyRealEval v β = ∑ i : Fin n, (v i : ℝ) * β ^ (i : ℕ) := rfl
  have hge : |greedyRealEval v β| - (vecLip v R : ℝ) * ((hi - lo : ℚ) : ℝ) ≤ |(vecEval v m : ℝ)| := by
    have := abs_sub_abs_le_abs_sub (greedyRealEval v β) (vecEval v m : ℝ)
    rw [hV] at this ⊢; linarith
  have hlt : (vecLip v R : ℝ) * ((hi - lo : ℚ) : ℝ) < |(vecEval v m : ℝ)| := by
    nlinarith [mul_nonneg hLn hwd]
  have hlt' : vecLip v R * (hi - lo) < |vecEval v m| := by
    rw [← Rat.cast_abs, ← Rat.cast_mul] at hlt; exact_mod_cast hlt
  unfold lipTest
  rw [if_pos hlt']
  exact ⟨_, rfl⟩

/-- The real value of the relation polynomial. -/
noncomputable def relEval (p : PolyQ) (x : ℝ) : ℝ := p.toRealPolynomial.eval x

/-- `β` is the principal root: the only root above one. -/
def PR (p : PolyQ) (β : ℝ) : Prop :=
  relEval p β = 0 ∧ 1 < β ∧ ∀ γ : ℝ, 1 < γ → relEval p γ = 0 → γ = β

/-- The bisection invariant: a rational bracket above one, with a sign change of
`p`, around the principal root, at which `v` has a nonzero value. -/
structure BisectHyp (p : PolyQ) (v : Fin n → ℤ) (R lo hi : ℚ) : Prop where
  one_lt : 1 < lo
  le : lo ≤ hi
  hi_le : hi ≤ R
  neg : p.eval lo < 0
  pos : 0 < p.eval hi
  root : ∃ β : ℝ, PR p β ∧ (lo : ℝ) ≤ β ∧ β ≤ (hi : ℝ) ∧ greedyRealEval v β ≠ 0

theorem relEval_rat (p : PolyQ) (q : ℚ) : relEval p (q : ℝ) = ((p.eval q : ℚ) : ℝ) := by
  unfold relEval; rw [← p.eval_rational_cast]

theorem BisectHyp.right {p : PolyQ} {v : Fin n → ℤ} {R lo hi : ℚ} (h : BisectHyp p v R lo hi)
    (h1 : p.eval ((lo + hi) / 2) < 0) : BisectHyp p v R ((lo + hi) / 2) hi := by
  obtain ⟨β, hβ, hb1, hb2, hV⟩ := h.root
  have hlh : lo ≤ (lo + hi) / 2 := by linarith [h.le]
  have hmh : (lo + hi) / 2 ≤ hi := by linarith [h.le]
  refine ⟨by linarith [h.one_lt], hmh, h.hi_le, h1, h.pos, β, hβ, ?_, hb2, hV⟩
  by_contra hlt
  push Not at hlt
  have hneg : relEval p (((lo + hi) / 2 : ℚ) : ℝ) < 0 := by
    rw [relEval_rat]; exact_mod_cast h1
  have hpos : 0 < relEval p (hi : ℝ) := by
    rw [relEval_rat]; exact_mod_cast h.pos
  have hmhR : (((lo + hi) / 2 : ℚ) : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hmh
  obtain ⟨γ, hγ, hγ0⟩ := intermediate_value_Icc hmhR p.toRealPolynomial.continuous.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (p.toRealPolynomial.eval (((lo + hi) / 2 : ℚ) : ℝ))
      (p.toRealPolynomial.eval (hi : ℝ)) from ⟨hneg.le, hpos.le⟩)
  have h1γ : 1 < γ := lt_of_lt_of_le (by exact_mod_cast (by linarith [h.one_lt] : (1 : ℚ) < (lo + hi) / 2)) hγ.1
  have hγβ := hβ.2.2 γ h1γ hγ0
  rw [hγβ] at hγ
  exact absurd hlt (not_lt.mpr hγ.1)

theorem BisectHyp.left {p : PolyQ} {v : Fin n → ℤ} {R lo hi : ℚ} (h : BisectHyp p v R lo hi)
    (h2 : 0 < p.eval ((lo + hi) / 2)) : BisectHyp p v R lo ((lo + hi) / 2) := by
  obtain ⟨β, hβ, hb1, hb2, hV⟩ := h.root
  have hlh : lo ≤ (lo + hi) / 2 := by linarith [h.le]
  have hmh : (lo + hi) / 2 ≤ hi := by linarith [h.le]
  refine ⟨h.one_lt, hlh, le_trans hmh h.hi_le, h.neg, h2, β, hβ, hb1, ?_, hV⟩
  by_contra hlt
  push Not at hlt
  have hneg : relEval p (lo : ℝ) < 0 := by rw [relEval_rat]; exact_mod_cast h.neg
  have hpos : 0 < relEval p (((lo + hi) / 2 : ℚ) : ℝ) := by
    rw [relEval_rat]; exact_mod_cast h2
  have hlmR : (lo : ℝ) ≤ (((lo + hi) / 2 : ℚ) : ℝ) := by exact_mod_cast hlh
  obtain ⟨γ, hγ, hγ0⟩ := intermediate_value_Icc hlmR p.toRealPolynomial.continuous.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (p.toRealPolynomial.eval (lo : ℝ))
      (p.toRealPolynomial.eval (((lo + hi) / 2 : ℚ) : ℝ)) from ⟨hneg.le, hpos.le⟩)
  have h1γ : 1 < γ := lt_of_lt_of_le (by exact_mod_cast h.one_lt) hγ.1
  have hγβ := hβ.2.2 γ h1γ hγ0
  rw [hγβ] at hγ
  exact absurd hlt (not_lt.mpr hγ.2)

open Classical in
/-- The width threshold below which the test passes; positive under the invariant. -/
noncomputable def epsOf (p : PolyQ) (v : Fin n → ℤ) (R : ℚ) : ℝ :=
  if h : ∃ β : ℝ, PR p β then
    |greedyRealEval v h.choose| / (2 * ((vecLip v R : ℝ) + 1)) else 1

open Classical in
/-- The termination measure: the number of halvings needed to get below the threshold. -/
noncomputable def bisectMeasure (p : PolyQ) (v : Fin n → ℤ) (R lo hi : ℚ) : ℕ :=
  if h : ∃ k : ℕ, ((hi - lo : ℚ) : ℝ) / 2 ^ k < epsOf p v R then Nat.find h else 0

theorem PR_unique {p : PolyQ} {a b : ℝ} (ha : PR p a) (hb : PR p b) : a = b :=
  hb.2.2 a ha.2.1 ha.1

theorem BisectHyp.eps {p : PolyQ} {v : Fin n → ℤ} {R lo hi : ℚ} (h : BisectHyp p v R lo hi)
    {β : ℝ} (hβ : PR p β) :
    epsOf p v R = |greedyRealEval v β| / (2 * ((vecLip v R : ℝ) + 1)) := by
  have hex : ∃ β : ℝ, PR p β := ⟨β, hβ⟩
  unfold epsOf
  rw [dif_pos hex]
  have : hex.choose = β := PR_unique hex.choose_spec hβ
  rw [this]

theorem measure_step {p : PolyQ} {v : Fin n → ℤ} {R lo hi lo' hi' : ℚ}
    (h : BisectHyp p v R lo hi) (hl : lipTest v R lo hi = none)
    (hw : hi' - lo' = (hi - lo) / 2) :
    bisectMeasure p v R lo' hi' < bisectMeasure p v R lo hi := by
  classical
  obtain ⟨β, hβ, hb1, hb2, hV⟩ := h.root
  have hV' : 0 < |greedyRealEval v β| := abs_pos.mpr hV
  have hL : (0 : ℝ) ≤ (vecLip v R : ℝ) := by
    exact_mod_cast vecLip_nonneg v (le_trans (by linarith [h.one_lt]) (le_trans h.le h.hi_le))
  have hD : 0 < 2 * ((vecLip v R : ℝ) + 1) := by linarith
  have hε := h.eps hβ
  have hεpos : 0 < epsOf p v R := by rw [hε]; positivity
  have hwd : (0 : ℝ) ≤ ((hi - lo : ℚ) : ℝ) := by
    have : (lo : ℝ) ≤ hi := by exact_mod_cast h.le
    push_cast; linarith
  -- existence for the parent
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (((hi - lo : ℚ) : ℝ) / epsOf p v R) (by norm_num : (1 : ℝ) < 2)
  have hex : ∃ k : ℕ, ((hi - lo : ℚ) : ℝ) / 2 ^ k < epsOf p v R :=
    ⟨k, by rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hεpos] at hk; linarith⟩
  have hmeas : bisectMeasure p v R lo hi = Nat.find hex := by
    unfold bisectMeasure; rw [dif_pos hex]
  -- the parent measure is positive: otherwise the test would have passed
  have hk0 : Nat.find hex ≠ 0 := by
    intro h0
    have hs := Nat.find_spec hex
    rw [h0] at hs
    simp only [pow_zero, div_one] at hs
    have hsmall : ((hi - lo : ℚ) : ℝ) * 2 * ((vecLip v R : ℝ) + 1) < |greedyRealEval v β| := by
      rw [hε, lt_div_iff₀ hD] at hs
      calc ((hi - lo : ℚ) : ℝ) * 2 * ((vecLip v R : ℝ) + 1)
          = ((hi - lo : ℚ) : ℝ) * (2 * ((vecLip v R : ℝ) + 1)) := by ring
        _ < _ := hs
    obtain ⟨s, hs'⟩ := lipTest_some v (by linarith [h.one_lt]) h.hi_le h.le β hb1 hb2 hsmall
    rw [hl] at hs'; exact absurd hs' (by simp)
  have hchild : ∃ k' : ℕ, ((hi' - lo' : ℚ) : ℝ) / 2 ^ k' < epsOf p v R := by
    refine ⟨Nat.find hex - 1, ?_⟩
    have hs := Nat.find_spec hex
    have hpow : (2 : ℝ) ^ Nat.find hex = 2 ^ (Nat.find hex - 1) * 2 := by
      rw [← pow_succ]; congr 1; omega
    rw [hw]; push_cast
    rw [hpow] at hs
    have h2 : (0 : ℝ) < 2 ^ (Nat.find hex - 1) := by positivity
    rw [div_lt_iff₀ (by positivity)] at hs ⊢
    push_cast at hs ⊢
    nlinarith
  have hmeas' : bisectMeasure p v R lo' hi' = Nat.find hchild := by
    unfold bisectMeasure; rw [dif_pos hchild]
  rw [hmeas', hmeas]
  have := Nat.find_min' hchild (m := Nat.find hex - 1) (by
    have hs := Nat.find_spec hex
    have hpow : (2 : ℝ) ^ Nat.find hex = 2 ^ (Nat.find hex - 1) * 2 := by
      rw [← pow_succ]; congr 1; omega
    rw [hw]; push_cast
    rw [hpow] at hs
    have h2 : (0 : ℝ) < 2 ^ (Nat.find hex - 1) := by positivity
    rw [div_lt_iff₀ (by positivity)] at hs ⊢
    push_cast at hs ⊢
    nlinarith)
  omega

/-- Exact bisection: the sign of the value of `v` at the principal root. -/
def bisectSign (p : PolyQ) (v : Fin n → ℤ) (R lo hi : ℚ) (h : BisectHyp p v R lo hi) : ℤ :=
  match hl : lipTest v R lo hi with
  | some s => s
  | none =>
    if h1 : p.eval ((lo + hi) / 2) < 0 then
      bisectSign p v R ((lo + hi) / 2) hi (h.right h1)
    else if h2 : 0 < p.eval ((lo + hi) / 2) then
      bisectSign p v R lo ((lo + hi) / 2) (h.left h2)
    else rationalSign (vecEval v ((lo + hi) / 2))
termination_by bisectMeasure p v R lo hi
decreasing_by
  · exact measure_step h hl (by ring)
  · exact measure_step h hl (by ring)

/-- **Correctness of the bisection**: the result is the sign of the real value at the
principal root. -/
theorem bisectSign_spec (p : PolyQ) (v : Fin n → ℤ) (R : ℚ) :
    ∀ (m : ℕ) (lo hi : ℚ) (h : BisectHyp p v R lo hi), bisectMeasure p v R lo hi = m →
      ∀ β : ℝ, PR p β → (lo : ℝ) ≤ β → β ≤ (hi : ℝ) →
        (bisectSign p v R lo hi h = 1 ∧ 0 < greedyRealEval v β) ∨
        (bisectSign p v R lo hi h = -1 ∧ greedyRealEval v β < 0) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro lo hi h hm β hβ hb1 hb2
    obtain ⟨β0, hβ0, hb01, hb02, hV0⟩ := h.root
    have hββ0 : β = β0 := PR_unique hβ hβ0
    subst hββ0
    have hlo0 : 0 ≤ lo := by linarith [h.one_lt]
    rw [bisectSign]
    split
    · rename_i s hl
      exact lipTest_sound v hlo0 h.hi_le h.le hl β hb1 hb2
    · rename_i hl
      by_cases h1 : p.eval ((lo + hi) / 2) < 0
      · rw [dif_pos h1]
        have hlt := measure_step h hl (lo' := (lo + hi) / 2) (hi' := hi) (by ring)
        have hrb : (((lo + hi) / 2 : ℚ) : ℝ) ≤ β := by
          by_contra hlt'
          push Not at hlt'
          have hneg : relEval p (((lo + hi) / 2 : ℚ) : ℝ) < 0 := by
            rw [relEval_rat]; exact_mod_cast h1
          have hpos : 0 < relEval p (hi : ℝ) := by rw [relEval_rat]; exact_mod_cast h.pos
          have hmh : (((lo + hi) / 2 : ℚ) : ℝ) ≤ (hi : ℝ) := by
            exact_mod_cast (by linarith [h.le] : (lo + hi) / 2 ≤ hi)
          obtain ⟨γ, hγ, hγ0⟩ := intermediate_value_Icc hmh p.toRealPolynomial.continuous.continuousOn
            (show (0 : ℝ) ∈ Set.Icc (p.toRealPolynomial.eval (((lo + hi) / 2 : ℚ) : ℝ))
              (p.toRealPolynomial.eval (hi : ℝ)) from ⟨hneg.le, hpos.le⟩)
          have h1γ : 1 < γ := lt_of_lt_of_le
            (by exact_mod_cast (by linarith [h.one_lt, h.le] : (1 : ℚ) < (lo + hi) / 2)) hγ.1
          have := hβ.2.2 γ h1γ hγ0
          rw [this] at hγ
          exact absurd hlt' (not_lt.mpr hγ.1)
        exact ih _ (by rw [← hm]; exact hlt) _ _ (h.right h1) rfl β hβ hrb hb2
      · rw [dif_neg h1]
        by_cases h2 : 0 < p.eval ((lo + hi) / 2)
        · rw [dif_pos h2]
          have hlt := measure_step h hl (lo' := lo) (hi' := (lo + hi) / 2) (by ring)
          have hlb : β ≤ (((lo + hi) / 2 : ℚ) : ℝ) := by
            by_contra hlt'
            push Not at hlt'
            have hneg : relEval p (lo : ℝ) < 0 := by rw [relEval_rat]; exact_mod_cast h.neg
            have hpos : 0 < relEval p (((lo + hi) / 2 : ℚ) : ℝ) := by
              rw [relEval_rat]; exact_mod_cast h2
            have hlm : (lo : ℝ) ≤ (((lo + hi) / 2 : ℚ) : ℝ) := by
              exact_mod_cast (by linarith [h.le] : lo ≤ (lo + hi) / 2)
            obtain ⟨γ, hγ, hγ0⟩ := intermediate_value_Icc hlm p.toRealPolynomial.continuous.continuousOn
              (show (0 : ℝ) ∈ Set.Icc (p.toRealPolynomial.eval (lo : ℝ))
                (p.toRealPolynomial.eval (((lo + hi) / 2 : ℚ) : ℝ)) from ⟨hneg.le, hpos.le⟩)
            have h1γ : 1 < γ := lt_of_lt_of_le (by exact_mod_cast h.one_lt) hγ.1
            have := hβ.2.2 γ h1γ hγ0
            rw [this] at hγ
            exact absurd hlt' (not_lt.mpr hγ.2)
          exact ih _ (by rw [← hm]; exact hlt) _ _ (h.left h2) rfl β hβ hb1 hlb
        · rw [dif_neg h2]
          -- the midpoint is a root above one, hence the principal root
          have hz : p.eval ((lo + hi) / 2) = 0 :=
            le_antisymm (not_lt.mp h2) (not_lt.mp h1)
          have hroot : relEval p (((lo + hi) / 2 : ℚ) : ℝ) = 0 := by
            rw [relEval_rat, hz]; simp
          have hgt : 1 < (((lo + hi) / 2 : ℚ) : ℝ) := by
            exact_mod_cast (by linarith [h.one_lt, h.le] : (1 : ℚ) < (lo + hi) / 2)
          have hmβ : (((lo + hi) / 2 : ℚ) : ℝ) = β := hβ.2.2 _ hgt hroot
          have hv : greedyRealEval v β = (vecEval v ((lo + hi) / 2) : ℝ) := by
            rw [← hmβ]; unfold greedyRealEval vecEval; push_cast; rfl
          unfold rationalSign
          rw [hv] at hV0 ⊢
          by_cases hn : vecEval v ((lo + hi) / 2) < 0
          · right; refine ⟨by simp [hn], by exact_mod_cast hn⟩
          · left
            have hp : 0 < vecEval v ((lo + hi) / 2) := by
              rcases lt_or_gt_of_ne (show vecEval v ((lo + hi) / 2) ≠ 0 from by
                intro h0; apply hV0; rw [h0]; simp) with h' | h'
              · exact absurd h' hn
              · exact h'
            refine ⟨by simp [hn, hp], by exact_mod_cast hp⟩

end Foundations.Substitutions
