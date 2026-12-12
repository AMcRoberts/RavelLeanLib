import Mathlib

/-! # The additive character `ψ_p : ℚ_p → ℂ` (fractional part of a `p`-adic number)

`ψ_p(u) = exp(2πi · {u}_p)`, where `{u}_p ∈ ℤ[1/p] ∩ [0,1)` is the fractional part of `u`:
the unique element with `u - {u}_p ∈ ℤ_p`.  It is an additive character of `ℚ_p`, trivial exactly
on `ℤ_p` (hence continuous), and on `a / p^m` with `a ∈ ℤ` it equals `exp(2πi a / p^m)`.

Construction without any rational lifts: for `x ∈ ℤ_p` the integer `x.appr n < p^n` approximates
`x` modulo `p^n`, and `ψ_p(u) = exp(2πi · (p^n u).appr n / p^n)` for any `n` with `p^n u ∈ ℤ_p`;
the value is independent of `n`.  Used for the characters of the β-primary local factors of the
Parry tile flow. -/
namespace Foundations.Spectral.PadicCharacter

open Complex Real
variable (p : ℕ) [hp : Fact p.Prime]

/-- `e(a/p^n)` for the `n`-th approximant `a = x.appr n` of `x ∈ ℤ_p`. -/
noncomputable def charInt (n : ℕ) (x : ℤ_[p]) : ℂ :=
  Complex.exp (2 * π * I * ((x.appr n : ℕ) : ℂ) / ((p : ℂ) ^ n))

theorem exp_eq_of_modEq (n : ℕ) {a b : ℕ} (h : a ≡ b [MOD p ^ n]) :
    Complex.exp (2 * π * I * (a : ℂ) / ((p : ℂ) ^ n)) =
      Complex.exp (2 * π * I * (b : ℂ) / ((p : ℂ) ^ n)) := by
  have hpn : ((p : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  have hdvd := (Nat.modEq_iff_dvd.1 h.symm)
  obtain ⟨k, hk⟩ := hdvd
  -- hk : (a : ℤ) - b = p^n * k  (as integers)
  have hab : (a : ℂ) = b + (k : ℂ) * (p : ℂ) ^ n := by
    have h1 : ((a : ℤ) : ℂ) = ((b : ℤ) : ℂ) + ((p ^ n : ℕ) : ℂ) * (k : ℂ) := by
      have : (a : ℤ) = (b : ℤ) + ((p ^ n : ℕ) : ℤ) * k := by linarith
      exact_mod_cast congrArg (fun z : ℤ => (z : ℂ)) this
    simp only [Int.cast_natCast] at h1
    push_cast at h1
    linear_combination h1
  rw [hab, mul_add, add_div, Complex.exp_add]
  have h2 : 2 * π * I * ((k : ℂ) * (p : ℂ) ^ n) / (p : ℂ) ^ n = (k : ℂ) * (2 * π * I) := by
    field_simp
  have h3 : Complex.exp (2 * π * I * ((k : ℂ) * (p : ℂ) ^ n) / (p : ℂ) ^ n) = 1 := by
    rw [h2]; exact Complex.exp_int_mul_two_pi_mul_I k
  rw [h3, mul_one]

theorem appr_cast (n : ℕ) (x : ℤ_[p]) :
    ((x.appr n : ℕ) : ZMod (p ^ n)) = PadicInt.toZModPow n x := by
  have h : x - (x.appr n : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ n} := PadicInt.appr_spec n x
  have hz : PadicInt.toZModPow n (x - (x.appr n : ℤ_[p])) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]; exact h
  rw [map_sub, map_natCast, sub_eq_zero] at hz
  exact hz.symm

/-- `x ↦ x.appr n` is determined modulo `p^n` by `x` modulo `p^n`. -/
theorem appr_modEq {n : ℕ} {x y : ℤ_[p]} (h : x - y ∈ Ideal.span {(p : ℤ_[p]) ^ n}) :
    x.appr n ≡ y.appr n [MOD p ^ n] := by
  have hz : PadicInt.toZModPow n (x - y) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]; exact h
  rw [map_sub, sub_eq_zero] at hz
  exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (by rw [appr_cast, appr_cast, hz])

theorem charInt_congr (n : ℕ) {x y : ℤ_[p]} (h : x - y ∈ Ideal.span {(p : ℤ_[p]) ^ n}) :
    charInt p n x = charInt p n y :=
  exp_eq_of_modEq p n (appr_modEq p h)

/-- Additivity at a fixed level. -/
theorem charInt_add (n : ℕ) (x y : ℤ_[p]) :
    charInt p n (x + y) = charInt p n x * charInt p n y := by
  have hmod : (x + y).appr n ≡ x.appr n + y.appr n [MOD p ^ n] := by
    refine (ZMod.natCast_eq_natCast_iff _ _ _).1 ?_
    rw [appr_cast, map_add, Nat.cast_add, appr_cast, appr_cast]
  unfold charInt
  rw [exp_eq_of_modEq p n hmod, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Raising the level while multiplying by `p`. -/
theorem charInt_succ_mul (n : ℕ) (x : ℤ_[p]) :
    charInt p (n + 1) ((p : ℤ_[p]) * x) = charInt p n x := by
  have hmod : ((p : ℤ_[p]) * x).appr (n + 1) ≡ p * x.appr n [MOD p ^ (n + 1)] := by
    refine (ZMod.natCast_eq_natCast_iff _ _ _).1 ?_
    rw [appr_cast]
    have h : (p : ℤ_[p]) * x - ((p * x.appr n : ℕ) : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ (n + 1)} := by
      have hx : x - (x.appr n : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ n} := PadicInt.appr_spec n x
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 hx
      refine Ideal.mem_span_singleton.2 ⟨c, ?_⟩
      push_cast
      calc (p : ℤ_[p]) * x - p * (x.appr n : ℤ_[p]) = p * (x - x.appr n) := by ring
        _ = p * ((p : ℤ_[p]) ^ n * c) := by rw [hc]
        _ = (p : ℤ_[p]) ^ (n + 1) * c := by ring
    have hz : PadicInt.toZModPow (n + 1) ((p : ℤ_[p]) * x - ((p * x.appr n : ℕ) : ℤ_[p])) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]; exact h
    rw [map_sub, sub_eq_zero] at hz
    rw [hz, map_natCast]
  unfold charInt
  rw [exp_eq_of_modEq p (n + 1) hmod]
  congr 1
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  push_cast
  field_simp
  ring

/-- The character of `u ∈ ℚ_p` read at a level `n` with `p^n u ∈ ℤ_p`. -/
noncomputable def charAt (n : ℕ) (u : ℚ_[p]) (h : ‖(p : ℚ_[p]) ^ n * u‖ ≤ 1) : ℂ :=
  charInt p n ⟨(p : ℚ_[p]) ^ n * u, h⟩

theorem charAt_succ (n : ℕ) (u : ℚ_[p]) (h : ‖(p : ℚ_[p]) ^ n * u‖ ≤ 1)
    (h' : ‖(p : ℚ_[p]) ^ (n + 1) * u‖ ≤ 1) : charAt p (n + 1) u h' = charAt p n u h := by
  unfold charAt
  rw [← charInt_succ_mul p n ⟨(p : ℚ_[p]) ^ n * u, h⟩]
  congr 1
  apply Subtype.ext
  change (p : ℚ_[p]) ^ (n + 1) * u = (p : ℚ_[p]) * ((p : ℚ_[p]) ^ n * u)
  ring

/-- The level does not matter. -/
theorem charAt_indep (u : ℚ_[p]) {n m : ℕ} (hnm : n ≤ m) (hn : ‖(p : ℚ_[p]) ^ n * u‖ ≤ 1)
    (hm : ‖(p : ℚ_[p]) ^ m * u‖ ≤ 1) : charAt p m u hm = charAt p n u hn := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    have hmid : ‖(p : ℚ_[p]) ^ m * u‖ ≤ 1 := by
      have hp1 : ‖(p : ℚ_[p])‖ ≤ 1 := by simp [Padic.norm_p, inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_lt.le : (1 : ℝ) ≤ p)]
      have hsplit : (p : ℚ_[p]) ^ m * u = (p : ℚ_[p]) ^ (m - n) * ((p : ℚ_[p]) ^ n * u) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hnm]
      rw [hsplit, norm_mul, norm_pow]
      exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hp1) (norm_nonneg _) hn
    rw [charAt_succ p m u hmid hm]
    exact ih hmid

theorem exp_eq_of_intModEq (n : ℕ) {a b : ℤ} (h : a ≡ b [ZMOD (p : ℤ) ^ n]) :
    Complex.exp (2 * π * I * (a : ℂ) / ((p : ℂ) ^ n)) =
      Complex.exp (2 * π * I * (b : ℂ) / ((p : ℂ) ^ n)) := by
  have hpn : ((p : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd.1 h.symm)
  have hab : (a : ℂ) = b + (k : ℂ) * (p : ℂ) ^ n := by
    have h1 : (a : ℂ) = b + ((p : ℤ) ^ n : ℤ) * (k : ℂ) := by
      have : a = b + (p : ℤ) ^ n * k := by linarith
      exact_mod_cast congrArg (fun z : ℤ => (z : ℂ)) this
    push_cast at h1
    linear_combination h1
  rw [hab, mul_add, add_div, Complex.exp_add]
  have h2 : 2 * π * I * ((k : ℂ) * (p : ℂ) ^ n) / (p : ℂ) ^ n = (k : ℂ) * (2 * π * I) := by
    field_simp
  have h3 : Complex.exp (2 * π * I * ((k : ℂ) * (p : ℂ) ^ n) / (p : ℂ) ^ n) = 1 := by
    rw [h2]; exact Complex.exp_int_mul_two_pi_mul_I k
  rw [h3, mul_one]

theorem exists_level (u : ℚ_[p]) : ∃ n : ℕ, ‖(p : ℚ_[p]) ^ n * u‖ ≤ 1 := by
  have hpp : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖u‖ hpp
  refine ⟨n, ?_⟩
  rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]
  have hpos : (0 : ℝ) < (p : ℝ) ^ n := by positivity
  rw [inv_mul_le_iff₀ hpos]
  linarith

theorem norm_pow_mul_le_one {u : ℚ_[p]} {n m : ℕ} (hnm : n ≤ m) (hn : ‖(p : ℚ_[p]) ^ n * u‖ ≤ 1) :
    ‖(p : ℚ_[p]) ^ m * u‖ ≤ 1 := by
  have hp1 : ‖(p : ℚ_[p])‖ ≤ 1 := by
    simp [Padic.norm_p, inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_lt.le : (1 : ℝ) ≤ p)]
  have hsplit : (p : ℚ_[p]) ^ m * u = (p : ℚ_[p]) ^ (m - n) * ((p : ℚ_[p]) ^ n * u) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hnm]
  rw [hsplit, norm_mul, norm_pow]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hp1) (norm_nonneg _) hn

/-- The least level at which `p^n u ∈ ℤ_p`. -/
noncomputable def level (u : ℚ_[p]) : ℕ := Nat.find (exists_level p u)

theorem level_spec (u : ℚ_[p]) : ‖(p : ℚ_[p]) ^ level p u * u‖ ≤ 1 := Nat.find_spec (exists_level p u)

/-- **The fractional-part character** of `ℚ_p`: `ψ_p(u) = exp(2πi {u}_p)`. -/
noncomputable def padicChar (u : ℚ_[p]) : ℂ := charAt p (level p u) u (level_spec p u)

/-- It can be read at any admissible level. -/
theorem padicChar_eq (u : ℚ_[p]) {n : ℕ} (h : ‖(p : ℚ_[p]) ^ n * u‖ ≤ 1) :
    padicChar p u = charAt p n u h := by
  have hle : level p u ≤ n := Nat.find_min' (exists_level p u) h
  exact (charAt_indep p u hle (level_spec p u) h).symm

theorem charAt_eq (n : ℕ) (u : ℚ_[p]) (h : ‖(p : ℚ_[p]) ^ n * u‖ ≤ 1) (x : ℤ_[p])
    (hx : (x : ℚ_[p]) = (p : ℚ_[p]) ^ n * u) : charAt p n u h = charInt p n x := by
  unfold charAt
  congr 1
  exact Subtype.ext hx.symm

theorem padicChar_add (u v : ℚ_[p]) : padicChar p (u + v) = padicChar p u * padicChar p v := by
  set m := max (level p u) (level p v) with hm
  have hu : ‖(p : ℚ_[p]) ^ m * u‖ ≤ 1 := norm_pow_mul_le_one p (le_max_left _ _) (level_spec p u)
  have hv : ‖(p : ℚ_[p]) ^ m * v‖ ≤ 1 := norm_pow_mul_le_one p (le_max_right _ _) (level_spec p v)
  have huv : ‖(p : ℚ_[p]) ^ m * (u + v)‖ ≤ 1 := by
    rw [mul_add]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le hu hv)
  let x : ℤ_[p] := ⟨(p : ℚ_[p]) ^ m * u, hu⟩
  let y : ℤ_[p] := ⟨(p : ℚ_[p]) ^ m * v, hv⟩
  rw [padicChar_eq p (u + v) huv, padicChar_eq p u hu, padicChar_eq p v hv]
  rw [charAt_eq p m u hu x rfl, charAt_eq p m v hv y rfl,
    charAt_eq p m (u + v) huv (x + y) (by change (p : ℚ_[p]) ^ m * u + (p : ℚ_[p]) ^ m * v = _; ring),
    charInt_add]

theorem padicChar_of_norm_le_one {u : ℚ_[p]} (hu : ‖u‖ ≤ 1) : padicChar p u = 1 := by
  have h0 : ‖(p : ℚ_[p]) ^ 0 * u‖ ≤ 1 := by simpa using hu
  rw [padicChar_eq p u h0]
  let x : ℤ_[p] := ⟨u, hu⟩
  rw [charAt_eq p 0 u h0 x (by simp [x])]
  unfold charInt
  have : PadicInt.appr x 0 = 0 := by
    have := PadicInt.appr_lt x 0
    simpa using this
  rw [this]
  simp

theorem padicChar_zero : padicChar p 0 = 1 := padicChar_of_norm_le_one p (by simp)

/-- `ψ_p` as an additive character of `ℚ_p`. -/
noncomputable def padicAddChar : AddChar ℚ_[p] ℂ where
  toFun := padicChar p
  map_zero_eq_one' := padicChar_zero p
  map_add_eq_mul' := padicChar_add p

theorem charInt_norm (n : ℕ) (x : ℤ_[p]) : ‖charInt p n x‖ = 1 := by
  unfold charInt
  have h : 2 * π * I * ((x.appr n : ℕ) : ℂ) / ((p : ℂ) ^ n) =
      ((2 * π * ((x.appr n : ℕ) : ℝ) / ((p : ℝ) ^ n) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

theorem padicChar_norm (u : ℚ_[p]) : ‖padicChar p u‖ = 1 := by
  let x : ℤ_[p] := ⟨(p : ℚ_[p]) ^ level p u * u, level_spec p u⟩
  rw [padicChar_eq p u (level_spec p u), charAt_eq p _ u (level_spec p u) x rfl]
  exact charInt_norm p _ _

/-- On `a / p^m` the character is `exp(2πi a / p^m)`: the fractional part of an element of
`ℤ[1/p]` is its rational fractional part. -/
theorem padicChar_div_pow (a : ℤ) (m : ℕ) :
    padicChar p ((a : ℚ_[p]) / (p : ℚ_[p]) ^ m) =
      Complex.exp (2 * π * I * (a : ℂ) / ((p : ℂ) ^ m)) := by
  have hpm : ((p : ℚ_[p]) ^ m) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  have hmul : (p : ℚ_[p]) ^ m * ((a : ℚ_[p]) / (p : ℚ_[p]) ^ m) = (a : ℚ_[p]) := by
    field_simp
  have hn : ‖(p : ℚ_[p]) ^ m * ((a : ℚ_[p]) / (p : ℚ_[p]) ^ m)‖ ≤ 1 := by
    rw [hmul]; exact Padic.norm_int_le_one a
  let x : ℤ_[p] := (a : ℤ_[p])
  rw [padicChar_eq p _ hn, charAt_eq p m _ hn x (by rw [hmul]; simp [x])]
  unfold charInt
  have hcast : (((x.appr m : ℕ) : ℤ) : ZMod (p ^ m)) = ((a : ℤ) : ZMod (p ^ m)) := by
    rw [Int.cast_natCast, appr_cast]
    simp [x]
  have hmod : ((x.appr m : ℕ) : ℤ) ≡ a [ZMOD ((p : ℤ) ^ m)] := by
    have := (ZMod.intCast_eq_intCast_iff _ _ (p ^ m)).1 hcast
    simpa using this
  have h := exp_eq_of_intModEq p m hmod
  simpa using h

theorem padicChar_sub_eq_of_norm_lt_one {u v : ℚ_[p]} (h : ‖v - u‖ < 1) :
    padicChar p v = padicChar p u := by
  have h1 : padicChar p (v - u) = 1 := padicChar_of_norm_le_one p h.le
  have h2 : padicChar p v = padicChar p (v - u) * padicChar p u := by
    rw [← padicChar_add]; congr 1; ring
  rw [h2, h1, one_mul]

/-- `ψ_p` is locally constant, hence continuous. -/
theorem padicChar_continuous : Continuous (padicChar p) := by
  rw [continuous_iff_continuousAt]
  intro u
  have hball : Metric.ball u 1 ∈ nhds u := Metric.ball_mem_nhds u one_pos
  have heq : (fun _ : ℚ_[p] => padicChar p u) =ᶠ[nhds u] padicChar p := by
    filter_upwards [hball] with v hv
    exact (padicChar_sub_eq_of_norm_lt_one p (by simpa [dist_eq_norm] using hv)).symm
  exact (continuousAt_const).congr heq

end Foundations.Spectral.PadicCharacter
