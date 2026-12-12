import Mathlib

/-!
# Two-time weights on an overlap transfer

Level is time. Forward time is inflation (a state splits into its children, matrix `A`); backward time is deflation
(a state goes to its parents, `Aᵀ`). Two weights are attached to a state:

* the **future weight** `len`: a positive right `β`-eigenvector, `Σ_c A p c · len c = β · len p` (for the overlap
  graph this is the overlap length, `sum_olen_childAt`: the children tile `β` times the overlap);
* a **past weight** `ρ`: a nonnegative left `β`-eigenvector, `Σ_p ρ p · A p c = β · ρ c` (frequency of the state among
  the descendants of the coarse levels; in internal-space terms, the Haar measure of the adelic set of pasts compatible
  with the state).

The two-time (bridge) weight of a state is `ρ · len`. `C` is the coincidence set, closed in forward time.

`past_weight_support`: if a non-coincident state has positive past weight, it has no coincident child and all its
children have positive past weight. So the non-coincident part of the support of any past weight is forward-closed
and coincidence-free: a trap. `past_weight_vanishes`: if there is no trap, every past weight vanishes off the
coincidences, i.e. the two-time measure lives on coincidences only.
-/

namespace Foundations.FiniteAdelicCarrier.TwoTime

variable {S : Type*} [Fintype S]

/-- **Past weight forces forward closure.** -/
theorem past_weight_support (A : S → S → ℝ) (hA : ∀ p c, 0 ≤ A p c) (len : S → ℝ) (hlen : ∀ p, 0 < len p)
    (β : ℝ) (hfut : ∀ p, ∑ c, A p c * len c = β * len p)
    (C : Set S) [DecidablePred (· ∈ C)] (hC : ∀ p ∈ C, ∀ c, 0 < A p c → c ∈ C)
    (ρ : S → ℝ) (hρ0 : ∀ p, 0 ≤ ρ p) (hpast : ∀ c, ∑ p, ρ p * A p c = β * ρ c)
    (p : S) (hpC : p ∉ C) (hρp : 0 < ρ p) (c : S) (hpc : 0 < A p c) : c ∉ C ∧ 0 < ρ c := by
  classical
  set NC := (Finset.univ : Finset S).filter (· ∉ C) with hNC
  set CC := (Finset.univ : Finset S).filter (· ∈ C) with hCC
  -- flow from `q` into the coincidences, weighted by the future weight
  set f : S → ℝ := fun q => ∑ c ∈ CC, A q c * len c with hf
  have hf0 : ∀ q, 0 ≤ f q := fun q => Finset.sum_nonneg fun c _ => mul_nonneg (hA q c) (hlen c).le
  have hsplit : ∀ q, ∑ c ∈ NC, A q c * len c + f q = β * len q := by
    intro q
    rw [hf, hNC, hCC, Finset.sum_filter_not_add_sum_filter, hfut]
  -- coincident states send nothing to non-coincident ones
  have hCzero : ∀ q ∈ C, ∑ c ∈ NC, A q c * len c = 0 := by
    intro q hq
    refine Finset.sum_eq_zero fun c hc => ?_
    have hcC : c ∉ C := (Finset.mem_filter.1 hc).2
    have : A q c = 0 := le_antisymm (not_lt.1 fun h => hcC (hC q hq c h)) (hA q c)
    rw [this, zero_mul]
  -- the balance of past × future weight on the non-coincident states
  have hbal : ∑ q ∈ NC, ρ q * f q = 0 := by
    have h1 : β * ∑ c ∈ NC, ρ c * len c = ∑ q, ρ q * ∑ c ∈ NC, A q c * len c := by
      rw [Finset.mul_sum]
      have : ∀ c ∈ NC, β * (ρ c * len c) = (∑ q, ρ q * A q c) * len c := by
        intro c _; rw [hpast c]; ring
      rw [Finset.sum_congr rfl this]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun c _ => by ring
    have h2 : ∑ q, ρ q * ∑ c ∈ NC, A q c * len c = ∑ q ∈ NC, ρ q * (β * len q - f q) := by
      rw [← Finset.sum_filter_not_add_sum_filter (s := Finset.univ) (p := (· ∈ C))]
      have hz : ∑ q ∈ CC, ρ q * ∑ c ∈ NC, A q c * len c = 0 :=
        Finset.sum_eq_zero fun q hq => by rw [hCzero q (Finset.mem_filter.1 hq).2, mul_zero]
      rw [← hCC, hz, add_zero, ← hNC]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← hsplit q]; ring
    have h3 : ∑ q ∈ NC, ρ q * (β * len q - f q) = β * ∑ c ∈ NC, ρ c * len c - ∑ q ∈ NC, ρ q * f q := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => by ring
    linarith [h1, h2, h3]
  have hpNC : p ∈ NC := Finset.mem_filter.2 ⟨Finset.mem_univ p, hpC⟩
  have hfp : f p = 0 := by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => mul_nonneg (hρ0 q) (hf0 q))).1 hbal p hpNC
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hρp.ne'
    · exact h
  have hcC : c ∉ C := by
    intro hc
    have hcCC : c ∈ CC := Finset.mem_filter.2 ⟨Finset.mem_univ c, hc⟩
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => mul_nonneg (hA p c) (hlen c).le)).1 hfp c hcCC
    rcases mul_eq_zero.1 this with h | h
    · exact hpc.ne' h
    · exact (hlen c).ne' h
  refine ⟨hcC, ?_⟩
  have hβρ : ρ p * A p c ≤ β * ρ c := by
    rw [← hpast c]
    exact Finset.single_le_sum (f := fun q => ρ q * A q c) (fun q _ => mul_nonneg (hρ0 q) (hA q c))
      (Finset.mem_univ p)
  have hβ : 0 < β := by
    have := hfut p
    have hsum : 0 < ∑ c, A p c * len c :=
      lt_of_lt_of_le (mul_pos hpc (hlen c))
        (Finset.single_le_sum (f := fun c => A p c * len c) (fun c _ => mul_nonneg (hA p c) (hlen c).le)
          (Finset.mem_univ c))
    rw [this] at hsum
    exact pos_of_mul_pos_left hsum (hlen p).le
  have : 0 < β * ρ c := lt_of_lt_of_le (mul_pos hρp hpc) hβρ
  exact pos_of_mul_pos_right this hβ.le

/-- **No trap ⇒ the past weight vanishes off the coincidences.** A trap is a nonempty set of non-coincident
states closed under children. -/
theorem past_weight_vanishes (A : S → S → ℝ) (hA : ∀ p c, 0 ≤ A p c) (len : S → ℝ) (hlen : ∀ p, 0 < len p)
    (β : ℝ) (hfut : ∀ p, ∑ c, A p c * len c = β * len p)
    (C : Set S) [DecidablePred (· ∈ C)] (hC : ∀ p ∈ C, ∀ c, 0 < A p c → c ∈ C)
    (hnotrap : ∀ U : Set S, (∀ p ∈ U, p ∉ C) → (∀ p ∈ U, ∀ c, 0 < A p c → c ∈ U) → U = ∅)
    (ρ : S → ℝ) (hρ0 : ∀ p, 0 ≤ ρ p) (hpast : ∀ c, ∑ p, ρ p * A p c = β * ρ c) :
    ∀ p, p ∉ C → ρ p = 0 := by
  have hU := hnotrap {p | p ∉ C ∧ 0 < ρ p} (fun p hp => hp.1)
    (fun p hp c hpc => past_weight_support A hA len hlen β hfut C hC ρ hρ0 hpast p hp.1 hp.2 c hpc)
  intro p hp
  by_contra hne
  have : p ∈ ({p | p ∉ C ∧ 0 < ρ p} : Set S) := ⟨hp, lt_of_le_of_ne (hρ0 p) (Ne.symm hne)⟩
  rw [hU] at this
  exact this

/-- The stationary variance of a discounted ancestry is paid entirely by the
squared local residuals, with each occurrence carrying its own weight. An
occurrence can itself be a whole block of indexed edges. -/
theorem stationary_variance_balance {E : Type*} [Fintype E]
    (next : S → E → S) (weight : S → E → ℝ) (past variance : S → ℝ)
    (residual : S → E → ℝ) (r : ℝ)
    (stationary : ∀ u : S → ℝ,
      ∑ s, past s * ∑ e, weight s e * u (next s e) = ∑ s, past s * u s)
    (step : ∀ s, variance s = r ^ 2 * ∑ e, weight s e * (variance (next s e) + residual s e ^ 2)) :
    (1 - r ^ 2) * (∑ s, past s * variance s) =
      r ^ 2 * ∑ s, past s * ∑ e, weight s e * residual s e ^ 2 := by
  have hb : ∑ s, past s * variance s = r ^ 2 *
      ((∑ s, past s * ∑ e, weight s e * variance (next s e)) +
        ∑ s, past s * ∑ e, weight s e * residual s e ^ 2) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [step s]
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  rw [stationary variance] at hb
  linarith

/-- A zero stationary variance forces the exact affine potential law at
every positive-weight indexed edge. -/
theorem stationary_variance_zero_iff {E : Type*} [Fintype E]
    (next : S → E → S) (weight : S → E → ℝ) (past variance : S → ℝ)
    (residual : S → E → ℝ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hpast : ∀ s, 0 < past s) (hweight : ∀ s e, 0 ≤ weight s e)
    (stationary : ∀ u : S → ℝ,
      ∑ s, past s * ∑ e, weight s e * u (next s e) = ∑ s, past s * u s)
    (step : ∀ s, variance s = r ^ 2 * ∑ e, weight s e * (variance (next s e) + residual s e ^ 2)) :
    (∑ s, past s * variance s) = 0 ↔
      ∀ s e, 0 < weight s e → residual s e = 0 := by
  have hb := stationary_variance_balance next weight past variance residual r stationary step
  constructor
  · intro hz s e he
    rw [hz, mul_zero, eq_comm, mul_eq_zero] at hb
    have hsum := hb.resolve_left (pow_ne_zero _ hr0.ne')
    have hinner (s : S) : 0 ≤ ∑ e, weight s e * residual s e ^ 2 :=
      Finset.sum_nonneg fun e _ => mul_nonneg (hweight s e) (sq_nonneg _)
    have hzrow : past s * (∑ e, weight s e * residual s e ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun t _ => mul_nonneg (hpast t).le (hinner t)).mp hsum s
        (Finset.mem_univ _)
    have hrow := (mul_eq_zero.mp hzrow).resolve_left (hpast s).ne'
    have hterm : weight s e * residual s e ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hweight s j) (sq_nonneg _)).mp hrow e
        (Finset.mem_univ _)
    by_contra hne
    exact (pow_ne_zero 2 hne) ((mul_eq_zero.mp hterm).resolve_left he.ne')
  · intro h
    have hrows (s : S) : ∑ e, weight s e * residual s e ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro e _
      rcases (hweight s e).eq_or_lt with hz | hp
      · simp [← hz]
      · simp [h s e hp]
    simp only [hrows, mul_zero, Finset.sum_const_zero] at hb
    have hfactor : 0 < 1 - r ^ 2 := by
      calc 0 < (1 - r) * (1 + r) := mul_pos (sub_pos.mpr hr1) (by linarith)
        _ = 1 - r ^ 2 := by ring
    exact (mul_eq_zero.mp hb).resolve_left hfactor.ne'

open Classical in
/-- A complete expanding component has an indexed branch whose indicator
cannot be encoded by an affine state potential. Occurrences remain distinct
even when their target states coincide. -/
theorem exists_occurrence_residual_of_expanding [Nonempty S] {E : Type*}
    (edges : S → Finset E) (next : S → E → S) (len : S → ℝ) (β : ℝ)
    (hβ : 1 < β) (hpos : ∀ s, 0 < len s)
    (mass : ∀ s, ∑ e ∈ edges s, len (next s e) = β * len s) :
    ∃ s e, e ∈ edges s ∧ ∀ g : S → ℝ, ∃ t a, a ∈ edges t ∧
      (if (t,a) = (s,e) then (1 : ℝ) else 0) + g (next t a) ≠ β * g t := by
  classical
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  have nonempty (t : S) : (edges t).Nonempty := by
    by_contra hn
    have hz := mass t
    rw [show edges t = ∅ from Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at hz
    exact (mul_pos hβ0 (hpos t)).ne' hz.symm
  obtain ⟨s, _, hmax⟩ := Finset.exists_max_image Finset.univ len Finset.univ_nonempty
  obtain ⟨e, he⟩ := nonempty s
  have branch : ∃ b ∈ edges s, b ≠ e := by
    by_contra hn
    push Not at hn
    have hs : edges s = {e} := Finset.eq_singleton_iff_unique_mem.mpr ⟨he, hn⟩
    have hm := mass s
    rw [hs, Finset.sum_singleton] at hm
    have h := hmax (next s e) (Finset.mem_univ _)
    rw [hm] at h
    nlinarith [hpos s]
  obtain ⟨b, hb, hbe⟩ := branch
  refine ⟨s, e, he, fun g => ?_⟩
  by_contra hn
  push Not at hn
  have unmarked (t : S) : ∃ a ∈ edges t, (t,a) ≠ (s,e) := by
    by_cases hts : t = s
    · subst t
      exact ⟨b, hb, fun h => hbe (congrArg Prod.snd h)⟩
    · obtain ⟨a, ha⟩ := nonempty t
      exact ⟨a, ha, fun h => hts (congrArg Prod.fst h)⟩
  obtain ⟨u, _, hgmax⟩ := Finset.exists_max_image Finset.univ (fun t => |g t|) Finset.univ_nonempty
  obtain ⟨a, ha, hmark⟩ := unmarked u
  have h := hn u a ha
  simp only [if_neg hmark, zero_add] at h
  have hc := hgmax (next u a) (Finset.mem_univ _)
  rw [h, abs_mul, abs_of_pos hβ0] at hc
  have hu : |g u| = 0 := by nlinarith [abs_nonneg (g u)]
  have hg (t : S) : g t = 0 := abs_eq_zero.mp
    (le_antisymm (hu ▸ hgmax t (Finset.mem_univ _)) (abs_nonneg _))
  simpa [hg] using hn s e he

end Foundations.FiniteAdelicCarrier.TwoTime
