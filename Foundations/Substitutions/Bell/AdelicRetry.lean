import Foundations.Substitutions.Bell.AdelicExchange

/-! Repeat the same resolved source with fresh private detector digits.
The reset/retry rule is an apparatus model. Its recurrence contains
no prescribed angle, Euclidean period or target correlation. -/
namespace Foundations.Substitutions.Bell.FaceRace
noncomputable section

/-- Mean reported sign at a fixed mode, averaging only the tie bit. -/
def reported (s t y : Bool) : ℝ :=
  (∑ z : Bool, spin (outB s t y z)) / 2

def heldRepeat (s t : Bool) :=
  (∑ y : Bool, reported s t y * reported s t y) / 2

def freshRepeat (p : ℝ) (s t : Bool) :=
  let m := ∑ y : Bool, (if y = (s ^^ t) then p else 1-p) * reported s t y
  m*m

theorem held_value (s t : Bool) : heldRepeat s t = 1/2 := by
  cases s <;> cases t <;> norm_num [heldRepeat,reported,outB,spin,Fintype.sum_bool]

theorem fresh_value (p : ℝ) (s t : Bool) : freshRepeat p s t = p^2 := by
  cases s <;> cases t <;> norm_num [freshRepeat,reported,outB,spin,Fintype.sum_bool] <;> ring

/-- The total probability of hitting the active mode. A fair reset
selects a mode uniformly. A retry tries an independent second child
only after a miss. -/
def retry (p : ℝ) : ℝ := (1/2 + (p + (1-p)*p))/2

theorem correction (p : ℝ) (s t : Bool) :
    retry p - p = (heldRepeat s t - freshRepeat p s t)/2 := by
  rw [held_value,fresh_value]
  unfold retry
  ring

theorem retry_range (p : ℝ) :
    retry p = 3/4 - (1-p)^2/2 := by unfold retry; ring

theorem retry_bounds {p : ℝ} (h : p ∈ Set.Icc (0:ℝ) 1) :
    retry p ∈ Set.Icc (1/4:ℝ) (3/4) := by
  rw [retry_range]
  constructor <;> nlinarith [h.1,h.2,sq_nonneg (1-p)]

theorem retry_fixed {p : ℝ} (hp : 0 ≤ p) :
    retry p = p ↔ gateScore p = 2 * Real.sqrt 2 := by
  have e := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have nn := Real.sqrt_nonneg (2:ℝ)
  rw [duty_score, retry_range]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith [congrArg (fun x : ℝ => x^2) h]

theorem retry_preserves_energy {p : ℝ} (hp : 0 ≤ p) :
    retry p = p ↔ ∀ a b, (transfer p a b).1^2 + (transfer p a b).2^2 = a^2+b^2 := by
  rw [retry_fixed hp,reciprocal_gain p hp]

def stage (p : ℝ) : ℕ → ℝ
  | 0 => p
  | n+1 => retry (stage p n)

theorem stage_valid {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    stage p n ∈ Set.Icc (0:ℝ) 1 := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    have h := retry_bounds ih
    rw [stage]
    constructor <;> linarith [h.1,h.2]

theorem retry_diff (p q : ℝ) :
    retry p - retry q = (1-(p+q)/2)*(p-q) := by unfold retry; ring

theorem stage_contract {p q : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    |stage p (n+1) - stage q (n+1)| ≤ (3/4:ℝ)^n / 2 := by
  induction n with
  | zero =>
    have a := retry_bounds hp
    have b := retry_bounds hq
    simp only [stage,pow_zero]
    exact abs_le.mpr ⟨by linarith [a.1,b.2],by linarith [a.2,b.1]⟩
  | succ n ih =>
    have a := retry_bounds (stage_valid hp n)
    have b := retry_bounds (stage_valid hq n)
    have h : |1 - (stage p (n+1) + stage q (n+1))/2| ≤ 3/4 := by
      rw [stage,stage]
      exact abs_le.mpr ⟨by linarith [a.2,b.2],by linarith [a.1,b.1]⟩
    change |retry (stage p (n+1)) - retry (stage q (n+1))| ≤ _
    rw [retry_diff,abs_mul]
    apply (mul_le_mul h ih (abs_nonneg _) (by norm_num)).trans
    rw [pow_succ]
    exact le_of_eq (by ring)

theorem stage_limit {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    Filter.Tendsto (fun n => gateScore (stage p n)) Filter.atTop
      (nhds (2*Real.sqrt 2)) := by
  let q := Real.sqrt 2 / 2
  have hq : q ∈ Set.Icc (0:ℝ) 1 := by
    dsimp [q]; constructor
    · positivity
    · nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hscore : gateScore q = 2*Real.sqrt 2 := by rw [duty_score]; unfold q; ring
  have he (n : ℕ) : stage q n = q := by
    induction n with
    | zero => rfl
    | succ n ih => rw [stage,ih,(retry_fixed hq.1).mpr hscore]
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num : (3:ℝ)/4 < 1)
  rw [← hscore]
  simp only [duty_score]
  apply Filter.Tendsto.const_mul
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp ht ε hε
  refine ⟨N+1,?_⟩
  rintro (_|n) hn
  · omega
  have h := hN n (by omega)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at h
  have b := stage_contract hp hq n
  rw [he] at b
  rw [Real.dist_eq]
  linarith


/-- One pending task gets split, fails, or succeeds. Success terminates
all pending work. The last argument gives the number of pending tasks. -/
def walk (fallback : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 0
  | 0, _+1 => fallback
  | n+1, k+1 => (1 + walk fallback n k + 2*walk fallback n (k+2))/4

/-- The two fallbacks bracket all unresolved cylinders. -/
theorem walk_tail (n k : ℕ) :
    0 ≤ walk 1 n k - walk 0 n k ∧ walk 1 n k - walk 0 n k ≤ (3/4:ℝ)^n := by
  induction n generalizing k with
  | zero => cases k <;> norm_num [walk]
  | succ n ih =>
    cases k with
    | zero => simp only [walk,sub_self]; exact ⟨le_rfl, by positivity⟩
    | succ k =>
      rw [walk,walk,pow_succ]
      constructor <;> linarith [(ih k).1,(ih k).2,(ih (k+2)).1,(ih (k+2)).2]

def hit (p : ℝ) (k : ℕ) := 1-(1-p)^k

theorem harmonic_hit {p : ℝ} (fix : retry p = p) (k : ℕ) :
    hit p (k+1) = (1 + hit p k + 2*hit p (k+2))/4 := by
  unfold hit
  rw [pow_succ,pow_succ _ (k+1),pow_succ]
  unfold retry at fix
  linear_combination -(1-p)^k * fix

theorem walk_brackets {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (fix : retry p = p) (n k : ℕ) :
    walk 0 n k ≤ hit p k ∧ hit p k ≤ walk 1 n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => norm_num [walk,hit]
    | succ k =>
      have h := sub_nonneg.mpr hp.2
      have h1 := pow_le_one₀ h (show 1-p ≤ 1 by linarith [hp.1]) (n := k+1)
      simp only [walk,hit]
      constructor <;> linarith [pow_nonneg h (k+1)]
  | succ n ih =>
    cases k with
    | zero => norm_num [walk,hit]
    | succ k =>
      rw [walk,walk,harmonic_hit fix k]
      constructor <;> linarith [(ih k).1,(ih k).2,(ih (k+2)).1,(ih (k+2)).2]

theorem token_score (n : ℕ) :
    gateScore (walk 0 n 1) ≤ 2 * Real.sqrt 2 ∧
    2 * Real.sqrt 2 ≤ gateScore (walk 1 n 1) ∧
    gateScore (walk 1 n 1) - gateScore (walk 0 n 1) ≤ 4*(3/4:ℝ)^n := by
  let p := Real.sqrt 2 / 2
  have hp : p ∈ Set.Icc (0:ℝ) 1 := by
    dsimp [p]; constructor
    · positivity
    · nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have e : gateScore p = 2*Real.sqrt 2 := by rw [duty_score]; unfold p; ring
  obtain ⟨a,b⟩ := walk_brackets hp ((retry_fixed hp.1).mpr e) n 1
  simp only [hit,pow_one] at a b
  rw [← e]
  simp only [duty_score]
  exact ⟨by linarith,by linarith,by linarith [(walk_tail n 1).2]⟩


/-- General split probability r. The leaf is a fresh uniform setting.
Only in the unsimplified recursion does a split produce two descendants. -/
def branch (r p : ℝ) := (1-r)/2 + r * (p+(1-p)*p)

theorem balance_forces_retry (r : ℝ) (balanced : (1-r)*0 + r*2 = 1) (p : ℝ) :
    branch r p = retry p := by
  have e : r = 1/2 := by linarith
  rw [e,branch,retry]
  ring

/-- At a fixed point, preserving response norm is equivalent to balanced
branching, so long as the reset is fair and the children independent. -/
theorem stationary_gain (r p : ℝ) (hp : 0 ≤ p) (stationary : branch r p = p) :
    gateScore p = 2 * Real.sqrt 2 ↔ 2*r = 1 := by
  rw [← retry_fixed hp]
  constructor
  · intro h
    have sq : p^2 = 1/2 := by unfold retry at h; nlinarith
    have ne : p ≠ 1/2 := by intro e; rw [e] at sq; norm_num at sq
    have eq : (2*r-1)*(p-1/2) = 0 := by
      unfold branch at stationary
      linear_combination stationary + r * sq
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr ne))
  · intro h
    rwa [← balance_forces_retry r (by linarith)]

/-- If both calls use the same sampled decision, their disjunction is
that decision. This is the resulting update. -/
def reused (p : ℝ) := (1/2+p)/2

theorem reused_stationary (p : ℝ) (fixed : reused p = p) : gateScore p = 2 := by
  unfold reused at fixed
  rw [duty_score]
  linarith

/-- For two fresh draws, both successful indicators have mean p.
The product is the only joint statistic needed by the update. -/
def pairedRetry (p both : ℝ) := (1/2 + (2*p-both))/2

theorem stationary_defect (p both : ℝ) (h : pairedRetry p both = p) :
    gateScore p ^ 2 = 8 - 16*(both-p^2) := by
  unfold pairedRetry at h
  rw [duty_score]
  nlinarith

end
end Foundations.Substitutions.Bell.FaceRace
