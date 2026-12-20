import Foundations.Substitutions.Bell.SourceTangent

namespace Foundations.Substitutions.Bell.FaceRace
noncomputable section

/-- The active mode owns one response span. The idle mode owns the
rest of the diagonal scan. -/
def duty (h : ℝ) := h / diagonalTime h h

def channel (h : ℝ) (s : Bool) := h * spin s / 2

def readMode (h : ℝ) (s t y : Bool) :=
  if y then channel h s - channel h t else channel h s + channel h t

theorem mode_duration {h : ℝ} (hh : 0 < h) (s t y : Bool) :
    |readMode h s t y| = if y = (s ^^ t) then h else 0 := by
  cases s <;> cases t <;> cases y <;>
    norm_num [readMode,channel,spin] <;>
    first | linarith | (rw [abs_eq_max_neg]; apply max_eq_iff.mpr; first | left; constructor <;> linarith | right; constructor <;> linarith)

/-- x is an independent fair setting. y is selected by the gate.
s,t are independent completion flags. z resolves the zero reading. -/
def gateWeight (p : ℝ) (s t _x y _z : Bool) :=
  (if y = (s ^^ t) then p else 1-p) / 16

def outA (s t x : Bool) := if x then t else s
def outB (s t y z : Bool) := if y = (s ^^ t) then s else z

def joint (p : ℝ) (x y a b : Bool) :=
  ∑ s : Bool, ∑ t : Bool, ∑ z : Bool,
    if outA s t x = a ∧ outB s t y z = b then gateWeight p s t x y z else 0

theorem joint_eq (p : ℝ) (x y a b : Bool) :
    joint p x y a b =
      (1 + spin (x && y) * spin a * spin b * p)/16 := by
  cases x <;> cases y <;> cases a <;> cases b <;>
    norm_num [joint,outA,outB,gateWeight,spin,Fintype.sum_bool] <;> ring

theorem gate_marginals (p : ℝ) (x y a : Bool) :
    (∑ b, joint p x y a b) = 1/8 ∧ (∑ b, joint p x y b a) = 1/8 := by
  simp only [Fintype.sum_bool,joint_eq]
  have h : spin true = -spin false := by norm_num [spin]
  rw [h]
  constructor <;> ring

theorem gate_settings (p : ℝ) (x y : Bool) :
    ∑ a, ∑ b, joint p x y a b = 1/4 := by
  simp only [Fintype.sum_bool]
  have h (a : Bool) := (gate_marginals p x y a).1
  simp only [Fintype.sum_bool] at h
  rw [h,h]
  norm_num

def gateCorr (p : ℝ) (x y : Bool) :=
  4 * ∑ a, ∑ b, joint p x y a b * (spin a * spin b)

theorem gate_corr (p : ℝ) (x y : Bool) :
    gateCorr p x y = spin (x && y) * p := by
  cases x <;> cases y <;> norm_num [gateCorr,Fintype.sum_bool,joint_eq,spin] <;> ring

def gateScore (p : ℝ) :=
  gateCorr p false false + gateCorr p false true +
  gateCorr p true false - gateCorr p true true

theorem duty_score (p : ℝ) : gateScore p = 4*p := by
  norm_num [gateScore,gate_corr,spin]
  ring

theorem diagonal_gate {h : ℝ} (hh : 0 < h) :
    0 < duty h ∧ duty h < 1 ∧ gateScore (duty h) = 2*Real.sqrt 2 := by
  rw [duty_score,duty,diagonal_equal h hh.le]
  have hp : 1 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg 2]
  have hr : 0 < Real.sqrt 2 := by linarith
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr (by nlinarith), ?_⟩
  field_simp
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]


theorem duty_information {h : ℝ} (hh : 0 < h) :
    let p := duty h
    ∑ s : Bool, ∑ t : Bool, ∑ x : Bool, ∑ y : Bool,
      (2 * gateWeight p s t x y false) *
      (Real.log (32 * gateWeight p s t x y false) / Real.log 2) =
    1 + (p * Real.log p + (1-p) * Real.log (1-p)) / Real.log 2 := by
  obtain ⟨hp,hq,_⟩ := diagonal_gate hh
  have nz := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  have hn := sub_pos.mpr hq
  have lg (x : ℝ) (hx : 0 < x) :
      Real.log (32 * (x / 16)) = Real.log 2 + Real.log x := by
    rw [show (32:ℝ)*(x/16) = 2*x by ring, Real.log_mul (by norm_num) hx.ne']
  dsimp only
  simp only [Fintype.sum_bool,gateWeight,Bool.false_xor,Bool.true_xor,
    Bool.not_false,Bool.not_true, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false,
    lg _ hp, lg _ hn]
  field_simp
  ring


/-- Divide the active slot or its complement by the whole scan period. -/
theorem gate_from_time {h : ℝ} (hh : 0 < h) (s t x y z : Bool) :
    let D := diagonalTime h h
    let duration := if |readMode h s t y| = 0 then D-h else |readMode h s t y|
    duration / D / 16 = gateWeight (duty h) s t x y z := by
  have hd : 0 < diagonalTime h h := by unfold diagonalTime; positivity
  dsimp only
  rw [mode_duration hh]
  by_cases e : y = (s ^^ t)
  · simp [e,hh.ne',gateWeight,duty]
  · simp [e,gateWeight,duty,sub_div,div_self hd.ne']


theorem serial_control {h : ℝ} (hh : 0 < h) :
    gateScore (h/(h+h)) = 2 := by
  rw [duty_score]
  have h2 : 0 < h+h := by positivity
  field_simp
  <;> ring

end
end Foundations.Substitutions.Bell.FaceRace
