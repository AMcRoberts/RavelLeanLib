import Foundations.Substitutions.Bell.FaceRace

/-! Independent softening of two earlier-arrival switches. -/
namespace Foundations.Substitutions.Bell.FaceRace
noncomputable section

def lead : Option Bool → ℝ
  | none => 0
  | some false => 1
  | some true => -1

def spin (x : Bool) : ℝ := if x then -1 else 1

def tilted (r : Race) (u v : ℝ) (x y : Bool) : ℝ :=
  (1 + spin x * u * lead r.left) * (1 + spin y * v * lead r.right) / 4

theorem tilted_hard (r : Race) (x y : Bool) :
    tilted r 1 1 x y = side r.left x * side r.right y := by
  have eq (a : Option Bool) (b : Bool) : 1 + spin b * 1 * lead a = 2 * side a b := by
    rcases a with _|(_|_) <;> cases b <;> norm_num [lead, spin, side]
  unfold tilted
  rw [eq, eq]
  ring

variable {Y : Type*} [Fintype Y] (w : Y → ℝ) (r : Y → Race)

def leftMoment := ∑ i, w i * lead (r i).left
def rightMoment := ∑ i, w i * lead (r i).right
def crossMoment := ∑ i, w i * lead (r i).left * lead (r i).right

/-- Signed weights also allow inserting an observable before taking moments. -/
theorem tilted_sum (u v : ℝ) (x y : Bool) :
    4 * ∑ i, w i * tilted (r i) u v x y =
    (∑ i, w i) + spin x * u * leftMoment w r + spin y * v * rightMoment w r +
      spin x * u * (spin y * v) * crossMoment w r := by
  unfold leftMoment rightMoment crossMoment
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold tilted
  ring

theorem tilted_fair_iff (hw : ∑ i, w i = 1) {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (∀ x y, ∑ i, w i * tilted (r i) u v x y = 1/4) ↔
    leftMoment w r = 0 ∧ rightMoment w r = 0 ∧ crossMoment w r = 0 := by
  constructor
  · intro h
    have e (x y : Bool) := tilted_sum w r u v x y
    simp only [h,hw] at e
    have a := e false false
    have b := e false true
    have c := e true false
    have d := e true true
    norm_num [spin] at a b c d
    refine ⟨(mul_eq_zero.mp (show u * leftMoment w r = 0 by linarith)).resolve_left hu,
      (mul_eq_zero.mp (show v * rightMoment w r = 0 by linarith)).resolve_left hv, ?_⟩
    exact (mul_eq_zero.mp (show u * v * crossMoment w r = 0 by linarith)).resolve_left
      (mul_ne_zero hu hv)
  · rintro ⟨a,b,c⟩ x y
    have e := tilted_sum w r u v x y
    rw [hw,a,b,c] at e
    linarith

/-- With fair settings the LHS is the change in Alice's conditional mean
as Bob switches. Insert Alice's local response in w for the chosen x. -/
theorem left_change (u v : ℝ) (x : Bool) :
    4 * (∑ i, w i * tilted (r i) u v x false) -
    4 * (∑ i, w i * tilted (r i) u v x true) =
    2 * v * (rightMoment w r + spin x * u * crossMoment w r) := by
  rw [tilted_sum,tilted_sum]
  cases x <;> norm_num [spin]
  <;> ring

theorem right_change (u v : ℝ) (y : Bool) :
    4 * (∑ i, w i * tilted (r i) u v false y) -
    4 * (∑ i, w i * tilted (r i) u v true y) =
    2 * u * (leftMoment w r + spin y * v * crossMoment w r) := by
  rw [tilted_sum,tilted_sum]
  cases y <;> norm_num [spin]
  <;> ring


/-- A common sign cancels in the product for each event, regardless of selection. -/
theorem common_product (s a b : Bool) :
    spin (s ^^ a) * spin (s ^^ b) = spin a * spin b := by
  cases s <;> cases a <;> cases b <;> norm_num [spin]

/-- A weight-preserving swap of opposite phases kills the conditional
one-point function. Apply separately at each setting with its own weights. -/
theorem paired_mean (phase outcome : Y → Bool) (e : Equiv.Perm Y)
    (pres : ∀ i, w (e i) = w i) (flip : ∀ i, phase (e i) = !(phase i))
    (same : ∀ i, outcome (e i) = outcome i) :
    ∑ i, w i * spin (phase i ^^ outcome i) = 0 := by
  let f := fun i => w i * spin (phase i ^^ outcome i)
  have neg (i : Y) : f (e i) = -f i := by
    unfold f
    rw [pres,flip,same]
    cases phase i <;> cases outcome i <;> simp [spin]
  have h := Equiv.sum_comp e f
  simp only [neg, Finset.sum_neg_distrib] at h
  change ∑ i, f i = 0
  linarith

end
end Foundations.Substitutions.Bell.FaceRace
