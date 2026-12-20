import Mathlib

/-! Standalone verification target, iteration 6.
The old additive lattice-displacement law is lifted to ordered transport.
The extra letter is a genuine one-step return register; a pending letter
returns conjugated by the retained prefix. The five-generator tuple update
is inverse substitution, not the assumed Wilson tick.

The existing Pisot accessibility/neutral ground-energy theorem and
`GaugeTagged.native_tagged_gap` are external inputs for applying these
identities to the actual complete native packet. No physical Wilson
identification, uniform scale limit, or reconstruction is assumed here.
-/
namespace NativeOrderedDefect

section Ordered
variable {G H : Type*} [Group G] [Group H]

/-- A relative record in the frame of the left endpoint. -/
def defect (l r a : G) : G := l⁻¹ * a⁻¹ * r

theorem defect_step (s : G →* G) (l r a p q : G) :
    defect (s l * p) (s r * q) (s a) = p⁻¹ * s (defect l r a) * q := by
  simp only [defect, map_mul, map_inv, mul_inv_rev]
  group

/-- The exterior return word is in a common source frame. -/
def exterior (l r : G) : G := r * l⁻¹

theorem exterior_step (l r p q : G) :
    exterior (l * p) (r * q) = exterior l r * (l * (q * p⁻¹) * l⁻¹) := by
  unfold exterior
  group

theorem matched_suffix_freezes (l r p : G) :
    exterior (l * p) (r * p) = exterior l r := by
  unfold exterior
  group

def signedLetter (z : G) (b : Bool) : G := if b then z else z⁻¹

/-- Pending extra letters are conjugated by their retained contexts. -/
def pendingProduct (z : G) (xs : List (G × Bool)) : G :=
  (xs.map fun c => c.1 * signedLetter z c.2 * c.1⁻¹).prod

/-- Ordered return reinjection under a group representation; the context
cannot in general be discarded before the pending letter returns. -/
theorem pendingProduct_map (s : G →* H) (z : G) (xs : List (G × Bool)) :
    s (pendingProduct z xs) = pendingProduct (s z) (xs.map fun c => (s c.1, c.2)) := by
  induction xs with
  | nil => simp [pendingProduct]
  | cons h t ih =>
    rcases h with ⟨c,b⟩
    change s ((c * signedLetter z b * c⁻¹) * pendingProduct z t) =
      (s c * signedLetter (s z) b * (s c)⁻¹) *
        pendingProduct (s z) (t.map fun d => (s d.1, d.2))
    rw [map_mul, ih]
    cases b <;> simp [signedLetter]

end Ordered

section Fibre
variable {G : Type*} [Group G]

/-- Evaluation of the five actual Bonacci generators in a group. -/
structure Five (G : Type*) where
  a0 : G
  a1 : G
  a2 : G
  a3 : G
  a4 : G

/-- Precomposition of a valuation with the Bonacci substitution. -/
def push (g : Five G) : Five G :=
  ⟨g.a0*g.a1, g.a0*g.a2, g.a0*g.a3, g.a0*g.a4, g.a0⟩

/-- Precomposition with its explicit free-group inverse. -/
def pull (g : Five G) : Five G :=
  ⟨g.a4, g.a4⁻¹*g.a0, g.a4⁻¹*g.a1, g.a4⁻¹*g.a2, g.a4⁻¹*g.a3⟩

theorem push_pull (g : Five G) : push (pull g) = g := by
  cases g
  simp [push, pull]

theorem pull_push (g : Five G) : pull (push g) = g := by
  cases g
  simp [push, pull]

abbrev Fibre (G : Type*) := Five G × G × G

def childPrefix (g : Five G) (i : Bool) : G := if i then g.a0 else 1

/-- The child branch determines whether each normalized prefix receives
one new generator. The generator valuation itself changes by inverse
substitution. -/
def tick (i j : Bool) (s : Fibre G) : Fibre G :=
  let g := pull s.1
  (g, s.2.1 * childPrefix g i, s.2.2 * childPrefix g j)

def untick (i j : Bool) (s : Fibre G) : Fibre G :=
  (push s.1, s.2.1 * (childPrefix s.1 i)⁻¹, s.2.2 * (childPrefix s.1 j)⁻¹)

theorem untick_tick (i j : Bool) (s : Fibre G) : untick i j (tick i j s) = s := by
  rcases s with ⟨g,l,r⟩
  simp [tick, untick, push_pull, mul_assoc]

theorem tick_untick (i j : Bool) (s : Fibre G) : tick i j (untick i j s) = s := by
  rcases s with ⟨g,l,r⟩
  simp [tick, untick, pull_push, mul_assoc]

def branchEquiv (i j : Bool) : Fibre G ≃ Fibre G where
  toFun := tick i j
  invFun := untick i j
  left_inv := untick_tick i j
  right_inv := tick_untick i j

def observedReturn (s : Fibre G) : G := exterior s.2.1 s.2.2

theorem matched_tick_freezes (i : Bool) (s : Fibre G) :
    observedReturn (tick i i s) = observedReturn s := by
  rcases s with ⟨g,l,r⟩
  exact matched_suffix_freezes l r (childPrefix (pull g) i)

end Fibre

section Reflected
variable {X : Type*} [Fintype X]

/-- A finite killed block acts on terminal observable values. -/
def step (A : X → X → ℝ) (f : X → ℝ) (i : X) : ℝ := ∑ j, A i j * f j

def sq (pi : X → ℝ) (f : X → ℝ) : ℝ := ∑ i, pi i * f i ^ 2

/-- Weighted reversal of a native history cut. Positivity of the
occupation weights is supplied by the witnessed source and reachability. -/
noncomputable def reverse (pi : X → ℝ) (A : X → X → ℝ) (i j : X) : ℝ := pi j * A j i / pi i

/-- All the sums are finite; weighted reflection gives the actual Gram
form of the forward history block. -/
theorem reflected_gram (pi : X → ℝ) (hp : ∀ i, 0 < pi i)
    (A : X → X → ℝ) (f g : X → ℝ) :
    (∑ i, pi i * f i * step (reverse pi A) (step A g) i) =
      ∑ j, pi j * step A f j * step A g j := by
  classical
  calc
    _ = ∑ i, ∑ j, pi j * A j i * f i * step A g j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change pi i * f i * (∑ j, reverse pi A i j * step A g j) = _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold reverse
      field_simp [ne_of_gt (hp i)]
    _ = ∑ j, ∑ i, pi j * A j i * f i * step A g j := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      change (∑ i, pi j * A j i * f i * step A g j) =
        pi j * (∑ i, A j i * f i) * step A g j
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring

/-- The quadratic form of the reflected block is nonnegative. -/
theorem reflected_nonnegative (pi : X → ℝ) (hp : ∀ i, 0 < pi i)
    (A : X → X → ℝ) (f : X → ℝ) :
    0 ≤ ∑ i, pi i * f i * step (reverse pi A) (step A f) i := by
  rw [reflected_gram pi hp A f f]
  exact Finset.sum_nonneg fun j _ => by
    rw [mul_assoc, ← pow_two]
    exact mul_nonneg (hp j).le (sq_nonneg _)

/-- Occupation weights satisfy pi A <= pi for killed steps. Here we use
that relation directly, rather than postulate a stationary Wilson law.
The scalar row inequality is the classical weighted Cauchy--Schwarz
inequality, supplied explicitly as an external elementary hypothesis.
The proof is the new weighted cut estimate. -/
theorem reflected_bound (pi : X → ℝ) (A : X → X → ℝ) (f : X → ℝ)
    (hp : ∀ i, 0 ≤ pi i) (q : ℝ) (hq : 0 ≤ q)
    (row : ∀ i, (step A f i)^2 ≤ q * ∑ j, A i j * (f j)^2)
    (col : ∀ j, ∑ i, pi i * A i j ≤ pi j) :
    sq pi (step A f) ≤ q * sq pi f := by
  classical
  unfold sq
  calc
    _ ≤ ∑ i, pi i * (q * ∑ j, A i j * (f j)^2) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (row i) (hp i)
    _ = ∑ i, ∑ j, q * (pi i * A i j * (f j)^2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = ∑ j, ∑ i, q * (pi i * A i j * (f j)^2) := Finset.sum_comm
    _ = q * ∑ j, (∑ i, pi i * A i j) * (f j)^2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (col j) (sq_nonneg _)) hq

end Reflected

end NativeOrderedDefect

#print axioms NativeOrderedDefect.defect_step
#print axioms NativeOrderedDefect.exterior_step
#print axioms NativeOrderedDefect.matched_suffix_freezes
#print axioms NativeOrderedDefect.pendingProduct_map
#print axioms NativeOrderedDefect.push_pull
#print axioms NativeOrderedDefect.pull_push
#print axioms NativeOrderedDefect.untick_tick
#print axioms NativeOrderedDefect.tick_untick
#print axioms NativeOrderedDefect.branchEquiv
#print axioms NativeOrderedDefect.matched_tick_freezes
#print axioms NativeOrderedDefect.reflected_gram
#print axioms NativeOrderedDefect.reflected_nonnegative
#print axioms NativeOrderedDefect.reflected_bound
