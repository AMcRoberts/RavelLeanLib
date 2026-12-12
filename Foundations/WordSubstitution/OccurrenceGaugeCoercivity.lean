import Foundations.WordSubstitution.ReturnTransportCoercivity

/-! Occurrence-dependent transport is compared with a pure gauge, not
assumed to be a function of the current letter. All products retain order.
The bound has coefficient 2 independent of word length and group dimension.
-/
namespace Foundations.WordSubstitution.OccurrenceGaugeCoercivity

variable {A G : Type*} [DecidableEq A] [Group G] [MetricSpace G]

def prefixTransport (u : ℕ → G) : ℕ → G
  | 0 => 1
  | i+1 => prefixTransport u i * u i

def chart (w : List A) (u : ℕ → G) (a : A) : G := prefixTransport u (w.idxOf a)

/-- A gauge is allowed at every occurrence vertex. -/
def gaugeTransport (h u : ℕ → G) (i : ℕ) : G := h i * u i * (h (i+1))⁻¹

theorem prefixTransport_gauge (h u : ℕ → G) (i : ℕ) :
    prefixTransport (gaugeTransport h u) i = h 0 * prefixTransport u i * (h i)⁻¹ := by
  induction i with
  | zero => simp [prefixTransport]
  | succ i ih => simp [prefixTransport,gaugeTransport,ih,mul_assoc]

/-- A literal same-label return has gauge-invariant discrepancy when
the two endpoint gauges agree. No curvature or field equation is assumed. -/
theorem return_distance_gauge
    (leftInvariant : ∀ x y z : G, dist (x*y) (x*z)=dist y z)
    (rightInvariant : ∀ x y z : G, dist (y*x) (z*x)=dist y z)
    (h u : ℕ → G) (i j : ℕ) (same : h i=h j) :
    dist (prefixTransport (gaugeTransport h u) i) (prefixTransport (gaugeTransport h u) j)=
      dist (prefixTransport u i) (prefixTransport u j) := by
  rw [prefixTransport_gauge,prefixTransport_gauge,same,rightInvariant,leftInvariant]

/-- For distinct carrier base points, comparing fibres requires its OWN
transport. Identity comparison must not be inserted merely because labels
agree. This datum transforms at both endpoints. -/
def gaugeComparison (h : ℕ → G) (c : ℕ → ℕ → G) (i j : ℕ) : G :=
  h i * c i j * (h j)⁻¹

def returnLoop (u : ℕ → G) (c : ℕ → ℕ → G) (i j : ℕ) : G :=
  prefixTransport u i * c i j * (prefixTransport u j)⁻¹

/-- Full gauge covariance retains occurrence/base-point dependence in
the comparator. No equality between endpoint gauges is required. -/
theorem returnLoop_gauge (h u : ℕ → G) (c : ℕ → ℕ → G) (i j : ℕ) :
    returnLoop (gaugeTransport h u) (gaugeComparison h c) i j =
      h 0 * returnLoop u c i j * (h 0)⁻¹ := by
  simp [returnLoop,prefixTransport_gauge,gaugeComparison,mul_assoc]

theorem returnLoop_distance_gauge
    (leftInvariant : ∀ x y z : G, dist (x*y) (x*z)=dist y z)
    (rightInvariant : ∀ x y z : G, dist (y*x) (z*x)=dist y z)
    (h u : ℕ → G) (c : ℕ → ℕ → G) (i j : ℕ) :
    dist (returnLoop (gaugeTransport h u) (gaugeComparison h c) i j) 1 =
      dist (returnLoop u c i j) 1 := by
  rw [returnLoop_gauge]
  calc
    _ = dist (h 0 * returnLoop u c i j * (h 0)⁻¹) (h 0 * 1 * (h 0)⁻¹) := by simp
    _ = dist (returnLoop u c i j) 1 := by rw [rightInvariant,leftInvariant]

/-- Choosing the comparison from the very same path makes every loop
flat by construction, for ANY connection. Such a choice cannot establish
physical coincidence or exclude a hidden sector. -/
theorem tautological_comparison_flat (u : ℕ → G) (i j : ℕ) :
    returnLoop u (fun i j => (prefixTransport u i)⁻¹ * prefixTransport u j) i j = 1 := by
  simp [returnLoop,mul_assoc]

noncomputable def returnEnergy (w : List A) (u : ℕ → G) : ℝ :=
  ∑ ij : Fin w.length × Fin w.length,
    if w[ij.1]=w[ij.2] then dist (prefixTransport u ij.1.val) (prefixTransport u ij.2.val)^2 else 0

theorem returnEnergy_nonnegative (w : List A) (u : ℕ → G) : 0 ≤ returnEnergy w u := by
  apply Finset.sum_nonneg
  intro ij _
  split_ifs <;> positivity

theorem returnEnergy_gauge
    (leftInvariant : ∀ x y z : G, dist (x*y) (x*z)=dist y z)
    (rightInvariant : ∀ x y z : G, dist (y*x) (z*x)=dist y z)
    (w : List A) (h u : ℕ → G)
    (compatible : ∀ i j : Fin w.length, w[i]=w[j] → h i.val=h j.val) :
    returnEnergy w (gaugeTransport h u)=returnEnergy w u := by
  apply Finset.sum_congr rfl
  intro ij _
  split_ifs with same
  · rw [return_distance_gauge leftInvariant rightInvariant h u _ _ (compatible _ _ same)]
  · rfl

/-- The connection can depend on every actual occurrence. Return-energy
smallness controls its distance to an explicitly constructed vertex gauge.
No shared-predecessor or letter-locality hypothesis is needed. -/
theorem occurrence_gauge_bound
    (leftInvariant : ∀ x y z : G, dist (x*y) (x*z)=dist y z)
    (rightInvariant : ∀ x y z : G, dist (y*x) (z*x)=dist y z)
    (w : List A) (u : ℕ → G) (d : ℝ)
    (returns : ∀ i j : Fin w.length, w[i]=w[j] →
      dist (prefixTransport u i.val) (prefixTransport u j.val) ≤ d)
    (i : ℕ) (hi : i+1<w.length) :
    dist (u i) ((chart w u w[i])⁻¹ * chart w u w[i+1]) ≤ 2*d := by
  have at_cut (j : ℕ) (hj : j<w.length) :
      dist (prefixTransport u j) (chart w u w[j]) ≤ d := by
    exact returns ⟨j,hj⟩
      ⟨w.idxOf w[j],List.idxOf_lt_length_iff.mpr (List.getElem_mem hj)⟩
      (List.getElem_idxOf _).symm
  have first : dist (chart w u w[i]*u i) (prefixTransport u (i+1)) ≤ d := by
    rw [prefixTransport,rightInvariant]
    simpa [dist_comm] using at_cut i (by omega)
  have second := at_cut (i+1) hi
  calc
    _ = dist (chart w u w[i]*u i)
        (chart w u w[i]*((chart w u w[i])⁻¹*chart w u w[i+1])) :=
      (leftInvariant _ _ _).symm
    _ = dist (chart w u w[i]*u i) (chart w u w[i+1]) := by
      rw [mul_inv_cancel_left]
    _ ≤ dist (chart w u w[i]*u i) (prefixTransport u (i+1))+
        dist (prefixTransport u (i+1)) (chart w u w[i+1]) := dist_triangle _ _ _
    _ ≤ d+d := add_le_add first second
    _ = 2*d := by ring

/-- The full return-loop energy controls every occurrence link modulo
gauge, without forcing a letter-local carrier. This is a quadratic bound
with the universal coefficient 4. -/
theorem occurrence_energy_coercivity
    (leftInvariant : ∀ x y z : G, dist (x*y) (x*z)=dist y z)
    (rightInvariant : ∀ x y z : G, dist (y*x) (z*x)=dist y z)
    (w : List A) (u : ℕ → G) (i : ℕ) (hi : i+1<w.length) :
    dist (u i) ((chart w u w[i])⁻¹ * chart w u w[i+1])^2 ≤ 4*returnEnergy w u := by
  have nonnegative := returnEnergy_nonnegative w u
  have return_bounds (j k : Fin w.length) (same : w[j]=w[k]) :
      dist (prefixTransport u j.val) (prefixTransport u k.val) ≤ Real.sqrt (returnEnergy w u) := by
    apply Real.le_sqrt_of_sq_le
    have bound := Finset.single_le_sum
      (f := fun ij : Fin w.length × Fin w.length =>
        if w[ij.1]=w[ij.2] then dist (prefixTransport u ij.1.val) (prefixTransport u ij.2.val)^2 else 0)
      (by intro ij _; split_ifs <;> positivity) (Finset.mem_univ (j,k))
    simpa only [same,if_pos,returnEnergy] using bound
  have estimate := occurrence_gauge_bound leftInvariant rightInvariant w u _ return_bounds i hi
  have square := pow_le_pow_left₀ (dist_nonneg) estimate 2
  rw [mul_pow,Real.sq_sqrt nonnegative] at square
  norm_num at square ⊢
  exact square

/-- Flatness on actual same-label return loops forces pure gauge even for
fully occurrence-dependent transport. It does not force each link to 1. -/
theorem occurrence_pure_gauge_of_return_flat
    (leftInvariant : ∀ x y z : G, dist (x*y) (x*z)=dist y z)
    (rightInvariant : ∀ x y z : G, dist (y*x) (z*x)=dist y z)
    (w : List A) (u : ℕ → G)
    (returns : ∀ i j : Fin w.length, w[i]=w[j] → prefixTransport u i.val=prefixTransport u j.val)
    (i : ℕ) (hi : i+1<w.length) :
    u i = (chart w u w[i])⁻¹ * chart w u w[i+1] := by
  have estimate := occurrence_gauge_bound leftInvariant rightInvariant w u 0
    (by intro j k same; simp [returns j k same]) i hi
  exact dist_eq_zero.mp (le_antisymm (by simpa using estimate) dist_nonneg)

end Foundations.WordSubstitution.OccurrenceGaugeCoercivity
