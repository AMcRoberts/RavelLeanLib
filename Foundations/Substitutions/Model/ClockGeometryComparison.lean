import Foundations.Substitutions.Model.TraceInversion

/-! Compatibility of measured changes of elapsed times on a square
with the endpoint-average metric, even allowing a signed field. -/
namespace Foundations.Substitutions.Model.ClockGeometryComparison
noncomputable section

/-- Horizontal edges in positions 1,4. Vertical edges in positions 2,3. -/
def defect (A B u v w z : ℝ) := B*(u+z)-A*(v+w)

theorem route_balance (a b c d : ℝ) :
    (a-b)+(b-d) = (a-c)+(c-d) := by ring

theorem scalar_test (A B p q r s : ℝ) :
    defect A B (A*((p+q)/2)) (B*((p+r)/2)) (B*((q+s)/2)) (A*((r+s)/2)) = 0 := by
  unfold defect
  ring

def fits (A B u v w z : ℝ) : Prop :=
  ∃ p q r s : ℝ, u = A*((p+q)/2) ∧ v = B*((p+r)/2) ∧
    w = B*((q+s)/2) ∧ z = A*((r+s)/2)

theorem scalar_iff {A B : ℝ} (ha : 0 < A) (hb : 0 < B) (u v w z : ℝ) :
    fits A B u v w z ↔ defect A B u v w z = 0 := by
  constructor
  · rintro ⟨p,q,r,s,rfl,rfl,rfl,rfl⟩
    exact scalar_test A B p q r s
  · intro h
    unfold defect at h
    refine ⟨0,2*u/A,2*v/B,2*w/B-2*u/A,?_,?_,?_,?_⟩
    · field_simp; ring
    · field_simp; ring
    · field_simp
      ring
    · field_simp
      linarith

theorem approximation {A B ε : ℝ} (ha : 0 < A) (hb : 0 < B)
    (u v w z p q r s : ℝ)
    (e : |u-A*((p+q)/2)| ≤ ε) (f : |v-B*((p+r)/2)| ≤ ε)
    (g : |w-B*((q+s)/2)| ≤ ε) (h : |z-A*((r+s)/2)| ≤ ε) :
    |defect A B u v w z| ≤ 2*(A+B)*ε := by
  have hor := mul_le_mul_of_nonneg_left
    ((abs_add_le (u-A*((p+q)/2)) (z-A*((r+s)/2))).trans (add_le_add e h)) hb.le
  have ver := mul_le_mul_of_nonneg_left
    ((abs_add_le (v-B*((p+r)/2)) (w-B*((q+s)/2))).trans (add_le_add f g)) ha.le
  rw [← abs_of_pos hb,← abs_mul,abs_of_pos hb] at hor
  rw [← abs_of_pos ha,← abs_mul,abs_of_pos ha] at ver
  obtain ⟨a,b⟩ := abs_le.mp hor
  obtain ⟨c,d⟩ := abs_le.mp ver
  unfold defect
  apply abs_le.mpr
  constructor <;> linarith

/-- All positive fields lengthen every original link. -/
theorem strictly_slower {A p q : ℝ} (ha : 0 < A) (hp : 0 < p) (hq : 0 < q) :
    A < TraceInversion.travel A p q := by
  unfold TraceInversion.travel
  nlinarith


/-- A strictly longer physical link cannot have unchanged event spacing
if it was controlling before. Waiting can only add to its new cost. -/
theorem elapsed_strict {A p q s t s' t' : ℝ} (ha : 0 < A) (hp : 0 < p)
    (hq : 0 < q) (tight : t = s+A)
    (legal : s'+TraceInversion.travel A p q ≤ t') : 0 < (t'-s')-(t-s) := by
  linarith [strictly_slower ha hp hq]

/-- Applied to differences of timestamps, the defect equals minus twice
the route difference obtained by inserting those vertex values as a
trial field. This is an operator identity, not a constitutive law. -/
theorem dual_identity (A B a b c d : ℝ) :
    defect A B (a-b) (a-c) (b-d) (c-d) =
      -2*(TraceInversion.travel A a b + TraceInversion.travel B b d -
        (TraceInversion.travel B a c + TraceInversion.travel A c d)) := by
  rw [TraceInversion.path_difference]
  unfold defect
  ring

/-- Angular separations measured in units of pi/8. Both unfolded
straight chords miss the vertex precisely when both angles are < pi. -/
theorem double_route_iff {q : ℕ} (hq : 3 ≤ q) (s : ℝ) :
    (s < 8 ∧ 4*(q:ℝ)-s < 8) ↔ q=3 ∧ 4<s ∧ s<8 := by
  constructor
  · rintro ⟨a,b⟩
    have le : (q:ℝ) < 4 := by linarith
    have lt : q < 4 := by exact_mod_cast le
    have e : q = 3 := by omega
    subst q
    norm_num at b ⊢
    constructor <;> linarith
  · rintro ⟨rfl,a,b⟩
    norm_num
    constructor <;> linarith

end
end Foundations.Substitutions.Model.ClockGeometryComparison
