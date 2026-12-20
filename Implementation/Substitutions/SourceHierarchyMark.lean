import Implementation.Substitutions.SourceHierarchyReindex

/-! Marks in the same actual supertile give the same phase. No degree-one
assumption is used; hierarchies with permanently distinct ancestor branches
still require the uniform discrepancy argument. -/
namespace Implementation.Substitutions.SourceCoordinates
open Foundations Foundations.Substitutions
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem InflationHierarchy.ancestor_eq_above {p : ParrySourceParam}
    (H : InflationHierarchy p) {a b : ℤ} {k : ℕ}
    (h : H.ancestor a k = H.ancestor b k) (j : ℕ) :
    H.ancestor a (k+j) = H.ancestor b (k+j) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Nat.add_succ]
    change H.parent (k+j) (H.ancestor a (k+j)) = H.parent (k+j) (H.ancestor b (k+j))
    exact congrArg (H.parent (k+j)) ih

theorem InflationHierarchy.lift_eq_above {p : ParrySourceParam}
    (H : InflationHierarchy p) {a b : ℤ} {k : ℕ}
    (h : H.ancestor a k = H.ancestor b k) (j : ℕ) :
    H.lift a (k+j) = H.lift b (k+j) := by
  have hv : H.vertex a (k+j) = H.vertex b (k+j) := by
    simp only [InflationHierarchy.vertex,H.ancestor_eq_above h j]
  have hs : H.stableAddress a (k+j) = H.stableAddress b (k+j) := by
    unfold InflationHierarchy.stableAddress
    congr 1
    funext m
    have hm := H.ancestor_eq_above h (j+m)
    simp only [InflationHierarchy.stableTerm,InflationHierarchy.digit,
      InflationHierarchy.address,Nat.add_assoc,hm]
  simp only [InflationHierarchy.lift,hv,hs]

private theorem coordinates_eq_below {X : Type*} {f : X → X}
    (x y : NaturalExtension f) (j n : ℕ)
    (h : x.coord (n+j) = y.coord (n+j)) : x.coord n = y.coord n := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    apply ih
    rw [← x.bond (n+j),← y.bond (n+j)]
    exact congrArg f (by simpa only [Nat.add_succ] using h)

/-- The premise is equality of two executed integer ancestor addresses,
not a supplied spectral or measure-theoretic fact. -/
theorem hierarchyPhase_eq_of_same_supertile (p : ParrySourceParam)
    (H : InflationHierarchy p) {a b : ℤ} {k : ℕ}
    (h : H.ancestor a k = H.ancestor b k) :
    hierarchyPhase p H a = hierarchyPhase p H b := by
  apply NaturalExtension.ext_coord
  intro n
  apply coordinates_eq_below _ _ k n
  have hl := H.lift_eq_above h n
  rw [Nat.add_comm k n] at hl
  funext i
  change ((H.lift a (n+k) i : ℝ) : UnitAddCircle) =
    ((H.lift b (n+k) i : ℝ) : UnitAddCircle)
  rw [hl]

end Implementation.Substitutions.SourceCoordinates
