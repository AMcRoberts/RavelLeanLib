import Foundations.Substitutions.Dynamics.OriginalHistoryMemory

/-!
# Gauge observables of the actual affine count transport

The transport is x' = M x + digit(e). Changing the reference count at a
vertex changes its digit by M*g(source)-g(target). Original M need not be
invertible. Closed-return fixed-point counts and equal-depth parallel-path
fluxes are gauge invariant. These are transport laws, not extra physical
postulates or an NC-to-carrier assertion.
-/
namespace Foundations.Substitutions.Dynamics.AffineGaugeField

open OriginalHistoryMemory

variable {R V E G : Type*} [Ring R] [AddCommGroup G] [Module R G]

def gaugeDigit (M : G →ₗ[R] G) (source target : E → V) (digit : E → G)
    (g : V → G) : E → G := residual M source target digit g

theorem run_gauge (M : G →ₗ[R] G) (source target : E → V) (digit : E → G)
    (g : V → G) {u v : V} {p : List E} (path : Walk source target u p v) (x : G) :
    run M (gaugeDigit M source target digit g) p (x-g u) =
      run M digit p x-g v := by
  induction path generalizing x with
  | nil v => rfl
  | cons e path ih =>
    change run M (gaugeDigit M source target digit g) _
      (M (x-g (source e))+residual M source target digit g e) = _
    rw [← error_step]
    exact ih (M x+digit e)

theorem run_gauge_shift (M : G →ₗ[R] G) (source target : E → V) (digit : E → G)
    (g : V → G) {u v : V} {p : List E} (path : Walk source target u p v) (x : G) :
    run M (gaugeDigit M source target digit g) p x =
      run M digit p (x+g u)-g v := by
  simpa only [add_sub_cancel_right] using run_gauge M source target digit g path (x+g u)

theorem parallel_difference_independent (M : G →ₗ[R] G) (digit : E → G)
    (p q : List E) (sameDepth : p.length=q.length) (x y : G) :
    run M digit p x-run M digit q x = run M digit p y-run M digit q y := by
  calc
    _ = (run M digit p x-run M digit p y)-(run M digit q x-run M digit q y)+
      (run M digit p y-run M digit q y) := by abel
    _ = _ := by rw [run_difference,run_difference,sameDepth,sub_self,zero_add]

/-- Two genuine equal-depth paths with common endpoints form a
gauge-invariant interference/flux measurement, even for singular M. -/
theorem parallel_flux_gauge_invariant (M : G →ₗ[R] G) (source target : E → V)
    (digit : E → G) (g : V → G) {u v : V} {p q : List E}
    (left : Walk source target u p v) (right : Walk source target u q v)
    (sameDepth : p.length=q.length) :
    run M (gaugeDigit M source target digit g) p 0-
        run M (gaugeDigit M source target digit g) q 0 =
      run M digit p 0-run M digit q 0 := by
  rw [run_gauge_shift M source target digit g left,
    run_gauge_shift M source target digit g right]
  simp only [zero_add]
  calc
    _ = run M digit p (g u)-run M digit q (g u) := by abel
    _ = _ := parallel_difference_independent M digit p q sameDepth (g u) 0

theorem loop_fixed_iff (M : G →ₗ[R] G) (source target : E → V) (digit : E → G)
    (g : V → G) {u : V} {p : List E} (path : Walk source target u p u) (x : G) :
    run M (gaugeDigit M source target digit g) p x=x ↔
      run M digit p (x+g u)=x+g u := by
  rw [run_gauge_shift M source target digit g path]
  exact sub_eq_iff_eq_add

def fixedPointGaugeEquiv (M : G →ₗ[R] G) (source target : E → V) (digit : E → G)
    (g : V → G) {u : V} {p : List E} (path : Walk source target u p u) :
    {x : G // run M (gaugeDigit M source target digit g) p x=x} ≃
      {x : G // run M digit p x=x} where
  toFun x := ⟨x.val+g u,(loop_fixed_iff M source target digit g path x.val).mp x.property⟩
  invFun y := ⟨y.val-g u,(loop_fixed_iff M source target digit g path (y.val-g u)).mpr
    (by simpa only [sub_add_cancel] using y.property)⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv y := by apply Subtype.ext; simp

/-- The trace of a finite permutation return operator is its number of
fixed charges. The count itself is invariant even for nonbijective returns. -/
theorem fixed_point_count_gauge [Fintype G] [DecidableEq G]
    (M : G →ₗ[R] G) (source target : E → V) (digit : E → G)
    (g : V → G) {u : V} {p : List E} (path : Walk source target u p u) :
    Fintype.card {x : G // run M (gaugeDigit M source target digit g) p x=x} =
      Fintype.card {x : G // run M digit p x=x} :=
  Fintype.card_congr (fixedPointGaugeEquiv M source target digit g path)

section Collision
variable {S A : Type*} [Fintype S] [Fintype A]

/-- Probability that two paths have the same observed base state but
different residue charges. No logarithmic approximation is involved. -/
def collisionSpread (mass : S → A → ℝ) : ℝ :=
  ∑ s, ((∑ a, mass s a)^2-∑ a, (mass s a)^2)

theorem collisionSpread_nonneg (mass : S → A → ℝ) (nonnegative : ∀ s a, 0 ≤ mass s a) :
    0 ≤ collisionSpread mass := by
  apply Finset.sum_nonneg
  intro s hs
  apply sub_nonneg.mpr
  simpa using Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := mass s) (fun a ha => nonnegative s a)

/-- Gauge charge activity cannot exceed the square of its supporting
mass. This gives decay of the activity whenever the measured NC mass
leaks to coincidence, without assuming strict decay for closed carriers. -/
theorem collisionSpread_le_total_mass_sq (mass : S → A → ℝ)
    (nonnegative : ∀ s a, 0 ≤ mass s a) :
    collisionSpread mass ≤ (∑ s, ∑ a, mass s a)^2 := by
  calc
    collisionSpread mass ≤ ∑ s, (∑ a, mass s a)^2 := by
      apply Finset.sum_le_sum
      intro s hs
      exact sub_le_self _ (Finset.sum_nonneg (fun a ha => sq_nonneg _))
    _ ≤ _ := by
      simpa using Finset.sum_sq_le_sq_sum_of_nonneg
        (s := Finset.univ) (f := fun s => ∑ a, mass s a)
        (fun s hs => Finset.sum_nonneg (fun a ha => nonnegative s a))

theorem collisionSpread_gauge_invariant (g : S → Equiv.Perm A) (mass : S → A → ℝ) :
    collisionSpread (fun s a => mass s (g s a)) = collisionSpread mass := by
  unfold collisionSpread
  apply Finset.sum_congr rfl
  intro s hs
  rw [Equiv.sum_comp (g s) (mass s),Equiv.sum_comp (g s) (fun a => (mass s a)^2)]

end Collision
end Foundations.Substitutions.Dynamics.AffineGaugeField
