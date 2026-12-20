import Foundations.Substitutions.Evolution.EmissionTrace

/-! Period of successive unobstructed fronts across a chart.
The reduced cost is minimized in a finite quotient, then lifted. -/
namespace Foundations.Substitutions.Evolution.FrontColor
open CausalSectors AncestryMemory PisotSpec.NonunitReturnSeparation
noncomputable section

/-- The potential inequality on each of the finite quotient's edges
gives a lower bound for every path from zero. -/
theorem path_bound {G : Type*} [AddMonoid G] {E : Type*} (step : E → G)
    (cost : E → ℝ) (p : G → ℝ) (base : p 0 = 0)
    (edge : ∀ g e, p (g + step e) ≤ p g + cost e) (l : List E) :
    p (l.map step).sum ≤ (l.map cost).sum := by
  induction l using List.reverseRecOn with
  | nil => simp [base]
  | append_singleton a b ih =>
    simp only [List.map_append,List.map_singleton,List.sum_append,List.sum_singleton]
    exact (edge _ _).trans (add_le_add_left ih _)

/-- For fixed target coordinate, comparing reduced costs is exactly
comparing the heights of the candidate origins. -/
theorem reduction (w h t a b : ℝ) (pos : 0 < w) :
    w*a + t*h ≤ w*b + t*h ↔ a ≤ b := by
  rw [add_le_add_iff_right,mul_le_mul_iff_right₀ pos]

/-- At the selected raw step the reduced cost is zero. -/
theorem free_lift (w h t a m : ℝ) :
    w * (a + m*h) + (t-m*w)*h = w*a + t*h := by ring

variable {n : ℕ}
theorem elapsed (u : Fin n → ℝ) (x a d q : Addr n) :
    observedLength u ((x+d)-(a-q)) - observedLength u (x-a) =
      observedLength u (d+q) := by
  rw [← difference]
  congr 1
  abel

/-- Total wait over any finite normal walk telescopes to the
endpoint displacement, including zero-wait steps. -/
theorem cycle_charge (a : ℕ → Addr n) (k : ℕ) :
    ∑ i ∈ Finset.range k, (a i - a (i+1)) = a 0 - a k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ,ih]; abel

/-- A shorter repeating block would translate the origins by its
integer charge vector. If the total is supported on a single axis,
every such block of equal charge must translate along that axis. -/
theorem single_axis (v : Addr n) (k : Fin n) (m b : ℤ) (pos : 0 < m)
    (e : ∀ j, m * v j = (Pi.single k b : Addr n) j) :
    v = Pi.single k (v k) ∧ m * v k = b := by
  constructor
  · funext j
    by_cases h : j = k
    · simp [h]
    · have z := e j
      simp [h,pos.ne'] at z
      simp [h,z]
  · simpa using e k

/-- A recurrence in the history labels may be slower than the
recurrence in the observed delays. -/
theorem residue_return {G : Type*} [AddCommGroup G] (π : Addr n →+ G)
    (a v : Addr n) (k : ℕ) :
    π (a - k • v) = π a ↔ k • π v = 0 := by
  rw [map_sub,map_nsmul,sub_eq_self]

end
end Foundations.Substitutions.Evolution.FrontColor
