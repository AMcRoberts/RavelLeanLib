import Mathlib

/-! Unit-cube lift. In a normal three-cube, bit j records that
corner j has fired. Wedges are the edges crossing the cut. -/
namespace Foundations.Substitutions.Evolution.MemoryCurvature
def cell (c j : ℕ) : ℤ := (c / 2^j % 2 : ℕ)
def pairs : List (ℕ × ℕ) :=
  [(0,1),(0,2),(0,4),(1,3),(1,5),(2,3),(2,6),(4,5),(4,6),(3,7),(5,7),(6,7)]
def legal (c : ℕ) : Bool :=
  pairs.all fun e => decide (cell c e.2 ≤ cell c e.1)
def wedges (c : ℕ) : ℤ :=
  (pairs.map fun e => |cell c e.1 - cell c e.2|).sum
def deficit (c : ℕ) : ℤ :=
  if wedges c = 0 then 0 else 4 - wedges c

def contrast {R : Type*} [AddCommGroup R] (u : ℕ → R) :=
  u 0 - u 1 - u 2 - u 4 + u 3 + u 5 + u 6 - u 7

theorem cube_law : ∀ c : Fin 256, legal c.val = true →
    deficit c.val = contrast (cell c.val) := by
  decide +kernel

theorem difference (a b : Fin 256) (ha : legal a.val) (hb : legal b.val) :
    deficit b.val - deficit a.val =
      contrast (fun i => cell b.val i - cell a.val i) := by
  rw [cube_law _ hb,cube_law _ ha]
  unfold contrast
  ring

/-- Integrated durations. A completed indicator of date d has integral
H-d between 0 and a common horizon H beyond completion. -/
theorem accumulated (H : ℝ) (a b : ℕ → ℝ) :
    contrast (fun i => H - b i) - contrast (fun i => H - a i) =
      contrast (fun i => a i - b i) := by
  unfold contrast
  ring

/-- The geometric source cancels on a uniform change of date. -/
theorem uniform (c : ℝ) : contrast (fun _ => c) = 0 := by
  unfold contrast
  ring

/-- A difference of four link waits predicts integrated curvature. -/
theorem four_links (d : ℕ → ℝ) :
    contrast d = ((d 0 - d 1) - (d 2 - d 3)) -
                 ((d 4 - d 5) - (d 6 - d 7)) := by
  unfold contrast
  ring

end Foundations.Substitutions.Evolution.MemoryCurvature
