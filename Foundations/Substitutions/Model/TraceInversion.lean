import Foundations.Substitutions.Model.TraceLens

namespace Foundations.Substitutions.Model.TraceInversion
noncomputable section

def travel (T a b : ℝ) := T * (1+(a+b)/2)
def window (T a b c : ℝ) := (travel T a b + travel T b c)/(2*T) - 1

theorem window_law (T a b c : ℝ) (ht : 0 < T) :
    window T a b c = (a+2*b+c)/4 := by
  unfold window travel
  field_simp
  ring

theorem path_difference (A B a b c d : ℝ) :
    travel A a b + travel B b d - (travel B a c + travel A c d) =
      ((A-B)*(a-d)+(A+B)*(b-c))/2 := by
  unfold travel
  ring

abbrev Field := ℤ → ℤ → ℝ

def screen (h v μ : ℝ) (f : Field) (x y : ℤ) :=
  h * (2*f x y - f (x-1) y - f (x+1) y) +
  v * (2*f x y - f x (y-1) - f x (y+1)) + μ*f x y

def measured (T : ℝ) (f : Field) (x y : ℤ) :=
  window T (f x (y-1)) (f x y) (f x (y+1))

/-- An interior stencil only uses the equation at three neighboring
sites. The measurement can be inverted without knowing the field. -/
theorem recover (T h v μ : ℝ) (ht : 0 < T) (φ ρ : Field) (x y : ℤ)
    (a : screen h v μ φ x (y-1) = ρ x (y-1))
    (b : screen h v μ φ x y = ρ x y)
    (c : screen h v μ φ x (y+1) = ρ x (y+1)) :
    screen h v μ (measured T φ) x y = (ρ x (y-1) + 2*ρ x y + ρ x (y+1))/4 := by
  rw [← a,← b,← c]
  simp only [screen,measured,window_law T _ _ _ ht]
  ring

theorem screening_from_empty (h v μ : ℝ) (r : Field) (x y : ℤ)
    (nz : r x y ≠ 0) (e : screen h v μ r x y = 0) :
    -(screen h v 0 r x y) / r x y = μ := by
  rw [div_eq_iff nz]
  unfold screen at *
  linarith

end
end Foundations.Substitutions.Model.TraceInversion
