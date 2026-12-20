/- Ravel Project, various models
References and scope in docs/AbelianSurfaces.md. -/
import Foundations.NumberTheory.AbelianSurfaces.Identities

/-! Reverse algebra on modular sources. The two input differentials
are represented by f and g, D denotes q d/dq. The coefficient equations
are homogeneous identities before division by f. -/
namespace Foundations.NumberTheory.AbelianSurfaces
open Matrix
section
variable {K : Type*} [Field K]

def sextic (p : Fin 7 → K) (x : K) :=
  p 0 + p 1*x + p 2*x^2 + p 3*x^3 + p 4*x^4 + p 5*x^5 + p 6*x^6

def binarySix (p : Fin 7 → K) (f g : K) :=
  p 0*f^6 + p 1*g*f^5 + p 2*g^2*f^4 + p 3*g^3*f^3 +
    p 4*g^4*f^2 + p 5*g^5*f + p 6*g^6

def bracket (f g df dg : K) := f*dg - g*df

theorem recover_equation (p : Fin 7 → K) (f g df dg : K) (hf : f ≠ 0) :
    (bracket f g df dg / f^3)^2 = sextic p (g/f) ↔
    (bracket f g df dg)^2 = binarySix p f g := by
  unfold sextic binarySix
  field_simp

theorem recover_differentials (f g df dg : K) (hf : f ≠ 0)
    (nonconstant : bracket f g df dg ≠ 0) :
    let x := g/f
    let dx := bracket f g df dg / f^2
    let y := bracket f g df dg / f^3
    dx / y = f ∧ x * (dx / y) = g := by
  dsimp only
  constructor <;> field_simp

theorem integral_model (p : Fin 7 → K) (x y d : K) (hd : d ≠ 0) :
    (d*y)^2 = sextic (fun i => d^2 * p i) x ↔ y^2 = sextic p x := by
  have eq : sextic (fun i => d^2*p i) x = d^2*sextic p x := by unfold sextic; ring
  rw [eq,mul_pow,mul_right_inj' (pow_ne_zero 2 hd)]

/-- Multiplication by a+bθ in the basis 1,θ with θ²+sθ+t=0. -/
def quadMul (s t a b : K) : Matrix (Fin 2) (Fin 2) K :=
  !![a,-b*t;b,a-b*s]

theorem quadratic_factor (s t a b q X : K) :
    ((1+q*X^2) • (1 : Matrix (Fin 2) (Fin 2) K) - X • quadMul s t a b).det =
      1 - (2*a-b*s)*X + (a^2-a*b*s+b^2*t+2*q)*X^2 -
       q*(2*a-b*s)*X^3 + q^2*X^4 := by
  simp [Matrix.det_fin_two,quadMul]
  ring
end

/-- If a local polynomial fails this square test it cannot be the
product of two rational elliptic good factors at p. -/
theorem rational_split_square (p a b : ℤ) :
    let e := Euler.split p a b
    e.c₁^2 - 4*(e.c₂-2*p) = (a-b)^2 := by
  simp only [Euler.split_eq,Euler.good]
  ring

end Foundations.NumberTheory.AbelianSurfaces
