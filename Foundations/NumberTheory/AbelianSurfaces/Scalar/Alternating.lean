/- Ravel Project, various models
See docs/ScalarReturn.md. Full alternating row before restriction to
the primitive exterior square, in paired eigenbasis coordinates. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FiveDirections

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar
open Matrix
noncomputable section
variable {K : Type} [Field K]

/-- Dual coordinates ordered by 01, 23, 02, 03, 12, 13. -/
def wedgeRow (f g : Fin 4 → K) : Fin 6 → K :=
  ![minor f g 0 1,minor f g 2 3,minor f g 0 2,minor f g 0 3,minor f g 1 2,minor f g 1 3]

def restrictRow (m : Fin 6 → K) : Fin 5 → K :=
  ![m 0 - m 1,m 2,m 3,m 4,m 5]

def pairedRoots (a b c d : K) : Fin 6 → K :=
  ![a*b,c*d,a*c,a*d,b*c,b*d]

def pfaffian (m : Fin 6 → K) := m 0*m 1 - m 2*m 5 + m 3*m 4

theorem plucker (f g : Fin 4 → K) : pfaffian (wedgeRow f g) = 0 := by
  simp [pfaffian,wedgeRow,minor]
  ring

theorem restrict_eval (m : Fin 6 → K) (x y z : K) :
    let u : Fin 4 → K := ![1,x,0,y]
    let v : Fin 4 → K := ![0,y,1,z]
    m ⬝ᵥ wedgeRow u v = restrictRow m ⬝ᵥ graph x y z := by
  simp [dotProduct,Fin.sum_univ_succ,wedgeRow,minor,restrictRow,graph]
  ring

theorem restrict_eigen (a b c d : K) (pair : a*b=c*d)
    (m : Fin 6 → K) (e : K) (law : ∀ i, m i * pairedRoots a b c d i = e*m i) :
    ∀ i, restrictRow m i * roots a b c d i = e * restrictRow m i := by
  have s := law 0
  have t := law 1
  simp [pairedRoots,← pair] at s t
  intro i
  fin_cases i
  · simp [restrictRow,roots,sub_mul,mul_sub,s,t]
  · exact law 2
  · exact law 3
  · exact law 4
  · exact law 5

/-- Before using any primitivity assumption, the only possible row is
a multiple of the symplectic pairing. -/
theorem pairing_only {a b c d x y z : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (pair : a*b=c*d)
    (distinct : Function.Injective (![a^2,b^2,c^2,d^2] : Fin 4 → K))
    (good : x*y*z*(x*z-y^2) ≠ 0)
    (m : Fin 6 → K) (e : K) (law : ∀ i, m i * pairedRoots a b c d i = e*m i)
    (filtered : m ⬝ᵥ wedgeRow ![1,x,0,y] ![0,y,1,z] = 0) :
    m = ![m 0,m 0,0,0,0,0] := by
  have cyc := graph_cyclic (roots_injective ha hb hc hd pair distinct) good
  have kill := eigenrow_zero cyc (restrictRow m) e (restrict_eigen a b c d pair m e law)
    ((restrict_eval m x y z).symm.trans filtered)
  have eq : m 0 - m 1 = 0 := congrFun kill 0
  funext i
  fin_cases i
  · rfl
  · exact (sub_eq_zero.mp eq).symm
  · exact congrFun kill 1
  · exact congrFun kill 2
  · exact congrFun kill 3
  · exact congrFun kill 4

theorem pairing_elimination [CharZero K] (m : Fin 6 → K)
    (pair : m = ![m 0,m 0,0,0,0,0]) (test : m 0+m 1 = 0 ∨ pfaffian m = 0) : m = 0 := by
  have zero : m 0 = 0 := by
    rcases test with h|h
    · have e : m 1 = m 0 := congrFun pair 1
      rw [e,← two_mul] at h
      exact (mul_eq_zero.mp h).resolve_left two_ne_zero
    · rw [pair] at h
      simpa [pfaffian] using h
  rw [pair,zero]
  funext i
  fin_cases i <;> rfl

/-- Primitive rows and decomposable rows both give exclusion. The
decomposable case does not require a separate inverse-pairing test. -/
theorem alternating_exclusion [CharZero K] {a b c d x y z : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (pair : a*b=c*d)
    (distinct : Function.Injective (![a^2,b^2,c^2,d^2] : Fin 4 → K))
    (good : x*y*z*(x*z-y^2) ≠ 0)
    (m : Fin 6 → K) (e : K) (law : ∀ i, m i * pairedRoots a b c d i = e*m i)
    (filtered : m ⬝ᵥ wedgeRow ![1,x,0,y] ![0,y,1,z] = 0)
    (test : m 0+m 1 = 0 ∨ ∃ f g, m = wedgeRow f g) : m = 0 := by
  apply pairing_elimination m (pairing_only ha hb hc hd pair distinct good m e law filtered)
  rcases test with h|⟨f,g,rfl⟩
  · exact .inl h
  · exact .inr (plucker f g)

theorem exterior_eval (f g u v : Fin 4 → K) :
    wedgeRow f g ⬝ᵥ wedgeRow u v =
      (f ⬝ᵥ u)*(g ⬝ᵥ v) - (f ⬝ᵥ v)*(g ⬝ᵥ u) := by
  simp [dotProduct,Fin.sum_univ_succ,wedgeRow,minor]
  ring

theorem exterior_eigen (a b c d : K) (f g : Fin 4 → K) (p q r s : K)
    (first : ∀ i, f i * ![a,b,c,d] i = p*f i + q*g i)
    (second : ∀ i, g i * ![a,b,c,d] i = r*f i + s*g i) :
    ∀ i, wedgeRow f g i * pairedRoots a b c d i = (p*s-q*r)*wedgeRow f g i := by
  let w : Fin 4 → K := ![a,b,c,d]
  have h (i j : Fin 4) :
      minor f g i j * (w i*w j) = (p*s-q*r)*minor f g i j := by
    calc
      _ = (f i*w i)*(g j*w j) - (f j*w j)*(g i*w i) := by unfold minor; ring
      _ = _ := by
        unfold w
        rw [first,first,second,second]
        unfold minor
        ring
  intro i
  fin_cases i
  · exact h 0 1
  · exact h 2 3
  · exact h 0 2
  · exact h 0 3
  · exact h 1 2
  · exact h 1 3

/-- An equivariant two-dimensional quotient cannot lower the high
plane to rank at most one. The two output rows need not separately
be eigenrows, even in the presence of a Jordan block. -/
theorem high_plane_rank [CharZero K] {a b c d x y z : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (pair : a*b=c*d)
    (distinct : Function.Injective (![a^2,b^2,c^2,d^2] : Fin 4 → K))
    (good : x*y*z*(x*z-y^2) ≠ 0)
    (f g : Fin 4 → K) (p q r s : K)
    (first : ∀ i, f i * ![a,b,c,d] i = p*f i + q*g i)
    (second : ∀ i, g i * ![a,b,c,d] i = r*f i + s*g i)
    (onto : ∀ u v : K, ∃ w, f ⬝ᵥ w = u ∧ g ⬝ᵥ w = v) :
    let u : Fin 4 → K := ![1,x,0,y]
    let v : Fin 4 → K := ![0,y,1,z]
    (f ⬝ᵥ u)*(g ⬝ᵥ v) - (f ⬝ᵥ v)*(g ⬝ᵥ u) ≠ 0 := by
  intro u v low
  have zero := alternating_exclusion ha hb hc hd pair distinct good (wedgeRow f g)
    (p*s-q*r) (exterior_eigen a b c d f g p q r s first second)
    ((exterior_eval f g u v).trans low) (.inr ⟨f,g,rfl⟩)
  obtain ⟨u',hu,gu⟩ := onto 1 0
  obtain ⟨v',hv,gv⟩ := onto 0 1
  have e := exterior_eval f g u' v'
  rw [zero,zero_dotProduct,hu,gv,hv,gu] at e
  simp at e

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar
