/- Ravel Project, various models
See docs/AbelianSurfaces.md. Primitive exterior-square calculation in
lem:asmp-five-directions and the last step of dgs:exclude. -/
import Mathlib

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar
open Matrix
noncomputable section
variable {K : Type*} [Field K]

/-- Paired eigenbasis e₁,f₁,e₂,f₂. The internal wedge coordinates
are opposite in the primitive subspace, so retain just one. -/
def roots (a b c d : K) : Fin 5 → K := ![a*b,a*c,a*d,b*c,b*d]

theorem complementary {a b c d : K} (hc : c ≠ 0) (pair : a*b = c*d)
    (diff : a^2 ≠ d^2) : a*c ≠ b*d := by
  intro eq
  apply diff
  apply mul_left_cancel₀ hc
  linear_combination a*eq + d*pair

theorem roots_injective {a b c d : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (pair : a*b=c*d)
    (distinct : Function.Injective (![a^2,b^2,c^2,d^2] : Fin 4 → K)) :
    Function.Injective (roots a b c d) := by
  have ab : a^2 ≠ b^2 := fun h => (by decide : (0:Fin 4) ≠ 1) (distinct (a₁:=0) (a₂:=1) h)
  have ac : a^2 ≠ c^2 := fun h => (by decide : (0:Fin 4) ≠ 2) (distinct (a₁:=0) (a₂:=2) h)
  have ad : a^2 ≠ d^2 := fun h => (by decide : (0:Fin 4) ≠ 3) (distinct (a₁:=0) (a₂:=3) h)
  have bc : b^2 ≠ c^2 := fun h => (by decide : (1:Fin 4) ≠ 2) (distinct (a₁:=1) (a₂:=2) h)
  have bd : b^2 ≠ d^2 := fun h => (by decide : (1:Fin 4) ≠ 3) (distinct (a₁:=1) (a₂:=3) h)
  have cd : c^2 ≠ d^2 := fun h => (by decide : (2:Fin 4) ≠ 3) (distinct (a₁:=2) (a₂:=3) h)
  have f : a*c ≠ b*d := complementary hc pair ad
  have g : a*d ≠ b*c := complementary hd (pair.trans (mul_comm c d)) ac
  have h : a*b ≠ a*c := fun e => bc (congrArg (·^2) (mul_left_cancel₀ ha e))
  have j : a*b ≠ a*d := fun e => bd (congrArg (·^2) (mul_left_cancel₀ ha e))
  have k : a*b ≠ b*c := fun e => ac (congrArg (·^2) (mul_left_cancel₀ hb ((mul_comm b a).trans e)))
  have l : a*b ≠ b*d := fun e => ad (congrArg (·^2) (mul_left_cancel₀ hb ((mul_comm b a).trans e)))
  have m : a*c ≠ a*d := fun e => cd (congrArg (·^2) (mul_left_cancel₀ ha e))
  have n : a*c ≠ b*c := fun e => ab (congrArg (·^2) (mul_right_cancel₀ hc e))
  have p : a*d ≠ b*d := fun e => ab (congrArg (·^2) (mul_right_cancel₀ hd e))
  have q : b*c ≠ b*d := fun e => cd (congrArg (·^2) (mul_left_cancel₀ hb e))
  intro i t eq
  fin_cases i <;> fin_cases t
  · rfl
  · exact absurd eq h
  · exact absurd eq j
  · exact absurd eq k
  · exact absurd eq l
  · exact absurd eq.symm h
  · rfl
  · exact absurd eq m
  · exact absurd eq n
  · exact absurd eq f
  · exact absurd eq.symm j
  · exact absurd eq.symm m
  · rfl
  · exact absurd eq g
  · exact absurd eq p
  · exact absurd eq.symm k
  · exact absurd eq.symm n
  · exact absurd eq.symm g
  · rfl
  · exact absurd eq q
  · exact absurd eq.symm l
  · exact absurd eq.symm f
  · exact absurd eq.symm p
  · exact absurd eq.symm q
  · rfl

def minor (u v : Fin 4 → K) (i j : Fin 4) := u i * v j - u j * v i

def primitive (u v : Fin 4 → K) : Fin 5 → K :=
  ![minor u v 0 1, minor u v 0 2, minor u v 0 3, minor u v 1 2, minor u v 1 3]

def graph (x y z : K) : Fin 5 → K := ![y,1,z,x,x*z-y^2]

theorem lagrangian_graph (x y z : K) :
    let u : Fin 4 → K := ![1,x,0,y]
    let v : Fin 4 → K := ![0,y,1,z]
    minor u v 0 1 + minor u v 2 3 = 0 ∧ primitive u v = graph x y z := by
  dsimp only
  constructor
  · simp [minor]
  · funext i
    fin_cases i <;> simp [primitive,minor,graph,pow_two]

def orbit {m : ℕ} (r v : Fin m → K) := diagonal v * vandermonde r

theorem orbit_iff {m : ℕ} {r v : Fin m → K} :
    (orbit r v).det ≠ 0 ↔ (∀ i, v i ≠ 0) ∧ Function.Injective r := by
  rw [orbit,det_mul,det_diagonal,mul_ne_zero_iff,Finset.prod_ne_zero_iff,
    det_vandermonde_ne_zero_iff]
  simp

/-- A filtered row to the shifted line kills the high wedge. Iterated
return then kills the remaining four columns, without choosing a
middle ordering. -/
theorem eigenrow_zero {m : ℕ} {r v : Fin m → K} (cyclic : (orbit r v).det ≠ 0)
    (row : Fin m → K) (eigenvalue : K) (eigen : ∀ i, row i * r i = eigenvalue * row i)
    (low : row ⬝ᵥ v = 0) : row = 0 := by
  have killed (k : ℕ) : ∑ i, row i * (v i * r i ^ k) = 0 := by
    induction k with
    | zero => simpa [dotProduct] using low
    | succ k ih =>
      calc
        _ = eigenvalue * (∑ i, row i * (v i * r i ^ k)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [pow_succ]
          linear_combination (v i * r i^k) * eigen i
        _ = 0 := by rw [ih,mul_zero]
  by_contra ne
  apply cyclic
  apply Matrix.exists_vecMul_eq_zero_iff.mp
  refine ⟨row,ne,?_⟩
  funext i
  simpa [vecMul,dotProduct,orbit,Matrix.diagonal_mul,vandermonde_apply] using killed i.val

theorem graph_cyclic {r : Fin 5 → K} (simple : Function.Injective r)
    {x y z : K} (good : x*y*z*(x*z-y^2) ≠ 0) : (orbit r (graph x y z)).det ≠ 0 := by
  refine orbit_iff.mpr ⟨?_,simple⟩
  simp only [mul_ne_zero_iff] at good
  intro i
  fin_cases i <;> simp [graph,good.1.1.1,good.1.1.2,good.1.2,good.2]

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar
