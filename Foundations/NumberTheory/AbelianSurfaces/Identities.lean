/- Ravel Project, various models
References and scope in docs/AbelianSurfaces.md. -/
import Mathlib
import Foundations.NumberTheory.AbelianSurfaces.Local

/-! Algebraic local compatibility for rational surfaces. These results
do not assume a global automorphy theorem. -/
namespace Foundations.NumberTheory.AbelianSurfaces
namespace Euler

theorem product_eval (a b c d t : ℤ) :
    (product a b c d).eval t = (1+a*t+b*t^2)*(1+c*t+d*t^2) := by
  simp only [eval,product]
  ring

theorem split_eq (p a b : ℤ) : split p a b = good p (a+b) (a*b+2*p) := by
  simp only [split,product,good]
  congr 1 <;> ring

theorem split_sound (p : ℤ) (e : Euler) (a b : ℤ)
    (h : e.ellipticTraces p = some (a,b)) : split p a b = e := by
  unfold ellipticTraces at h
  dsimp only at h
  split at h
  · rename_i eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact eq
  · contradiction

theorem counts_inverse (p a b : ℤ) :
    let data := (good p a b).extensionCounts p
    fromCounts p data.1 data.2 = some (good p a b) := by
  simp only [extensionCounts,good,fromCounts]
  simp only [show p+1-(p+1 + -a) = a by ring,
      show a^2-(p^2+1-(p^2+1-((-a)^2-2*b)))=2*b by ring]
  simp

theorem from_split_counts (p a b : ℤ) :
    fromCounts p (p+1-a-b) (p^2+1-(a^2-2*p)-(b^2-2*p)) = some (split p a b) := by
  rw [split_eq]
  convert counts_inverse p (a+b) (a*b+2*p) using 2 <;> simp [extensionCounts,good] <;> ring

theorem inert_eval (p a t : ℤ) :
    (inert p a).eval t = 1-a*t^2+p^2*t^4 := by simp [eval,inert]; ring

theorem scale_eval (e : Euler) (u t : ℤ) :
    (e.scale u).eval t = e.eval (u*t) := by simp [eval,scale]; ring

theorem coefficient_zero (e : Euler) : e.coeff 0 = 1 := rfl

theorem coefficient_one (e : Euler) : e.coeff 1 = -e.c₁ := by simp [coeff,state]

theorem coefficient_two (e : Euler) : e.coeff 2 = e.c₁^2 - e.c₂ := by
  simp [coeff,state]
  ring

theorem recurrence (e : Euler) (n : ℕ) :
    e.coeff (n+4) + e.c₁*e.coeff (n+3) + e.c₂*e.coeff (n+2) +
      e.c₃*e.coeff (n+1) + e.c₄*e.coeff n = 0 := by
  simp only [coeff,state]
  ring

end Euler

theorem disjoint_product (F : LocalSystem) (l r : List (ℕ × ℕ)) :
    onFactors F (l ++ r) = (do
      let a ← onFactors F l
      let b ← onFactors F r
      pure (a*b)) := by
  induction l with
  | nil => simp [onFactors]
  | cons h l ih =>
    rcases h with ⟨p,k⟩
    simp only [List.cons_append,onFactors,ih]
    cases F p <;> cases onFactors F l <;> cases onFactors F r <;> simp [mul_assoc]

section
open Matrix
variable {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]

/-- Local reciprocal characteristic polynomial evaluated at t on the
Frobenius block for inertia invariants in the kernel of monodromy. -/
def localDet (F : Matrix m m K) (t : K) := (1 - t • F).det

theorem direct_sum (A : Matrix m m K) (B : Matrix n n K) (t : K) :
    localDet (fromBlocks A 0 0 B) t = localDet A t * localDet B t := by
  have eq : (1 : Matrix (m ⊕ n) (m ⊕ n) K) - t • fromBlocks A 0 0 B =
      fromBlocks (1-t • A) 0 0 (1-t • B) := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.one_apply]
  unfold localDet
  rw [eq,det_fromBlocks_zero₂₁]

/-- At an unramified inert prime, induction exchanges the two cosets. -/
theorem induction_inert (A : Matrix m m K) (t : K) :
    localDet (fromBlocks (0 : Matrix m m K) A 1 0) t = localDet A (t^2) := by
  have eq : (1 : Matrix (m ⊕ m) (m ⊕ m) K) - t • fromBlocks 0 A 1 0 =
      fromBlocks (1 : Matrix m m K) (-(t • A)) (-(t • (1 : Matrix m m K))) 1 := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.one_apply]
  unfold localDet
  rw [eq,det_fromBlocks_one₁₁]
  simp [smul_smul,pow_two]
end

section
open Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The affine character sum of y² = f(x). -/
noncomputable def traceSum (f : F → F) : ℤ := ∑ x, quadraticChar F (f x)

/-- For y² = f(x²) this identifies the two elliptic character sums
over every finite extension of odd characteristic. -/
theorem even_cover (odd : ringChar F ≠ 2) (f : F → F) :
    traceSum (fun x => f (x^2)) = traceSum f + traceSum (fun x => x*f x) := by
  classical
  unfold traceSum
  rw [← Finset.sum_fiberwise' Finset.univ (fun x : F => x^2)
    (fun t => quadraticChar F (f t)),← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h : ((Finset.univ.filter fun x : F => x^2=t).card : ℤ) = quadraticChar F t + 1 := by
    simpa [Set.toFinset_ofPred] using quadraticChar_card_sqrts odd t
  rw [Finset.sum_const,nsmul_eq_mul,h,map_mul]
  ring

omit [Fintype F] [DecidableEq F] in
/-- Explicit second elliptic quotient, for t ≠ 0 and c ≠ 0. -/
theorem second_quotient (a b c t z : F) (ht : t ≠ 0)
    (h : z^2=t*(t^3+a*t^2+b*t+c)) :
    (c*z/t^2)^2=(c/t)^3+b*(c/t)^2+a*c*(c/t)+c^2 := by
  field_simp
  linear_combination c^2 * h
end
end Foundations.NumberTheory.AbelianSurfaces
