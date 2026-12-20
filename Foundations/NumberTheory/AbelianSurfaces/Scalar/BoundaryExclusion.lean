/- Ravel Project, various models
Boundary exclusion on a joint finite quotient. A generator of a
cyclic subgroup suffices. The four distinct target roots prevent a
nondual pair at the generator from becoming dual after powering. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BoundaryCommutator
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PowerSamples

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Boundary
open Matrix Polynomial Betti TraceComparison
variable {K G S : Type} [Field K] [Group G]
    {q N : ℕ}

theorem distinct (z : Kˣ) (ord : orderOf z = q) (large : 3 < q) [Fact q.Prime] :
    Function.Injective (roots z) := by
  have e1 : z ≠ 1 := (orderOf_eq_prime_iff.mp ord).2
  have e2 : z^2 ≠ 1 := pow_ne_one_of_lt_orderOf (by decide) (by rw [ord]; omega)
  have e3 : z^3 ≠ 1 := pow_ne_one_of_lt_orderOf (by decide) (by rw [ord]; omega)
  have e4 : z^4 ≠ 1 := pow_ne_one_of_lt_orderOf (by decide) (by
    rw [ord]
    have h := (Fact.out : q.Prime).odd_of_ne_two (by omega)
    obtain ⟨k,hk⟩ := h
    omega)
  have ab : z ≠ z^2 := fun e => e1 (mul_left_cancel (a := z) (by
    calc
      z*z = z := (sq z).symm.trans e.symm
      _ = z*1 := (mul_one _).symm))
  have ac : z ≠ z⁻¹ := fun e => e2 (by rw [sq]; exact (congrArg (z*·) e).trans (mul_inv_cancel _))
  have ad : z ≠ (z^2)⁻¹ := fun e => e3 (by rw [pow_succ]; exact (congrArg (z^2*·) e).trans (mul_inv_cancel _))
  have bc : z^2 ≠ z⁻¹ := fun e => e3 (by rw [pow_succ,e,inv_mul_cancel])
  have bd : z^2 ≠ (z^2)⁻¹ := fun e => e4 (by
    rw [show 4 = 2*2 by rfl,pow_mul,sq (z^2)]
    exact (congrArg (z^2*·) e).trans (mul_inv_cancel _))
  intro i j
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
    simp [roots,ab,ab.symm,ac,ac.symm,ad,ad.symm,bc,bc.symm,bd,bd.symm]

theorem diagonal_of_power (M : Four K) (m : ℕ) (z : Kˣ)
    (inj : Function.Injective (roots z)) (e : M^m = torus z) :
    M = diagonal (fun i => M i i) := by
  have h := (Commute.self_pow M m).eq
  rw [e] at h
  ext i j
  by_cases eq : i = j
  · simp [eq]
  have f := congrArg (fun A : Four K => A i j) h
  simp only [torus,mul_diagonal,diagonal_mul] at f
  rw [diagonal_apply_ne _ eq]
  by_contra nz
  rw [mul_comm _ (M i j)] at f
  exact eq (inj (Units.ext (mul_left_cancel₀ nz f.symm)))

theorem powered_root (M : Four K) (m : ℕ) (z : Kˣ)
    (inj : Function.Injective (roots z)) (e : M^m = torus z)
    (x : Kˣ) (hx : M.charpoly.eval x.val = 0) :
    ∃ i, M i i = x.val ∧ x^m = roots z i := by
  have d := diagonal_of_power M m z inj e
  rw [d,charpoly_diagonal,eval_prod] at hx
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hx
  have hi' : M i i = x.val := by simpa [sub_eq_zero,eq_comm] using hi
  rw [d,diagonal_pow] at e
  refine ⟨i,hi',Units.ext ?_⟩
  have h := congrArg (fun A : Four K => A i i) e
  simpa [torus,hi'] using h

def LeviReading (P : K[X]) (μ χ : Kˣ) (N : ℕ) : Prop :=
  (∃ x : Kˣ, P.eval x.val = 0 ∧ (x^2 / μ)^N = χ) ∨
  (∃ x y : Kˣ, P.eval x.val = 0 ∧ P.eval y.val = 0 ∧
    P.eval (μ / x).val = 0 ∧ y ≠ μ / x ∧ (x*y / μ)^N = χ)

theorem exclude_power [Fact q.Prime] (M : Four K) (m : ℕ) (z : Kˣ)
    (ord : orderOf z = q) (large : 3 < q) (nd : ¬ q ∣ N)
    (e : M^m = torus z) (μ χ : Kˣ) (hm : μ^m = 1) (hc : χ^m = 1) :
    ¬ LeviReading M.charpoly μ χ N := by
  have inj := distinct z ord large
  obtain ⟨one,two⟩ := no_levi z ord large nd
  rintro (⟨x,hx,line⟩|⟨x,y,hx,hy,ht,ne,plane⟩)
  · obtain ⟨i,_,ei⟩ := powered_root M m z inj e x hx
    rw [← line,pow_right_comm,div_pow,hm,div_one,pow_right_comm x,ei] at hc
    exact one i hc
  · obtain ⟨i,_,ei⟩ := powered_root M m z inj e x hx
    obtain ⟨j,hj,ej⟩ := powered_root M m z inj e y hy
    obtain ⟨l,hl,el⟩ := powered_root M m z inj e (μ/x) ht
    rw [div_pow,hm,one_div,ei] at el
    have nondual : roots z j ≠ (roots z i)⁻¹ := by
      intro eq
      have jl := inj (eq.trans el)
      subst l
      exact ne (Units.ext (hj.symm.trans hl))
    rw [← plane,pow_right_comm,div_pow,hm,div_one,mul_pow,ei,ej] at hc
    exact two i j nondual hc

theorem exclude_sample [Fact q.Prime] (ρ : G →* Four K) (μ χ : G →* Kˣ)
    (f : S → G) (w : Witness S G) (z : Kˣ) (ord : orderOf z = q)
    (large : 3 < q) (nd : ¬ q ∣ N) (e : ρ (evaluate f w) = torus z)
    (hm : μ (evaluate f w) = 1) (hc : χ (evaluate f w) = 1) :
    ¬ LeviReading (ρ (f w.1)).charpoly (μ (f w.1)) (χ (f w.1)) N := by
  rcases w with ⟨s,m,u⟩
  let a := u * f s * u⁻¹
  have eq : evaluate f (s,m,u) = a^m := by
    simp only [a,evaluate,conj_pow]
  rw [eq,map_pow] at e
  simp only [evaluate,map_mul,map_pow,map_inv,mul_comm (μ u),mul_comm (χ u),
    mul_assoc,inv_mul_cancel,mul_one] at hm hc
  have ch : (ρ a).charpoly = (ρ (f s)).charpoly := by
    unfold a
    rw [map_mul,map_mul,charpoly_mul_comm,← Matrix.mul_assoc,← map_mul ρ u⁻¹ u,
      inv_mul_cancel,map_one,one_mul]
  have bad := exclude_power (ρ a) m z ord large nd e (μ (f s)) (χ (f s)) hm hc
  rw [ch] at bad
  exact bad


/-- It is sufficient for the finite sample table to cover by conjugates
of powers. No full conjugacy-class distribution assumption occurs. -/
theorem table_exclusion [Fact q.Prime] [Fintype G] [DecidableEq G]
    (ρ : G →* Four K) (μ χ : G →* Kˣ)
    (image : ∀ M ∈ symplecticGroup (Fin 2) K, ∃ a, ρ a = M)
    (z : Kˣ) (ord : orderOf z = q) (large : 3 < q) (nd : ¬ q ∣ N)
    (f : S → G) (ws : List (Witness S G)) (cover : (table f ws id).isSome = true) :
    ∃ w ∈ ws, ¬ LeviReading (ρ (f w.1)).charpoly (μ (f w.1)) (χ (f w.1)) N := by
  obtain ⟨g,e,ab,_⟩ := joint_witness ρ image z ord large nd
  obtain ⟨w,hw,hit⟩ := (table_complete _ _ _).mp cover g
  change evaluate f w = g at hit
  exact ⟨w,hw,exclude_sample ρ μ χ f w z ord large nd (by rw [hit]; exact e)
    (by rw [hit]; exact ab μ) (by rw [hit]; exact ab χ)⟩

/-- Boundary vanishing for any restriction whose nonzero values
yield the indicated Levi equations in the same joint quotient. -/
theorem boundary_zero {V : Type} [Zero V] [Fact q.Prime] [Fintype G] [DecidableEq G]
    (ρ : G →* Four K) (μ χ : G →* Kˣ)
    (image : ∀ M ∈ symplecticGroup (Fin 2) K, ∃ a, ρ a = M)
    (z : Kˣ) (ord : orderOf z = q) (large : 3 < q) (nd : ¬ q ∣ N)
    (f : S → G) (ws : List (Witness S G)) (cover : (table f ws id).isSome = true)
    (v : V) (levi : v ≠ 0 → ∀ w ∈ ws,
      LeviReading (ρ (f w.1)).charpoly (μ (f w.1)) (χ (f w.1)) N) : v = 0 := by
  obtain ⟨w,hw,fail⟩ := table_exclusion ρ μ χ image z ord large nd f ws cover
  exact not_ne_iff.mp fun hv => fail (levi hv w hw)
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Boundary
