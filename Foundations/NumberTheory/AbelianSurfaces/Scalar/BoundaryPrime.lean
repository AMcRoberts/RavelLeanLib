/- Ravel Project, various models
Modularity of abelian surfaces over Q, prop:classical-section-spin.
Executable auxiliary-prime and root selection. The search for a place
of a specified Galois conjugacy class is a separate assertion. -/
import Mathlib
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Boundary

def auxiliaryOrder (N : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (max 4 (N+1)))

theorem order_spec (N : ℕ) :
    (auxiliaryOrder N).Prime ∧ 3 < auxiliaryOrder N ∧ N < auxiliaryOrder N := by
  have h : max 4 (N+1) ≤ auxiliaryOrder N ∧ (auxiliaryOrder N).Prime :=
    Nat.find_spec (Nat.exists_infinite_primes (max 4 (N+1)))
  exact ⟨h.2,by omega,by omega⟩

theorem eligible (N bound : ℕ) :
    ∃ l > bound, l.Prime ∧ l ≡ 1 [MOD auxiliaryOrder N] :=
  Nat.forall_exists_prime_gt_and_modEq bound (order_spec N).1.ne_zero (Nat.coprime_one_left _)

def auxiliaryPrime (N bound : ℕ) : ℕ := Nat.find (eligible N bound)

theorem prime_spec (N bound : ℕ) :
    bound < auxiliaryPrime N bound ∧ (auxiliaryPrime N bound).Prime ∧
      auxiliaryOrder N ∣ auxiliaryPrime N bound - 1 := by
  have h := Nat.find_spec (eligible N bound)
  exact ⟨h.1,h.2.1,(Nat.modEq_iff_dvd' h.2.1.one_le).mp h.2.2.symm⟩

theorem has_root (l q : ℕ) [Fact l.Prime] [Fact q.Prime] (div : q ∣ l-1) :
    ∃ a : ℕ, (a : ZMod l)^q = 1 ∧ (a : ZMod l) ≠ 1 := by
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card (G := (ZMod l)ˣ) q
    (by rw [ZMod.card_units]; exact div)
  obtain ⟨e,ne⟩ := orderOf_eq_prime_iff.mp hu
  refine ⟨u.val.val,?_⟩
  rw [ZMod.natCast_zmod_val]
  exact ⟨by simpa using congrArg Units.val e, fun h => ne (Units.ext h)⟩

def root (l q : ℕ) [Fact l.Prime] [Fact q.Prime] (div : q ∣ l-1) : ZMod l :=
  (Nat.find (has_root l q div) : ZMod l)

theorem root_order (l q : ℕ) [Fact l.Prime] [Fact q.Prime] (div : q ∣ l-1) :
    orderOf (root l q div) = q :=
  orderOf_eq_prime_iff.mpr (Nat.find_spec (has_root l q div))

def select (N bound : ℕ) : ℕ × ℕ × ℕ :=
  letI : Fact (auxiliaryPrime N bound).Prime := ⟨(prime_spec N bound).2.1⟩
  letI : Fact (auxiliaryOrder N).Prime := ⟨(order_spec N).1⟩
  (auxiliaryOrder N,auxiliaryPrime N bound,
    (root _ _ (prime_spec N bound).2.2).val)

theorem select_spec (N bound : ℕ) (positive : 0 < N) :
    let (q,l,z) := select N bound
    q.Prime ∧ 3 < q ∧ ¬ q ∣ N ∧ bound < l ∧ l.Prime ∧ q ∣ l - 1 ∧
      orderOf (z : ZMod l) = q := by
  let : Fact (auxiliaryPrime N bound).Prime := ⟨(prime_spec N bound).2.1⟩
  let : Fact (auxiliaryOrder N).Prime := ⟨(order_spec N).1⟩
  obtain ⟨p,h,gt⟩ := order_spec N
  obtain ⟨lt,prime,dvd⟩ := prime_spec N bound
  refine ⟨p,h,fun d => (Nat.not_le.mpr gt) (Nat.le_of_dvd positive d),lt,prime,dvd,?_⟩
  simp only [ZMod.natCast_zmod_val,root_order]

section
variable {D : Type} [CommGroup D] {q N : ℕ} [Fact q.Prime]

theorem reject (x : D) (pow : x^q = 1) (ne : x ≠ 1) (nd : ¬ q ∣ N) : x^N ≠ 1 := by
  intro e
  exact nd ((orderOf_eq_prime pow ne) ▸ orderOf_dvd_of_pow_eq_one e)

theorem line (x : D) (pow : x^q = 1) (ne : x ≠ 1) (large : 3 < q) (nd : ¬ q ∣ N) :
    (x^2)^N ≠ 1 := by
  apply reject _ _ _ nd
  · rw [pow_right_comm,pow,one_pow]
  · exact pow_ne_one_of_lt_orderOf (by decide) (by rw [orderOf_eq_prime pow ne]; omega)

theorem plane (x y : D) (hx : x^q = 1) (hy : y^q = 1) (nondual : y ≠ x⁻¹)
    (nd : ¬ q ∣ N) : (x*y)^N ≠ 1 := by
  apply reject _ _ _ nd
  · rw [mul_pow,hx,hy,one_mul]
  · exact fun h => nondual (eq_inv_of_mul_eq_one_left ((mul_comm y x).trans h))

theorem twist_line (u x μ : D) : (u*x)^2/(u^2*μ) = x^2/μ := by
  rw [mul_pow,mul_div_mul_left_eq_div]

theorem twist_plane (u x y μ : D) : (u*x)*(u*y)/(u^2*μ) = x*y/μ := by
  rw [mul_mul_mul_comm,← sq,mul_div_mul_left_eq_div]

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Boundary
