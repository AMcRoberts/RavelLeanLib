/- Ravel Project, various models
An explicit commutator for the two Levi exclusions in
prop:classical-section-spin. Only lifts of two symplectic elements
are used. No perfectness theorem is required. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BoundaryPrime
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiDomain
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Boundary
open Matrix Betti
open scoped commutatorElement

variable {K : Type} [Field K]

def roots (z : Kˣ) : Index → Kˣ :=
  Sum.elim ![z,z^2] ![z⁻¹,(z^2)⁻¹]

def torus (z : Kˣ) : Four K := diagonal fun i => (roots z i).val

theorem torus_J (z : Kˣ) :
    torus z * Matrix.J (Fin 2) K * torus z = Matrix.J (Fin 2) K := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp only [torus,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.J,
      Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂]
  all_goals
    by_cases h : i = j
    · subst j; fin_cases i <;> simp [roots]
    · simp [h]

theorem torus_symplectic (z : Kˣ) : torus z ∈ symplecticGroup (Fin 2) K := by
  rw [SymplecticGroup.mem_iff]
  simpa only [torus,diagonal_transpose] using torus_J z

theorem root_power (z : Kˣ) (n : ℕ) (i : Index) :
    roots (z^n) i = (roots z i)^n := by
  rcases i with i|i <;> fin_cases i <;> simp [roots,inv_pow,pow_right_comm z n 2]

theorem torus_square (z : Kˣ) : torus z * torus z = torus (z^2) := by
  unfold torus
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  rw [root_power,sq]
  rfl

theorem explicit_commutator {G : Type} [Group G] (ρ : G →* Four K)
    (a b : G) (z : Kˣ) (ha : ρ a = torus z) (hb : ρ b = Matrix.J (Fin 2) K) :
    ρ ⁅a,b⁆ = torus (z^2) := by
  have e : ρ a * ρ b * ρ a = ρ b := by rw [ha,hb,torus_J]
  have f : ρ b * ρ a⁻¹ = ρ a * ρ b := by
    calc
      _ = (ρ a * ρ b * ρ a) * ρ a⁻¹ := by rw [e]
      _ = _ := by rw [Matrix.mul_assoc,← map_mul ρ a a⁻¹,mul_inv_cancel,map_one,mul_one]
  rw [commutatorElement_def,map_mul,map_mul,map_mul,Matrix.mul_assoc (ρ a) (ρ b),f,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ (ρ b),← map_mul ρ b,mul_inv_cancel,map_one,
    mul_one,ha,torus_square]

theorem abelian_trivial {G C : Type} [Group G] [CommGroup C] (χ : G →* C) (a b : G) :
    χ ⁅a,b⁆ = 1 := by
  rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,mul_comm]

theorem no_levi {q N : ℕ} [Fact q.Prime] (z : Kˣ)
    (ord : orderOf z = q) (large : 3 < q) (nd : ¬ q ∣ N) :
    (∀ i, (roots z i ^ 2)^N ≠ 1) ∧
    (∀ i j, roots z j ≠ (roots z i)⁻¹ → (roots z i * roots z j)^N ≠ 1) := by
  have hp : z^q = 1 := ord ▸ pow_orderOf_eq_one z
  have h (i : Index) : roots z i ^ q = 1 := by
    rw [← root_power,hp]
    rcases i with i|i <;> fin_cases i <;> simp [roots]
  have nz (i : Index) : roots z i ≠ 1 := by
    have e : z ≠ 1 := (orderOf_eq_prime_iff.mp ord).2
    have f : z^2 ≠ 1 := pow_ne_one_of_lt_orderOf (by decide) (by rw [ord]; omega)
    rcases i with i|i <;> fin_cases i <;> simp [roots,e,f]
  exact ⟨fun i => line _ (h i) (nz i) large nd,
    fun i j ne => plane _ _ (h i) (h j) ne nd⟩

/-- A single element in the joint quotient kills every abelian factor
and rejects every line and nondual plane simultaneously. -/
theorem joint_witness {G : Type} [Group G] (ρ : G →* Four K)
    (largeImage : ∀ M ∈ symplecticGroup (Fin 2) K, ∃ a, ρ a = M)
    {q N : ℕ} [Fact q.Prime] (z : Kˣ)
    (ord : orderOf z = q) (large : 3 < q) (nd : ¬ q ∣ N) :
    ∃ g : G, ρ g = torus z ∧ (∀ {C : Type} [CommGroup C] (χ : G →* C), χ g = 1) ∧
      (∀ i, (roots z i ^ 2)^N ≠ 1) ∧
      (∀ i j, roots z j ≠ (roots z i)⁻¹ → (roots z i * roots z j)^N ≠ 1) := by
  have odd := (Fact.out : q.Prime).odd_of_ne_two (by omega)
  obtain ⟨r,hr⟩ := odd
  let w := z^(r+1)
  have sw : w^2 = z := by
    change (z^(r+1))^2 = z
    rw [← pow_mul,show (r+1)*2 = q+1 by omega,pow_succ,← ord,pow_orderOf_eq_one,one_mul]
  obtain ⟨a,ha⟩ := largeImage _ (torus_symplectic w)
  obtain ⟨b,hb⟩ := largeImage _ (SymplecticGroup.J_mem (Fin 2) K)
  exact ⟨⁅a,b⁆,(explicit_commutator ρ a b w ha hb).trans (congrArg torus sw),
    fun χ => abelian_trivial χ a b,no_levi z ord large nd⟩
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Boundary
