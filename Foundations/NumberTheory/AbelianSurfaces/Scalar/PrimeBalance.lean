/- Ravel Project, various models
Simultaneous comparison for all primes, with the Pisot pair fixed first. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticExponent
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti TraceComparison CategoryTheory AlgebraicGeometry Spin
open scoped CategoryTheory.MonObj
noncomputable section

theorem all_prime_balance (σ : PisotSpec.Subst 4) (h : σ.InvertiblePisot)
    (e : Fin 4 ≃ Index) (i j : Index) :
    let X := placedIncidence σ e
    let Y := X + Matrix.single i j 1
    ∃ (a : Fin 16 → List Bool) (k : ℕ), wordDiscriminant X Y a ≠ 0 ∧
      ∀ (p : ℕ) [Fact p.Prime],
        let t := if (p : ℤ) ∣ wordDiscriminant X Y a then k else 1
        ∀ (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
          (d : FirstLevel A p), scalarEndomorphisms A →
        let T := X.map (Int.castRingHom ℤ_[p])
        let U := Y.map (Int.castRingHom ℤ_[p])
        let L := principalField A d.basis
        let S := readable (integralDual d.basis (action A)) (principalFrame A d.basis)
        ∃ M r : ℕ,
          (p^r * Nat.card S = p^16 ∧ (r = 0 ∨ 3 ≤ r) ∧ r ≤ 15) ∧
          (r = 0 ↔ p^13 < Nat.card S) ∧
          (∀ k : ℕ, 0 < k → (r = 0 ↔ ∃ m : ℕ,
            ∃ f : principalModel A d (m+k) ⟶ principalModel A d m, ∃ _ : IsMonHom f,
              Finite (arithRead A d L f).ker ∧ Nat.card (arithRead A d L f).ker < p^(3*k))) ∧
          (∀ m ≥ M, ∀ j, Nat.card {x : orbitQuotient A d.basis L.fixingSubgroup (m+j) //
            ∀ f : principalModel A d (m+j) ⟶ principalModel A d m, ∀ [IsMonHom f],
              arithRead A d L f x = 0} = p^(r*j)) ∧
          (r = 0 ↔ (Set.range (tracePair A d T U)).Finite) ∧
          (r = 0 ↔ hitPair A d.basis t T U) ∧
          (r = 0 ↔ ∃ n m, m < n ∧ geometricReturn A d.basis (principalFrame A d.basis) n m) ∧
          (r = 0 ↔ ∀ J : Subgroup Galois, J.FiniteIndex → ∀ (E : Type) [Field E] (emb : ℚ_[p] →+* E),
            Representation.IsIrreducible (underlying
              ((extend (matrixAction d.basis (action A)) emb).comp J.subtype))) ∧
          (r = 0 → allComparisons A d.basis) ∧
          (r ≠ 0 → Function.Injective (fun n => tracePair A d T U (t+n))) := by
  intro X Y
  obtain ⟨a,k,nz,hn⟩ := common_precision σ h e i j
  refine ⟨a,k,nz,?_⟩
  intro p _ t A _ _ _ d sc T U L S
  have good := digits_at p t X Y a (hn p)
  obtain ⟨M,r,hr,b,c⟩ := arithmetic_exponent A d sc
  have hit := hr.trans (hit_iff_uniform A d.basis t T U good).symm
  have large : r = 0 ↔ p^13 < Nat.card S := by
    have bal : p^r * Nat.card S = p^16 := b.1
    have hp := (Fact.out : p.Prime).one_lt
    constructor
    · intro z
      rw [z,pow_zero,one_mul] at bal
      rw [bal]
      exact pow_lt_pow_right₀ hp (by decide)
    · intro lt
      refine b.2.1.resolve_right ?_
      intro le
      have a := Nat.mul_lt_mul_of_pos_left lt (pow_pos (Fact.out : p.Prime).pos r)
      rw [bal,← pow_add] at a
      exact (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega : 16 ≤ r+13)).not_gt a
  refine ⟨M,r,b,large,fun j hj => hr.trans (cubic_kernel_iff A d L (principal_group A d.basis) sc j hj),c,hr.trans (trace_finite_iff A d T U t good).symm,hit,hr.trans ?_,
    hit.trans (hit_iff_absolute A d.basis t T U good),
    fun z => compare_frames A d.basis (hr.mp z),?_⟩
  · constructor
    · intro fr
      obtain ⟨m,hm⟩ := ((eventual_return_iff A d sc).mp fr).exists
      exact ⟨m+1,m,Nat.lt_succ_self _,hm⟩
    · rintro ⟨n,m,lt,w⟩
      exact (uniform_iff_principal A d.basis).mpr (one_return_full A d.basis _ sc lt w)
  · intro nz
    exact (trace_alternative A d T U t good).resolve_left fun z => nz (hr.mpr z.1)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
