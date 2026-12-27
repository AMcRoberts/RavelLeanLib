/- Ravel Project, various models
Simultaneous comparison for all primes, with the Pisot pair fixed first. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PisotWindow
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti TraceComparison CategoryTheory AlgebraicGeometry Spin
open scoped CategoryTheory.MonObj
noncomputable section

theorem trace_finite_iff {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] (d : FirstLevel A p)
    (T U : Four ℤ_[p]) (t : ℕ) (g : goodDigits p t T U) :
    (Set.range (tracePair A d T U)).Finite ↔ uniformFrames A d.basis := by
  constructor
  · intro f
    rcases trace_alternative A d T U t g with h|inj
    · exact h.1
    have : Finite (Set.range (tracePair A d T U)) := f
    let v : ℕ → Set.range (tracePair A d T U) :=
      fun n => ⟨tracePair A d T U (t+n),t+n,rfl⟩
    have : Finite ℕ := Finite.of_injective v (fun _ _ e => inj (congrArg Subtype.val e))
    exact (not_finite ℕ).elim
  · intro h
    exact (Set.finite_singleton 0).subset (by
      rintro _ ⟨n,rfl⟩
      rcases trace_alternative A d T U t g with all|inj
      · exact all.2 n
      · have full := (uniform_iff_principal A d.basis).mp h
        have z (X : Four ℤ_[p]) : stableRead A d (matrixPoints A d.basis n X) = 0 := by
          obtain ⟨m,hm⟩ := hits_of_mem A d.basis (principalFrame A d.basis) X (by rw [full]; trivial)
          exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,hm n⟩
        exact Prod.ext (z T) (z U))
theorem all_prime_growth (σ : PisotSpec.Subst 4) (h : σ.InvertiblePisot)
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
        ∃ M r : ℕ,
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
  intro p _ t A _ _ _ d sc T U L
  have good := digits_at p t X Y a (hn p)
  obtain ⟨M,r,hr,c⟩ := arithmetic_growth A d L (principal_group A d.basis) sc
  have hit := hr.trans (hit_iff_uniform A d.basis t T U good).symm
  refine ⟨M,r,c,hr.trans (trace_finite_iff A d T U t good).symm,hit,hr.trans ?_,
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
