/- Ravel Project, various models
The same integer word determinant works simultaneously at every prime.
Its exceptional primes and required precision precede all surface data. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TateDichotomy
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti TraceComparison CategoryTheory AlgebraicGeometry Spin
open scoped CategoryTheory.MonObj
noncomputable section

def wordDiscriminant (X Y : Four ℤ) (a : Fin 16 → List Bool) : ℤ :=
  (integralGram (pairWord X Y ∘ a)).det

theorem reduce_discriminant (p : ℕ) [Fact p.Prime] (k : ℕ) (X Y : Four ℤ)
    (a : Fin 16 → List Bool) :
    let f := Int.castRingHom ℤ_[p]
    PadicInt.toZModPow k (integralGram (pairWord (X.map f) (Y.map f) ∘ a)).det =
      (wordDiscriminant X Y a : ZMod (p^k)) := by
  intro f
  rw [show (integralGram (pairWord (X.map f) (Y.map f) ∘ a)).det =
    f (wordDiscriminant X Y a) from (word_det_map f X Y a).symm]
  simp [f]

theorem integer_words (σ : PisotSpec.Subst 4) (h : σ.InvertiblePisot)
    (e : Fin 4 ≃ Index) (i j : Index) :
    let X := placedIncidence σ e
    ∃ a, wordDiscriminant X (X + Matrix.single i j 1) a ≠ 0 := by
  intro X
  obtain ⟨k,a,nz⟩ := fixed_precision 2 σ h e i j
  refine ⟨a,fun z => nz ?_⟩
  exact (reduce_discriminant 2 k X (X+Matrix.single i j 1) a).trans (by rw [z,Int.cast_zero])

theorem digits_at (p : ℕ) [Fact p.Prime] (k : ℕ) (X Y : Four ℤ)
    (a : Fin 16 → List Bool) (nd : ¬ (↑(p^k : ℕ) : ℤ) ∣ wordDiscriminant X Y a) :
    goodDigits p k (X.map (Int.castRingHom ℤ_[p])) (Y.map (Int.castRingHom ℤ_[p])) := by
  refine ⟨a,fun z => nd ?_⟩
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((reduce_discriminant p k X Y a).symm.trans z)

theorem common_precision (σ : PisotSpec.Subst 4) (h : σ.InvertiblePisot)
    (e : Fin 4 ≃ Index) (i j : Index) :
    let X := placedIncidence σ e
    let Y := X + Matrix.single i j 1
    ∃ (a : Fin 16 → List Bool) (k : ℕ), wordDiscriminant X Y a ≠ 0 ∧
      ∀ (p : ℕ) [Fact p.Prime],
        let d := if (p : ℤ) ∣ wordDiscriminant X Y a then k else 1
        ¬ (↑(p^d : ℕ) : ℤ) ∣ wordDiscriminant X Y a := by
  intro X Y
  obtain ⟨a,ha⟩ := integer_words σ h e i j
  let D := wordDiscriminant X Y a
  refine ⟨a,D.natAbs,ha,?_⟩
  intro p _ d
  unfold d
  split
  · intro dvd
    have le := Nat.le_of_dvd (Int.natAbs_pos.mpr (show D ≠ 0 from ha))
      (show p^D.natAbs ∣ D.natAbs by simpa using (Int.natAbs_dvd_natAbs.mpr dvd))
    exact (D.natAbs.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _)).not_ge le
  · rename_i nd; rwa [pow_one]

theorem all_prime_transfer (σ : PisotSpec.Subst 4) (h : σ.InvertiblePisot)
    (e : Fin 4 ≃ Index) (i j : Index) :
    let X := placedIncidence σ e
    let Y := X + Matrix.single i j 1
    ∃ (a : Fin 16 → List Bool) (k : ℕ), wordDiscriminant X Y a ≠ 0 ∧
      ∀ (p : ℕ) [Fact p.Prime],
        let t := if (p : ℤ) ∣ wordDiscriminant X Y a then k else 1
        ∀ (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
          (d : FirstLevel A p),
        let T := X.map (Int.castRingHom ℤ_[p])
        let U := Y.map (Int.castRingHom ℤ_[p])
        (hitPair A d.basis t T U ↔
          ∀ H : Subgroup Galois, H.FiniteIndex → ∀ (E : Type) [Field E] (emb : ℚ_[p] →+* E),
            Representation.IsIrreducible (underlying
              ((extend (matrixAction d.basis (action A)) emb).comp H.subtype))) ∧
        (hitPair A d.basis t T U → allComparisons A d.basis) ∧
        (scalarEndomorphisms A →
          (hitPair A d.basis t T U ↔ ∃ n m, m < n ∧
            geometricReturn A d.basis (principalFrame A d.basis) n m)) := by
  intro X Y
  obtain ⟨a,k,nz,hn⟩ := common_precision σ h e i j
  refine ⟨a,k,nz,?_⟩
  intro p _ t A _ _ _ d T U
  have good := digits_at p t X Y a (hn p)
  have link := hit_iff_uniform A d.basis t T U good
  refine ⟨hit_iff_absolute A d.basis t T U good,fun r => compare_frames A d.basis (link.mp r),?_⟩
  intro sc
  rw [link]
  constructor
  · intro fr
    obtain ⟨m,hm⟩ := ((eventual_return_iff A d sc).mp fr).exists
    exact ⟨m+1,m,Nat.lt_succ_self _,hm⟩
  · rintro ⟨n,m,lt,r⟩
    exact (uniform_iff_principal A d.basis).mpr (one_return_full A d.basis _ sc lt r)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
