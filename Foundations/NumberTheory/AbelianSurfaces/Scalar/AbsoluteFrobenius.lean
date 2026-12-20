/- Ravel Project, various models
Lift the finite-field power map to a single element of a possibly
infinite Galois group. The top and bottom residue fields need not
have the same size. Only the bottom residue field must be finite. -/
import Mathlib
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Frobenius
noncomputable section
open scoped Pointwise

section Profinite
variable (A B G : Type) [CommRing A] [CommRing B] [Algebra A B]
    [Group G] [MulSemiringAction G B] [SMulCommClass G A B]
    [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [IsTopologicalGroup G] [TopologicalSpace B] [DiscreteTopology B] [ContinuousSMul G B]
    [Algebra.IsInvariant A B G] [Algebra.IsIntegral A B]

attribute [local instance] Ideal.Quotient.field in
theorem lift (P : Ideal A) [P.IsMaximal] [Finite (A ⧸ P)]
    (Q : Ideal B) [Q.IsMaximal] [Q.LiesOver P] :
    ∃ σ : G, ∀ x : B, σ • x - x ^ Nat.card (A ⧸ P) ∈ Q := by
  have ip : Algebra.IsIntegral (A ⧸ P) (B ⧸ Q) := by
    have hp := Ideal.over_def Q P
    subst P
    exact Algebra.IsIntegral.quotient
  have perfect : PerfectField (B ⧸ Q) := Algebra.IsAlgebraic.perfectField (A ⧸ P)
  obtain ⟨p,hp⟩ := CharP.exists (A ⧸ P)
  let _ := Fintype.ofFinite (A ⧸ P)
  obtain ⟨k,prime,card⟩ := FiniteField.card (A ⧸ P) p
  have hc := CharP.of_ringHom_of_ne_zero (algebraMap (A ⧸ P) (B ⧸ Q)) p prime.ne_zero
  have he : ExpChar (B ⧸ Q) p := .prime prime
  let e : (B ⧸ Q) ≃ₐ[A ⧸ P] B ⧸ Q :=
    { __ := iterateFrobeniusEquiv (B ⧸ Q) p k
      commutes' := by
        intro x
        dsimp [iterateFrobenius_def]
        rw [← map_pow,← card,FiniteField.pow_card] }
  obtain ⟨g,hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := G) P Q e
  refine ⟨g.val,fun x => ?_⟩
  rw [← Ideal.Quotient.eq,Nat.card_eq_fintype_card,card,map_pow]
  exact DFunLike.congr_fun hg (Ideal.Quotient.mk Q x)
end Profinite

section Closure
variable (A K L B : Type) [CommRing A] [CommRing B] [Field K] [Field L]
    [Algebra A K] [Algebra B L] [IsFractionRing A K] [IsFractionRing B L]
    [Algebra A B] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsScalarTower A B L]
    [IsIntegrallyClosed A] [IsIntegralClosure B A L] [IsGalois K L]

theorem fixed_integral :
    letI := IsIntegralClosure.MulSemiringAction A K L B
    Algebra.IsInvariant A B Gal(L/K) := by
  let := IsIntegralClosure.MulSemiringAction A K L B
  refine ⟨fun b hb => ?_⟩
  have fixed : algebraMap B L b ∈ Set.range (algebraMap K L) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro g
    exact (algebraMap_galRestrict_apply A g b).symm.trans (congrArg (algebraMap B L) (hb g))
  obtain ⟨x,hx⟩ := fixed
  have h : IsIntegral A b := IsIntegralClosure.isIntegral A L b
  rw [← isIntegral_algebraMap_iff (FaithfulSMul.algebraMap_injective B L),← hx,
    isIntegral_algebraMap_iff (FaithfulSMul.algebraMap_injective K L)] at h
  obtain ⟨a,rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h
  rw [← IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply A B L,
    (FaithfulSMul.algebraMap_injective B L).eq_iff] at hx
  exact ⟨a,hx⟩

theorem absolute (P : Ideal A) [P.IsMaximal] [Finite (A ⧸ P)]
    (Q : Ideal B) [Q.IsMaximal] [Q.LiesOver P] :
    ∃ σ : Gal(L/K), ∀ x : B,
      galRestrict A K L B σ x - x ^ Nat.card (A ⧸ P) ∈ Q := by
  let := IsIntegralClosure.MulSemiringAction A K L B
  let : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have : ContinuousSMul Gal(L/K) B := by
    apply continuousSMul_iff_stabilizer_isOpen.mpr
    intro b
    have e : MulAction.stabilizer Gal(L/K) b =
        MulAction.stabilizer Gal(L/K) (algebraMap B L b) := by
      ext g
      change galRestrict A K L B g b = b ↔ g (algebraMap B L b) = algebraMap B L b
      rw [← (FaithfulSMul.algebraMap_injective B L).eq_iff,algebraMap_galRestrict_apply]
    rw [e]
    exact stabilizer_isOpen_of_isIntegral _
  have : Algebra.IsInvariant A B Gal(L/K) := fixed_integral A K L B
  have : Algebra.IsIntegral A B := ⟨IsIntegralClosure.isIntegral A L⟩
  have : SMulCommClass Gal(L/K) A B := ⟨fun g a b => map_smul (galRestrict A K L B g) a b⟩
  exact lift A B Gal(L/K) P Q
end Closure
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Frobenius
