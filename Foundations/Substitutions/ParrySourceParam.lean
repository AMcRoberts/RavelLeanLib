import Foundations.Substitutions.Laws.GreedyAdmission
import Foundations.RelationPolynomialFacts
import Foundations.Substitutions.GreedyCertificateLaw

/-! The stage-artifact source. The law is a derived annotation, never a
stored admission gate. The classical domain is only a specification witness. -/

namespace Foundations.Substitutions

open Foundations.RootIsolation Foundations.FiniteAdelicCarrier.Executable

structure ParrySourceParam : Type where
  rel : List ℤ
  inverse : BetaInverseArtifact ⟨rel.length,rel.map Neg.neg⟩
  inverse_ok : constructBetaInverse ⟨rel.length,rel.map Neg.neg⟩ = .ok inverse
  certificate : GreedyBoundCertificate rel
  checked : certificate.check = true

namespace ParrySourceParam

theorem pos (p : ParrySourceParam) : 0 < p.1.length := (p.certificate.checked p.checked).1

theorem rel0_ne (p : ParrySourceParam) : p.1.getD 0 0 ≠ 0 := by
  have hn := p.pos
  intro h
  have hget : zcoeff (p.1.map Neg.neg) 0 = 0 := by
    change (p.1.map Neg.neg).getD 0 0 = 0
    rw [List.getD_eq_getElem _ _ (by simpa using p.pos),List.getElem_map]
    have hz : p.1[0] = 0 := by
      rwa [List.getD_eq_getElem _ _ p.pos] at h
    simp [hz]
  have he := p.inverse_ok
  rw [constructBetaInverse,dif_pos ⟨p.pos,hget⟩] at he
  contradiction

theorem law (p : ParrySourceParam) : GreedyMethod.InternalLaw p.1 :=
  p.certificate.law_of_check p.rel0_ne p.checked

/-- Pack successful stages; no law witness is supplied by the caller. -/
def ofCertified (rel : List ℤ)
    (inv : BetaInverseArtifact ⟨rel.length,rel.map Neg.neg⟩)
    (hinv : constructBetaInverse ⟨rel.length,rel.map Neg.neg⟩ = .ok inv)
    (C : GreedyBoundCertificate rel) (hc : C.check = true) : ParrySourceParam :=
  ⟨rel,inv,hinv,C,hc⟩

/-- The method's intrinsic source law.  It is stated only in terms of the two
checked artifacts that the source constructor itself consumes: a successful beta inverse and
an accepted greedy-bound certificate.  No external named law occurs in this definition. -/
def SourceLaw (rel : List ℤ) : Prop :=
  ∃ inv : BetaInverseArtifact ⟨rel.length, rel.map Neg.neg⟩,
    constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ = .ok inv ∧
      ∃ C : GreedyBoundCertificate rel, C.check = true

/-- Every constructed source certifies the method's own source law. -/
theorem sourceLaw (p : ParrySourceParam) : SourceLaw p.rel :=
  ⟨p.inverse, p.inverse_ok, p.certificate, p.checked⟩

/-- Successful stage data exists exactly when the method's own checked source law holds.
This is a packing/unpacking theorem for the constructor fields; it does not classify the
domain by any externally named law. -/
theorem stage_exists_iff_sourceLaw (rel : List ℤ) :
    (∃ p : ParrySourceParam, p.rel = rel) ↔ SourceLaw rel := by
  constructor
  · rintro ⟨p, rfl⟩
    exact p.sourceLaw
  · rintro ⟨inv, hinv, C, hc⟩
    exact ⟨ofCertified rel inv hinv C hc, rfl⟩

/-- The internally sourced method law covers a user-provided law when every relation admitted
by the provided law satisfies the method's own checked source predicate. -/
def Covers (provided : Law) : Prop :=
  ∀ rel, provided rel → SourceLaw rel

theorem rootData (p : ParrySourceParam) :
    ∃ beta : ℝ, 1 < beta ∧
      (quotientRelationPolynomial p.1).toPolynomial.eval₂ (algebraMap ℚ ℝ) beta = 0 := by
  obtain ⟨_,beta,hb,hr,_⟩ := p.law
  exact ⟨beta,hb,hr⟩

theorem irreducible (p : ParrySourceParam) :
    Irreducible (quotientRelationPolynomial p.1).toPolynomial := p.law.1

/-- Classical witness used exclusively by specification and semantic proofs. -/
noncomputable def domain (p : ParrySourceParam) : GreedyMethodDomain p.1 :=
  Classical.choice (GreedyMethod.greedySupported p.1 p.law)

theorem rel0_neg_ne (p : ParrySourceParam) :
    (zcoeff (p.1.map Neg.neg) 0 : ℚ) ≠ 0 := by
  have h0 := p.pos
  have hget : (p.1.map Neg.neg).getD 0 (0 : ℤ) = -(p.1.getD 0 0) := by
    rw [List.getD_eq_getElem _ _ h0,List.getD_eq_getElem _ _ (by simpa using h0),List.getElem_map]
  show ((p.1.map Neg.neg).getD 0 0 : ℚ) ≠ 0
  rw [hget]
  simpa using p.rel0_ne

end ParrySourceParam
end Foundations.Substitutions
