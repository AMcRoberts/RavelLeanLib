import Foundations.Substitutions.GreedyBoundCertificate
import Foundations.Spectral.RationalWeightedGram

/-! # Assembling accepted bound certificates from rational inequalities

This is the algebraic end of the completeness proof. It does not assert
that the Law supplies the input inequalities: that analytic existence
step remains separate and must not be assumed downstream.
-/

namespace Foundations.Substitutions

open Foundations.Spectral.RationalLyapunov Foundations.RootIsolation

theorem greedyBoundCertificate_of_rational_data (rel : List ℤ)
    (H : Matrix (Fin rel.length) (Fin rel.length) ℚ) (epsilon lo hi tau eta : ℚ)
    (hn : 0 < rel.length) (hlo : 1 < lo) (horder : lo ≤ hi)
    (hH : H.transpose = H) (he : 0 < epsilon) (htau : 0 ≤ tau) (heta : 0 < eta)
    (hdef : (H - (greedyBoundMatrix rel).transpose * H * greedyBoundMatrix rel -
      epsilon • (1 : Matrix (Fin rel.length) (Fin rel.length) ℚ)).PosSemidef)
    (hcenter : (H + tau • powerGram rel.length ((lo+hi)/2) -
      (2*eta) • (1 : Matrix (Fin rel.length) (Fin rel.length) ℚ)).PosSemidef)
    (hwidth : tau*(hi-lo)*powerLipschitzSum rel.length (intervalRadius lo hi) ≤ eta)
    (hneg : (quotientRelationPolynomial rel).eval lo < 0)
    (hpos : 0 < (quotientRelationPolynomial rel).eval hi) :
    ∃ C : GreedyBoundCertificate rel, C.check = true := by
  obtain ⟨T,hform,_,hT⟩ := stein_certificate_of_rational_defect
    (greedyBoundMatrix rel) H epsilon hH he hdef
  obtain ⟨S,hSl,hSu,_,_,hS⟩ := slab_certificate_of_rational_center
    H lo hi tau eta hH horder htau heta hcenter hwidth
  refine ⟨⟨T,S⟩,?_⟩
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply decide_eq_true
    refine ⟨hn,?_,hT,?_⟩
    · simpa [hSl] using hlo
    · simpa [hform] using hS
  · apply decide_eq_true
    simpa [hSl,hSu] using And.intro hneg hpos

end Foundations.Substitutions
