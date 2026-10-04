import Foundations.Substitutions.GreedyCertificateCompletenessAux
import Foundations.Substitutions.PisotPrincipalDerivative

/-! # Completeness of the executable greedy bound certificate

All certificate entries are rational. This classical existence theorem
supplies the rational data from the irreducible Pisot law; no completeness
claim is an assumption of the constructor or its executable checker.
-/

namespace Foundations.Substitutions

open Matrix Foundations.Spectral.RationalLyapunov Foundations.RootIsolation
open scoped BigOperators

theorem Law.irreduciblePisot_has_greedyBoundCertificate (rel : List ℤ)
    (hlaw : Law.irreduciblePisot rel) :
    ∃ C : GreedyBoundCertificate rel, C.check = true := by
  classical
  obtain ⟨D,K,tau,htau,hK,mu,nu,hmu,hnu,hdef,hslab⟩ :=
    Law.irreduciblePisot_rational_stein_form rel hlaw
  obtain ⟨epsilon,he0,he1⟩ := exists_rat_btwn hmu
  obtain ⟨eta,hn0,hn1⟩ := exists_rat_btwn (show 0 < nu/4 by positivity)
  have he : (0 : ℚ) < epsilon := by exact_mod_cast he0
  have heta : (0 : ℚ) < eta := by exact_mod_cast hn0
  have hnorm (v : Fin rel.length → ℝ) : 0 ≤ realSquareNorm v :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (v i))
  let A := greedyBoundMatrix rel
  have hdefsym : (K-A.transpose*K*A).transpose = K-A.transpose*K*A := by
    simp [Matrix.transpose_sub,Matrix.transpose_mul,hK,Matrix.mul_assoc]
  have hdefpsd : (K-A.transpose*K*A-epsilon • (1 : Matrix (Fin rel.length) (Fin rel.length) ℚ)).PosSemidef := by
    apply rational_psd_of_margin _ epsilon hdefsym
    intro v
    rw [rationalMatrixReal_sub,rationalMatrixReal_mul,rationalMatrixReal_mul,
      rationalMatrixReal_transpose]
    exact (mul_le_mul_of_nonneg_right he1.le (hnorm v)).trans (hdef v)
  obtain ⟨r,hr,hlocal⟩ := principal_gram_local_margin K D.β (tau : ℝ) nu hnu hslab
  obtain ⟨b,hb⟩ := exists_rat_gt (D.β+1)
  have hb0 : (0 : ℚ) < b := by
    have h : (0 : ℝ) < (b : ℝ) := by linarith [D.one_lt]
    exact_mod_cast h
  let R : ℚ := 1+2*b
  let L := powerLipschitzSum rel.length R
  have hR : 0 ≤ R := by dsimp [R];positivity
  have hL : 0 ≤ L := powerLipschitzSum_nonneg _ _ hR
  have hden : 0 < 1+tau*L := by positivity
  let W : ℚ := eta/(1+tau*L)
  have hW : (0 : ℝ) < (W : ℝ) := by
    have h : (0 : ℚ) < W := div_pos heta hden
    exact_mod_cast h
  let width : ℝ := min (min r 1) (W : ℝ)
  have hw : 0 < width := lt_min (lt_min hr zero_lt_one) hW
  have hroot : (quotientRelationPolynomial rel).toRealPolynomial.eval D.β = 0 := by
    rw [← PolyQ.eval_eq_toRealPolynomial_eval]
    exact quotientRelationPolynomial_eval₂_zero_of_root rel D.β D.root
  obtain ⟨lo,hi,hlo,hlb,hbu,hwidth,hneg,hpos⟩ := exists_rational_greedy_root_bracket
    (quotientRelationPolynomial rel) D.β width D.one_lt hw hroot
    (Law.irreduciblePisot_principal_derivative_pos rel hlaw D)
  have horder : lo ≤ hi := by
    have h : (lo : ℝ) < (hi : ℝ) := hlb.trans hbu
    exact_mod_cast h.le
  have hwidthr : (hi : ℝ)-(lo : ℝ) < r :=
    hwidth.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hwidth1 : (hi : ℝ)-(lo : ℝ) < 1 :=
    hwidth.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hwidthW : (hi : ℝ)-(lo : ℝ) < (W : ℝ) := hwidth.trans_le (min_le_right _ _)
  let c : ℚ := (lo+hi)/2
  have hc : |(c : ℝ)-D.β| < r := by
    have hcr : (c : ℝ) = ((lo : ℝ)+(hi : ℝ))/2 := by dsimp [c];push_cast;rfl
    rw [hcr,abs_lt]
    constructor <;> linarith
  have hcenterbound := hlocal (c : ℝ) hc
  have hcentersym : (K+tau • powerGram rel.length c).transpose = K+tau • powerGram rel.length c := by
    rw [Matrix.transpose_add,Matrix.transpose_smul,hK]
    congr 1
    ext i j
    simp [powerGram,Nat.add_comm]
  have hcenterpsd : (K+tau • powerGram rel.length c-
      (2*eta) • (1 : Matrix (Fin rel.length) (Fin rel.length) ℚ)).PosSemidef := by
    apply rational_psd_of_margin _ (2*eta) hcentersym
    intro v
    rw [rationalMatrixReal_add,rationalMatrixReal_smul,rationalMatrixReal_powerGram]
    have hn : ((2*eta : ℚ) : ℝ) ≤ nu/2 := by push_cast;linarith
    exact (mul_le_mul_of_nonneg_right hn (hnorm v)).trans (hcenterbound v)
  have hloB : lo ≤ b := by
    have h : (lo : ℝ) ≤ (b : ℝ) := by linarith
    exact_mod_cast h
  have hhiB : hi ≤ b := by
    have h : (hi : ℝ) ≤ (b : ℝ) := by linarith
    exact_mod_cast h
  have hrad : intervalRadius lo hi ≤ R := by
    have hlo0 : (0 : ℚ) ≤ lo := by linarith
    have hhi0 : (0 : ℚ) ≤ hi := hlo0.trans horder
    simp only [intervalRadius,abs_of_nonneg hlo0,abs_of_nonneg hhi0]
    dsimp [R]
    linarith
  have hlips : powerLipschitzSum rel.length (intervalRadius lo hi) ≤ L :=
    powerLipschitzSum_mono _ _ _ (by unfold intervalRadius;positivity) hrad
  have hwQ : hi-lo ≤ W := by exact_mod_cast hwidthW.le
  have hwprod : (hi-lo)*(1+tau*L) ≤ eta := (le_div_iff₀ hden).mp hwQ
  have hwidthnonneg : (0 : ℚ) ≤ hi-lo := sub_nonneg.mpr horder
  have hbudget : tau*(hi-lo)*L ≤ eta := by
    have hid : tau*(hi-lo)*L = (hi-lo)*(1+tau*L)-(hi-lo) := by ring
    rw [hid]
    linarith
  have hwidthcheck : tau*(hi-lo)*powerLipschitzSum rel.length (intervalRadius lo hi) ≤ eta :=
    (mul_le_mul_of_nonneg_left hlips (mul_nonneg htau.le hwidthnonneg)).trans hbudget
  exact greedyBoundCertificate_of_rational_data rel K epsilon lo hi tau eta
    D.pos hlo horder hK he htau.le heta hdefpsd hcenterpsd hwidthcheck hneg hpos

#print axioms Law.irreduciblePisot_has_greedyBoundCertificate

end Foundations.Substitutions
