import Foundations.Substitutions.GreedyCertificateCompletenessAux
import Foundations.RootIsolationSignBridge
import Foundations.Spectral.PowerBasisStableProjection

/-! # Soundness lemmas for accepted stage certificates

No law witness is an input to these lemmas. They are the analytic half of
the certificate-to-law direction; no unproved soundness claim is assumed.
-/

namespace Foundations.Substitutions

open Foundations.RootIsolation Foundations.Spectral.RationalLyapunov Matrix
open Foundations.FiniteAdelicCarrier.Executable
open scoped BigOperators Topology

theorem rational_psd_real_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ)
    (hM : M.PosSemidef) (v : Fin n → ℝ) :
    0 ≤ realMatrixEnergy (rationalMatrixReal M) v := by
  obtain ⟨F,w,hw,hgram⟩ := rational_weighted_gram M hM
  rw [hgram,rationalMatrixReal_mul,rationalMatrixReal_mul,rationalMatrixReal_transpose,
    real_energy_congruence]
  have he : realMatrixEnergy (rationalMatrixReal (Matrix.diagonal w))
      ((rationalMatrixReal F).mulVec v) =
      ∑ i, (w i : ℝ)*(((rationalMatrixReal F).mulVec v) i)^2 := by
    have hdiag : rationalMatrixReal (Matrix.diagonal w) = Matrix.diagonal (fun i => (w i : ℝ)) := by
      ext i j
      by_cases h : i = j <;> simp [rationalMatrixReal,Matrix.diagonal_apply,h]
    rw [hdiag]
    simp only [realMatrixEnergy,Matrix.mulVec_diagonal,dotProduct,Pi.mul_apply]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [he]
  apply Finset.sum_nonneg
  intro i hi
  exact mul_nonneg (by exact_mod_cast hw i) (sq_nonneg _)

theorem GreedyBoundCertificate.principal_root_exists {rel : List ℤ}
    (C : GreedyBoundCertificate rel) (hc : C.check = true) :
    ∃ beta : ℝ, 1 < beta ∧
      (C.slab.lower : ℝ) < beta ∧ beta < (C.slab.upper : ℝ) ∧
      (quotientRelationPolynomial rel).toRealPolynomial.eval beta = 0 := by
  let p := quotientRelationPolynomial rel
  have hg := C.checked hc
  have hb := C.bracket_checked hc
  have hlo : p.toRealPolynomial.eval (C.slab.lower : ℝ) < 0 := by
    rw [← p.eval_rational_cast]
    exact_mod_cast hb.1
  have hhi : 0 < p.toRealPolynomial.eval (C.slab.upper : ℝ) := by
    rw [← p.eval_rational_cast]
    exact_mod_cast hb.2
  have horder : (C.slab.lower : ℝ) ≤ (C.slab.upper : ℝ) := by
    exact_mod_cast (of_decide_eq_true hg.2.2.2).1
  obtain ⟨beta,hmem,hzero⟩ := intermediate_value_Icc horder
    p.toRealPolynomial.continuous.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (p.toRealPolynomial.eval (C.slab.lower : ℝ))
      (p.toRealPolynomial.eval (C.slab.upper : ℝ)) from ⟨hlo.le,hhi.le⟩)
  have hbl : (C.slab.lower : ℝ) < beta := by
    apply lt_of_le_of_ne hmem.1
    intro he
    rw [he] at hlo
    linarith
  have hbu : beta < (C.slab.upper : ℝ) := by
    apply lt_of_le_of_ne hmem.2
    intro he
    rw [he] at hzero
    linarith
  have h1 : (1 : ℝ) < (C.slab.lower : ℝ) := by exact_mod_cast hg.2.1
  exact ⟨beta,h1.trans hbl,hbl,hbu,hzero⟩

theorem slab_rational_parameter_real_vectors {n : ℕ}
    (S : SlabCoercivityCertificate n) (H : Matrix (Fin n) (Fin n) ℚ)
    (hs : S.check H = true) (t : ℚ) (ht : S.lower ≤ t ∧ t ≤ S.upper)
    (v : Fin n → ℝ) :
    (S.margin : ℝ)*realSquareNorm v ≤ realMatrixEnergy (rationalMatrixReal H) v+
      (S.tau : ℝ)*(realEvaluation (t : ℝ) v)^2 := by
  let M := H+S.tau • powerGram n t-S.margin • (1 : Matrix (Fin n) (Fin n) ℚ)
  have hH : H.transpose = H := by
    have hh := (of_decide_eq_true (of_decide_eq_true hs).2.2.2.1).1
    change (H+S.tau • powerGram n S.midpoint).transpose = H+S.tau • powerGram n S.midpoint at hh
    have hg : (powerGram n S.midpoint).transpose = powerGram n S.midpoint := by
      ext i j;simp [powerGram,Nat.add_comm]
    rw [Matrix.transpose_add,Matrix.transpose_smul,hg] at hh
    exact add_right_cancel hh
  have hsym : M.transpose = M := by
    dsimp [M]
    simp only [Matrix.transpose_sub,Matrix.transpose_add,Matrix.transpose_smul,
      Matrix.transpose_one,hH]
    congr 2
    ext i j
    simp [powerGram,Nat.add_comm]
  have hpsd : M.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · change M.conjTranspose = M
      ext i j
      simp only [Matrix.conjTranspose_apply,star_trivial]
      exact congrArg (fun N => N i j) hsym
    · intro q
      have h := S.coercivity H hs t ht q
      have he : energy M q = energy H q+S.tau*(powerEvaluation t q)^2-S.margin*squareNorm q := by
        dsimp [M]
        simp [energy,Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,
          dotProduct_sub,dotProduct_add,dotProduct_smul,smul_eq_mul]
        rw [← energy_powerGram]
        simp [energy,squareNorm,dotProduct,pow_two]
      change 0 ≤ energy M q
      rw [he]
      linarith
  have hr := rational_psd_real_nonneg M hpsd v
  dsimp [M] at hr
  rw [rationalMatrixReal_sub,rationalMatrixReal_add,rationalMatrixReal_smul,
    rationalMatrixReal_smul,rationalMatrixReal_one,rationalMatrixReal_powerGram,
    real_energy_sub,real_energy_add,real_energy_smul,real_energy_smul,realPrincipalGram_energy,
    complexPowerEvaluation_real,Complex.normSq_ofReal] at hr
  have hi : realMatrixEnergy (1 : Matrix (Fin n) (Fin n) ℝ) v = realSquareNorm v := by
    simp [realMatrixEnergy,realSquareNorm,dotProduct,pow_two]
  rw [hi] at hr
  nlinarith

theorem slab_real_parameter_real_vectors {n : ℕ}
    (S : SlabCoercivityCertificate n) (H : Matrix (Fin n) (Fin n) ℚ)
    (hs : S.check H = true) (beta : ℝ)
    (hb : (S.lower : ℝ) ≤ beta ∧ beta ≤ (S.upper : ℝ)) (v : Fin n → ℝ) :
    (S.margin : ℝ)*realSquareNorm v ≤ realMatrixEnergy (rationalMatrixReal H) v+
      (S.tau : ℝ)*(realEvaluation beta v)^2 := by
  have hq : ∀ t : ℚ, S.lower ≤ t → t ≤ S.upper →
      (S.margin : ℝ)*realSquareNorm v ≤ realMatrixEnergy (rationalMatrixReal H) v+
        (S.tau : ℝ)*(realEvaluation (t : ℝ) v)^2 := by
    intro t hl hu
    exact slab_rational_parameter_real_vectors S H hs t ⟨hl,hu⟩ v
  have horder := (of_decide_eq_true hs).1
  by_cases hl : beta = (S.lower : ℝ)
  · subst beta;exact hq S.lower le_rfl horder
  by_cases hu : beta = (S.upper : ℝ)
  · subst beta;exact hq S.upper horder le_rfl
  have hl' : (S.lower : ℝ) < beta := lt_of_le_of_ne hb.1 (Ne.symm hl)
  have hu' : beta < (S.upper : ℝ) := lt_of_le_of_ne hb.2 hu
  let f : ℝ → ℝ := fun t => realMatrixEnergy (rationalMatrixReal H) v+
    (S.tau : ℝ)*(realEvaluation t v)^2-(S.margin : ℝ)*realSquareNorm v
  have hcont : ContinuousAt f beta := by unfold f realEvaluation;fun_prop
  by_contra h
  have hn : f beta < 0 := by dsimp [f];linarith
  have hev := hcont.eventually_lt continuousAt_const hn
  obtain ⟨e,he,hball⟩ := Metric.eventually_nhds_iff.mp hev
  let l := max (S.lower : ℝ) (beta-e/2)
  let u := min (S.upper : ℝ) (beta+e/2)
  have hlb : l < beta := max_lt hl' (by linarith)
  have hbu : beta < u := lt_min hu' (by linarith)
  obtain ⟨q,hql,hqu⟩ := exists_rat_btwn (hlb.trans hbu)
  have hql' : (S.lower : ℝ) < (q : ℝ) := (le_max_left _ _).trans_lt hql
  have hqu' : (q : ℝ) < (S.upper : ℝ) := hqu.trans_le (min_le_left _ _)
  have hqlo : beta-e/2 < (q : ℝ) := (le_max_right _ _).trans_lt hql
  have hqhi : (q : ℝ) < beta+e/2 := hqu.trans_le (min_le_right _ _)
  have hd : dist (q : ℝ) beta < e := by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith
  have hbad := hball hd
  have hgood := hq q (by exact_mod_cast hql'.le) (by exact_mod_cast hqu'.le)
  dsimp [f] at hbad
  linarith

theorem GreedyBoundCertificate.real_stein_decrease {rel : List ℤ}
    (C : GreedyBoundCertificate rel) (hc : C.check = true) (v : Fin rel.length → ℝ) :
    (C.stein.margin : ℝ)*realSquareNorm v ≤
      realMatrixEnergy (rationalMatrixReal C.stein.form) v-
        realMatrixEnergy (rationalMatrixReal C.stein.form) ((realGreedyCompanion rel).mulVec v) := by
  have hs := of_decide_eq_true (C.checked hc).2.2.1
  let A := greedyBoundMatrix rel
  let M := C.stein.form-A.transpose*C.stein.form*A-C.stein.margin • (1 : Matrix (Fin rel.length) (Fin rel.length) ℚ)
  have hm : M = C.stein.factor.transpose*Matrix.diagonal C.stein.weights*C.stein.factor := by
    dsimp [M,A]
    rw [hs.2.2.2]
    abel
  have hdiag : (Matrix.diagonal C.stein.weights).PosSemidef := Matrix.PosSemidef.diagonal hs.2.2.1
  have hpsd : M.PosSemidef := by
    rw [hm]
    have h := hdiag.conjTranspose_mul_mul_same C.stein.factor
    have he : C.stein.factor.conjTranspose = C.stein.factor.transpose := by
      ext i j;simp [Matrix.conjTranspose_apply]
    rwa [he] at h
  have h := rational_psd_real_nonneg M hpsd v
  dsimp [M] at h
  rw [rationalMatrixReal_sub,rationalMatrixReal_sub,rationalMatrixReal_mul,
    rationalMatrixReal_mul,rationalMatrixReal_transpose,rationalMatrixReal_smul,
    rationalMatrixReal_one,real_energy_sub,real_energy_sub,real_energy_congruence,real_energy_smul] at h
  have hi : realMatrixEnergy (1 : Matrix (Fin rel.length) (Fin rel.length) ℝ) v = realSquareNorm v := by
    simp [realMatrixEnergy,realSquareNorm,dotProduct,pow_two]
  rw [hi] at h
  exact sub_nonneg.mp h

theorem GreedyBoundCertificate.no_expanding_kernel_eigenvector {rel : List ℤ}
    (C : GreedyBoundCertificate rel) (hc : C.check = true) (beta : ℝ) (hb1 : 1 < beta)
    (hb : (C.slab.lower : ℝ) ≤ beta ∧ beta ≤ (C.slab.upper : ℝ))
    (v : Fin rel.length → ℝ) (hv : v ≠ 0)
    (heig : (realGreedyCompanion rel).mulVec v = beta • v)
    (hker : realEvaluation beta v = 0) : False := by
  have hslab := slab_real_parameter_real_vectors C.slab C.stein.form (C.checked hc).2.2.2 beta hb v
  rw [hker] at hslab
  have hdef := C.real_stein_decrease hc v
  rw [heig,realMatrixEnergy_smul] at hdef
  have hn := realSquareNorm_pos v hv
  have hmargin : (0 : ℝ) < (C.slab.margin : ℝ) := by
    exact_mod_cast (of_decide_eq_true (C.checked hc).2.2.2).2.2.1
  have hepsilon : (0 : ℝ) < (C.stein.margin : ℝ) := by
    exact_mod_cast (of_decide_eq_true (C.checked hc).2.2.1).2.1
  have hh : 0 < realMatrixEnergy (rationalMatrixReal C.stein.form) v := by
    nlinarith
  have hmult := mul_pos (show 0 < beta^2-1 by nlinarith) hh
  nlinarith

theorem GreedyBoundCertificate.real_kernel_eigenvalue_contracts {rel : List ℤ}
    (C : GreedyBoundCertificate rel) (hc : C.check = true) (beta gamma : ℝ)
    (hb : (C.slab.lower : ℝ) ≤ beta ∧ beta ≤ (C.slab.upper : ℝ))
    (v : Fin rel.length → ℝ) (hv : v ≠ 0)
    (heig : (realGreedyCompanion rel).mulVec v = gamma • v)
    (hker : realEvaluation beta v = 0) : |gamma| < 1 := by
  have hslab := slab_real_parameter_real_vectors C.slab C.stein.form (C.checked hc).2.2.2 beta hb v
  rw [hker] at hslab
  have hdef := C.real_stein_decrease hc v
  rw [heig,realMatrixEnergy_smul] at hdef
  have hn := realSquareNorm_pos v hv
  have hm : (0 : ℝ) < (C.slab.margin : ℝ) := by
    exact_mod_cast (of_decide_eq_true (C.checked hc).2.2.2).2.2.1
  have he : (0 : ℝ) < (C.stein.margin : ℝ) := by
    exact_mod_cast (of_decide_eq_true (C.checked hc).2.2.1).2.1
  have hh : 0 < realMatrixEnergy (rationalMatrixReal C.stein.form) v := by nlinarith
  have hg : gamma^2 < 1 := by
    by_contra h
    have hmult := mul_nonneg (show 0 ≤ gamma^2-1 by linarith) hh.le
    nlinarith
  nlinarith [sq_abs gamma,abs_nonneg gamma]

/- The real and imaginary parts of a complex eigenvector rotate together.
The mixed terms cancel before any positivity argument is used. -/
theorem real_energy_rotation {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin n → ℝ) (a b : ℝ) :
    realMatrixEnergy H (a • x - b • y) +
      realMatrixEnergy H (b • x + a • y) =
    (a^2+b^2)*(realMatrixEnergy H x+realMatrixEnergy H y) := by
  simp only [realMatrixEnergy,Matrix.mulVec,dotProduct,Pi.sub_apply,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  simp only [← Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem GreedyBoundCertificate.kernel_rotation_contracts {rel : List ℤ}
    (C : GreedyBoundCertificate rel) (hc : C.check = true) (beta a b : ℝ)
    (hb : (C.slab.lower : ℝ) ≤ beta ∧ beta ≤ (C.slab.upper : ℝ))
    (x y : Fin rel.length → ℝ) (hne : x ≠ 0 ∨ y ≠ 0)
    (hx : (realGreedyCompanion rel).mulVec x = a • x - b • y)
    (hy : (realGreedyCompanion rel).mulVec y = b • x + a • y)
    (hkx : realEvaluation beta x = 0) (hky : realEvaluation beta y = 0) :
    a^2+b^2 < 1 := by
  have sx := slab_real_parameter_real_vectors C.slab C.stein.form
    (C.checked hc).2.2.2 beta hb x
  have sy := slab_real_parameter_real_vectors C.slab C.stein.form
    (C.checked hc).2.2.2 beta hb y
  rw [hkx] at sx
  rw [hky] at sy
  have dx := C.real_stein_decrease hc x
  have dy := C.real_stein_decrease hc y
  rw [hx] at dx
  rw [hy] at dy
  have hr := real_energy_rotation (rationalMatrixReal C.stein.form) x y a b
  have hn : 0 < realSquareNorm x + realSquareNorm y := by
    rcases hne with h | h
    · exact add_pos_of_pos_of_nonneg (realSquareNorm_pos x h)
        (by unfold realSquareNorm; positivity)
    · exact add_pos_of_nonneg_of_pos (by unfold realSquareNorm; positivity)
        (realSquareNorm_pos y h)
  have hm : (0 : ℝ) < (C.slab.margin : ℝ) := by
    exact_mod_cast (of_decide_eq_true (C.checked hc).2.2.2).2.2.1
  have he : (0 : ℝ) < (C.stein.margin : ℝ) := by
    exact_mod_cast (of_decide_eq_true (C.checked hc).2.2.1).2.1
  have hp := mul_pos hm hn
  have hd := mul_pos he hn
  have hh : 0 < realMatrixEnergy (rationalMatrixReal C.stein.form) x +
      realMatrixEnergy (rationalMatrixReal C.stein.form) y := by nlinarith
  by_contra h
  have ht := mul_nonneg (show 0 ≤ a^2+b^2-1 by linarith) hh.le
  nlinarith

theorem GreedyBoundCertificate.complex_kernel_eigenvalue_contracts {rel : List ℤ}
    (C : GreedyBoundCertificate rel) (hc : C.check = true) (beta : ℝ) (gamma : ℂ)
    (hb : (C.slab.lower : ℝ) ≤ beta ∧ beta ≤ (C.slab.upper : ℝ))
    (v : Fin rel.length → ℂ) (hv : v ≠ 0)
    (heig : Matrix.mulVec (fun i j => (greedyBoundMatrix rel i j : ℂ)) v = gamma • v)
    (hker : (∑ i, v i * (beta : ℂ)^i.val) = 0) : ‖gamma‖ < 1 := by
  let x : Fin rel.length → ℝ := fun i => (v i).re
  let y : Fin rel.length → ℝ := fun i => (v i).im
  have hx : (realGreedyCompanion rel).mulVec x = gamma.re • x - gamma.im • y := by
    funext i
    have h := congrArg Complex.re (congrFun heig i)
    simpa [realGreedyCompanion,rationalMatrixReal,Matrix.mulVec,dotProduct,
      Complex.mul_re,x,y] using h
  have hy : (realGreedyCompanion rel).mulVec y = gamma.im • x + gamma.re • y := by
    funext i
    have h := congrArg Complex.im (congrFun heig i)
    simpa [realGreedyCompanion,rationalMatrixReal,Matrix.mulVec,dotProduct,
      Complex.mul_im,x,y,add_comm] using h
  have hkx : realEvaluation beta x = 0 := by
    have h := congrArg Complex.re hker
    simpa [realEvaluation,x,Complex.mul_re,← Complex.ofReal_pow] using h
  have hky : realEvaluation beta y = 0 := by
    have h := congrArg Complex.im hker
    simpa [realEvaluation,y,Complex.mul_im,← Complex.ofReal_pow] using h
  have hn : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push_neg at h
    apply hv
    funext i
    apply Complex.ext
    · exact congrFun h.1 i
    · exact congrFun h.2 i
  have hr := C.kernel_rotation_contracts hc beta gamma.re gamma.im hb x y hn hx hy hkx hky
  have hs : ‖gamma‖^2 = gamma.re^2 + gamma.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    ring
  nlinarith [norm_nonneg gamma]

theorem companion_complex_evaluation_eigen (rel : List ℤ) (hn : 0 < rel.length)
    (z : ℂ)
    (hz : z^rel.length = ∑ i : Fin rel.length, (rel.getD i.val 0 : ℂ)*z^i.val)
    (v : Fin rel.length → ℂ) :
    (∑ i, (Matrix.mulVec (fun i j => (greedyBoundMatrix rel i j : ℂ)) v) i*z^i.val) =
      z*(∑ i, v i*z^i.val) := by
  simp only [Matrix.mulVec,dotProduct,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have h : (∑ i : Fin rel.length,
      ((greedyBoundMatrix rel i j : ℂ)*v j)*z^i.val) =
      v j*(∑ i : Fin rel.length, (greedyBoundMatrix rel i j : ℂ)*z^i.val) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [h,companion_evaluation_column rel hn z hz j]
  ring

theorem greedyBoundMatrix_charpoly (rel : List ℤ) :
    (greedyBoundMatrix rel).charpoly = (quotientRelationPolynomial rel).toPolynomial := by
  unfold greedyBoundMatrix
  change ((Foundations.Spectral.betaCompanionMatrix
    ⟨rel.length,rel.map Neg.neg⟩).map (Int.castRingHom ℚ)).charpoly = _
  rw [Matrix.charpoly_map,Foundations.Spectral.betaCompanionMatrix_charpoly,
    quotientRelationPolynomial_eq]
  simp [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_sum,Polynomial.map_mul,
    zcoeff,List.getD_eq_getElem?_getD,List.getElem?_map]

theorem GreedyBoundCertificate.other_root_contracts {rel : List ℤ}
    (C : GreedyBoundCertificate rel) (hc : C.check = true) (beta : ℝ)
    (hb : (C.slab.lower : ℝ) ≤ beta ∧ beta ≤ (C.slab.upper : ℝ))
    (hbeta : (quotientRelationPolynomial rel).toPolynomial.eval₂ (algebraMap ℚ ℝ) beta = 0)
    (gamma : ℂ)
    (hgamma : (quotientRelationPolynomial rel).toPolynomial.eval₂ (algebraMap ℚ ℂ) gamma = 0)
    (hne : gamma ≠ (beta : ℂ)) : ‖gamma‖ < 1 := by
  classical
  let A : Matrix (Fin rel.length) (Fin rel.length) ℂ :=
    (greedyBoundMatrix rel).map (algebraMap ℚ ℂ)
  have hroot : A.charpoly.eval gamma = 0 := by
    rw [Matrix.charpoly_map,greedyBoundMatrix_charpoly,Polynomial.eval_map]
    exact hgamma
  have hdet : (gamma • (1 : Matrix (Fin rel.length) (Fin rel.length) ℂ)-A).det = 0 := by
    have h := (Matrix.eval_charpoly A gamma).symm.trans hroot
    change (Matrix.diagonal (fun _ => gamma)-A).det = 0 at h
    simpa [Matrix.smul_one_eq_diagonal] using h
  obtain ⟨v,hv,hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have heig : A.mulVec v = gamma • v := by
    have h : gamma • v - A.mulVec v = 0 := by
      simpa [Matrix.sub_mulVec,Matrix.smul_mulVec] using hv0
    exact (sub_eq_zero.mp h).symm
  have hbe : (beta : ℂ)^rel.length =
      ∑ i : Fin rel.length, (rel.getD i.val 0 : ℂ)*(beta : ℂ)^i.val := by
    have h := quotientRelationPolynomial_root_eq rel beta hbeta
    exact_mod_cast h
  have he := companion_complex_evaluation_eigen rel (C.checked hc).1 (beta : ℂ) hbe v
  change (∑ i, (A.mulVec v) i*(beta : ℂ)^i.val) = _ at he
  rw [heig] at he
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum] at he
  have hker : (∑ i, v i*(beta : ℂ)^i.val) = 0 := by
    have h : (gamma-(beta : ℂ))*(∑ i, v i*(beta : ℂ)^i.val) = 0 := by
      rw [sub_mul,he,sub_self]
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  exact C.complex_kernel_eigenvalue_contracts hc beta gamma hb v hv heig hker

end Foundations.Substitutions
