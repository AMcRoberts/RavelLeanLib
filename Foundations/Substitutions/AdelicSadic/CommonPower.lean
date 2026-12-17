/- Ravel Project, various models
Dan Rust's common-matrix S-adic family. Generalize the local power
argument from SadicDegreeOne to every nonsingular matrix. -/
import Foundations.Substitutions.Dynamics.SAdicCommonMatrix
import Foundations.Substitutions.Dynamics.LatticeNoTrap
import Foundations.Substitutions.Dynamics.PisotResolution

namespace PisotSpec.AdelicSadic
open Matrix Polynomial PisotSpec.Subst
noncomputable section

structure Family (d : ℕ) where
  ι : Type*
  [fintypeι : Fintype ι]
  [nonemptyι : Nonempty ι]
  subst : ι → Subst d
  mat : Matrix (Fin d) (Fin d) ℤ
  beta : ℝ
  ell : Fin d → ℝ
  same_mat : ∀ s : ι, (subst s).mat = mat
  nonsingular : mat.det ≠ 0
  pisot : IsPisotPoly mat.charpoly beta
  lengths : ∀ s : ι, (subst s).LengthVec beta ell

attribute [instance] Family.fintypeι Family.nonemptyι

theorem Family.irreducible {d : ℕ} (F : Family d) :
    Irreducible ((F.mat.map (Int.castRingHom ℚ)).charpoly) := by
  have h0 : F.mat.charpoly.coeff 0 ≠ 0 := by
    intro e
    exact F.nonsingular (by rw [det_eq_sign_charpoly_coeff,e,mul_zero])
  rw [charpoly_map]
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    F.pisot.1.isPrimitive).mp (irreducible_of_pisot F.pisot h0)

private lemma isRoot_charpoly_of_pisot {d : ℕ} {M : Matrix (Fin d) (Fin d) ℤ} {β : ℝ}
    (hP : IsPisotPoly M.charpoly β) :
    (M.charpoly.map (Int.castRingHom ℂ)).IsRoot (β : ℂ) := by
  have hne : (M.charpoly.map (Int.castRingHom ℂ)) ≠ 0 := (hP.1.map _).ne_zero
  exact (Polynomial.rootMultiplicity_pos hne).mp (by rw [hP.2.2.1]; exact zero_lt_one)

private lemma mulVec_pow_eigenvector {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (v : Fin d → ℂ) (μ : ℂ) (hv : A *ᵥ v = μ • v) :
    ∀ L : ℕ, (A ^ L) *ᵥ v = (μ ^ L) • v := by
  intro L
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, ih, smul_smul, ← pow_succ']

/-- For any `0 < L`, `(F.mat ^ L).charpoly` is a Pisot polynomial with Pisot root `F.beta ^ L`. -/
theorem isPisotPoly_mat_pow {d : ℕ} [NeZero d] (F : Family d)
    {L : ℕ} (hL : 0 < L) :
    IsPisotPoly (F.mat ^ L).charpoly (F.beta ^ L) := by
  classical
  have hβ1 : 1 < F.beta := F.pisot.2.1
  have hβpow1 : 1 < F.beta ^ L := one_lt_pow₀ hβ1 hL.ne'
  set A : Matrix (Fin d) (Fin d) ℂ := F.mat.map (Int.castRingHom ℂ)
  have hA_cp : A.charpoly = F.mat.charpoly.map (Int.castRingHom ℂ) := Matrix.charpoly_map _ _
  have hAL_map : (F.mat ^ L).charpoly.map (Int.castRingHom ℂ) = (A ^ L).charpoly := by
    rw [← Matrix.charpoly_map]
    congr 1
    exact (Int.castRingHom ℂ).mapMatrix.map_pow F.mat L
  have hsepQ : ((F.mat.map (Int.castRingHom ℚ)).charpoly).Separable :=
    F.irreducible.separable
  have hmapQ : ((F.mat.map (Int.castRingHom ℚ)).charpoly).map (algebraMap ℚ ℂ) = A.charpoly := by
    rw [Matrix.charpoly_map, Polynomial.map_map, hA_cp]
    rfl
  have hsepC : A.charpoly.Separable := by
    rw [← hmapQ]
    exact hsepQ.map
  have hnodup : A.charpoly.roots.Nodup := Polynomial.nodup_roots hsepC
  have hspl : A.charpoly.Splits := IsAlgClosed.splits A.charpoly
  have hcard_roots : A.charpoly.roots.card = d := by
    rw [Polynomial.splits_iff_card_roots.mp hspl, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hcard_finset : A.charpoly.roots.toFinset.card = d := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard_roots]
  let e : Fin d ≃ A.charpoly.roots.toFinset :=
    (Fintype.equivFinOfCardEq (by simpa using hcard_finset)).symm
  let μ : Fin d → ℂ := fun i => (e i).1
  have hμ_inj : Function.Injective μ := by
    intro i j hij
    exact e.injective (Subtype.ext hij)
  have hμ_root : ∀ i : Fin d, A.charpoly.IsRoot (μ i) := fun i => by
    have hm : μ i ∈ A.charpoly.roots := Multiset.mem_toFinset.mp (e i).2
    exact (Polynomial.mem_roots (A.charpoly_monic.ne_zero)).mp hm
  have heig : ∀ i : Fin d, ∃ v : Fin d → ℂ, v ≠ 0 ∧ A *ᵥ v = μ i • v := by
    intro i
    have hdet : (Matrix.scalar (Fin d) (μ i) - A).det = 0 := by
      rw [← Matrix.eval_charpoly]
      exact hμ_root i
    obtain ⟨v, hv0, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    refine ⟨v, hv0, ?_⟩
    rw [Matrix.sub_mulVec, sub_eq_zero, Matrix.scalar_apply, Matrix.diagonal_const_mulVec] at hker
    exact hker.symm
  let v : Fin d → (Fin d → ℂ) := fun i => (heig i).choose
  have hv_ne : ∀ i : Fin d, v i ≠ 0 := fun i => (heig i).choose_spec.1
  have hv_eq : ∀ i : Fin d, A *ᵥ v i = μ i • v i := fun i => (heig i).choose_spec.2
  let f : Module.End ℂ (Fin d → ℂ) := Matrix.toLin' A
  have hf_eig : ∀ i : Fin d, f (v i) = μ i • v i := fun i => by
    simpa [f, Matrix.toLin'_apply] using hv_eq i
  have hli : LinearIndependent ℂ v := by
    refine Module.End.eigenvectors_linearIndependent' f μ hμ_inj v (fun i => ?_)
    exact ⟨Module.End.mem_genEigenspace_one.mpr (hf_eig i), hv_ne i⟩
  let b : Module.Basis (Fin d) ℂ (Fin d → ℂ) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hb_apply : ∀ i : Fin d, b i = v i := fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli (by simp)) i
  have hAL_mat : LinearMap.toMatrix b b (Matrix.toLin' (A ^ L)) =
      Matrix.diagonal (fun i => μ i ^ L) := by
    ext j i
    rw [LinearMap.toMatrix_apply, hb_apply i, Matrix.toLin'_apply,
      mulVec_pow_eigenvector A (v i) (μ i) (hv_eq i) L, map_smul, ← hb_apply i, b.repr_self,
      Finsupp.smul_single, smul_eq_mul, mul_one]
    by_cases hij : i = j
    · subst hij; simp [Matrix.diagonal]
    · simp [Matrix.diagonal, Ne.symm hij]
  have hAL_cp : (A ^ L).charpoly = ∏ i : Fin d, (Polynomial.X - Polynomial.C (μ i ^ L)) := by
    have h0 : LinearMap.toMatrix (Pi.basisFun ℂ (Fin d)) (Pi.basisFun ℂ (Fin d))
        (Matrix.toLin' (A ^ L)) = A ^ L := by
      ext j i
      rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Matrix.toLin'_apply,
        Pi.basisFun_repr, Matrix.mulVec_single]
      simp
    have h1 : (A ^ L).charpoly = (Matrix.toLin' (A ^ L)).charpoly := by
      conv_lhs => rw [← h0, LinearMap.charpoly_toMatrix]
    have h2 : (Matrix.toLin' (A ^ L)).charpoly =
        (LinearMap.toMatrix b b (Matrix.toLin' (A ^ L))).charpoly :=
      (LinearMap.charpoly_toMatrix (Matrix.toLin' (A ^ L)) b).symm
    rw [h1, h2, hAL_mat, Matrix.charpoly_diagonal]
  have hβ_root : (F.beta : ℂ) ∈ A.charpoly.roots := by
    rw [hA_cp]
    exact (Polynomial.mem_roots (F.pisot.1.map _).ne_zero).mpr (isRoot_charpoly_of_pisot F.pisot)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, μ i₀ = (F.beta : ℂ) := by
    have hm : (F.beta : ℂ) ∈ A.charpoly.roots.toFinset := Multiset.mem_toFinset.mpr hβ_root
    obtain ⟨i₀, hi₀⟩ := e.surjective ⟨(F.beta : ℂ), hm⟩
    exact ⟨i₀, congrArg Subtype.val hi₀⟩
  have hsmall : ∀ i : Fin d, i ≠ i₀ → ‖μ i ^ L‖ < 1 := fun i hi => by
    have hneβ : μ i ≠ (F.beta : ℂ) := fun heq => hi (hμ_inj (heq.trans hi₀.symm))
    have hm : μ i ∈ (F.mat.charpoly.map (Int.castRingHom ℂ)).roots := by
      rw [← hA_cp]
      exact Multiset.mem_toFinset.mp (e i).2
    have hlt1 : ‖μ i‖ < 1 := F.pisot.2.2.2 (μ i) hm hneβ
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hlt1 hL.ne'
  have hne_pow : ∀ i : Fin d, i ≠ i₀ → μ i ^ L ≠ ((F.beta ^ L : ℝ) : ℂ) := fun i hi heq => by
    have h1 : ‖μ i ^ L‖ < 1 := hsmall i hi
    have h2 : 1 < ‖((F.beta ^ L : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_trans zero_lt_one hβpow1)]
      exact hβpow1
    linarith [heq ▸ h1]
  refine ⟨Matrix.charpoly_monic _, hβpow1, ?_, ?_⟩
  · rw [hAL_map, hAL_cp]
    let rest := ∏ i ∈ Finset.univ.erase i₀, (Polynomial.X - Polynomial.C (μ i ^ L))
    have hsplit : (∏ i : Fin d, (Polynomial.X - Polynomial.C (μ i ^ L))) =
        (Polynomial.X - Polynomial.C (μ i₀ ^ L)) * rest := by
      simpa [rest] using (Finset.mul_prod_erase Finset.univ
        (fun i => Polynomial.X - Polynomial.C (μ i ^ L)) (Finset.mem_univ i₀)).symm
    have hrest_ne : rest ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
    have hprod_ne : (Polynomial.X - Polynomial.C (μ i₀ ^ L)) * rest ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero _) hrest_ne
    have hrest_not_root : ¬ rest.IsRoot ((F.beta ^ L : ℝ) : ℂ) := by
      rw [Polynomial.IsRoot, Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
      have hine : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      simpa [sub_eq_zero] using (hne_pow i hine).symm
    rw [hsplit, Polynomial.rootMultiplicity_mul hprod_ne,
      Polynomial.rootMultiplicity_eq_zero hrest_not_root, add_zero, hi₀]
    rw [← Complex.ofReal_pow]
    exact Polynomial.rootMultiplicity_X_sub_C.trans (if_pos rfl)
  · intro z hz hzne
    rw [hAL_map, hAL_cp] at hz
    have hne_prod : (∏ i : Fin d, (Polynomial.X - Polynomial.C (μ i ^ L))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
    rw [Polynomial.mem_roots hne_prod, Polynomial.IsRoot, Polynomial.eval_prod] at hz
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
    have hzeq : z = μ i ^ L := sub_eq_zero.mp (by simpa using hi)
    have hine : i ≠ i₀ := by
      rintro rfl
      apply hzne
      rw [hzeq, hi₀]
      push_cast; rfl
    rw [hzeq]
    exact hsmall i hine

/-- For any `0 < L`, `((F.mat ^ L).map (Int.castRingHom ℚ)).charpoly` is irreducible over `ℚ`. -/
theorem irreducible_mat_pow {d : ℕ} [NeZero d] (F : Family d)
    {L : ℕ} (hL : 0 < L) :
    Irreducible (((F.mat ^ L).map (Int.castRingHom ℚ)).charpoly) := by
  have hdet : (F.mat ^ L).det ≠ 0 := by
    rw [Matrix.det_pow]
    exact pow_ne_zero L F.nonsingular
  have hc0 : (F.mat ^ L).charpoly.coeff 0 ≠ 0 := by
    intro h
    exact hdet (by rw [Matrix.det_eq_sign_charpoly_coeff, h, mul_zero])
  rw [Matrix.charpoly_map]
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (Matrix.charpoly_monic _).isPrimitive).mp
      (irreducible_of_pisot (isPisotPoly_mat_pow F hL) hc0)


namespace Family
variable {d : ℕ} (F : Family d)
def block (w : List F.ι) := SAdicCommonMatrix.product (w.map F.subst)

theorem block_mat (w : List F.ι) : (F.block w).mat = F.mat ^ w.length := by
  unfold block
  rw [SAdicCommonMatrix.product_mat F.mat,List.length_map]
  rintro s hs
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
  exact F.same_mat i

theorem block_det (w : List F.ι) : (F.block w).mat.det ≠ 0 := by
  rw [block_mat,det_pow]
  exact pow_ne_zero _ F.nonsingular

theorem block_length (w : List F.ι) : (F.block w).LengthVec (F.beta^w.length) F.ell := by
  refine ⟨(F.lengths (Classical.arbitrary F.ι)).1,fun i => ?_⟩
  rw [block_mat,mul_comm]
  have e := ResetBranching.length_pow (F.lengths (Classical.arbitrary F.ι)) w.length
    (Pi.single i 1)
  rw [F.same_mat,ResetBranching.length_single] at e
  simp only [Matrix.mulVec_single] at e
  simpa [NonunitReturnSeparation.observedLength,Matrix.mulVec,dotProduct,Pi.single_apply] using e.symm

theorem block_pisot [NeZero d] (w : List F.ι) (hw : w ≠ []) :
    IsPisotPoly (F.block w).mat.charpoly (F.beta ^ w.length) := by
  rw [block_mat]
  exact isPisotPoly_mat_pow F (List.length_pos_of_ne_nil hw)
end Family
end
end PisotSpec.AdelicSadic
