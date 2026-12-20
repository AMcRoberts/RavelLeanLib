/- Ravel Project, various models
**Weil Purity from Rosati Positivity (Bottleneck 2a of Stage 1).**

Proves Weil's purity theorem (`‖λ‖² = q`) purely algebraically from a positive-definite
Rosati anti-involution on a finite-dimensional `ℚ`-algebra `B`:

* `real_quadForm_pos_of_rat_posDef`: Sylvester/orthogonal diagonalization over `ℚ` extends
  positive definiteness of a symmetric bilinear form from `Fin d → ℚ` to `Fin d → ℝ`.
* `weil_purity_of_rosati`: given a finite-dimensional `ℚ`-algebra `B` with Rosati anti-involution
  `ros`, symmetric positive-definite trace `tr`, and `F ∈ B` satisfying `F * ros F = q • 1`
  (`0 < q`) and `F * ros F = ros F * F`, every complex root `λ` of
  `(minpoly ℚ F).map (algebraMap ℚ ℂ)` satisfies `‖λ‖ ^ 2 = (q : ℝ)`.
* `weil_purity_of_rosati_rep`: for any `ℚ`-linear ring homomorphism
  `ρ : B →+* Module.End K V` over a `ℚ`-field `K` (such as `K = ℚ_[p]`) and any `φ : K →+* ℂ`,
  every root `z` of `(ρ F).charpoly.map φ` satisfies `‖z‖ ^ 2 = (q : ℝ)`.
-/
import Mathlib
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open Polynomial
open scoped BigOperators

section PositiveDefiniteExtension

/-- Extending a positive-definite symmetric bilinear form from `Fin d → ℚ` to `Fin d → ℝ`
via an orthogonal `ℚ`-basis (`LinearMap.BilinForm.exists_orthogonal_basis`). -/
theorem real_quadForm_pos_of_rat_posDef {d : ℕ} (M : Matrix (Fin d) (Fin d) ℚ)
    (hsym : M.IsSymm)
    (hpos : ∀ u : Fin d → ℚ, u ≠ 0 → 0 < ∑ i, ∑ j, u i * u j * M i j) :
    ∀ x : Fin d → ℝ, x ≠ 0 →
      0 < ∑ i, ∑ j, x i * x j * (M i j : ℝ) := by
  let B : LinearMap.BilinForm ℚ (Fin d → ℚ) := Matrix.toBilin' M
  have hB_apply : ∀ u v : Fin d → ℚ, B u v = ∑ i, ∑ j, u i * v j * M i j := by
    intro u v
    rw [Matrix.toBilin'_apply']
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hBsym : LinearMap.IsSymm B :=
    ⟨fun u v => by
      rw [hB_apply, hB_apply, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hM : M j i = M i j := congrFun (congrFun hsym i) j
      rw [hM]; ring⟩
  obtain ⟨b₀, hortho₀⟩ := LinearMap.BilinForm.exists_orthogonal_basis hBsym
  let b : Module.Basis (Fin d) ℚ (Fin d → ℚ) :=
    b₀.reindex (finCongr (Module.finrank_fin_fun ℚ))
  have hortho : ∀ k l : Fin d, k ≠ l → B (b k) (b l) = 0 := by
    intro k l hkl
    have hne : (finCongr (Module.finrank_fin_fun ℚ)).symm k ≠
        (finCongr (Module.finrank_fin_fun ℚ)).symm l := fun h => hkl ((finCongr _).symm.injective h)
    exact hortho₀ hne
  let P : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun i j => b j i
  have hP_det : P.det ≠ 0 := by
    have hli : LinearIndependent ℚ (fun j => b j) := b.linearIndependent
    have hlin : LinearMap.ker P.mulVecLin = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro c hc
      have hsum : ∑ j, c j • b j = 0 := by
        ext i
        have hi := congrFun hc i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply, P,
          Matrix.of_apply] at hi
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hi
      exact funext fun j => (Fintype.linearIndependent_iff.mp hli c hsum) j
    intro h0
    have hinj : Function.Injective P.mulVecLin := LinearMap.ker_eq_bot.mp hlin
    have hsurj : Function.Surjective P.mulVecLin := LinearMap.surjective_of_injective hinj
    let e := LinearEquiv.ofBijective P.mulVecLin ⟨hinj, hsurj⟩
    have hu : IsUnit P.det := by
      rw [← LinearMap.det_toMatrix' (f := P.mulVecLin)]
      exact LinearEquiv.isUnit_det e (Pi.basisFun ℚ (Fin d)) (Pi.basisFun ℚ (Fin d))
    exact hu.ne_zero h0
  let Pℝ : Matrix (Fin d) (Fin d) ℝ := P.map (algebraMap ℚ ℝ)
  have hPℝ_det : Pℝ.det ≠ 0 := by
    change ((algebraMap ℚ ℝ).mapMatrix P).det ≠ 0
    rw [RingHom.map_det]
    exact Rat.cast_ne_zero.mpr hP_det
  intro x hx
  letI : Invertible Pℝ := Matrix.invertibleOfIsUnitDet Pℝ (isUnit_iff_ne_zero.mpr hPℝ_det)
  let c : Fin d → ℝ := Pℝ⁻¹.mulVec x
  have hx_eq : x = Pℝ.mulVec c := by
    simp [c, Matrix.mulVec_mulVec]
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hx
    rw [hx_eq, hc0, Matrix.mulVec_zero]
  have hPM : ∀ k l : Fin d, ∑ i, ∑ j, (P i k : ℝ) * (P j l : ℝ) * (M i j : ℝ) =
      ((B (b k) (b l) : ℚ) : ℝ) := by
    intro k l
    rw [hB_apply]
    push_cast
    rfl
  have hexpand : ∑ i, ∑ j, x i * x j * (M i j : ℝ) =
      ∑ k, c k ^ 2 * ((B (b k) (b k) : ℚ) : ℝ) := by
    have h1 : ∑ i, ∑ j, x i * x j * (M i j : ℝ) =
        ∑ i, ∑ j, ∑ k, ∑ l, c k * c l * ((P i k : ℝ) * (P j l : ℝ) * (M i j : ℝ)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hxi : x i = ∑ k, (P i k : ℝ) * c k := by
        conv_lhs => rw [hx_eq]
        simp [Matrix.mulVec, dotProduct, Pℝ]
      have hxj : x j = ∑ l, (P j l : ℝ) * c l := by
        conv_lhs => rw [hx_eq]
        simp [Matrix.mulVec, dotProduct, Pℝ]
      rw [hxi, hxj, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => by ring
    have h2 : ∑ i, ∑ j, ∑ k, ∑ l, c k * c l * ((P i k : ℝ) * (P j l : ℝ) * (M i j : ℝ)) =
        ∑ k, ∑ l, c k * c l * (∑ i, ∑ j, (P i k : ℝ) * (P j l : ℝ) * (M i j : ℝ)) := by
      -- Swap `j` past `k` and `l`, then `i` past `k` and `l`
      have swap_j : ∀ i : Fin d,
          ∑ j, ∑ k, ∑ l, c k * c l * ((P i k : ℝ) * (P j l : ℝ) * (M i j : ℝ)) =
          ∑ k, ∑ l, ∑ j, c k * c l * ((P i k : ℝ) * (P j l : ℝ) * (M i j : ℝ)) := fun i => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
      simp_rw [swap_j]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp_rw [Finset.mul_sum]
    rw [h1, h2]
    calc ∑ k, ∑ l, c k * c l * (∑ i, ∑ j, (P i k : ℝ) * (P j l : ℝ) * (M i j : ℝ))
        = ∑ k, ∑ l, c k * c l * ((B (b k) (b l) : ℚ) : ℝ) := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hPM k l]
      _ = ∑ k, c k ^ 2 * ((B (b k) (b k) : ℚ) : ℝ) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single k]
          · ring
          · intro l _ hlk
            have h0 : B (b k) (b l) = 0 := hortho k l (Ne.symm hlk)
            simp [h0]
          · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hexpand]
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, c k₀ ≠ 0 := Function.ne_iff.mp hc_ne
  have hdiag_pos : ∀ k, (0 : ℝ) < ((B (b k) (b k) : ℚ) : ℝ) := fun k => by
    exact_mod_cast (hB_apply (b k) (b k) ▸ hpos (b k) (b.ne_zero k))
  have hterm_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin d)),
      0 ≤ c k ^ 2 * ((B (b k) (b k) : ℚ) : ℝ) := fun k _ =>
    mul_nonneg (sq_nonneg _) (hdiag_pos k).le
  have hterm_pos : 0 < c k₀ ^ 2 * ((B (b k₀) (b k₀) : ℚ) : ℝ) :=
    mul_pos (sq_pos_of_ne_zero hk₀) (hdiag_pos k₀)
  exact Finset.sum_pos' hterm_nonneg ⟨k₀, Finset.mem_univ k₀, hterm_pos⟩

end PositiveDefiniteExtension

section WeilRosati

/-- A finite-dimensional `ℚ`-algebra equipped with a positive-definite Rosati anti-involution
and trace. -/
structure RosatiData (B : Type*) [Ring B] [Algebra ℚ B] where
  ros : B →ₗ[ℚ] B
  ros_one : ros 1 = 1
  ros_mul : ∀ a b, ros (a * b) = ros b * ros a
  ros_invol : ∀ a, ros (ros a) = a
  tr : B →ₗ[ℚ] ℚ
  tr_comm : ∀ a b, tr (a * b) = tr (b * a)
  tr_ros : ∀ a, tr (ros a) = tr a
  tr_pos : ∀ a, a ≠ 0 → 0 < tr (a * ros a)

section MainTheorem
variable {B : Type*} [Ring B] [Algebra ℚ B]

private theorem ros_pow (R : RosatiData B) (F : B) (n : ℕ) : R.ros (F ^ n) = (R.ros F) ^ n := by
  induction n with
  | zero => simp [R.ros_one]
  | succ n ih =>
    rw [pow_succ, R.ros_mul, ih, pow_succ']

private theorem ros_aeval (R : RosatiData B) (F : B) (g : Polynomial ℚ) :
    R.ros (aeval F g) = aeval (R.ros F) g := by
  induction g using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | monomial n a =>
    simp only [aeval_monomial, Algebra.smul_def, ← Algebra.algebraMap_eq_smul_one]
    rw [LinearMap.map_smul_of_tower, ros_pow R F n]

private theorem minpoly_coeff_zero_ne [FiniteDimensional ℚ B] (R : RosatiData B) (F : B)
    (q : ℚ) (hq : 0 < q) (hFq : F * R.ros F = q • 1) (hFcomm : F * R.ros F = R.ros F * F) :
    (minpoly ℚ F).coeff 0 ≠ 0 := by
  intro h0
  set m := minpoly ℚ F
  have hm_ne : m ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral F)
  have hX : X ∣ m := Polynomial.X_dvd_iff.mpr h0
  obtain ⟨r, hr⟩ := hX
  have hm0 : aeval F m = 0 := minpoly.aeval ℚ F
  rw [hr, map_mul, aeval_X] at hm0
  have hr0 : aeval F r = 0 := by
    have h1 := congrArg (fun x => R.ros F * x) hm0
    simp only [mul_zero, ← mul_assoc, ← hFcomm, hFq] at h1
    rw [smul_mul_assoc, one_mul] at h1
    have h2 := congrArg (fun x => q⁻¹ • x) h1
    simpa [smul_smul, inv_mul_cancel₀ hq.ne'] using h2
  have hdvd : m ∣ r := minpoly.dvd ℚ F hr0
  have hr_ne : r ≠ 0 := by
    intro hr_zero
    rw [hr_zero, mul_zero] at hr
    exact hm_ne hr
  have hle : m.natDegree ≤ r.natDegree := Polynomial.natDegree_le_of_dvd hdvd hr_ne
  have hdeg : m.natDegree = r.natDegree + 1 := by
    rw [hr, Polynomial.natDegree_X_mul hr_ne]
  omega

/-- **Every complex root `λ` of `(minpoly ℚ F).map (algebraMap ℚ ℂ)` satisfies `‖λ‖ ^ 2 = q`.** -/
theorem weil_purity_of_rosati [FiniteDimensional ℚ B] (R : RosatiData B) (F : B)
    (q : ℚ) (hq : 0 < q) (hFq : F * R.ros F = q • 1) (hFcomm : F * R.ros F = R.ros F * F) :
    ∀ z ∈ ((minpoly ℚ F).map (algebraMap ℚ ℂ)).roots, ‖z‖ ^ 2 = (q : ℝ) := by
  classical
  by_cases hnt : Nontrivial B
  swap
  · -- If `B` is subsingleton, `minpoly ℚ F = 1`, which has no roots
    haveI : Subsingleton B := not_nontrivial_iff_subsingleton.mp hnt
    have hm1 : minpoly ℚ F = 1 := minpoly.eq_one F
    rw [hm1, Polynomial.map_one, Polynomial.roots_one]
    intro z hz
    exact absurd hz (Multiset.notMem_zero z)
  haveI : Nontrivial B := hnt
  set m : Polynomial ℚ := minpoly ℚ F with hm_def
  have hm_monic : m.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral F)
  have hm_ne : m ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral F)
  have hm_pos : 0 < m.natDegree := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral F)
  set d := m.natDegree with hd_def
  set mℝ : Polynomial ℝ := m.map (algebraMap ℚ ℝ) with hmℝ_def
  have hmℝ_monic : mℝ.Monic := hm_monic.map (algebraMap ℚ ℝ)
  have hmℝ_ne : mℝ ≠ 0 := hmℝ_monic.ne_zero
  have hmℝ_deg : mℝ.natDegree = d := hm_monic.natDegree_map (algebraMap ℚ ℝ)
  -- Express `F⁻¹` as a polynomial `invP(F)` in `ℚ[X]`
  have hmc0 : m.coeff 0 ≠ 0 := minpoly_coeff_zero_ne R F q hq hFq hFcomm
  let sP : Polynomial ℚ := Polynomial.divX m
  have hm_split : m = C (m.coeff 0) + X * sP := by
    rw [add_comm]
    exact (Polynomial.X_mul_divX_add m).symm
  let invP : Polynomial ℚ := C (-(m.coeff 0)⁻¹) * sP
  have hX_invP_mod : m ∣ (X * invP - 1) := by
    refine ⟨C (-(m.coeff 0)⁻¹), ?_⟩
    have hmul : C (-(m.coeff 0)⁻¹) * C (m.coeff 0) = -1 := by
      rw [← map_mul, neg_mul, inv_mul_cancel₀ hmc0, map_neg, map_one]
    calc X * invP - 1
        = X * (C (-(m.coeff 0)⁻¹) * sP) + (-1) := by ring
      _ = X * (C (-(m.coeff 0)⁻¹) * sP) + C (-(m.coeff 0)⁻¹) * C (m.coeff 0) := by rw [hmul]
      _ = (C (m.coeff 0) + X * sP) * C (-(m.coeff 0)⁻¹) := by ring
      _ = m * C (-(m.coeff 0)⁻¹) := by rw [← hm_split]
  have hinvP_eval : aeval F invP = q⁻¹ • R.ros F := by
    have h1 : F * aeval F invP = 1 := by
      obtain ⟨w, hw⟩ := hX_invP_mod
      have hd := congrArg (aeval F) hw
      rw [map_sub, map_mul, aeval_X, map_one, map_mul, minpoly.aeval ℚ F, zero_mul] at hd
      exact sub_eq_zero.mp hd
    have h2 := congrArg (fun x => R.ros F * x) h1
    simp only [mul_one, ← mul_assoc, ← hFcomm, hFq] at h2
    rw [smul_mul_assoc, one_mul] at h2
    have h3 := congrArg (fun x => q⁻¹ • x) h2
    simpa [smul_smul, inv_mul_cancel₀ hq.ne'] using h3
  let rosP : Polynomial ℚ := C q * invP
  have hrosP_eval : aeval F rosP = R.ros F := by
    rw [map_mul, aeval_C, hinvP_eval, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_smul, mul_inv_cancel₀ hq.ne', one_smul]
  -- Check `m ∣ m.comp rosP`, `m ∣ rosP.comp rosP - X`, and `m ∣ X * rosP - C q`
  have hm_comp_rosP : m ∣ m.comp rosP := by
    rw [← minpoly.dvd_iff (x := F), Polynomial.aeval_comp, hrosP_eval, ← ros_aeval R F m,
      minpoly.aeval ℚ F, map_zero]
  have hrosP_invol : m ∣ rosP.comp rosP - X := by
    rw [← minpoly.dvd_iff (x := F), map_sub, Polynomial.aeval_comp, hrosP_eval, aeval_X,
      ← ros_aeval R F rosP, hrosP_eval, R.ros_invol, sub_self]
  have hX_rosP : m ∣ X * rosP - C q := by
    obtain ⟨w, hw⟩ := hX_invP_mod
    refine ⟨C q * w, ?_⟩
    have h1 : X * rosP - C q = C q * (X * invP - 1) := by
      simp only [rosP]; ring
    rw [h1, hw]; ring
  -- Construct the real algebra `K_ℝ = ℝ[X] ⧸ (m_ℝ)` and its `ℝ`-algebra involution `σℝ`
  let Iℝ : Ideal (Polynomial ℝ) := Ideal.span {mℝ}
  let mkℝ : Polynomial ℝ →ₐ[ℝ] (Polynomial ℝ ⧸ Iℝ) := Ideal.Quotient.mkₐ ℝ Iℝ
  have hmk_zero : ∀ f : Polynomial ℝ, mkℝ f = 0 ↔ mℝ ∣ f := by
    intro f
    change Ideal.Quotient.mk Iℝ f = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  let rosPℝ : Polynomial ℝ := rosP.map (algebraMap ℚ ℝ)
  let σAux : Polynomial ℝ →ₐ[ℝ] (Polynomial ℝ ⧸ Iℝ) := Polynomial.aeval (mkℝ rosPℝ)
  have hσAux_mk : ∀ f : Polynomial ℝ, σAux f = mkℝ (f.comp rosPℝ) := fun f => by
    induction f using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => simp [Polynomial.add_comp, map_add, ih₁, ih₂]
    | monomial n a =>
      simp only [σAux, aeval_monomial, Polynomial.monomial_comp,
        ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Algebra.algebraMap_eq_smul_one,
        Polynomial.algebraMap_eq]
      rw [← Algebra.smul_def, map_smul]
      simp [Algebra.smul_def, Polynomial.algebraMap_eq]
  have hσAux_ker : ∀ f ∈ Iℝ, σAux f = 0 := by
    intro f hf
    rw [Ideal.mem_span_singleton] at hf
    obtain ⟨g, rfl⟩ := hf
    rw [map_mul, hσAux_mk]
    have hm_zero : mkℝ (mℝ.comp rosPℝ) = 0 := by
      rw [hmk_zero]
      have hmap : mℝ.comp rosPℝ = (m.comp rosP).map (algebraMap ℚ ℝ) := by
        simp [mℝ, rosPℝ, Polynomial.map_comp]
      rw [hmap]
      exact Polynomial.map_dvd (algebraMap ℚ ℝ) hm_comp_rosP
    rw [hm_zero, zero_mul]
  let σℝ : (Polynomial ℝ ⧸ Iℝ) →ₐ[ℝ] (Polynomial ℝ ⧸ Iℝ) :=
    Ideal.Quotient.liftₐ Iℝ σAux hσAux_ker
  have hσℝ_mk : ∀ f : Polynomial ℝ, σℝ (mkℝ f) = mkℝ (f.comp rosPℝ) := fun f =>
    hσAux_mk f
  have hσℝ_X : σℝ (mkℝ X) = mkℝ rosPℝ := by
    rw [hσℝ_mk, Polynomial.X_comp]
  have hσℝ_invol : ∀ x : Polynomial ℝ ⧸ Iℝ, σℝ (σℝ x) = x := by
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change σℝ (σℝ (mkℝ f)) = mkℝ f
    rw [hσℝ_mk, hσℝ_mk, Polynomial.comp_assoc]
    have hsub : mkℝ (f.comp (rosPℝ.comp rosPℝ)) - mkℝ f = 0 := by
      rw [← map_sub, hmk_zero]
      have h1 : mℝ ∣ rosPℝ.comp rosPℝ - X := by
        have hmap : rosPℝ.comp rosPℝ - X = (rosP.comp rosP - X).map (algebraMap ℚ ℝ) := by
          simp [rosPℝ, Polynomial.map_comp]
        rw [hmap]
        exact Polynomial.map_dvd (algebraMap ℚ ℝ) hrosP_invol
      have h2 : rosPℝ.comp rosPℝ - X ∣ f.comp (rosPℝ.comp rosPℝ) - f.comp X := by
        clear h1
        induction f using Polynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ =>
          simp only [Polynomial.add_comp]
          have : p₁.comp (rosPℝ.comp rosPℝ) + p₂.comp (rosPℝ.comp rosPℝ) -
              (p₁.comp X + p₂.comp X) =
              (p₁.comp (rosPℝ.comp rosPℝ) - p₁.comp X) +
              (p₂.comp (rosPℝ.comp rosPℝ) - p₂.comp X) := by ring
          rw [this]
          exact dvd_add ih₁ ih₂
        | monomial n a =>
          simp only [Polynomial.monomial_comp]
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
            Polynomial.pow_comp, Polynomial.X_comp, ← mul_sub]
          exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow _ _ n) _
      simpa [Polynomial.comp_X] using h1.trans h2
    exact sub_eq_zero.mp hsub
  have hX_mul_σX : mkℝ X * σℝ (mkℝ X) = (q : ℝ) • 1 := by
    rw [hσℝ_X, ← map_mul]
    have hq1 : (q : ℝ) • (1 : Polynomial ℝ ⧸ Iℝ) = mkℝ (C (q : ℝ)) := by
      rw [← Polynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    rw [hq1]
    apply sub_eq_zero.mp
    rw [← map_sub, hmk_zero]
    have hmap : X * rosPℝ - C (q : ℝ) = (X * rosP - C q).map (algebraMap ℚ ℝ) := by
      simp [rosPℝ]
    rw [hmap]
    exact Polynomial.map_dvd (algebraMap ℚ ℝ) hX_rosP
  -- Build the `ℝ`-linear trace `trℝ : K_ℝ →ₗ[ℝ] ℝ` sending `X ^ n ↦ tr(F ^ n)`
  let trFun : Polynomial ℝ → ℝ := fun f =>
    f.sum fun n c => c * (R.tr (F ^ n) : ℝ)
  have htrFun_add : ∀ f g, trFun (f + g) = trFun f + trFun g := fun f g => by
    simp only [trFun]
    exact Polynomial.sum_add_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  have htrFun_smul : ∀ (a : ℝ) f, trFun (a • f) = a * trFun f := fun a f => by
    simp only [trFun, Polynomial.sum_def, Finset.mul_sum]
    have hsub : (a • f).support ⊆ f.support := Polynomial.support_smul
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n _ => ?_
      simp [mul_assoc]
    · intro n _ hn
      have hc : (a • f).coeff n = 0 := Polynomial.notMem_support_iff.mp hn
      simp only [Polynomial.coeff_smul, smul_eq_mul] at hc
      rw [← mul_assoc, hc, zero_mul]
  let trLin : Polynomial ℝ →ₗ[ℝ] ℝ :=
    { toFun := trFun
      map_add' := htrFun_add
      map_smul' := htrFun_smul }
  have htrLin_C_mul_X_pow : ∀ (a : ℝ) (n : ℕ), trLin (C a * X ^ n) = a * (R.tr (F ^ n) : ℝ) := by
    intro a n
    rw [Polynomial.C_mul_X_pow_eq_monomial]
    change trFun (monomial n a) = _
    simp [trFun, Polynomial.sum_monomial_index]
  have htrLin_map : ∀ g : Polynomial ℚ, trLin (g.map (algebraMap ℚ ℝ)) = (R.tr (aeval F g) : ℝ) := by
    intro g
    induction g using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      simp only [Polynomial.map_add, map_add, ih₁, ih₂]
    | monomial n a =>
      rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, htrLin_C_mul_X_pow]
      simp only [aeval_monomial, Algebra.smul_def, ← Algebra.algebraMap_eq_smul_one,
        LinearMap.map_smul_of_tower, smul_eq_mul, Rat.cast_mul]
      rfl
  have htrLin_vanish : ∀ f ∈ Iℝ, trLin f = 0 := by
    intro f hf
    rw [Ideal.mem_span_singleton] at hf
    obtain ⟨g, rfl⟩ := hf
    induction g using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => rw [mul_add, map_add, ih₁, ih₂, add_zero]
    | monomial n a =>
      have h1 : mℝ * monomial n a = a • ((m * X ^ n).map (algebraMap ℚ ℝ)) := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_X, Algebra.smul_def, Polynomial.algebraMap_eq]
        ring
      rw [h1, map_smul, htrLin_map, map_mul, minpoly.aeval ℚ F, zero_mul, map_zero,
        Rat.cast_zero, smul_zero]
  let trℝ : (Polynomial ℝ ⧸ Iℝ) →ₗ[ℝ] ℝ :=
    Submodule.liftQ (Iℝ.restrictScalars ℝ) trLin (fun f hf => htrLin_vanish f hf)
  have htrℝ_mk : ∀ f : Polynomial ℝ, trℝ (mkℝ f) = trLin f := fun _ => rfl
  -- **Positive definiteness of `trℝ (x * σℝ x)` on `K_ℝ`!**
  let M : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun i j => R.tr (F ^ i.val * R.ros (F ^ j.val))
  have hMsym : M.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, M, Matrix.of_apply]
    rw [← R.tr_ros, R.ros_mul, R.ros_invol, R.tr_comm]
  have hMpos : ∀ u : Fin d → ℚ, u ≠ 0 → 0 < ∑ i, ∑ j, u i * u j * M i j := by
    intro u hu
    let p : Polynomial ℚ := ∑ i : Fin d, C (u i) * X ^ i.val
    have hp_deg : p.natDegree < d := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.sup_lt_iff hm_pos]
      intro i _
      exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le i.val (u i)) i.isLt
    have hp_ne : p ≠ 0 := by
      intro hp0
      apply hu; funext i
      have hc := congrArg (fun f => Polynomial.coeff f i.val) hp0
      simp only [p, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_zero] at hc
      rw [Finset.sum_eq_single i] at hc
      · simpa using hc
      · intro j _ hji
        have : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
        simp [this]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have haeval_ne : aeval F p ≠ 0 := by
      intro h0
      have hdvd : m ∣ p := minpoly.dvd ℚ F h0
      have hle := Polynomial.natDegree_le_of_dvd hdvd hp_ne
      omega
    have hcalc : R.tr (aeval F p * R.ros (aeval F p)) = ∑ i, ∑ j, u i * u j * M i j := by
      have ha : aeval F p = ∑ i : Fin d, u i • F ^ i.val := by
        simp [p, map_sum, map_mul, aeval_C, Algebra.smul_def]
      rw [ha, map_sum]
      simp_rw [LinearMap.map_smul, Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc,
        mul_smul_comm, LinearMap.map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [M, mul_assoc]
    rw [← hcalc]
    exact R.tr_pos _ haeval_ne
  have hMℝ_pos := real_quadForm_pos_of_rat_posDef M hMsym hMpos
  have htrℝ_pos : ∀ x : Polynomial ℝ ⧸ Iℝ, x ≠ 0 → 0 < trℝ (x * σℝ x) := by
    intro x hx
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    let r : Polynomial ℝ := f %ₘ mℝ
    have hfr : mkℝ f = mkℝ r := by
      apply sub_eq_zero.mp
      rw [← map_sub, hmk_zero]
      have hdiv := Polynomial.modByMonic_add_div f mℝ
      exact ⟨f /ₘ mℝ, by linear_combination hdiv.symm⟩
    have hr_deg : r.natDegree < d := by
      rw [← hmℝ_deg]
      have hdeg_pos : 0 < mℝ.natDegree := by omega
      exact Polynomial.natDegree_modByMonic_lt f hmℝ_monic (by
        intro h1; rw [h1, Polynomial.natDegree_one] at hdeg_pos; exact lt_irrefl 0 hdeg_pos)
    have hr_ne : r ≠ 0 := by
      intro hr0
      apply hx
      change mkℝ f = 0
      rw [hfr, hr0, map_zero]
    let c : Fin d → ℝ := fun i => r.coeff i.val
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hr_ne
      ext n
      by_cases hn : n < d
      · exact congrFun hc0 ⟨n, hn⟩
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hr_deg (not_lt.mp hn))
    have hr_eq : r = ∑ i : Fin d, C (c i) * X ^ i.val := by
      ext n
      rw [Polynomial.finset_sum_coeff]
      by_cases hn : n < d
      · rw [Finset.sum_eq_single ⟨n, hn⟩]
        · simp [c]
        · intro j _ hj
          have : n ≠ j.val := fun h => hj (Fin.ext h.symm)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hr_deg (not_lt.mp hn))]
        symm
        refine Finset.sum_eq_zero fun j _ => ?_
        have : n ≠ j.val := by omega
        simp [this]
    have htr_calc : trℝ (mkℝ r * σℝ (mkℝ r)) = ∑ i, ∑ j, c i * c j * (M i j : ℝ) := by
      rw [hr_eq, map_sum, map_sum]
      simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hterm : mkℝ (C (c i) * X ^ i.val) * σℝ (mkℝ (C (c j) * X ^ j.val)) =
          (c i * c j) • mkℝ ((X ^ i.val * rosP ^ j.val).map (algebraMap ℚ ℝ)) := by
        rw [hσℝ_mk, ← map_mul]
        have hcomp : (C (c j) * X ^ j.val).comp rosPℝ = C (c j) * rosPℝ ^ j.val := by
          simp [Polynomial.mul_comp, Polynomial.pow_comp]
        rw [hcomp, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_X]
        have h1 : C (c i) * X ^ i.val * (C (c j) * rosPℝ ^ j.val) =
            (c i * c j) • (X ^ i.val * rosPℝ ^ j.val) := by
          simp only [Algebra.smul_def, Polynomial.algebraMap_eq, map_mul]
          ring
        rw [h1, map_smul]
      rw [hterm, map_smul, htrℝ_mk, htrLin_map, map_mul, map_pow, map_pow, aeval_X, hrosP_eval,
        ← ros_pow R F]
      simp [M, smul_eq_mul]
    change 0 < trℝ (mkℝ f * σℝ (mkℝ f))
    rw [hfr, htr_calc]
    exact hMℝ_pos c hc_ne
  -- **Corollary: `K_ℝ` is reduced (`a^2 = 0 → a = 0`)!**
  have hreduced : ∀ a : Polynomial ℝ ⧸ Iℝ, a ^ 2 = 0 → a = 0 := by
    intro a ha2
    by_contra ha0
    have hy : (a * σℝ a) ^ 2 = 0 := by
      calc (a * σℝ a) ^ 2 = a ^ 2 * σℝ (a ^ 2) := by rw [map_pow]; ring
        _ = 0 := by rw [ha2, map_zero, mul_zero]
    have hpos_a : 0 < trℝ (a * σℝ a) := htrℝ_pos a ha0
    have haσ_ne : a * σℝ a ≠ 0 := by
      intro h0; rw [h0, map_zero] at hpos_a; exact lt_irrefl 0 hpos_a
    have hpos_y : 0 < trℝ ((a * σℝ a) * σℝ (a * σℝ a)) := htrℝ_pos (a * σℝ a) haσ_ne
    have hσy : σℝ (a * σℝ a) = a * σℝ a := by
      rw [map_mul, hσℝ_invol, mul_comm]
    rw [hσy, ← sq, hy, map_zero] at hpos_y
    exact lt_irrefl 0 hpos_y
  -- **Take any complex root `z` of `m.map (algebraMap ℚ ℂ)`!**
  intro z hz
  have hz_eval : Polynomial.aeval z mℝ = 0 := by
    have hroot := (Polynomial.mem_roots (hm_monic.map (algebraMap ℚ ℂ)).ne_zero).mp hz
    have hmap : mℝ.map (algebraMap ℝ ℂ) = m.map (algebraMap ℚ ℂ) := by
      rw [hmℝ_def, Polynomial.map_map]
      congr 1
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hmap]
    exact hroot
  have hz_int : IsIntegral ℝ z := IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic z)
  let p : Polynomial ℝ := minpoly ℝ z
  have hp_irred : Irreducible p := minpoly.irreducible hz_int
  have hp_monic : p.Monic := minpoly.monic hz_int
  have hp_dvd : p ∣ mℝ := minpoly.dvd ℝ z hz_eval
  obtain ⟨Q, hQ⟩ := hp_dvd
  have hcop : IsCoprime p Q := by
    apply (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irred).isCoprime_iff_not_dvd.mpr
    intro hpQ
    obtain ⟨W, rfl⟩ := hpQ
    have hQ2 : mkℝ (p * W) ^ 2 = 0 := by
      rw [← map_pow, hmk_zero, hQ]
      exact ⟨W, by ring⟩
    have hQ0 : mkℝ (p * W) = 0 := hreduced _ hQ2
    rw [hmk_zero, hQ] at hQ0
    obtain ⟨U, hU⟩ := hQ0
    have h1 : p * W * (1 - p * U) = 0 := by linear_combination -hU
    have hpW_ne : p * W ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hQ
      exact hmℝ_ne hQ
    have h1_eq : 1 = p * U := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hpW_ne)
    exact hp_irred.not_isUnit (isUnit_iff_exists_inv.mpr ⟨U, h1_eq.symm⟩)
  obtain ⟨u, v, huv⟩ := hcop
  let e : Polynomial ℝ ⧸ Iℝ := mkℝ (v * Q)
  have he_sq : e * e = e := by
    rw [← map_mul]
    apply sub_eq_zero.mp
    rw [← map_sub, hmk_zero]
    refine ⟨-u * v, ?_⟩
    have : v * Q * (v * Q) - v * Q = v * Q * (v * Q - 1) := by ring
    rw [this, show v * Q - 1 = -(u * p) by linear_combination huv, hQ]
    ring
  have he_ne : e ≠ 0 := by
    intro he0
    rw [hmk_zero, hQ] at he0
    obtain ⟨W, hW⟩ := he0
    have hQ_ne : Q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hQ; exact hmℝ_ne hQ
    have hv : v = p * W := mul_right_cancel₀ hQ_ne (by linear_combination hW)
    have h1 : 1 = p * (u + W * Q) := by linear_combination -huv + Q * hv
    exact hp_irred.not_isUnit (isUnit_iff_exists_inv.mpr ⟨u + W * Q, h1.symm⟩)
  let Ip : Ideal (Polynomial ℝ) := Ideal.span {p}
  haveI : Ip.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp_irred
  letI : Field (Polynomial ℝ ⧸ Ip) := Ideal.Quotient.field Ip
  let π : (Polynomial ℝ ⧸ Iℝ) →ₐ[ℝ] (Polynomial ℝ ⧸ Ip) :=
    Ideal.Quotient.liftₐ Iℝ (Ideal.Quotient.mkₐ ℝ Ip) (fun f hf => by
      rw [Ideal.mem_span_singleton] at hf
      obtain ⟨w, rfl⟩ := hf
      change Ideal.Quotient.mk Ip (mℝ * w) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hQ]
      exact ⟨Q * w, by ring⟩)
  have hπ_e : π e = 1 := by
    change Ideal.Quotient.mk Ip (v * Q) = Ideal.Quotient.mk Ip 1
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨-u, by linear_combination -huv⟩
  have hπ_inj_on_e : ∀ a : Polynomial ℝ ⧸ Iℝ, π (e * a) = 0 → e * a = 0 := by
    intro a ha
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hpf : p ∣ f := by
      have h1 : Ideal.Quotient.mk Ip (v * Q * f) = 0 := ha
      rw [map_mul, show Ideal.Quotient.mk Ip (v * Q) = 1 from hπ_e, one_mul,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h1
      exact h1
    obtain ⟨w, rfl⟩ := hpf
    change mkℝ (v * Q) * mkℝ (p * w) = 0
    rw [← map_mul, hmk_zero, hQ]
    exact ⟨v * w, by ring⟩
  -- **Key step: `e * σℝ e = e` and hence `σℝ e = e`!**
  have heσ_ne : e * σℝ e ≠ 0 := by
    intro h0
    have hpos_e := htrℝ_pos e he_ne
    rw [h0, map_zero] at hpos_e
    exact lt_irrefl 0 hpos_e
  have hπ_eσ_ne : π (e * σℝ e) ≠ 0 := fun h0 => heσ_ne (hπ_inj_on_e (σℝ e) h0)
  have hπ_eσ_sq : π (e * σℝ e) * π (e * σℝ e) = π (e * σℝ e) := by
    rw [← map_mul]
    congr 1
    calc e * σℝ e * (e * σℝ e) = (e * e) * σℝ (e * e) := by rw [map_mul]; ring
      _ = e * σℝ e := by rw [he_sq]
  have hπ_eσ_one : π (e * σℝ e) = 1 := by
    have h1 : π (e * σℝ e) * (π (e * σℝ e) - 1) = 0 := by linear_combination hπ_eσ_sq
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hπ_eσ_ne)
  have he_mul_σe : e * σℝ e = e := by
    have hsub : e * (σℝ e - 1) = 0 := by
      apply hπ_inj_on_e
      rw [map_mul, map_sub, map_one, hπ_e, one_mul]
      have : π (σℝ e) = 1 := by
        have := hπ_eσ_one
        rw [map_mul, hπ_e, one_mul] at this
        exact this
      rw [this, sub_self]
    linear_combination hsub
  have hσe : σℝ e = e := by
    calc σℝ e = σℝ (e * σℝ e) := by rw [he_mul_σe]
      _ = σℝ e * σℝ (σℝ e) := map_mul σℝ e (σℝ e)
      _ = σℝ e * e := by rw [hσℝ_invol]
      _ = e * σℝ e := mul_comm _ _
      _ = e := he_mul_σe
  let ψ : (Polynomial ℝ ⧸ Ip) →ₐ[ℝ] ℂ :=
    Ideal.Quotient.liftₐ Ip (Polynomial.aeval z) (fun f hf => by
      rw [Ideal.mem_span_singleton] at hf
      obtain ⟨w, rfl⟩ := hf
      rw [map_mul, minpoly.aeval ℝ z, zero_mul])
  let τ : (Polynomial ℝ ⧸ Ip) →ₐ[ℝ] (Polynomial ℝ ⧸ Ip) :=
    Ideal.Quotient.liftₐ Ip (π.comp (σℝ.comp mkℝ)) (fun f hf => by
      rw [Ideal.mem_span_singleton] at hf
      obtain ⟨w, rfl⟩ := hf
      have h0 : e * mkℝ (p * w) = 0 := by
        apply hπ_inj_on_e
        rw [map_mul, hπ_e, one_mul]
        change Ideal.Quotient.mk Ip (p * w) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact ⟨w, rfl⟩
      have h1 : σℝ (e * mkℝ (p * w)) = 0 := by rw [h0, map_zero]
      rw [map_mul, hσe] at h1
      have h2 := congrArg π h1
      rw [map_mul, hπ_e, one_mul, map_zero] at h2
      exact h2)
  have hτ_mk : ∀ f : Polynomial ℝ, τ (Ideal.Quotient.mk Ip f) = π (σℝ (mkℝ f)) := fun _ => rfl
  let x₀ : Polynomial ℝ ⧸ Ip := Ideal.Quotient.mk Ip X
  have hx₀_τ : x₀ * τ x₀ = (q : ℝ) • 1 := by
    rw [hτ_mk]
    change π (mkℝ X) * π (σℝ (mkℝ X)) = _
    rw [← map_mul, hX_mul_σX, map_smul, map_one]
  by_cases him : z.im = 0
  · have hz_real : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    have hp_eq : p = X - C z.re := by
      have hd : p ∣ X - C z.re := by
        apply minpoly.dvd ℝ z
        rw [map_sub, aeval_X, aeval_C]
        change z - (z.re : ℂ) = 0
        rw [hz_real, sub_self]
      obtain ⟨c, hc⟩ := hd
      have hc0 : c ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hc; exact Polynomial.X_sub_C_ne_zero z.re hc
      have h1 := Polynomial.natDegree_le_of_dvd ⟨c, hc⟩ (Polynomial.X_sub_C_ne_zero z.re)
      have h2 : 1 ≤ p.natDegree := minpoly.natDegree_pos hz_int
      have hdeg : p.natDegree = (X - C z.re).natDegree := by
        rw [Polynomial.natDegree_X_sub_C] at h1 ⊢; omega
      have hc_deg : c.natDegree = 0 := by
        have := Polynomial.natDegree_mul hp_monic.ne_zero hc0
        rw [← hc, ← hdeg] at this; omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hc_deg] at hc
      have hlc : c.coeff 0 = 1 := by
        have h3 := congrArg Polynomial.leadingCoeff hc
        rw [Polynomial.leadingCoeff_X_sub_C, Polynomial.leadingCoeff_mul,
          hp_monic.leadingCoeff, one_mul, Polynomial.leadingCoeff_C] at h3
        exact h3.symm
      rw [hlc, map_one, mul_one] at hc
      exact hc.symm
    have hx₀_eq : x₀ = algebraMap ℝ (Polynomial ℝ ⧸ Ip) z.re := by
      change Ideal.Quotient.mk Ip X = Ideal.Quotient.mk Ip (C z.re)
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, hp_eq]
    have hτx₀ : τ x₀ = x₀ := by rw [hx₀_eq, AlgHom.commutes]
    rw [hτx₀, hx₀_eq, ← map_mul, Algebra.smul_def, mul_one] at hx₀_τ
    have hre2 : z.re * z.re = (q : ℝ) := (algebraMap ℝ (Polynomial ℝ ⧸ Ip)).injective hx₀_τ
    rw [hz_real, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]
    exact hre2
  · have hψ_surj : Function.Surjective ψ := by
      intro w
      let b : ℝ := w.im / z.im
      let a : ℝ := w.re - b * z.re
      refine ⟨Ideal.Quotient.mk Ip (C a + C b * X), ?_⟩
      change Polynomial.aeval z (C a + C b * X) = w
      simp only [map_add, map_mul, aeval_C, aeval_X]
      apply Complex.ext
      · simp [a, b]
      · simp [a, b, div_mul_cancel₀ _ him]
    let eℂ : (Polynomial ℝ ⧸ Ip) ≃ₐ[ℝ] ℂ :=
      AlgEquiv.ofBijective ψ ⟨ψ.injective, hψ_surj⟩
    have heℂ_x₀ : eℂ x₀ = z := by
      change Polynomial.aeval z X = z
      exact aeval_X z
    let τℂ : ℂ →ₐ[ℝ] ℂ := (eℂ.toAlgHom.comp τ).comp eℂ.symm.toAlgHom
    have hτℂ_I_sq : (τℂ Complex.I) ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    have hτℂ_I_cases : τℂ Complex.I = Complex.I ∨ τℂ Complex.I = -Complex.I := by
      have h1 : (τℂ Complex.I - Complex.I) * (τℂ Complex.I + Complex.I) = 0 := by
        linear_combination hτℂ_I_sq - Complex.I_sq
      rcases mul_eq_zero.mp h1 with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    have hτℂ_I_neg : τℂ Complex.I = -Complex.I := by
      rcases hτℂ_I_cases with hposI | hnegI
      · exfalso
        let i₀ : Polynomial ℝ ⧸ Ip := eℂ.symm Complex.I
        obtain ⟨fI, hfI⟩ := Ideal.Quotient.mk_surjective i₀
        let j : Polynomial ℝ ⧸ Iℝ := e * mkℝ fI
        have hπ_j : π j = i₀ := by
          rw [map_mul, hπ_e, one_mul]
          exact hfI
        have hj_sq : j * j = -e := by
          have hsub : e * (mkℝ fI * mkℝ fI + 1) = 0 := by
            apply hπ_inj_on_e
            rw [map_mul, hπ_e, one_mul, map_add, map_mul, map_one]
            change Ideal.Quotient.mk Ip fI * Ideal.Quotient.mk Ip fI + 1 = 0
            rw [hfI]
            apply eℂ.injective
            rw [map_add, map_mul, map_one, map_zero, eℂ.apply_symm_apply]
            have : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
            rw [this, neg_add_cancel]
          calc j * j = (e * e) * (mkℝ fI * mkℝ fI) := by ring
            _ = e * (mkℝ fI * mkℝ fI) := by rw [he_sq]
            _ = -e := by linear_combination hsub
        have hj_ne : j ≠ 0 := by
          intro h0
          rw [h0, map_zero] at hπ_j
          have h1 := congrArg eℂ hπ_j
          rw [map_zero, eℂ.apply_symm_apply] at h1
          exact Complex.I_ne_zero h1.symm
        have hσj : σℝ j = j := by
          have hsub : e * (σℝ (mkℝ fI) - mkℝ fI) = 0 := by
            apply hπ_inj_on_e
            rw [map_mul, hπ_e, one_mul, map_sub, ← hτ_mk, hfI]
            apply eℂ.injective
            rw [map_sub, map_zero]
            have hτi₀ : eℂ (τ i₀) = τℂ Complex.I := rfl
            rw [hτi₀, hposI, eℂ.apply_symm_apply, sub_self]
          calc σℝ j = σℝ e * σℝ (mkℝ fI) := map_mul σℝ e (mkℝ fI)
            _ = e * σℝ (mkℝ fI) := by rw [hσe]
            _ = j := by linear_combination hsub
        have hpos_j := htrℝ_pos j hj_ne
        have hpos_e := htrℝ_pos e he_ne
        rw [hσj, hj_sq, map_neg] at hpos_j
        rw [he_mul_σe] at hpos_e
        linarith
      · exact hnegI
    have hτℂ_conj : ∀ w : ℂ, τℂ w = star w := fun w => by
      have hw : w = algebraMap ℝ ℂ w.re + algebraMap ℝ ℂ w.im * Complex.I :=
        (Complex.re_add_im w).symm
      conv_lhs => rw [hw]
      rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes, hτℂ_I_neg]
      apply Complex.ext <;> simp
    have hz_conj : z * star z = (q : ℂ) := by
      have h1 := congrArg eℂ hx₀_τ
      rw [map_mul, map_smul, map_one, heℂ_x₀] at h1
      have h2 : eℂ (τ x₀) = τℂ z := by
        have : eℂ.symm z = x₀ := by rw [← heℂ_x₀, eℂ.symm_apply_apply]
        change eℂ (τ x₀) = eℂ (τ (eℂ.symm z))
        rw [this]
      rw [h2, hτℂ_conj] at h1
      simpa [Complex.real_smul] using h1
    have hnorm : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hqC : ((‖z‖ ^ 2 : ℝ) : ℂ) = ((q : ℝ) : ℂ) := by
      rw [hnorm, hz_conj]
    exact Complex.ofReal_injective hqC

/-- **Representation Corollary:** for any `ℚ`-linear ring homomorphism
`ρ : B →+* Module.End K V` over a `ℚ`-field `K` (e.g. `K = ℚ_[p]`) and any `φ : K →+* ℂ`,
every complex root `z` of `(ρ F).charpoly.map φ` satisfies `‖z‖ ^ 2 = (q : ℝ)`. -/
theorem weil_purity_of_rosati_rep [FiniteDimensional ℚ B] (R : RosatiData B) (F : B)
    (q : ℚ) (hq : 0 < q) (hFq : F * R.ros F = q • 1) (hFcomm : F * R.ros F = R.ros F * F)
    {K : Type*} [Field K] [Algebra ℚ K]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : B →+* Module.End K V)
    (hρ_rat : ∀ c : ℚ, ρ (algebraMap ℚ B c) = (algebraMap ℚ K c) • 1)
    (φ : K →+* ℂ) :
    ∀ z ∈ ((ρ F).charpoly.map φ).roots, ‖z‖ ^ 2 = (q : ℝ) := by
  intro z hz
  have hchar_ne : (ρ F).charpoly.map φ ≠ 0 := ((ρ F).charpoly_monic.map φ).ne_zero
  have hroot_char : Polynomial.IsRoot ((ρ F).charpoly.map φ) z :=
    (Polynomial.mem_roots hchar_ne).mp hz
  let b := Module.finBasis K V
  let M : Matrix (Fin (Module.finrank K V)) (Fin (Module.finrank K V)) K :=
    LinearMap.toMatrix b b (ρ F)
  let Mℂ : Matrix (Fin (Module.finrank K V)) (Fin (Module.finrank K V)) ℂ := M.map φ
  have hz_Mℂ : Polynomial.eval z Mℂ.charpoly = 0 := by
    have hcp : Mℂ.charpoly = (ρ F).charpoly.map φ := by
      rw [Matrix.charpoly_map, LinearMap.charpoly_toMatrix]
    rw [hcp]
    exact hroot_char
  have hdet0 : (Matrix.scalar (Fin (Module.finrank K V)) z - Mℂ).det = 0 := by
    rw [← Matrix.eval_charpoly]
    exact hz_Mℂ
  have hker_ne : LinearMap.ker (Matrix.scalar (Fin (Module.finrank K V)) z - Mℂ).mulVecLin ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective
        (Matrix.scalar (Fin (Module.finrank K V)) z - Mℂ).mulVecLin :=
      LinearMap.ker_eq_bot.mp hbot
    have hsurj := LinearMap.surjective_of_injective hinj
    let e := LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩
    have hu : IsUnit (Matrix.scalar (Fin (Module.finrank K V)) z - Mℂ).det := by
      rw [← LinearMap.det_toMatrix' (f := (Matrix.scalar _ z - Mℂ).mulVecLin)]
      exact LinearEquiv.isUnit_det e (Pi.basisFun ℂ _) (Pi.basisFun ℂ _)
    exact hu.ne_zero hdet0
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hv_eig : Mℂ.mulVec v = z • v := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.scalar_apply,
      Matrix.diagonal_mulVec] at hv_ker
    have h1 : z • v - Mℂ.mulVec v = 0 := by
      ext i
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun hv_ker i
    exact (sub_eq_zero.mp h1).symm
  have hv_pow : ∀ n : ℕ, (Mℂ ^ n).mulVec v = (z ^ n) • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv_eig, smul_smul, pow_succ']
  have hv_aeval : ∀ P : Polynomial ℂ, (Polynomial.aeval Mℂ P).mulVec v = (Polynomial.aeval z P) • v := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      simp only [map_add, Matrix.add_mulVec, add_smul, ih₁, ih₂]
    | monomial n a =>
      simp only [aeval_monomial, Matrix.smul_mulVec, hv_pow, smul_smul, Algebra.smul_def,
        Matrix.algebraMap_eq_diagonal, Matrix.diagonal_mulVec]
      ext i
      simp [Pi.smul_apply, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
  have hφ_rat : φ.comp (algebraMap ℚ K) = algebraMap ℚ ℂ := Subsingleton.elim _ _
  have hP_Mℂ : Polynomial.aeval Mℂ ((minpoly ℚ F).map (algebraMap ℚ ℂ)) = 0 := by
    have hρ_zero : Polynomial.aeval (ρ F) ((minpoly ℚ F).map (algebraMap ℚ K)) = 0 := by
      have hQ : ∀ Q : Polynomial ℚ,
          Polynomial.aeval (ρ F) (Q.map (algebraMap ℚ K)) = ρ (Polynomial.aeval F Q) := by
        intro Q
        induction Q using Polynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
        | monomial n a =>
          simp only [Polynomial.map_monomial, aeval_monomial, map_mul, map_pow,
            Algebra.algebraMap_eq_smul_one, Algebra.smul_def]
          rw [hρ_rat a, smul_mul_assoc, one_mul, Algebra.smul_def]
      rw [hQ, minpoly.aeval ℚ F, map_zero]
    have hM_zero : Polynomial.aeval M ((minpoly ℚ F).map (algebraMap ℚ K)) = 0 := by
      have h2 := congrArg (LinearMap.toMatrixAlgEquiv b) hρ_zero
      rw [map_zero] at h2
      simpa [M, Polynomial.aeval_algHom_apply] using h2
    have h3 := congrArg (RingHom.mapMatrix φ) hM_zero
    rw [map_zero] at h3
    have h4 : (RingHom.mapMatrix φ) (Polynomial.aeval M ((minpoly ℚ F).map (algebraMap ℚ K))) =
        Polynomial.aeval Mℂ ((minpoly ℚ F).map (algebraMap ℚ ℂ)) := by
      have h5 : (minpoly ℚ F).map (algebraMap ℚ ℂ) =
          ((minpoly ℚ F).map (algebraMap ℚ K)).map φ := by
        rw [Polynomial.map_map, hφ_rat]
      rw [h5]
      generalize ((minpoly ℚ F).map (algebraMap ℚ K)) = Q
      induction Q using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | monomial n a =>
        simp only [Polynomial.map_monomial, aeval_monomial, map_mul, map_pow,
          Algebra.algebraMap_eq_smul_one]
        ext i j
        simp [Mℂ, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [← h4]
    exact h3
  have hz_min : Polynomial.aeval z ((minpoly ℚ F).map (algebraMap ℚ ℂ)) = 0 := by
    have h1 := hv_aeval ((minpoly ℚ F).map (algebraMap ℚ ℂ))
    rw [hP_Mℂ, Matrix.zero_mulVec] at h1
    exact (smul_eq_zero.mp h1.symm).resolve_right hv_ne
  refine weil_purity_of_rosati R F q hq hFq hFcomm z ?_
  have hm_monic : (minpoly ℚ F).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral F)
  rw [Polynomial.mem_roots (hm_monic.map (algebraMap ℚ ℂ)).ne_zero]
  exact hz_min

end MainTheorem

end WeilRosati

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
