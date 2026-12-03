import Foundations.Substitutions.Dynamics.PisotSteinFull

/-!
# Left `β`-eigenvectors of an irreducible Pisot matrix are parallel

`left_eigen_parallel`: any two nonzero real left `β`-eigenvectors are proportional
(decay on `ker ℓ` forbids a left eigenvector orthogonal to the right one).
-/

open Polynomial Matrix Filter Topology

namespace PisotSpec

variable {n : ℕ}

theorem left_eigen_parallel (M : Matrix (Fin n) (Fin n) ℤ) (β : ℝ)
    (hP : IsPisotPoly M.charpoly β) (hdet : M.det ≠ 0) (x y : Fin n → ℝ) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx : (M.map (Int.castRingHom ℝ))ᵀ *ᵥ x = β • x) (hy : (M.map (Int.castRingHom ℝ))ᵀ *ᵥ y = β • y) :
    ∃ c : ℝ, c ≠ 0 ∧ x = c • y := by
  set p := M.charpoly
  set A : Matrix (Fin n) (Fin n) ℝ := M.map (Int.castRingHom ℝ)
  set AC : Matrix (Fin n) (Fin n) ℂ := M.map (Int.castRingHom ℂ)
  have hAC : A.map (algebraMap ℝ ℂ) = AC := by ext i j; simp [A, AC]
  -- irreducible, separable, distinct roots
  have hc0 : p.coeff 0 ≠ 0 := by
    intro h0; apply hdet; rw [Matrix.det_eq_sign_charpoly_coeff, h0, mul_zero]
  have hirrZ := irreducible_of_pisot hP hc0
  have hirr : Irreducible (p.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hP.1.isPrimitive).1 hirrZ
  have hsepQ : (p.map (Int.castRingHom ℚ)).Separable := PerfectField.separable_of_irreducible hirr
  have hsepC : (p.map (Int.castRingHom ℂ)).Separable := by
    have := hsepQ.map (f := algebraMap ℚ ℂ)
    rwa [Polynomial.map_map, RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ))
      (Int.castRingHom ℂ)] at this
  have hpC0 : p.map (Int.castRingHom ℂ) ≠ 0 := (hP.1.map _).ne_zero
  set S := (p.map (Int.castRingHom ℂ)).roots.toFinset
  have hS : S.card = n := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsepC),
      splits_iff_card_roots.1 (IsAlgClosed.splits _), hP.1.natDegree_map, charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  have hroot : ∀ μ ∈ S, (p.map (Int.castRingHom ℂ)).IsRoot μ := fun μ hμ =>
    (mem_roots hpC0).1 (Multiset.mem_toFinset.1 hμ)
  have hβroot : (p.map (Int.castRingHom ℂ)).IsRoot (β : ℂ) := by
    by_contra hnr
    have := hP.2.2.1
    rw [rootMultiplicity_eq_zero hnr] at this
    exact absurd this (by norm_num)
  have hβS : (β : ℂ) ∈ S := Multiset.mem_toFinset.2 ((mem_roots hpC0).2 hβroot)
  -- eigenvectors
  have hev : ∀ μ ∈ S, ∃ w : Fin n → ℂ, w ≠ 0 ∧ AC *ᵥ w = μ • w := fun μ hμ =>
    eigenvector_of_root M μ (hroot μ hμ)
  classical
  let v : ℂ → (Fin n → ℂ) := fun μ => if h : μ ∈ S then (hev μ h).choose else 0
  have hv0 : ∀ μ ∈ S, v μ ≠ 0 := fun μ hμ => by simp only [v, dif_pos hμ]; exact (hev μ hμ).choose_spec.1
  have hv : ∀ μ ∈ S, AC *ᵥ v μ = μ • v μ := fun μ hμ => by
    simp only [v, dif_pos hμ]; exact (hev μ hμ).choose_spec.2
  have hsmall : ∀ μ ∈ S, μ ≠ (β : ℂ) → ‖μ‖ < 1 := fun μ hμ hne =>
    hP.2.2.2 μ (Multiset.mem_toFinset.1 hμ) hne
  -- real eigenvectors
  have hβR : (p.map (Int.castRingHom ℝ)).eval β = 0 := by
    have := hβroot
    rw [IsRoot.def] at this
    have e : (p.map (Int.castRingHom ℂ)).eval (β : ℂ) = (((p.map (Int.castRingHom ℝ)).eval β : ℝ) : ℂ) := by
      simp [eval_map, eval₂_eq_sum_range]
    rw [e] at this; exact_mod_cast this
  have hdetβ : (Matrix.scalar (Fin n) β - A).det = 0 := by
    rw [← eval_charpoly, show A.charpoly = p.map (Int.castRingHom ℝ) from charpoly_map M _]
    exact hβR
  obtain ⟨r, hr0, hr⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdetβ
  have hrA : A *ᵥ r = β • r := by
    rw [sub_mulVec, sub_eq_zero] at hr
    rw [← hr]; ext i; simp [Matrix.scalar_apply, mulVec_diagonal]
  have key : ∀ ℓ : Fin n → ℝ, ℓ ≠ 0 → Aᵀ *ᵥ ℓ = β • ℓ → ℓ ⬝ᵥ r ≠ 0 := by
    intro ℓ hℓ0 hℓA
    have hℓw : ∀ w, ℓ ⬝ᵥ (A *ᵥ w) = β * (ℓ ⬝ᵥ w) := by
      intro w
      rw [dotProduct_mulVec, ← mulVec_transpose, hℓA, smul_dotProduct, smul_eq_mul]
    -- complex left eigenvector and decay
    set ℓC : Fin n → ℂ := fun i => (ℓ i : ℂ)
    have hℓC0 : ℓC ≠ 0 := by
      intro h; apply hℓ0; funext i; have := congrFun h i; simpa [ℓC] using this
    have hℓCw : ∀ w, ℓC ⬝ᵥ (AC *ᵥ w) = (β : ℂ) * (ℓC ⬝ᵥ w) := by
      intro w
      have hT : AC.transpose *ᵥ ℓC = (β : ℂ) • ℓC := by
        ext i
        have := congrFun hℓA i
        simp only [mulVec, dotProduct, transpose_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
        simp only [AC, ℓC, Matrix.map_apply, eq_intCast]
        have := congrArg (fun x : ℝ => (x : ℂ)) this
        push_cast at this
        simpa [A] using this
      rw [dotProduct_mulVec, ← mulVec_transpose, hT, smul_dotProduct, smul_eq_mul]
    have hdecay : ∀ z, ℓ ⬝ᵥ z = 0 → Tendsto (fun K : ℕ => (A ^ K) *ᵥ z) atTop (𝓝 0) := by
      intro z hz
      set zC : Fin n → ℂ := fun i => (z i : ℂ)
      have hzC : ℓC ⬝ᵥ zC = 0 := by
        simp only [ℓC, zC, dotProduct]
        have := congrArg (fun x : ℝ => (x : ℂ)) hz
        simpa [dotProduct] using this
      have hC := decay_of_eigenbasis AC S hS v hv0 hv (β : ℂ) hβS hsmall ℓC hℓC0 hℓCw zC hzC
      have hcast : ∀ K : ℕ, (AC ^ K) *ᵥ zC = fun i => ((((A ^ K) *ᵥ z) i : ℝ) : ℂ) := by
        intro K
        rw [← hAC, ← Matrix.map_pow]
        ext i; simp [mulVec, dotProduct, zC]
      have hre : Continuous (fun w : Fin n → ℂ => fun i => (w i).re) :=
        continuous_pi fun i => Complex.continuous_re.comp (continuous_apply i)
      have := (hre.tendsto 0).comp hC
      simp only [Function.comp_def, hcast, Complex.ofReal_re] at this
      exact this
    have hℓr : ℓ ⬝ᵥ r ≠ 0 := by
      intro h0
      have hd := hdecay r h0
      have hpow : ∀ K : ℕ, (A ^ K) *ᵥ r = β ^ K • r := by
        intro K
        induction K with
        | zero => simp
        | succ k ih => rw [pow_succ, ← mulVec_mulVec, hrA, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
      simp only [hpow] at hd
      have hn0 : 0 < ‖r‖ := norm_pos_iff.2 hr0
      have hnorm := hd.norm
      simp only [norm_smul, norm_zero, Real.norm_eq_abs] at hnorm
      have hge : ∀ K : ℕ, ‖r‖ ≤ |β ^ K| * ‖r‖ := fun K => by
        rw [abs_of_pos (pow_pos (by linarith [hP.2.1]) K)]
        exact le_mul_of_one_le_left hn0.le (one_le_pow₀ (le_of_lt hP.2.1))
      have := ge_of_tendsto' hnorm hge
      linarith
    exact hℓr
  have hxr := key x hx0 hx
  have hyr := key y hy0 hy
  set w := (x ⬝ᵥ r) • y - (y ⬝ᵥ r) • x
  have hw : Aᵀ *ᵥ w = β • w := by
    simp only [w, mulVec_sub, mulVec_smul, hx, hy, smul_sub, smul_smul, mul_comm]
  have hwr : w ⬝ᵥ r = 0 := by
    simp only [w, sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
  have hw0 : w = 0 := by
    by_contra h; exact key w h hw hwr
  refine ⟨(x ⬝ᵥ r) / (y ⬝ᵥ r), div_ne_zero hxr hyr, ?_⟩
  have := congrArg (fun v => (y ⬝ᵥ r)⁻¹ • v) hw0
  simp only [w, smul_sub, smul_smul, smul_zero, inv_mul_cancel₀ hyr, one_smul, sub_eq_zero] at this
  rw [div_eq_inv_mul]; exact this.symm

end PisotSpec
