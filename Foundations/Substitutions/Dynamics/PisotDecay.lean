import Foundations.Substitutions.Dynamics.PisotSteinFull

/-! # Contraction transverse to the expanding direction

For an integer matrix whose characteristic polynomial is Pisot with root
`β`, every real vector annihilated by a left `β`-eigenvector tends to zero
under the powers of the matrix. The left eigenvector is arbitrary, so the
length vector of a substitution qualifies.
-/

open Polynomial Matrix Filter Topology

namespace PisotSpec

variable {n : ℕ}

theorem pisot_transverse_decay (M : Matrix (Fin n) (Fin n) ℤ) (β : ℝ)
    (hP : IsPisotPoly M.charpoly β) (hdet : M.det ≠ 0)
    (ℓ : Fin n → ℝ) (hℓ0 : ℓ ≠ 0) (hℓA : (M.map (Int.castRingHom ℝ))ᵀ *ᵥ ℓ = β • ℓ)
    (z : Fin n → ℝ) (hz : ℓ ⬝ᵥ z = 0) :
    Tendsto (fun K : ℕ => ((M.map (Int.castRingHom ℝ)) ^ K) *ᵥ z) atTop (𝓝 0) := by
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
  exact hdecay z hz

end PisotSpec
