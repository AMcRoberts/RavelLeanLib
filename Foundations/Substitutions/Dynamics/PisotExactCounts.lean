import Foundations.Substitutions.Dynamics.PisotSteinFull
import Foundations.Substitutions.Dynamics.PisotPrimitive

/-! # Exact spectral counts

For an integer matrix whose characteristic polynomial is Pisot with root
`β` and whose determinant is nonzero, the eigenvalues are distinct, so the
eigenvectors form a basis. Every entry of every power is then exactly a
fixed combination of the powers of all `d+1` eigenvalues: the expanding
one and every contracting conjugate. For a substitution this gives the
exact number of every letter in every iterate, for every iterate, with no
word built.
-/

open Polynomial Matrix Filter Topology

namespace PisotSpec

variable {n : ℕ}

theorem pisot_exact_entries (M : Matrix (Fin n) (Fin n) ℤ) (β : ℝ)
    (hP : IsPisotPoly M.charpoly β) (hdet : M.det ≠ 0) (a b : Fin n) :
    ∃ c : (M.charpoly.map (Int.castRingHom ℂ)).roots.toFinset → ℂ, ∀ K : ℕ,
      (((M ^ K) a b : ℤ) : ℂ) = ∑ μ, c μ * (μ : ℂ) ^ K := by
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
  let bv : S → (Fin n → ℂ) := fun μ => v μ
  have hli : LinearIndependent ℂ bv := by
    refine Module.End.eigenvectors_linearIndependent' (Matrix.toLin' AC) (fun μ : S => (μ : ℂ))
      Subtype.coe_injective bv fun μ => ⟨?_, hv0 μ μ.2⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]; exact hv μ μ.2
  have hspan : Submodule.span ℂ (Set.range bv) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp [hS])
  have hexp : ∀ w : Fin n → ℂ, ∃ c : S → ℂ, ∑ μ, c μ • bv μ = w := fun w =>
    (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hspan ▸ Submodule.mem_top)
  obtain ⟨c, hc⟩ := hexp (Pi.single b 1)
  refine ⟨fun μ => c μ * v μ a, fun K => ?_⟩
  have hpow : (AC ^ K) *ᵥ Pi.single b 1 = ∑ μ : S, (c μ * (μ : ℂ) ^ K) • bv μ := by
    rw [← hc, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Matrix.mulVec_smul, pow_mulVec_eig AC μ (bv μ) (hv μ μ.2) K, smul_smul]
  have comp := congrFun hpow a
  rw [Finset.sum_apply] at comp
  have lhs : ((AC ^ K) *ᵥ Pi.single b 1) a = (((M ^ K) a b : ℤ) : ℂ) := by
    rw [← Matrix.map_pow]
    simp [mulVec, dotProduct, Pi.single_apply]
  rw [lhs] at comp
  rw [comp]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, bv]
  ring

/-- The exact number of each letter in each iterate of an invertible
Pisot substitution, as a fixed combination of the powers of all eigenvalues. -/
theorem exact_counts (σ : Subst n) (β : ℝ) (hP : IsPisotPoly σ.mat.charpoly β)
    (hdet : σ.mat.det ≠ 0) (a b : Fin n) :
    ∃ c : (σ.mat.charpoly.map (Int.castRingHom ℂ)).roots.toFinset → ℂ, ∀ K : ℕ,
      (((σ.iter K b).count a : ℕ) : ℂ) = ∑ μ, c μ * (μ : ℂ) ^ K := by
  obtain ⟨c, hc⟩ := pisot_exact_entries σ.mat β hP hdet a b
  refine ⟨c, fun K => ?_⟩
  rw [← hc K, σ.mat_pow_apply K a b, Int.cast_natCast]

end PisotSpec
