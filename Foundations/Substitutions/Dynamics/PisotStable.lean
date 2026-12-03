import Mathlib

/-!
# Decay on the stable subspace

`decay_of_eigenbasis`: let `A` have `n` distinct eigenvalues `S` with eigenvectors, one
eigenvalue `β`, all others of modulus `< 1`, and `ℓ ≠ 0` a left `β`-eigenvector. If
`ℓ · z = 0` then `Aᴷ z → 0`. (Expand `z` in the eigenbasis; `ℓ` kills every non-`β`
eigenvector and not the `β` one, so the `β` coefficient vanishes.)
-/

open Matrix Filter Topology

namespace PisotSpec

variable {n : ℕ}

lemma pow_mulVec_eig (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (w : Fin n → ℂ) (h : A *ᵥ w = μ • w) (K : ℕ) :
    (A ^ K) *ᵥ w = μ ^ K • w := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

theorem decay_of_eigenbasis (A : Matrix (Fin n) (Fin n) ℂ) (S : Finset ℂ) (hS : S.card = n)
    (v : ℂ → (Fin n → ℂ)) (hv0 : ∀ μ ∈ S, v μ ≠ 0) (hv : ∀ μ ∈ S, A *ᵥ v μ = μ • v μ)
    (β : ℂ) (hβ : β ∈ S) (hsmall : ∀ μ ∈ S, μ ≠ β → ‖μ‖ < 1)
    (ℓ : Fin n → ℂ) (hℓ0 : ℓ ≠ 0) (hℓ : ∀ w, ℓ ⬝ᵥ (A *ᵥ w) = β * (ℓ ⬝ᵥ w))
    (z : Fin n → ℂ) (hz : ℓ ⬝ᵥ z = 0) :
    Tendsto (fun K : ℕ => (A ^ K) *ᵥ z) atTop (𝓝 0) := by
  let b : S → (Fin n → ℂ) := fun μ => v μ
  have hli : LinearIndependent ℂ b := by
    refine Module.End.eigenvectors_linearIndependent' (Matrix.toLin' A) (fun μ : S => (μ : ℂ))
      Subtype.coe_injective b fun μ => ⟨?_, hv0 μ μ.2⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]; exact hv μ μ.2
  have hspan : Submodule.span ℂ (Set.range b) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp [hS])
  have hexp : ∀ w : Fin n → ℂ, ∃ c : S → ℂ, ∑ μ, c μ • b μ = w := fun w =>
    (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hspan ▸ Submodule.mem_top)
  have hkill : ∀ μ ∈ S, μ ≠ β → ℓ ⬝ᵥ v μ = 0 := by
    intro μ hμ hne
    have h1 := hℓ (v μ)
    rw [hv μ hμ, dotProduct_smul, smul_eq_mul] at h1
    have : (μ - β) * (ℓ ⬝ᵥ v μ) = 0 := by linear_combination h1
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  have hdot : ∀ c : S → ℂ, ℓ ⬝ᵥ (∑ μ, c μ • b μ) = c ⟨β, hβ⟩ * (ℓ ⬝ᵥ v β) := by
    intro c
    rw [dotProduct_sum, Finset.sum_eq_single ⟨β, hβ⟩]
    · simp [b, dotProduct_smul]
    · intro μ _ hne
      rw [dotProduct_smul, hkill μ μ.2 (fun h => hne (Subtype.ext h)), smul_zero]
    · simp
  have hβv : ℓ ⬝ᵥ v β ≠ 0 := by
    intro h0; apply hℓ0
    funext i
    obtain ⟨d, hd⟩ := hexp (Pi.single i 1)
    have := hdot d
    rw [hd, h0, mul_zero] at this
    simpa [dotProduct_single] using this
  obtain ⟨c, hc⟩ := hexp z
  have hcβ : c ⟨β, hβ⟩ = 0 := by
    have := hdot c
    rw [hc, hz] at this
    exact (mul_eq_zero.1 this.symm).resolve_right hβv
  have hpow : ∀ K : ℕ, (A ^ K) *ᵥ z = ∑ μ : S, (c μ * (μ : ℂ) ^ K) • b μ := by
    intro K
    rw [← hc, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Matrix.mulVec_smul, pow_mulVec_eig A μ (b μ) (hv μ μ.2) K, smul_smul]
  rw [show (fun K : ℕ => (A ^ K) *ᵥ z) = fun K => ∑ μ : S, (c μ * (μ : ℂ) ^ K) • b μ from funext hpow]
  rw [show (0 : Fin n → ℂ) = ∑ μ : S, (0 : ℂ) • b μ by simp]
  refine tendsto_finset_sum _ fun μ _ => Tendsto.smul_const ?_ _
  by_cases h : (μ : ℂ) = β
  · have hμ : μ = ⟨β, hβ⟩ := Subtype.ext h
    rw [hμ, hcβ]; simp
  · have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hsmall μ μ.2 h)).const_mul (c μ)
    simpa using this

end PisotSpec
