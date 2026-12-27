import Foundations.Substitutions.Dynamics.TrapSubstitution

/-!
# Lifted jump registers of a trap

For an invertible Pisot substitution the length map `D ↦ Σ ℓ_a D_a` is injective on `ℤⁿ`
(`lam_injective_of_invertiblePisot`), so an overlap offset that is a lattice length has a unique lift.
Across the right cut of a trap state the offset changes by `-ℓ_x` (the plus tile ends first), `+ℓ_y`
(the minus tile ends first) or `ℓ_y - ℓ_x` (common cut). The lifted jump `-e_x`, `+e_y` or `e_y - e_x`
is therefore edge-consistent: for adjacent states `lift o₂ = lift o₁ + jump o₁`.

`jump_register`: every linear functional of the lifted jump is a boundary vector of the trap
substitution, hence eventually periodic under the trap transfer (it lies in the eigenvalue-`0` /
root-of-unity part). This uses the original irreducibility through the uniqueness of lifts.
-/

open Classical

namespace PisotSpec

namespace Subst

open Foundations.Substitutions.Dynamics.WordSystemBoundary Matrix

variable {n : ℕ} (σ : Subst n)

/-- The lifted offset jump across the right cut of an overlap. -/
noncomputable def jump (ℓ : Fin n → ℝ) (o : Overlap n) : Fin n → ℤ :=
  if ℓ o.1 < o.2.2 + ℓ o.2.1 then -Pi.single o.1 1
  else if o.2.2 + ℓ o.2.1 < ℓ o.1 then Pi.single o.2.1 1
  else Pi.single o.2.1 1 - Pi.single o.1 1

theorem jump_length (ℓ : Fin n → ℝ) (o : Overlap n) :
    ∑ a, ℓ a * (jump ℓ o a : ℝ) =
      if ℓ o.1 < o.2.2 + ℓ o.2.1 then -ℓ o.1
      else if o.2.2 + ℓ o.2.1 < ℓ o.1 then ℓ o.2.1 else ℓ o.2.1 - ℓ o.1 := by
  unfold jump
  split_ifs <;> simp [Pi.single_apply, Finset.sum_sub_distrib, mul_sub]

/-- Adjacent states differ in lifted offset by the lifted jump. -/
theorem lift_adj {ℓ : Fin n → ℝ}
    (inj : ∀ δ : Fin n → ℤ, ∑ a, ℓ a * (δ a : ℝ) = 0 → δ = 0)
    {o₁ o₂ : Overlap n} (h : Adj ℓ o₁ o₂) (D₁ D₂ : Fin n → ℤ)
    (h₁ : ∑ a, ℓ a * (D₁ a : ℝ) = o₁.2.2) (h₂ : ∑ a, ℓ a * (D₂ a : ℝ) = o₂.2.2) :
    D₂ = D₁ + jump ℓ o₁ := by
  have key : ∑ a, ℓ a * ((D₂ - (D₁ + jump ℓ o₁)) a : ℝ) = 0 := by
    simp only [Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add, mul_sub, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [h₁, h₂, jump_length]
    obtain ⟨_, hT | hS | hC⟩ := h
    · obtain ⟨_, hu, hc⟩ := hT
      rw [if_pos hc, hu]; ring
    · obtain ⟨_, hu, hc⟩ := hS
      rw [if_neg (by linarith), if_pos hc, hu]; ring
    · obtain ⟨hc, hu⟩ := hC
      rw [if_neg (by linarith), if_neg (by linarith), hu]; linarith
  exact (sub_eq_zero.mp (inj _ key))

variable {σ}

/-- **Lifted jump registers.** For an invertible Pisot substitution and a trap whose offsets are
lattice lengths, every linear functional `φ` of the lifted jump is eventually periodic under the trap
transfer: it lies in the eigenvalue-`0` / root-of-unity part of the trap transfer matrix. -/
theorem jump_register (hσ : σ.InvertiblePisot) {β : ℝ} {ℓ : Fin n → ℝ}
    (hP : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ) (T : Finset (Overlap n))
    (hTo : ∀ o ∈ T, IsOverlap ℓ o ∧ ¬ coincident o)
    (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    (lift : T → (Fin n → ℤ)) (hlift : ∀ s : T, ∑ a, ℓ a * (lift s a : ℝ) = s.1.2.2)
    (φ : Fin n → ℂ) :
    ∃ i p, 0 < p ∧
      (fun s : T => ∑ k, φ k * (jump ℓ s.1 k : ℂ)) ᵥ*
          (trapWord hℓ (by linarith [hP.2.1]) T hTo hT).mat ^ i ᵥ*
          (trapWord hℓ (by linarith [hP.2.1]) T hTo hT).mat ^ p =
        (fun s : T => ∑ k, φ k * (jump ℓ s.1 k : ℂ)) ᵥ*
          (trapWord hℓ (by linarith [hP.2.1]) T hTo hT).mat ^ i := by
  have hβ : 0 < β := by linarith [hP.2.1]
  have inj := σ.lam_injective_of_invertiblePisot hσ hP hℓ
  set W := trapWord hℓ hβ T hTo hT
  have himg : ∀ s, WordSystem.ChainAdj (fun a b : T => Adj ℓ a.1 b.1) (W.img s) := by
    intro s
    apply chainAdj_val
    show WordSystem.ChainAdj (Adj ℓ) ((trapImg hℓ hβ T hTo hT s).map Subtype.val)
    rw [trapImg_val]
    exact trapSub_chain hℓ hβ (hTo s.1 s.2).1
  have hstep : ∀ a b : T, Adj ℓ a.1 b.1 → Adj ℓ (W.lastL a).1 (W.firstL b).1 := by
    intro a b h
    obtain ⟨c₁, c₂, h1, h2, hc⟩ := adj_step hℓ hβ h
    rw [trapWord_lastL hℓ hβ T hTo hT h1, trapWord_firstL hℓ hβ T hTo hT h2]
    exact hc
  let P : T → ℂ := fun s => ∑ k, φ k * (lift s k : ℂ)
  let N : T → ℂ := fun s => ∑ k, φ k * ((lift s k : ℂ) + (jump ℓ s.1 k : ℂ))
  have hPN : ∀ a b : T, Adj ℓ a.1 b.1 → N a = P b := by
    intro a b h
    have e := lift_adj inj h (lift a) (lift b) (hlift a) (hlift b)
    simp only [N, P, e, Pi.add_apply, Int.cast_add]
  have hbdry : WordSystem.bdry P N = fun s : T => ∑ k, φ k * (jump ℓ s.1 k : ℂ) := by
    funext s
    simp only [WordSystem.bdry, N, P, mul_add, Finset.sum_add_distrib]
    ring
  rw [← hbdry]
  exact W.bdry_cyclotomic_adj (fun a b : T => Adj ℓ a.1 b.1) himg hstep P N hPN

end Subst

end PisotSpec
