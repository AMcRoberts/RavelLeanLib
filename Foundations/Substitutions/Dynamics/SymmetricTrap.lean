import Foundations.Substitutions.Dynamics.CrossedParent
import Foundations.FiniteAdelicCarrier.PairedReturnCarrier

/-!
# The symmetric mechanism: free letter automorphisms give traps and glue the Perron lattice

`symmetric_trap`: if a fixed-point-free letter permutation `π` commutes with `σ` (`σ(π a) = π(σ a)` letterwise) and
preserves lengths, then `{(b, π b, 0)}` is a trap: closed under children and coincidence-free. (`σ(a)` and
`σ(π a)` have the same tile-length sequence, so children from positions `j ≠ k` never overlap; aligned children are
`(c, π c, 0)`, and `π` has no fixed letter.)

`orbit_glue`: let `O` be a set of letters containing `a`. If every Perron-lattice vector (`Ψ p = 0`) is constant on
`O` and every vector of the other factors' lattice (`Φ q = 0`) sums to zero over `O`, then `m • e_a ∈ L_P + L_rest`
forces `|O| ∣ m`. In particular (`|O| ≥ 2`) the Perron lattice does not split integrally: `GP ≠ 0`, and the class of
`e_a` in `GP` has order divisible by `|O|`.

For a free automorphism group with `V_P` equal to its fixed space, Perron-lattice vectors are invariant (hence
constant on orbits) and the other factors lie in the augmentation (orbit sums zero). This is the Thue–Morse
mechanism. It explains the sheets ≤ |GP| law only for symmetric traps (33 of the 300 trapped census sources).
-/

namespace PisotSpec
namespace Subst

variable {n : ℕ} (σ : Subst n)

theorem pos_map_eq {ℓ : Fin n → ℝ} (π : Fin n → Fin n) (hlen : ∀ a, ℓ (π a) = ℓ a) (w : List (Fin n)) (k : ℕ) :
    pos ℓ (w.map π) k = pos ℓ w k := by
  simp only [pos, ← List.map_take, List.map_map]
  congr 1
  exact List.map_congr_left fun a _ => hlen a

/-- **A free length-preserving letter automorphism gives a trap.** -/
theorem symmetric_trap {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (π : Fin n → Fin n)
    (hcomm : ∀ a, σ.img (π a) = (σ.img a).map π) (hlen : ∀ a, ℓ (π a) = ℓ a) (hfree : ∀ a, π a ≠ a) :
    (∀ o : Overlap n, o.2.1 = π o.1 → o.2.2 = 0 → ∀ c, σ.IsChild β ℓ o c → c.2.1 = π c.1 ∧ c.2.2 = 0) ∧
      (∀ o : Overlap n, o.2.1 = π o.1 → ¬ coincident o) := by
  refine ⟨?_, fun o ho hco => hfree o.1 (ho ▸ hco.1).symm⟩
  rintro ⟨a, b, u⟩ hb hu c ⟨j, k, hj, hk, rfl, hov⟩
  simp only at hb hu hj hk ⊢
  subst hb hu
  have hk' : k < (σ.img a).length := by rw [hcomm] at hk; simpa using hk
  have hposk : pos ℓ (σ.img (π a)) k = pos ℓ (σ.img a) k := by rw [hcomm, pos_map_eq π hlen]
  have hletk : (σ.img (π a))[k] = π ((σ.img a)[k]) := by simp [hcomm]
  obtain ⟨h1, h2⟩ := hov
  simp only [mul_zero, zero_add, hposk, hletk, hlen] at h1 h2
  -- positions are strictly increasing, so the overlap forces j = k
  have hjk : j = k := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · -- j < k: pos k ≥ pos (j+1) = pos j + ℓ(σ a)[j]
      have := pos_mono' hℓ.1 (σ.img a) (Nat.succ_le_of_lt hlt) hk'.le
      rw [pos_succ ℓ _ j hj] at this
      linarith
    · have := pos_mono' hℓ.1 (σ.img a) (Nat.succ_le_of_lt hgt) hj.le
      rw [pos_succ ℓ _ k hk'] at this
      linarith
  subst hjk
  exact ⟨hletk, by rw [hposk]; ring⟩

end Subst
end PisotSpec

namespace Foundations.FiniteAdelicCarrier.Paired

open Matrix

variable {n d r : ℕ} (Φ : Matrix (Fin d) (Fin n) ℤ) (Ψ : Matrix (Fin r) (Fin n) ℤ)

/-- **Orbit glue.** -/
theorem orbit_glue (O : Finset (Fin n)) (a : Fin n) (ha : a ∈ O)
    (hP : ∀ p : Fin n → ℤ, Ψ *ᵥ p = 0 → ∀ b ∈ O, p b = p a)
    (hR : ∀ q : Fin n → ℤ, Φ *ᵥ q = 0 → ∑ b ∈ O, q b = 0) (m : ℤ)
    (hm : (m • Pi.single a 1 : Fin n → ℤ) ∈ glue Φ Ψ) : (O.card : ℤ) ∣ m := by
  obtain ⟨p, q, hpq, hp, hq⟩ := hm
  have hsum : ∑ b ∈ O, (m • Pi.single a 1 : Fin n → ℤ) b = ∑ b ∈ O, p b + ∑ b ∈ O, q b := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b _ => by rw [hpq]; rfl
  have hl : ∑ b ∈ O, (m • Pi.single a 1 : Fin n → ℤ) b = m := by
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' O a (fun _ => m)]; simp [ha]
  have hpc : ∑ b ∈ O, p b = O.card * p a := by
    rw [Finset.sum_congr rfl (hP p hp), Finset.sum_const, nsmul_eq_mul]
  rw [hl, hpc, hR q hq, add_zero] at hsum
  exact ⟨p a, hsum⟩

/-- An orbit of size at least two prevents integral Perron splitting. -/
theorem orbit_not_split (O : Finset (Fin n)) (a : Fin n) (ha : a ∈ O) (hO : 2 ≤ O.card)
    (hP : ∀ p : Fin n → ℤ, Ψ *ᵥ p = 0 → ∀ b ∈ O, p b = p a)
    (hR : ∀ q : Fin n → ℤ, Φ *ᵥ q = 0 → ∑ b ∈ O, q b = 0) : ¬ IntegralSplit Φ Ψ := by
  intro hs
  have := orbit_glue Φ Ψ O a ha hP hR 1 (by simpa using hs (Pi.single a 1))
  have h1 : (O.card : ℤ) ≤ 1 := Int.le_of_dvd one_pos this
  omega

end Foundations.FiniteAdelicCarrier.Paired
