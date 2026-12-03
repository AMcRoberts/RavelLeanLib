import Mathlib

/-! # A common root mod p forces p ∣ Res

REDUCTION_THEOREM.md, Theorem 9, last step: if `f` (monic) and `g` in `ℤ[X]` have reductions mod `p` with a common root in
some field extension of `ZMod p`, then `p ∣ Res(f, g)`. With `f` the minimal polynomial of `β` and `g` a factor of `𝒫_σ`,
this places every prime with forced eigenvalues in the finite set `E(σ)`. -/

namespace Foundations.Substitutions.Dynamics.ResultantPrime

open Polynomial

theorem prime_dvd_resultant (p : ℕ) [Fact p.Prime] (f g : ℤ[X]) (hf : f.Monic) (n : ℕ) (hg : g.natDegree ≤ n)
    {K : Type*} [Field K] [Algebra (ZMod p) K] (α : K)
    (hfα : aeval α (f.map (Int.castRingHom (ZMod p))) = 0)
    (hgα : aeval α (g.map (Int.castRingHom (ZMod p))) = 0) :
    (p : ℤ) ∣ resultant f g f.natDegree n := by
  set φ := Int.castRingHom (ZMod p)
  set F := f.map φ
  set G := g.map φ
  have hFm : F.Monic := hf.map φ
  have hFdeg : F.natDegree = f.natDegree := hf.natDegree_map φ
  have hGdeg : G.natDegree ≤ n := (natDegree_map_le).trans hg
  -- reduce mod p
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← eq_intCast φ, ← resultant_map_map]
  -- drop the size parameter n to deg G (F is monic, so the correction factor is 1)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hGdeg
  rw [hk, resultant_add_right_deg F G _ _ k le_rfl, ← hFdeg, hFm.coeff_natDegree, one_pow, one_mul]
  -- F, G not coprime: a common root in K
  have hnc : ¬ IsCoprime F G := by
    rintro ⟨a, b, hab⟩
    have := congrArg (aeval α) hab
    simp only [map_add, map_mul, map_one] at this
    rw [hfα, hgα, mul_zero, mul_zero, add_zero] at this
    exact zero_ne_one this
  exact (resultant_eq_zero_iff (f := F) (g := G)).2 ⟨Or.inl hFm.ne_zero, hnc⟩
end Foundations.Substitutions.Dynamics.ResultantPrime
