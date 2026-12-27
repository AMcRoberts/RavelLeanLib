import Foundations.Substitutions.Dynamics.PisotCarrier
import Foundations.Substitutions.Dynamics.PisotIrreducible

/-!
# The alias channel of a Pisot substitution is nilpotent

For a genuinely Pisot characteristic polynomial (`IsPisotPoly`: simple Perron root `β > 1`, every
other root strictly inside the unit disk), Kronecker's observation gives `χ_M = X^k · Q` with `Q`
irreducible and `Q(0) ≠ 0`. The zero-length rational vectors (the alias channel `ker Λ`) are
exactly the vectors killed by a power of `M`:

* `pisot_split`: `χ_M = X^k · Q`, `Q(0) ≠ 0`, `Q` Pisot (so irreducible).
* `lam_zero_imp_nilpotent`: `Λ δ = 0 ⇒ Mⁿ δ = 0`.

So an alias (two letter combinations of equal length) exists only through the nilpotent factor,
and every alias vector is annihilated after `n` substitution steps: the hidden channel of a
genuinely Pisot substitution is transient. For `InvertiblePisot` (`k = 0`) this is
`lam_injective_of_invertiblePisot`.

Proof: `u = Mⁿ δ` lies in `ker Q(M)` and has `Λ u = 0`. If `u ≠ 0`, its Krylov map on
polynomials of degree `< deg Q` is injective (Bezout with the irreducible `Q`), so it fills
`ker Q(M)`, whose dimension is at most `deg Q` because it meets the generalized `0`-eigenspace
(dimension `k`, `finrank_maxGenEigenspace_eq`) trivially. Then `Λ` vanishes on `ker Q(M)` and on
`ker M^k`, whose sum is everything (Cayley–Hamilton, coprimality): `ℓ = 0`, impossible.
-/

open Polynomial Matrix Module

namespace PisotSpec

variable {n : ℕ}

/-- Kronecker split of a Pisot polynomial: `p = X^k · q`, `q(0) ≠ 0`, `q` Pisot. -/
theorem pisot_split {p : ℤ[X]} {β : ℝ} (hP : IsPisotPoly p β) :
    ∃ k : ℕ, ∃ q : ℤ[X], p = X ^ k * q ∧ q.coeff 0 ≠ 0 ∧ IsPisotPoly q β := by
  have hp0 : p ≠ 0 := hP.1.ne_zero
  obtain ⟨q, hpq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  simp only [map_zero, sub_zero] at hpq hnd
  refine ⟨p.rootMultiplicity 0, q, hpq, fun h => hnd (X_dvd_iff.2 h), ?_⟩
  have hqm : q.Monic := by
    have hm := hP.1
    rw [hpq] at hm
    exact (monic_X_pow _).of_mul_monic_left hm
  have hβ0 : (β : ℂ) ≠ 0 := by exact_mod_cast (show β ≠ 0 by linarith [hP.2.1])
  have hmap : p.map (Int.castRingHom ℂ) = X ^ p.rootMultiplicity 0 * q.map (Int.castRingHom ℂ) := by
    rw [hpq, Polynomial.map_mul, Polynomial.map_pow, map_X]
    congr 1
    rw [← hpq]
  refine ⟨hqm, hP.2.1, ?_, ?_⟩
  · have hne : X ^ p.rootMultiplicity 0 * q.map (Int.castRingHom ℂ) ≠ 0 := by
      rw [← hmap]; exact (hP.1.map _).ne_zero
    have h1 := hP.2.2.1
    rw [hmap, rootMultiplicity_mul hne] at h1
    have h2 : rootMultiplicity (β : ℂ) ((X : ℂ[X]) ^ p.rootMultiplicity 0) = 0 := by
      rw [rootMultiplicity_eq_zero_iff]
      intro h; simp [IsRoot, hβ0] at h
    omega
  · intro z hz hzβ
    apply hP.2.2.2 z _ hzβ
    have hq0 : q.map (Int.castRingHom ℂ) ≠ 0 := (hqm.map _).ne_zero
    rw [mem_roots hq0] at hz
    rw [mem_roots (hP.1.map _).ne_zero, hmap, IsRoot, eval_mul, hz.eq_zero, mul_zero]

/-- **The alias channel is nilpotent.** For a Pisot characteristic polynomial and a positive
left `β`-eigenvector `ℓ`, every rational zero-length vector is killed by `Mⁿ`. -/
theorem lam_zero_imp_nilpotent (M : Matrix (Fin n) (Fin n) ℤ) {β : ℝ}
    (hP : IsPisotPoly M.charpoly β) (ℓ : Fin n → ℝ) (hpos : ∀ a, 0 < ℓ a)
    (hℓ : ∀ b, ℓ b * β = ∑ a, ℓ a * (M a b : ℝ))
    (δ : Fin n → ℚ) (hΛ : Lam ℓ δ = 0) : ((M.map (Int.castRingHom ℚ)) ^ n) *ᵥ δ = 0 := by
  classical
  set MQ := M.map (Int.castRingHom ℚ) with hMQ
  obtain ⟨k, q, hpq, hq0, hqP⟩ := pisot_split hP
  have hβ0 : 0 < β := by linarith [hP.2.1]
  -- Q over ℚ is irreducible
  have hqirr : Irreducible (q.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hqP.1.isPrimitive).1
      (irreducible_of_pisot hqP hq0)
  set Q := q.map (Int.castRingHom ℚ) with hQ
  set f : Module.End ℚ (Fin n → ℚ) := Matrix.toLin' MQ with hf
  -- aeval through toLin'
  have haev : ∀ g : ℚ[X], aeval f g = Matrix.toLin' (aeval MQ g) := by
    intro g
    have h := Polynomial.aeval_algHom_apply
      (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℚ ≃ₐ[ℚ] _).toAlgHom MQ g
    apply LinearMap.ext
    intro v
    exact congrFun (congrArg DFunLike.coe h) v
  have happ : ∀ (g : ℚ[X]) (v : Fin n → ℚ), aeval f g v = (aeval MQ g) *ᵥ v := by
    intro g v; rw [haev, Matrix.toLin'_apply]
  -- charpoly of f over ℚ = X^k * Q
  have hchar : f.charpoly = X ^ k * Q := by
    rw [hf, Matrix.charpoly_toLin', hMQ, Matrix.charpoly_map, hpq, Polynomial.map_mul,
      Polynomial.map_pow, map_X]
  have hdeg : n = k + Q.natDegree := by
    have h1 : f.charpoly.natDegree = n := by
      rw [LinearMap.charpoly_natDegree]; simp
    rw [hchar, natDegree_mul (pow_ne_zero _ X_ne_zero) (hqirr.ne_zero), natDegree_X_pow] at h1
    omega
  have hQX : IsCoprime Q X := by
    refine (irreducible_X.coprime_iff_not_dvd.2 ?_).symm
    intro hd
    apply hq0
    have := X_dvd_iff.1 hd
    simpa [hQ, coeff_map] using this
  -- Λ vanishes on vectors killed by a power of M
  have hΛpow : ∀ (m : ℕ) (v : Fin n → ℚ), (MQ ^ m) *ᵥ v = 0 → Lam ℓ v = 0 := by
    intro m v hv
    have := Lam_aeval M β ℓ hℓ (X ^ m) v
    rw [map_pow, aeval_X, hv] at this
    simp only [Polynomial.map_pow, map_X, eval_pow, eval_X] at this
    have h0 : Lam ℓ 0 = 0 := by simp [Lam]
    rw [h0] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ hβ0.ne')
  -- u = Mⁿ δ is in ker Q(M) and has Λ u = 0
  set u := (MQ ^ n) *ᵥ δ with hu
  have hΛu : Lam ℓ u = 0 := by
    have := Lam_aeval M β ℓ hℓ (X ^ n) δ
    rw [map_pow, aeval_X, hΛ, mul_zero] at this
    exact this
  have hCH : aeval MQ (X ^ k * Q) = 0 := by
    have : MQ.charpoly = X ^ k * Q := by
      rw [hMQ, Matrix.charpoly_map, hpq, Polynomial.map_mul, Polynomial.map_pow, map_X]
    rw [← this]; exact Matrix.aeval_self_charpoly MQ
  have huQ : (aeval MQ Q) *ᵥ u = 0 := by
    have hkn : k ≤ n := by omega
    have hpoly : Q * X ^ n = X ^ (n - k) * (X ^ k * Q) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hkn, mul_comm]
    have hmat : aeval MQ Q * MQ ^ n =
        aeval MQ ((X : ℚ[X]) ^ (n - k)) * aeval MQ ((X : ℚ[X]) ^ k * Q) := by
      rw [← map_mul, ← hpoly, map_mul, map_pow, aeval_X]
    rw [hu, Matrix.mulVec_mulVec, hmat, hCH, mul_zero, Matrix.zero_mulVec]
  by_contra hne
  have hu0 : u ≠ 0 := hne
  -- Krylov map on degree < deg Q
  set d := Q.natDegree with hd
  let φ : degreeLT ℚ d →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun g => (aeval MQ (g : ℚ[X])) *ᵥ u
      map_add' := fun g h => by simp [Matrix.add_mulVec]
      map_smul' := fun c g => by simp [Matrix.smul_mulVec] }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    by_contra hg0
    have hgne : (g : ℚ[X]) ≠ 0 := fun h => hg0 (Subtype.ext h)
    have hgdeg : (g : ℚ[X]).degree < d := mem_degreeLT.1 g.2
    have hndvd : ¬ Q ∣ (g : ℚ[X]) := by
      intro hdv
      have := Polynomial.natDegree_le_of_dvd hdv hgne
      have h2 : (g : ℚ[X]).natDegree < d := by
        rw [Polynomial.degree_eq_natDegree hgne] at hgdeg; exact_mod_cast hgdeg
      omega
    obtain ⟨a, b, hab⟩ := hqirr.coprime_iff_not_dvd.2 hndvd
    apply hu0
    have e := congrArg (fun g' => (aeval MQ g') *ᵥ u) hab
    simp only [map_add, map_mul, map_one, Matrix.one_mulVec, Matrix.add_mulVec,
      ← Matrix.mulVec_mulVec, huQ, Matrix.mulVec_zero, zero_add] at e
    have hgu : (aeval MQ (g : ℚ[X])) *ᵥ u = 0 := hg
    rw [hgu, Matrix.mulVec_zero] at e
    exact e.symm
  -- range φ ≤ ker Q(f), dim ker Q(f) ≤ d
  let KQ := LinearMap.ker (aeval f Q)
  have hrange : LinearMap.range φ ≤ KQ := by
    rintro _ ⟨g, rfl⟩
    show aeval f Q ((aeval MQ (g : ℚ[X])) *ᵥ u) = 0
    rw [happ, Matrix.mulVec_mulVec, ← map_mul, mul_comm, map_mul, ← Matrix.mulVec_mulVec, huQ,
      Matrix.mulVec_zero]
  have hdisj : Disjoint KQ (f.maxGenEigenspace 0) := by
    rw [Submodule.disjoint_def]
    intro v hvQ hvG
    obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace f 0 v).1 hvG
    have hcop : IsCoprime Q (X ^ m) := hQX.pow_right
    have := Submodule.disjoint_def.1 (Polynomial.disjoint_ker_aeval_of_isCoprime f hcop) v hvQ
    apply this
    rw [LinearMap.mem_ker, map_pow, aeval_X]
    simpa using hm
  have hfinG : finrank ℚ (f.maxGenEigenspace 0) = k := by
    rw [LinearMap.finrank_maxGenEigenspace_eq, hchar, rootMultiplicity_mul (by
      exact mul_ne_zero (pow_ne_zero _ X_ne_zero) hqirr.ne_zero)]
    have h1 : rootMultiplicity (0 : ℚ) ((X : ℚ[X]) ^ k) = k := by
      simpa using rootMultiplicity_X_sub_C_pow (0 : ℚ) k
    have h2 : rootMultiplicity (0 : ℚ) Q = 0 := by
      rw [rootMultiplicity_eq_zero_iff]
      intro hr
      exfalso
      apply hq0
      have : Q.coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero]; exact hr
      simpa [hQ, coeff_map] using this
    omega
  have hKQle : finrank ℚ KQ ≤ d := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq KQ (f.maxGenEigenspace 0)
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hsum
    have hle := Submodule.finrank_le (KQ ⊔ f.maxGenEigenspace 0)
    simp only [Module.finrank_fin_fun] at hle
    omega
  have hrangeEq : LinearMap.range φ = KQ := by
    apply Submodule.eq_of_le_of_finrank_le hrange
    rw [LinearMap.finrank_range_of_inj hinj, (degreeLTEquiv ℚ d).finrank_eq]
    simpa using hKQle
  -- Λ vanishes on KQ and on ker f^k; their sup is everything
  have hΛKQ : ∀ v ∈ KQ, Lam ℓ v = 0 := by
    intro v hv
    rw [← hrangeEq] at hv
    obtain ⟨g, rfl⟩ := hv
    show Lam ℓ ((aeval MQ (g : ℚ[X])) *ᵥ u) = 0
    rw [Lam_aeval M β ℓ hℓ, hΛu, mul_zero]
  have htop : KQ ⊔ LinearMap.ker (aeval f ((X : ℚ[X]) ^ k)) = ⊤ := by
    rw [Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime f hQX.pow_right, mul_comm, ← hchar,
      LinearMap.aeval_self_charpoly, LinearMap.ker_zero]
  have hpos0 : ∀ a, ℓ a = 0 := by
    intro a
    have hmem : (Pi.single a (1 : ℚ)) ∈ KQ ⊔ LinearMap.ker (aeval f ((X : ℚ[X]) ^ k)) := by
      rw [htop]; trivial
    obtain ⟨w₁, hw₁, w₂, hw₂, hsum⟩ := Submodule.mem_sup.1 hmem
    have h1 := hΛKQ w₁ hw₁
    have h2 : Lam ℓ w₂ = 0 := by
      apply hΛpow k w₂
      have := LinearMap.mem_ker.1 hw₂
      rw [happ, map_pow, aeval_X] at this
      exact this
    have : Lam ℓ (Pi.single a 1) = 0 := by rw [← hsum, Lam_add, h1, h2, add_zero]
    have hs : Lam ℓ (Pi.single a (1 : ℚ)) = ℓ a := by
      unfold Lam
      rw [Finset.sum_eq_single a (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]
      simp
    rw [hs] at this
    exact this
  obtain ⟨a, -⟩ := Function.ne_iff.1 hu0
  exact (hpos a).ne' (hpos0 a)

end PisotSpec
