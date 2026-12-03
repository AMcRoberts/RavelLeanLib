import Foundations.Substitutions.Dynamics.PisotTrapSpec

/-!
# Linear Carrier Principle ⇒ the Pisot conjecture (trap form)

A *carrier* for lengths `ℓ` is a nonzero rational vector `δ` with `Λ δ = Σ δ_a ℓ_a = 0`:
room in `ker Λ` for the holonomy lattice of a trap to live.

* `no_carrier_of_irreducible`: if `M.charpoly` is irreducible over `ℚ` and `ℓ` is a positive
  left `β`-eigenvector, there is no carrier. (`f ↦ f(M) δ` is injective on degree `< n`
  by Bezout with the irreducible `p` and Cayley–Hamilton, hence onto; so every `e_a = f(M) δ`
  and `ℓ_a = f(β) Λ δ = 0`.)
* `LinearCarrierPrinciple`: every real trap has a carrier.
* `pisot_of_LCP`: `LinearCarrierPrinciple → PisotConjectureTrap`.
-/

open Polynomial Matrix

namespace PisotSpec

variable {n : ℕ}

/-- `Λ v = Σ_a ℓ_a v_a` for rational `v`. -/
noncomputable def Lam (ℓ : Fin n → ℝ) (v : Fin n → ℚ) : ℝ := ∑ a, ℓ a * (v a : ℝ)

lemma Lam_add (ℓ : Fin n → ℝ) (v w : Fin n → ℚ) : Lam ℓ (v + w) = Lam ℓ v + Lam ℓ w := by
  simp [Lam, mul_add, Finset.sum_add_distrib]

lemma Lam_smul (ℓ : Fin n → ℝ) (c : ℚ) (v : Fin n → ℚ) : Lam ℓ (c • v) = (c : ℝ) * Lam ℓ v := by
  simp [Lam, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring

/-- `Λ (M v) = β Λ v` for a left `β`-eigenvector `ℓ` of the integer matrix `M`. -/
lemma Lam_mulVec (M : Matrix (Fin n) (Fin n) ℤ) (β : ℝ) (ℓ : Fin n → ℝ)
    (hℓ : ∀ b, ℓ b * β = ∑ a, ℓ a * (M a b : ℝ)) (v : Fin n → ℚ) :
    Lam ℓ ((M.map (Int.castRingHom ℚ)) *ᵥ v) = β * Lam ℓ v := by
  simp only [Lam, Matrix.mulVec, dotProduct, Matrix.map_apply, Rat.cast_sum, Rat.cast_mul,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have := hℓ b
  calc _ = (∑ a, ℓ a * (M a b : ℝ)) * (v b : ℝ) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by simp; ring
    _ = β * (ℓ b * (v b : ℝ)) := by rw [← this]; ring

lemma Lam_aeval (M : Matrix (Fin n) (Fin n) ℤ) (β : ℝ) (ℓ : Fin n → ℝ)
    (hℓ : ∀ b, ℓ b * β = ∑ a, ℓ a * (M a b : ℝ)) (f : ℚ[X]) (v : Fin n → ℚ) :
    Lam ℓ ((aeval (M.map (Int.castRingHom ℚ)) f) *ᵥ v) = (f.map (algebraMap ℚ ℝ)).eval β * Lam ℓ v := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Matrix.add_mulVec, Lam_add, hp, hq, Polynomial.map_add, eval_add, add_mul]
  | monomial k c =>
    induction k generalizing v with
    | zero =>
      simp [Matrix.smul_mulVec, Lam_smul, Algebra.algebraMap_eq_smul_one]
    | succ k ih =>
      have h1 : aeval (M.map (Int.castRingHom ℚ)) (monomial (k + 1) c) =
          aeval (M.map (Int.castRingHom ℚ)) (monomial k c) * M.map (Int.castRingHom ℚ) := by
        rw [← monomial_mul_X, map_mul, aeval_X]
      rw [h1, ← Matrix.mulVec_mulVec, ih, Lam_mulVec M β ℓ hℓ]
      simp [eval_monomial, pow_succ]; ring

/-- **No carrier in the irreducible case.** -/
theorem no_carrier_of_irreducible (M : Matrix (Fin n) (Fin n) ℤ)
    (hirr : Irreducible ((M.charpoly).map (Int.castRingHom ℚ)))
    (β : ℝ) (ℓ : Fin n → ℝ) (hpos : ∀ a, 0 < ℓ a)
    (hℓ : ∀ b, ℓ b * β = ∑ a, ℓ a * (M a b : ℝ))
    (δ : Fin n → ℚ) (hδ : δ ≠ 0) (hΛ : Lam ℓ δ = 0) : False := by
  set MQ := M.map (Int.castRingHom ℚ)
  set p := (M.charpoly).map (Int.castRingHom ℚ)
  have hpM : aeval MQ p = 0 := by
    have : p = MQ.charpoly := (Matrix.charpoly_map M (Int.castRingHom ℚ)).symm
    rw [this]; exact Matrix.aeval_self_charpoly MQ
  have hpdeg : p.natDegree = n := by
    simp [p, (charpoly_monic M).natDegree_map, charpoly_natDegree_eq_dim]
  -- the Krylov map on polynomials of degree < n
  let φ : degreeLT ℚ n →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun f => (aeval MQ (f : ℚ[X])) *ᵥ δ
      map_add' := fun f g => by simp [Matrix.add_mulVec]
      map_smul' := fun c f => by simp [Matrix.smul_mulVec] }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    by_contra hf0
    have hfne : (f : ℚ[X]) ≠ 0 := fun h => hf0 (Subtype.ext h)
    have hdeg : (f : ℚ[X]).degree < n := mem_degreeLT.1 f.2
    have hndvd : ¬ p ∣ (f : ℚ[X]) := by
      intro hd
      have := Polynomial.natDegree_le_of_dvd hd hfne
      have h2 : (f : ℚ[X]).natDegree < n := by
        rw [Polynomial.degree_eq_natDegree hfne] at hdeg; exact_mod_cast hdeg
      omega
    obtain ⟨a, b, hab⟩ := (hirr.coprime_iff_not_dvd.2 hndvd)
    have hδ0 : δ = 0 := by
      have e := congrArg (fun g => (aeval MQ g) *ᵥ δ) hab
      simp only [map_add, map_mul, hpM, mul_zero, zero_add, map_one, Matrix.one_mulVec] at e
      rw [← e, ← Matrix.mulVec_mulVec]
      have : (aeval MQ (f : ℚ[X])) *ᵥ δ = 0 := hf
      rw [this, Matrix.mulVec_zero]
    exact hδ hδ0
  have hsurj : Function.Surjective φ := by
    have hdim : Module.finrank ℚ (degreeLT ℚ n) = Module.finrank ℚ (Fin n → ℚ) := by
      rw [(degreeLTEquiv ℚ n).finrank_eq]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj
  -- every basis vector is f(M) δ, so ℓ_a = f(β) Λ δ = 0
  have ha : ∀ a, ℓ a = 0 := by
    intro a
    obtain ⟨f, hf⟩ := hsurj (Pi.single a 1)
    have := Lam_aeval M β ℓ hℓ (f : ℚ[X]) δ
    have hfa : (aeval MQ (f : ℚ[X])) *ᵥ δ = Pi.single a 1 := hf
    rw [hfa, hΛ, mul_zero] at this
    simp only [Lam, Pi.single_apply] at this
    simpa [apply_ite, Finset.sum_ite_eq'] using this
  have h0 : n ≠ 0 := by
    intro h; subst h; exact hδ (funext fun i => i.elim0)
  exact (hpos ⟨0, Nat.pos_of_ne_zero h0⟩).ne' (ha _)

/-- A carrier: a nonzero integer vector in `ker Λ`. -/
def HasCarrier (ℓ : Fin n → ℝ) : Prop := ∃ δ : Fin n → ℤ, δ ≠ 0 ∧ ∑ a, ℓ a * (δ a : ℝ) = 0

/-- **Linear Carrier Principle**: conserved information (a real trap) needs a linear
carrier in `ker Λ`. (The full statement places the trap's holonomy lattice there; this is
the part the irreducible corollary uses.) -/
def LinearCarrierPrinciple : Prop :=
  ∀ (n : ℕ) (σ : Subst n) (β : ℝ) (ℓ : Fin n → ℝ), IsPisotPoly σ.mat.charpoly β → σ.LengthVec β ℓ →
    (∃ T : Finset (Subst.Overlap n), (∃ o ∈ T, σ.RealOverlap β ℓ o) ∧
      (∀ o ∈ T, Subst.IsOverlap ℓ o ∧ ¬ Subst.coincident o) ∧
      (∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)) → HasCarrier ℓ

/-- **LCP ⇒ Pisot conjecture (trap form).** -/
theorem pisot_of_LCP (h : LinearCarrierPrinciple) : PisotConjectureTrap := by
  intro n σ ⟨hdet, β₀, hP₀⟩ ⟨β, ℓ, hP, hℓ, hT⟩
  obtain ⟨δ, hδ, hΛ⟩ := h n σ β ℓ hP hℓ hT
  have hc0 : σ.mat.charpoly.coeff 0 ≠ 0 := by
    intro h0; apply hdet; rw [Matrix.det_eq_sign_charpoly_coeff, h0, mul_zero]
  have hirrZ := irreducible_of_pisot hP hc0
  have hirr : Irreducible (σ.mat.charpoly.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hP.1.isPrimitive).1 hirrZ
  refine no_carrier_of_irreducible σ.mat hirr β ℓ hℓ.1 hℓ.2 (fun a => (δ a : ℚ)) ?_ ?_
  · intro h0; apply hδ; funext a; have := congrFun h0 a; simpa using this
  · simpa [Lam] using hΛ

end PisotSpec
