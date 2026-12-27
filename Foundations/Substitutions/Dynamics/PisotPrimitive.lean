import Foundations.Substitutions.Dynamics.TrapCharge
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

/-!
# Irreducible Pisot substitutions are primitive

`PisotTrapSpec` asserts in prose that primitivity follows from `InvertiblePisot`.  This file proves
it, with Mathlib's `Matrix.IsPrimitive` as the definition.

* `mat_pow_apply`: `(Mᵏ)_{ab}` counts `a` in `σᵏ(b)`.
* `reach_of_irreducible`: an irreducible characteristic polynomial makes every letter reachable
  from every letter (every basis vector is cyclic).
* `mat_isPrimitive`: a period `g ≥ 2` of the cycle lengths would give a diagonal `D` with
  `M (D v) = ω⁻¹ D (M v)`, `ω = e^{2πi/g}`, so `ω⁻¹ β` would be a second root of modulus `β`.
-/

open Polynomial Matrix

namespace PisotSpec

namespace Subst

variable {n : ℕ} (σ : Subst n)

theorem count_flatMap (a : Fin n) (l : List (Fin n)) :
    ((l.flatMap σ.img).count a : ℤ) = ∑ c, σ.mat a c * (l.count c : ℤ) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.flatMap_cons, List.count_append, Nat.cast_add, ih]
    simp only [List.count_cons, beq_iff_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp [mat]
    ring

/-- `(Mᵏ)_{ab}` is the number of `a` in `σᵏ(b)`. -/
theorem mat_pow_apply (k : ℕ) (a b : Fin n) : (σ.mat ^ k) a b = ((σ.iter k b).count a : ℤ) := by
  induction k generalizing a with
  | zero =>
    simp only [pow_zero, iter, List.count_singleton]
    by_cases h : a = b
    · subst h; simp
    · simp [Matrix.one_apply, h, Ne.symm h]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply, iter_succ, count_flatMap]
    exact Finset.sum_congr rfl fun c _ => by rw [ih]

theorem mat_nonneg (a b : Fin n) : 0 ≤ σ.mat a b := by simp [mat]

theorem mat_pow_pos_iff (k : ℕ) (a b : Fin n) : 0 < (σ.mat ^ k) a b ↔ a ∈ σ.iter k b := by
  rw [mat_pow_apply]; simp [List.count_pos_iff]

theorem mem_iter_trans {j k : ℕ} {a b c : Fin n} (h1 : c ∈ σ.iter j b) (h2 : a ∈ σ.iter k c) :
    a ∈ σ.iter (j + k) b := by
  rw [iter_add]; exact List.mem_flatMap.2 ⟨c, h1, h2⟩

theorem iter_one (b : Fin n) : σ.iter 1 b = σ.img b := by simp [iter]

/-- **Strong connectivity.**  If the characteristic polynomial is irreducible over `ℚ`, every
letter occurs in some iterate of every letter: the Krylov span of `e_b` is everything. -/
theorem reach_of_irreducible (hirr : Irreducible ((σ.mat.charpoly).map (Int.castRingHom ℚ)))
    (a b : Fin n) : ∃ k, a ∈ σ.iter k b := by
  classical
  set M := σ.mat
  set MQ := M.map (Int.castRingHom ℚ)
  set p := (M.charpoly).map (Int.castRingHom ℚ)
  set δ : Fin n → ℚ := Pi.single b 1
  have hpM : aeval MQ p = 0 := by
    have : p = MQ.charpoly := (Matrix.charpoly_map M (Int.castRingHom ℚ)).symm
    rw [this]; exact Matrix.aeval_self_charpoly MQ
  have hδ : δ ≠ 0 := fun h => by simpa [δ] using congrFun h b
  let φ : degreeLT ℚ n →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun f => (aeval MQ (f : ℚ[X])) *ᵥ δ
      map_add' := fun f g => by simp [Matrix.add_mulVec]
      map_smul' := fun c f => by simp [Matrix.smul_mulVec] }
  have hpdeg : p.natDegree = n := by
    simp [p, (charpoly_monic M).natDegree_map, charpoly_natDegree_eq_dim]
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
    obtain ⟨u, w, huw⟩ := (hirr.coprime_iff_not_dvd.2 hndvd)
    apply hδ
    have e := congrArg (fun g => (aeval MQ g) *ᵥ δ) huw
    simp only [map_add, map_mul, hpM, mul_zero, zero_add, map_one, Matrix.one_mulVec] at e
    rw [← e, ← Matrix.mulVec_mulVec]
    have : (aeval MQ (f : ℚ[X])) *ᵥ δ = 0 := hf
    rw [this, Matrix.mulVec_zero]
  have hsurj : Function.Surjective φ := by
    have hdim : Module.finrank ℚ (degreeLT ℚ n) = Module.finrank ℚ (Fin n → ℚ) := by
      rw [(degreeLTEquiv ℚ n).finrank_eq]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj
  obtain ⟨f, hf⟩ := hsurj (Pi.single a 1)
  have hfa : (aeval MQ (f : ℚ[X])) *ᵥ δ = Pi.single a 1 := hf
  by_contra hno
  push_neg at hno
  have hzero : ∀ k, (MQ ^ k) a b = 0 := by
    intro k
    have h0 : ¬ 0 < (M ^ k) a b := fun h => hno k ((σ.mat_pow_pos_iff k a b).1 h)
    have hnn : 0 ≤ (M ^ k) a b := by rw [mat_pow_apply]; positivity
    have : (M ^ k) a b = 0 := le_antisymm (not_lt.1 h0) hnn
    rw [show MQ ^ k = (M ^ k).map (Int.castRingHom ℚ) from
      ((RingHom.mapMatrix (Int.castRingHom ℚ)).map_pow M k).symm]
    simp [this]
  have := congrFun hfa a
  rw [Polynomial.aeval_eq_sum_range, Matrix.sum_mulVec] at this
  simp only [Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, δ,
    Matrix.mulVec_single_one, Matrix.col_apply, Matrix.transpose_apply, hzero, mul_zero,
    Finset.sum_const_zero, Pi.single_eq_same] at this
  simp only [Matrix.smul_apply, hzero, smul_zero, Finset.sum_const_zero] at this
  exact zero_ne_one this

theorem img_ne_nil (hdet : σ.mat.det ≠ 0) (b : Fin n) : σ.img b ≠ [] := by
  intro h
  apply hdet
  apply Matrix.det_eq_zero_of_column_eq_zero b
  intro a; simp [mat, h]

/-- Return lengths at `b₀`. -/
def returnSet (b₀ : Fin n) : Set ℕ := {k | b₀ ∈ σ.iter k b₀}

theorem zero_mem_returnSet (b₀ : Fin n) : 0 ∈ σ.returnSet b₀ := by simp [returnSet, iter]

theorem add_mem_returnSet {b₀ : Fin n} {j k : ℕ} (hj : j ∈ σ.returnSet b₀)
    (hk : k ∈ σ.returnSet b₀) : j + k ∈ σ.returnSet b₀ := σ.mem_iter_trans hj hk

theorem mul_mem_returnSet {b₀ : Fin n} {k : ℕ} (hk : k ∈ σ.returnSet b₀) (m : ℕ) :
    m * k ∈ σ.returnSet b₀ := by
  induction m with
  | zero => simpa using σ.zero_mem_returnSet b₀
  | succ m ih => rw [add_mul, one_mul]; exact σ.add_mem_returnSet ih hk

/-- Two consecutive return lengths give every length `≥ m²`. -/
theorem returnSet_eventually {b₀ : Fin n} {m : ℕ} (hm : m ∈ σ.returnSet b₀)
    (hm1 : m + 1 ∈ σ.returnSet b₀) {k : ℕ} (hk : m * m ≤ k) : k ∈ σ.returnSet b₀ := by
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0; simpa using σ.mul_mem_returnSet hm1 k
  · have hq : m ≤ k / m := (Nat.le_div_iff_mul_le hpos).2 hk
    have hr : k % m < m := Nat.mod_lt _ hpos
    have hk' : k = (k / m - k % m) * m + (k % m) * (m + 1) := by
      have := Nat.div_add_mod k m
      have h2 : (k / m - k % m) * m + k % m * m = k / m * m := by
        rw [← add_mul, Nat.sub_add_cancel (by omega)]
      rw [Nat.mul_succ, ← add_assoc, h2, Nat.mul_comm]; exact this.symm
    rw [hk']
    exact σ.add_mem_returnSet (σ.mul_mem_returnSet hm _) (σ.mul_mem_returnSet hm1 _)

/-- **Strongly connected Pisot substitutions are primitive** (Mathlib's `Matrix.IsPrimitive`):
every letter reaches every letter and no image is empty. -/
theorem mat_isPrimitive_of_reach (reach : ∀ a b : Fin n, ∃ k, a ∈ σ.iter k b)
    (img : ∀ b, σ.img b ≠ []) {β : ℝ} (hP : IsPisotPoly σ.mat.charpoly β) :
    σ.mat.IsPrimitive := by
  classical
  refine ⟨σ.mat_nonneg, ?_⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; exact ⟨1, one_pos, fun i => i.elim0⟩
  set b₀ : Fin n := ⟨0, hn⟩
  set R := σ.returnSet b₀
  -- a positive return
  obtain ⟨c, hc⟩ : ∃ c, c ∈ σ.img b₀ := List.exists_mem_of_ne_nil _ (img b₀)
  obtain ⟨k₁, hk₁⟩ := reach b₀ c
  have hr : 1 + k₁ ∈ R := σ.mem_iter_trans (by rwa [iter_one]) hk₁
  -- the group generated by return lengths
  set G : AddSubgroup ℤ := AddSubgroup.closure ((fun k : ℕ => (k : ℤ)) '' R)
  obtain ⟨g₀, hg₀⟩ := Int.subgroup_cyclic G
  have hdvd : ∀ k ∈ R, g₀ ∣ (k : ℤ) := by
    intro k hk
    have hkG : (k : ℤ) ∈ G := AddSubgroup.subset_closure ⟨k, hk, rfl⟩
    rw [hg₀, AddSubgroup.mem_closure_singleton] at hkG
    obtain ⟨m, hm⟩ := hkG
    exact ⟨m, by rw [← hm]; simp [mul_comm]⟩
  have hdiff : ∃ A ∈ R, ∃ B ∈ R, g₀ = (A : ℤ) - B := by
    let H : AddSubgroup ℤ :=
      { carrier := {z | ∃ A ∈ R, ∃ B ∈ R, z = (A : ℤ) - B}
        zero_mem' := ⟨0, σ.zero_mem_returnSet b₀, 0, σ.zero_mem_returnSet b₀, by simp⟩
        add_mem' := by
          rintro _ _ ⟨A, hA, B, hB, rfl⟩ ⟨A', hA', B', hB', rfl⟩
          exact ⟨A + A', σ.add_mem_returnSet hA hA', B + B', σ.add_mem_returnSet hB hB',
            by push_cast; ring⟩
        neg_mem' := by
          rintro _ ⟨A, hA, B, hB, rfl⟩
          exact ⟨B, hB, A, hA, by ring⟩ }
    have hGH : G ≤ H := (AddSubgroup.closure_le H).2 (by
      rintro _ ⟨k, hk, rfl⟩
      exact ⟨k, hk, 0, σ.zero_mem_returnSet b₀, by simp⟩)
    have hg : g₀ ∈ G := by rw [hg₀]; exact AddSubgroup.subset_closure rfl
    exact hGH hg
  have hg0 : g₀ ≠ 0 := by
    intro h; rw [h] at hdvd
    have := hdvd _ hr; rw [zero_dvd_iff] at this; omega
  by_cases hg1 : g₀.natAbs = 1
  · -- aperiodic: consecutive return lengths, then a uniform positive power
    obtain ⟨A, hA, B, hB, hAB⟩ := hdiff
    obtain ⟨m, hm, hm1⟩ : ∃ m, m ∈ R ∧ m + 1 ∈ R := by
      rcases Int.natAbs_eq g₀ with h | h <;> rw [hg1] at h
      · exact ⟨B, hB, by rwa [show B + 1 = A by omega]⟩
      · exact ⟨A, hA, by rwa [show A + 1 = B by omega]⟩
    choose i hi using fun b => reach b₀ b
    choose j hj using fun a => reach a b₀
    set I := ∑ b, i b
    set J := ∑ a, j a
    refine ⟨m * m + I + J + 1, by omega, fun a b => (σ.mat_pow_pos_iff _ a b).2 ?_⟩
    have hib : i b ≤ I := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
    have hja : j a ≤ J := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    have hk := σ.returnSet_eventually hm hm1
      (show m * m ≤ m * m + I + J + 1 - i b - j a by omega)
    have := σ.mem_iter_trans (σ.mem_iter_trans (hi b) hk) (hj a)
    rwa [show i b + (m * m + I + J + 1 - i b - j a) + j a = m * m + I + J + 1 by omega] at this
  · -- period `g ≥ 2`: a rotated eigenvalue contradicts Pisot
    exfalso
    set g := g₀.natAbs
    have hg2 : 2 ≤ g := by have := Int.natAbs_pos.2 hg0; omega
    set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / g)
    have hω : IsPrimitiveRoot ω g := Complex.isPrimitiveRoot_exp g (by omega)
    have hω0 : ω ≠ 0 := Complex.exp_ne_zero _
    have hRω : ∀ k ∈ R, ω ^ k = 1 := by
      intro k hk
      rw [hω.pow_eq_one_iff_dvd]
      have := Int.natAbs_dvd_natAbs.2 (hdvd k hk)
      simpa using this
    choose j hj using fun a => reach a b₀
    set e : Fin n → ℂ := fun a => ω ^ j a
    have he0 : ∀ a, e a ≠ 0 := fun a => pow_ne_zero _ hω0
    have hW : ∀ a k, a ∈ σ.iter k b₀ → ω ^ k = e a := by
      intro a k hk
      obtain ⟨i, hi⟩ := reach b₀ a
      have h1 := hRω _ (σ.mem_iter_trans hk hi)
      have h2 := hRω _ (σ.mem_iter_trans (hj a) hi)
      rw [pow_add] at h1 h2
      exact mul_right_cancel₀ (pow_ne_zero i hω0) (h1.trans h2.symm)
    have hedge : ∀ a b, σ.mat a b ≠ 0 → e b = ω⁻¹ * e a := by
      intro a b hab
      have hmem : a ∈ σ.img b := by
        have : 0 < σ.mat a b := lt_of_le_of_ne (σ.mat_nonneg a b) (Ne.symm hab)
        simpa [mat, List.count_pos_iff] using this
      have := hW a (j b + 1) (σ.mem_iter_trans (hj b) (by rwa [iter_one]))
      rw [← this, pow_succ, mul_comm (ω ^ j b) ω, ← mul_assoc, inv_mul_cancel₀ hω0, one_mul]
    -- the Perron eigenvector over `ℂ`
    set MC := σ.mat.map (Int.castRingHom ℂ)
    have hpC : (σ.mat.charpoly.map (Int.castRingHom ℂ)) ≠ 0 :=
      (hP.1.map (Int.castRingHom ℂ)).ne_zero
    have hcharC : MC.charpoly = σ.mat.charpoly.map (Int.castRingHom ℂ) :=
      Matrix.charpoly_map _ _
    have hroot : MC.charpoly.eval (β : ℂ) = 0 := by
      rw [hcharC]
      have := (Polynomial.rootMultiplicity_pos hpC).1 (by rw [hP.2.2.1]; exact one_pos)
      exact this
    rw [Matrix.eval_charpoly] at hroot
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hroot
    have hMv : ∀ a, (MC *ᵥ v) a = (β : ℂ) * v a := by
      intro a
      have := congrFun hv a
      simp only [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal,
        Pi.zero_apply] at this
      linear_combination -this
    -- the rotated eigenvector
    set w : Fin n → ℂ := fun a => e a * v a
    have hMw : ∀ a, (MC *ᵥ w) a = (ω⁻¹ * β) * w a := by
      intro a
      have hterm : ∀ b, MC a b * w b = ω⁻¹ * e a * (MC a b * v b) := by
        intro b
        by_cases hab : σ.mat a b = 0
        · simp [MC, hab]
        · simp only [w, hedge a b hab]; ring
      simp only [Matrix.mulVec, dotProduct, hterm, ← Finset.mul_sum]
      have := hMv a
      simp only [Matrix.mulVec, dotProduct] at this
      rw [this]; simp only [w]; ring
    have hw0 : w ≠ 0 := by
      intro h
      apply hv0
      funext a
      have := congrFun h a
      simp only [w, Pi.zero_apply, mul_eq_zero] at this
      exact this.resolve_left (he0 a)
    have hdet0 : (Matrix.scalar (Fin n) (ω⁻¹ * (β : ℂ)) - MC).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨w, hw0, ?_⟩
      funext a
      simp only [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal,
        Pi.zero_apply, hMw]
      ring
    rw [← Matrix.eval_charpoly, hcharC] at hdet0
    have hmem : ω⁻¹ * (β : ℂ) ∈ (σ.mat.charpoly.map (Int.castRingHom ℂ)).roots :=
      (Polynomial.mem_roots hpC).2 hdet0
    have hnorm : ‖ω⁻¹ * (β : ℂ)‖ = β := by
      rw [norm_mul, norm_inv, hω.norm'_eq_one (by omega), inv_one, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith [hP.2.1])]
    by_cases hb : ω⁻¹ * (β : ℂ) = β
    · have hβ0 : (β : ℂ) ≠ 0 := by exact_mod_cast (show β ≠ 0 by linarith [hP.2.1])
      have : ω⁻¹ = 1 := mul_right_cancel₀ hβ0 (by rw [hb, one_mul])
      have h1 : ω = 1 := by rw [← inv_inv ω, this, inv_one]
      rw [h1] at hω
      have := hω.eq_orderOf
      rw [orderOf_one] at this
      omega
    · have := hP.2.2.2 _ hmem hb
      rw [hnorm] at this
      linarith [hP.2.1]

/-- **Invertible Pisot substitutions are primitive.** -/
theorem mat_isPrimitive (hdet : σ.mat.det ≠ 0) {β : ℝ} (hP : IsPisotPoly σ.mat.charpoly β) :
    σ.mat.IsPrimitive :=
  σ.mat_isPrimitive_of_reach (σ.reach_of_irreducible (charpoly_irreducible_of_det hP hdet))
    (σ.img_ne_nil hdet) hP

/-- A positive length vector makes every image nonempty. -/
theorem img_ne_nil_of_lengths {β : ℝ} {ℓ : Fin n → ℝ} (h : σ.LengthVec β ℓ) (hb : 0 < β)
    (b : Fin n) : σ.img b ≠ [] := by
  intro e
  have s := h.2 b
  have z : ∀ a, (σ.mat a b : ℝ) = 0 := fun a => by simp [mat, e]
  simp only [z, mul_zero, Finset.sum_const_zero] at s
  exact (mul_pos (h.1 b) hb).ne' s

/-- `InvertiblePisot` gives primitivity. -/
theorem invertiblePisot_isPrimitive (h : σ.InvertiblePisot) : σ.mat.IsPrimitive := by
  obtain ⟨hdet, β, hP⟩ := h
  exact σ.mat_isPrimitive hdet hP

/-- Primitivity as letter occurrence: every letter occurs in `σᵖ(b)` for all `b`. -/
theorem iter_mem_of_isPrimitive (h : σ.mat.IsPrimitive) : ∃ p, ∀ a b, a ∈ σ.iter p b := by
  obtain ⟨p, -, hp⟩ := h.exists_pos_pow
  exact ⟨p, fun a b => (σ.mat_pow_pos_iff p a b).1 (hp a b)⟩

/-- `Λ` is injective on `ℤⁿ` for an invertible Pisot substitution with length vector `ℓ`. -/
theorem lam_injective_of_invertiblePisot (hσ : σ.InvertiblePisot) {β : ℝ} {ℓ : Fin n → ℝ}
    (hP : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ) :
    ∀ δ : Fin n → ℤ, ∑ a, ℓ a * (δ a : ℝ) = 0 → δ = 0 := by
  intro δ hΛ
  have hc0 : σ.mat.charpoly.coeff 0 ≠ 0 := by
    intro h0; apply hσ.1; rw [Matrix.det_eq_sign_charpoly_coeff, h0, mul_zero]
  have hirr : Irreducible (σ.mat.charpoly.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hP.1.isPrimitive).1
      (irreducible_of_pisot hP hc0)
  by_contra hδ
  refine no_carrier_of_irreducible σ.mat hirr β ℓ hℓ.1 hℓ.2 (fun a => (δ a : ℚ)) ?_ ?_
  · intro h0; apply hδ; funext a; have := congrFun h0 a; simpa using this
  · simpa [Lam] using hΛ

/-- **Invertible Pisot traps carry no letter charge.**  For an invertible Pisot substitution,
any child-closed set of overlaps `T` and any `h : letters → ℂ`, `ζ ≠ 0` with
`h(c.x) - h(c.y) = ζ (h(o.x) - h(o.y))` along every child: `h(o.x) = h(o.y)` on every overlap
of `T`.  No primitivity or injectivity hypothesis: both are derived from `InvertiblePisot`. -/
theorem invertiblePisot_letter_charge_vanishes (hσ : σ.InvertiblePisot) {β : ℝ} {ℓ : Fin n → ℝ}
    (hP : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ)
    (T : Set (Overlap n)) (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    (h : Fin n → ℂ) (ζ : ℂ) (hζ : ζ ≠ 0)
    (hQ : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → h c.1 - h c.2.1 = ζ * (h o.1 - h o.2.1))
    (o : Overlap n) (ho : o ∈ T) (hov : IsOverlap ℓ o) : h o.1 = h o.2.1 :=
  σ.letter_charge_vanishes hℓ hP.2.1 (σ.lam_injective_of_invertiblePisot hσ hP hℓ)
    (σ.iter_mem_of_isPrimitive (σ.invertiblePisot_isPrimitive hσ)) T hT h ζ hζ hQ o ho hov

/-- **Real traps of invertible Pisot substitutions are uncharged**: in the data of
`HasRealTrap`, every letter charge vanishes identically on the trap. -/
theorem real_trap_uncharged (hσ : σ.InvertiblePisot) {β : ℝ} {ℓ : Fin n → ℝ}
    (hP : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ) (T : Finset (Overlap n))
    (hTov : ∀ o ∈ T, IsOverlap ℓ o ∧ ¬ coincident o)
    (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    (h : Fin n → ℂ) (ζ : ℂ) (hζ : ζ ≠ 0)
    (hQ : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → h c.1 - h c.2.1 = ζ * (h o.1 - h o.2.1)) :
    ∀ o ∈ T, h o.1 = h o.2.1 := fun o ho =>
  σ.invertiblePisot_letter_charge_vanishes hσ hP hℓ (↑T) (fun o ho c hc => hT o ho c hc) h ζ hζ
    (fun o ho c hc => hQ o ho c hc) o ho (hTov o ho).1

/-! ## Finite traps only carry root-of-unity charges -/

/-- Every overlap has an overlapping tile pair at every level. -/
theorem exists_level_pair {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β)
    (o : Overlap n) (hov : IsOverlap ℓ o) (m : ℕ) :
    ∃ i k, ∃ hi : i < (σ.iter m o.1).length, ∃ hk : k < (σ.iter m o.2.1).length,
      IsOverlap ℓ ((σ.iter m o.1)[i], (σ.iter m o.2.1)[k],
        β ^ m * o.2.2 + pos ℓ (σ.iter m o.2.1) k - pos ℓ (σ.iter m o.1) i) := by
  obtain ⟨x, y, u⟩ := o
  obtain ⟨hux, huy⟩ := hov
  simp only at hux huy ⊢
  set X := σ.iter m x
  set Y := σ.iter m y
  have hβm : 0 < β ^ m := pow_pos hβ m
  set t := β ^ m * max 0 u
  have hX0 : pos ℓ X 0 ≤ t := by rw [pos_zero]; positivity
  have hXL : t < pos ℓ X X.length := by
    rw [pos_length, σ.len_iter hℓ]
    exact mul_lt_mul_of_pos_left (max_lt (hℓ.1 x) hux) hβm
  obtain ⟨i, -, hi, hil, hir⟩ := exists_tile_of_mem ℓ hℓ.1 X hX0 hXL
  have hY0 : pos ℓ Y 0 ≤ t - β ^ m * u := by
    rw [pos_zero, sub_nonneg]; exact mul_le_mul_of_nonneg_left (le_max_right 0 u) hβm.le
  have hYL : t - β ^ m * u < pos ℓ Y Y.length := by
    rw [pos_length, σ.len_iter hℓ, ← mul_sub]
    refine mul_lt_mul_of_pos_left ?_ hβm
    rcases le_total 0 u with h | h
    · rw [max_eq_right h]; linarith [hℓ.1 y]
    · rw [max_eq_left h]; linarith
  obtain ⟨k, -, hk, hkl, hkr⟩ := exists_tile_of_mem ℓ hℓ.1 Y hY0 hYL
  rw [pos_succ ℓ X i hi] at hir
  rw [pos_succ ℓ Y k hk] at hkr
  exact ⟨i, k, hi, hk, by simp only; linarith, by simp only; linarith⟩

/-- **Finite traps only carry root-of-unity charges.**  On a finite child-closed set, a cocycle
`Q c = ζ Q o` that is nonzero at an overlap forces `ζᵏ = 1` for some `k ≥ 1`: the level-`m`
descendants carry `ζᵐ Q o`, and these values lie in the finite set `Q '' T`. -/
theorem charge_root_of_unity {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β)
    (T : Finset (Overlap n)) (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    (Q : Overlap n → ℂ) (ζ : ℂ) (hζ : ζ ≠ 0)
    (hQ : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → Q c = ζ * Q o)
    (o : Overlap n) (ho : o ∈ T) (hov : IsOverlap ℓ o) (hQo : Q o ≠ 0) :
    ∃ k, 0 < k ∧ ζ ^ k = 1 := by
  have hmem : ∀ m, ζ ^ m * Q o ∈ Q '' (T : Set (Overlap n)) := by
    intro m
    obtain ⟨i, k, hi, hk, hik⟩ := σ.exists_level_pair hℓ hβ o hov m
    obtain ⟨hT', hQ'⟩ := σ.descendant hℓ hβ (T : Set (Overlap n))
      (fun o ho c hc => hT o ho c hc) Q ζ (fun o ho c hc => hQ o ho c hc) o ho m i k hi hk hik
    exact ⟨_, hT', hQ'⟩
  obtain ⟨a, b, hab, he⟩ :=
    Set.Finite.exists_lt_map_eq_of_forall_mem hmem ((T.finite_toSet).image Q)
  refine ⟨b - a, by omega, ?_⟩
  have h1 : ζ ^ a * Q o * ζ ^ (b - a) = ζ ^ a * Q o * 1 := by
    rw [mul_one, mul_right_comm, ← pow_add, Nat.add_sub_cancel' hab.le]; exact he.symm
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero a hζ) hQo) h1

/-- A Pisot matrix has no left eigenvector with a root-of-unity eigenvalue. -/
theorem left_eigen_root_of_unity_zero {β : ℝ} (hP : IsPisotPoly σ.mat.charpoly β)
    (η : Fin n → ℂ) (ζ : ℂ) (hη : η ᵥ* σ.mat.map (Int.castRingHom ℂ) = ζ • η)
    {k : ℕ} (hk : 0 < k) (hζk : ζ ^ k = 1) : η = 0 := by
  classical
  by_contra hη0
  set MC := σ.mat.map (Int.castRingHom ℂ)
  have hdet : (Matrix.scalar (Fin n) ζ - MC).det = 0 := by
    refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨η, hη0, ?_⟩
    rw [Matrix.vecMul_sub, hη, Matrix.scalar_apply]
    funext a; simp [Matrix.vecMul_diagonal, mul_comm]
  have hpC : (σ.mat.charpoly.map (Int.castRingHom ℂ)) ≠ 0 :=
    (hP.1.map (Int.castRingHom ℂ)).ne_zero
  rw [← Matrix.eval_charpoly, Matrix.charpoly_map] at hdet
  have hmem : ζ ∈ (σ.mat.charpoly.map (Int.castRingHom ℂ)).roots :=
    (Polynomial.mem_roots hpC).2 hdet
  have hn1 : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζk (by omega)
  by_cases hb : ζ = (β : ℂ)
  · rw [hb, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hP.2.1])] at hn1
    linarith [hP.2.1]
  · have := hP.2.2.2 _ hmem hb
    linarith

/-- **No affine charge on an invertible Pisot trap.**  Let `T` be a finite child-closed set of
overlaps, `D` any function from overlaps to `ℂⁿ`, `η` a left eigenvector-or-zero
(`η M = ζ η`), `h` a letter function, `ζ ≠ 0`, and `Q = η·D + h(x) - h(y)` with
`Q c = ζ Q o` along children.  Then `Q` vanishes on `T`.

Proof: a nonzero value forces `ζ` to be a root of unity (finiteness); a Pisot `M` has no
root-of-unity eigenvalue, so `η = 0`; the remaining letter charge vanishes. -/
theorem invertiblePisot_charge_vanishes (hσ : σ.InvertiblePisot) {β : ℝ} {ℓ : Fin n → ℝ}
    (hP : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ) (T : Finset (Overlap n))
    (hTov : ∀ o ∈ T, IsOverlap ℓ o) (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    (D : Overlap n → Fin n → ℂ) (η : Fin n → ℂ) (h : Fin n → ℂ) (ζ : ℂ) (hζ : ζ ≠ 0)
    (hη : η ᵥ* σ.mat.map (Int.castRingHom ℂ) = ζ • η)
    (hQ : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c →
      η ⬝ᵥ D c + (h c.1 - h c.2.1) = ζ * (η ⬝ᵥ D o + (h o.1 - h o.2.1))) :
    ∀ o ∈ T, η ⬝ᵥ D o + (h o.1 - h o.2.1) = 0 := by
  intro o ho
  by_contra hne
  obtain ⟨k, hk, hζk⟩ := σ.charge_root_of_unity hℓ (by linarith [hP.2.1]) T hT
    (fun o => η ⬝ᵥ D o + (h o.1 - h o.2.1)) ζ hζ hQ o ho (hTov o ho) hne
  have hη0 := σ.left_eigen_root_of_unity_zero hP η ζ hη hk hζk
  subst hη0
  have hlet := σ.invertiblePisot_letter_charge_vanishes hσ hP hℓ (T : Set (Overlap n))
    (fun o ho c hc => hT o ho c hc) h ζ hζ
    (fun o ho c hc => by simpa using hQ o ho c hc) o ho (hTov o ho)
  apply hne
  simp [hlet]

/-! ## Common cuts in trap regions, and proper substitutions -/

/-- A common cut inside a trap region produces a left-aligned node `(a, b, 0)` of the trap. -/
theorem aligned_node_of_common_cut {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β)
    (T : Set (Overlap n)) (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    (o : Overlap n) (ho : o ∈ T) (m i k : ℕ) (hi : i < (σ.iter m o.1).length)
    (hk : k < (σ.iter m o.2.1).length)
    (hcut : pos ℓ (σ.iter m o.1) i = β ^ m * o.2.2 + pos ℓ (σ.iter m o.2.1) k) :
    ((σ.iter m o.1)[i], (σ.iter m o.2.1)[k], (0 : ℝ)) ∈ T := by
  have h0 : β ^ m * o.2.2 + pos ℓ (σ.iter m o.2.1) k - pos ℓ (σ.iter m o.1) i = 0 := by
    rw [hcut]; ring
  have hov : IsOverlap ℓ ((σ.iter m o.1)[i], (σ.iter m o.2.1)[k],
      β ^ m * o.2.2 + pos ℓ (σ.iter m o.2.1) k - pos ℓ (σ.iter m o.1) i) := by
    rw [h0]; exact ⟨hℓ.1 _, by simp only; linarith [hℓ.1 (σ.iter m o.2.1)[k]]⟩
  have := (σ.descendant hℓ hβ T hT (fun _ => 0) 1 (fun _ _ _ _ => by simp) o ho m i k hi hk hov).1
  rwa [h0] at this

/-- A common cut inside a trap region produces a right-aligned node: the tiles ending there. -/
theorem right_aligned_node_of_common_cut {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ)
    (hβ : 0 < β) (T : Set (Overlap n)) (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    (o : Overlap n) (ho : o ∈ T) (m i k : ℕ) (hi : i < (σ.iter m o.1).length)
    (hk : k < (σ.iter m o.2.1).length)
    (hcut : pos ℓ (σ.iter m o.1) (i + 1) = β ^ m * o.2.2 + pos ℓ (σ.iter m o.2.1) (k + 1)) :
    ∃ u', ((σ.iter m o.1)[i], (σ.iter m o.2.1)[k], u') ∈ T ∧
      u' + ℓ (σ.iter m o.2.1)[k] = ℓ (σ.iter m o.1)[i] := by
  set X := σ.iter m o.1
  set Y := σ.iter m o.2.1
  have hX := pos_succ ℓ X i hi
  have hY := pos_succ ℓ Y k hk
  have hov : IsOverlap ℓ (X[i], Y[k], β ^ m * o.2.2 + pos ℓ Y k - pos ℓ X i) :=
    ⟨by simp only; linarith [hℓ.1 Y[k]], by simp only; linarith [hℓ.1 X[i]]⟩
  refine ⟨_, (σ.descendant hℓ hβ T hT (fun _ => 0) 1 (fun _ _ _ _ => by simp) o ho m i k hi hk
    hov).1, by linarith⟩

/-- Left-proper: every image begins with the same letter. -/
def LeftProper : Prop := ∃ c : Fin n, ∀ a, (σ.img a).head? = some c

/-- Right-proper: every image ends with the same letter. -/
def RightProper : Prop := ∃ c : Fin n, ∀ a, (σ.img a).getLast? = some c

/-- **Left-proper substitutions have no left-aligned trap node**: `(a, b, 0)` has the coincident
child `(c, c, 0)`. -/
theorem leftProper_no_aligned {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (hL : σ.LeftProper)
    (T : Set (Overlap n)) (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    (hNC : ∀ o ∈ T, ¬ coincident o) (a b : Fin n) : (a, b, (0 : ℝ)) ∉ T := by
  obtain ⟨c, hc⟩ := hL
  intro hab
  have ha : 0 < (σ.img a).length := by
    have := hc a; rcases h : σ.img a with _ | ⟨d, l⟩
    · rw [h] at this; cases this
    · exact Nat.succ_pos _
  have hb : 0 < (σ.img b).length := by
    have := hc b; rcases h : σ.img b with _ | ⟨d, l⟩
    · rw [h] at this; cases this
    · exact Nat.succ_pos _
  have hca : (σ.img a)[0] = c := by
    have := hc a; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem ha] at this
    exact Option.some_injective _ this
  have hcb : (σ.img b)[0] = c := by
    have := hc b; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hb] at this
    exact Option.some_injective _ this
  have hchild : σ.IsChild β ℓ (a, b, 0) (c, c, 0) := by
    refine ⟨0, 0, ha, hb, ?_, ⟨hℓ.1 c, by simp only; linarith [hℓ.1 c]⟩⟩
    simp [hca, hcb, pos_zero]
  exact hNC _ (hT _ hab _ hchild) ⟨rfl, rfl⟩

/-- **Right-proper substitutions have no right-aligned trap node**: the last subtiles of
`σ(x)` and `σ(y)` end at the same point and carry the same letter. -/
theorem rightProper_no_right_aligned {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ)
    (hR : σ.RightProper) (T : Set (Overlap n)) (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    (hNC : ∀ o ∈ T, ¬ coincident o) (o : Overlap n) (ho : o ∈ T)
    (hra : o.2.2 + ℓ o.2.1 = ℓ o.1) : False := by
  obtain ⟨c, hc⟩ := hR
  obtain ⟨x, y, u⟩ := o
  simp only at hra
  have hlast : ∀ a, ∃ j, ∃ hj : j < (σ.img a).length, (σ.img a)[j] = c ∧
      pos ℓ (σ.img a) j + ℓ c = β * ℓ a := by
    intro a
    have h := hc a
    have hne : σ.img a ≠ [] := by intro h'; rw [h'] at h; simp at h
    refine ⟨(σ.img a).length - 1, by
      have := List.length_pos_of_ne_nil hne; omega, ?_, ?_⟩
    · rw [List.getLast?_eq_getLast hne] at h
      rw [← List.getLast_eq_getElem hne]; exact Option.some_injective _ h
    · have hlt : (σ.img a).length - 1 < (σ.img a).length := by
        have := List.length_pos_of_ne_nil hne; omega
      have hs := pos_succ ℓ (σ.img a) _ hlt
      rw [Nat.sub_add_cancel (List.length_pos_of_ne_nil hne), pos_length, σ.len_img hℓ] at hs
      have : (σ.img a)[(σ.img a).length - 1] = c := by
        rw [List.getLast?_eq_getLast hne] at h
        rw [← List.getLast_eq_getElem hne]; exact Option.some_injective _ h
      rw [this] at hs; linarith
  obtain ⟨j, hj, hjc, hjp⟩ := hlast x
  obtain ⟨k, hk, hkc, hkp⟩ := hlast y
  have hu : β * u + pos ℓ (σ.img y) k - pos ℓ (σ.img x) j = 0 := by
    have : β * u = β * ℓ x - β * ℓ y := by rw [← hra]; ring
    linarith
  have hchild : σ.IsChild β ℓ (x, y, u) (c, c, 0) := by
    refine ⟨j, k, hj, hk, ?_, ⟨hℓ.1 c, by simp only; linarith [hℓ.1 c]⟩⟩
    simp only [hjc, hkc, hu]
  exact hNC _ (hT _ ho _ hchild) ⟨rfl, rfl⟩

/-- **Traps of proper substitutions are cut-free**: no trap region, at any level, contains a
common cut point between two tiles of each word. -/
theorem proper_trap_cutFree {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β)
    (hP : σ.LeftProper ∨ σ.RightProper)
    (T : Set (Overlap n)) (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    (hNC : ∀ o ∈ T, ¬ coincident o) (o : Overlap n) (ho : o ∈ T) (m i k : ℕ)
    (hi : i + 1 < (σ.iter m o.1).length) (hk : k + 1 < (σ.iter m o.2.1).length) :
    pos ℓ (σ.iter m o.1) (i + 1) ≠ β ^ m * o.2.2 + pos ℓ (σ.iter m o.2.1) (k + 1) := by
  intro hcut
  rcases hP with hL | hR
  · exact σ.leftProper_no_aligned hℓ hL T hT hNC _ _
      (σ.aligned_node_of_common_cut hℓ hβ T hT o ho m (i + 1) (k + 1) hi hk hcut)
  · obtain ⟨u', hu', hra⟩ := σ.right_aligned_node_of_common_cut hℓ hβ T hT o ho m i k
      (by omega) (by omega) hcut
    exact σ.rightProper_no_right_aligned hℓ hR T hT hNC _ hu' hra

/-- **A left-aligned trap node is a strong-coincidence failure**: if `(a, b, 0)` lies in a
child-closed non-coincident set, then for every `k`, `σᵏ(a)` and `σᵏ(b)` (both starting at `0`)
never carry the same letter on tiles starting at the same point. -/
theorem aligned_node_no_strong_coincidence {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ)
    (hβ : 0 < β) (T : Set (Overlap n)) (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    (hNC : ∀ o ∈ T, ¬ coincident o) (a b : Fin n) (hab : (a, b, (0 : ℝ)) ∈ T) (k i j : ℕ)
    (hi : i < (σ.iter k a).length) (hj : j < (σ.iter k b).length)
    (hpos : pos ℓ (σ.iter k a) i = pos ℓ (σ.iter k b) j) :
    (σ.iter k a)[i] ≠ (σ.iter k b)[j] := by
  intro heq
  have hmem := σ.aligned_node_of_common_cut hℓ hβ T hT (a, b, 0) hab k i j hi hj
    (by simp only [mul_zero, zero_add]; exact hpos)
  exact hNC _ hmem ⟨heq, rfl⟩

/-! ## The eigenvalue of a positive left eigenvector

For a positive left eigenvector `ℓ` with eigenvalue `β`, the cases `β ≤ 1` are decided by the
substitution itself: `β ≥ 0` always; `β > 0` exactly when no letter is erased, and then `β ≥ 1`;
`β = 1` is impossible for a primitive substitution on two or more letters and for an irrational
`β`. So expansion is a consequence, never an extra hypothesis, wherever primitivity on two letters
or irrationality is present. -/

section Eigenvalue

variable {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}

namespace LengthVec

/-- A word containing the letter `a` is at least as long as `a`. -/
theorem le_len_of_mem (h : σ.LengthVec β ℓ) {w : List (Fin n)} {a : Fin n} (mem : a ∈ w) :
    ℓ a ≤ len ℓ w := by
  rw [len_eq_count]
  have hc : (1 : ℝ) ≤ (w.count a : ℝ) := by exact_mod_cast List.count_pos_iff.mpr mem
  calc ℓ a ≤ ℓ a * (w.count a : ℝ) := le_mul_of_one_le_right (h.1 a).le hc
    _ ≤ ∑ c, ℓ c * (w.count c : ℝ) := Finset.single_le_sum (f := fun c => ℓ c * (w.count c : ℝ))
        (fun c _ => mul_nonneg (h.1 c).le (Nat.cast_nonneg _)) (Finset.mem_univ a)

/-- A positive left eigenvector forces a nonnegative eigenvalue. -/
theorem beta_nonneg (h : σ.LengthVec β ℓ) (b : Fin n) : 0 ≤ β := by
  have e := h.2 b
  have s : 0 ≤ ∑ a, ℓ a * (σ.mat a b : ℝ) := Finset.sum_nonneg fun a _ =>
    mul_nonneg (h.1 a).le (by simp [mat])
  by_contra neg
  push Not at neg
  exact (mul_neg_of_pos_of_neg (h.1 b) neg).not_ge (s.trans_eq e.symm)

/-- **No contraction.** A substitution erasing no letter has eigenvalue at least `1`: its iterates stay
nonempty, so `β ^ k * ℓ b` never drops below the shortest length. -/
theorem one_le_of_pos (h : σ.LengthVec β ℓ) (hb : 0 < β) (b : Fin n) : 1 ≤ β := by
  have img (a : Fin n) : ∃ c, c ∈ σ.img a := by
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil (σ.img a) (by
      intro e
      have := σ.len_img h a
      rw [e] at this
      simp [len] at this
      rcases this with z | z
      · exact hb.ne' z
      · exact (h.1 a).ne' z)
    exact ⟨c, hc⟩
  have iter (k : ℕ) : ∃ c, c ∈ σ.iter k b := by
    induction k with
    | zero => exact ⟨b, by simp [iter]⟩
    | succ k ih =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨c, hc⟩ := img a
      exact ⟨c, by rw [iter_succ]; exact List.mem_flatMap.mpr ⟨a, ha, hc⟩⟩
  obtain ⟨m, -, hm⟩ := Finset.exists_min_image Finset.univ ℓ ⟨b, Finset.mem_univ b⟩
  by_contra lt
  push Not at lt
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos (h.1 m) (h.1 b)) lt
  obtain ⟨c, hc⟩ := iter k
  have low := (hm c (Finset.mem_univ c)).trans (h.le_len_of_mem hc)
  rw [σ.len_iter h, lt_div_iff₀ (h.1 b)] at *
  linarith

/-- A primitive substitution has eigenvalue at least `1`. -/
theorem one_le_of_isPrimitive (h : σ.LengthVec β ℓ) (prim : σ.mat.IsPrimitive) (b : Fin n) : 1 ≤ β := by
  obtain ⟨k, k0, pos⟩ := prim.exists_pos_pow
  have mem : b ∈ σ.iter k b := (σ.mat_pow_pos_iff k b b).mp (pos b b)
  have low := h.le_len_of_mem mem
  rw [σ.len_iter h] at low
  have one : 1 ≤ β ^ k := le_of_mul_le_mul_right (by linear_combination low) (h.1 b)
  by_contra lt
  push Not at lt
  exact absurd one (not_le.mpr (pow_lt_one₀ (h.beta_nonneg b) lt k0.ne'))

/-- **A primitive substitution on at least two letters expands.** Some power of the matrix is
positive, so an iterate of each letter contains every letter and is strictly longer than the letter. -/
theorem one_lt_of_isPrimitive (h : σ.LengthVec β ℓ) (prim : σ.mat.IsPrimitive) (size : 2 ≤ n) : 1 < β := by
  obtain ⟨k, k0, pos⟩ := prim.exists_pos_pow
  let b : Fin n := ⟨0, by omega⟩
  let c : Fin n := ⟨1, by omega⟩
  have bc : b ≠ c := by simp [b, c, Fin.ext_iff]
  have hb : b ∈ σ.iter k b := (σ.mat_pow_pos_iff k b b).mp (pos b b)
  have hc : c ∈ σ.iter k b := (σ.mat_pow_pos_iff k c b).mp (pos c b)
  have two : ℓ b + ℓ c ≤ len ℓ (σ.iter k b) := by
    rw [len_eq_count]
    have cb : (1 : ℝ) ≤ ((σ.iter k b).count b : ℝ) := by exact_mod_cast List.count_pos_iff.mpr hb
    have cc : (1 : ℝ) ≤ ((σ.iter k b).count c : ℝ) := by exact_mod_cast List.count_pos_iff.mpr hc
    calc ℓ b + ℓ c ≤ ℓ b * ((σ.iter k b).count b : ℝ) + ℓ c * ((σ.iter k b).count c : ℝ) :=
          add_le_add (le_mul_of_one_le_right (h.1 b).le cb) (le_mul_of_one_le_right (h.1 c).le cc)
      _ = ∑ a ∈ {b, c}, ℓ a * ((σ.iter k b).count a : ℝ) := by rw [Finset.sum_pair bc]
      _ ≤ ∑ a, ℓ a * ((σ.iter k b).count a : ℝ) := Finset.sum_le_univ_sum_of_nonneg
          fun a => mul_nonneg (h.1 a).le (Nat.cast_nonneg _)
  rw [σ.len_iter h] at two
  have one : 1 < β ^ k := lt_of_mul_lt_mul_right (by linear_combination two + h.1 c) (h.1 b).le
  by_contra le
  push Not at le
  exact absurd one (not_lt.mpr (pow_le_one₀ (h.beta_nonneg b) le))

/-- **An irrational eigenvalue expands.** It is not `0`, so no letter is erased and `1 ≤ β`; and it is
not `1`. -/
theorem one_lt_of_irrational (h : σ.LengthVec β ℓ) (b : Fin n) (irrational : Irrational β) : 1 < β := by
  have ne0 : β ≠ 0 := fun e => irrational ⟨0, by simp [e]⟩
  have ne1 : β ≠ 1 := fun e => irrational ⟨1, by simp [e]⟩
  have hb : 0 < β := lt_of_le_of_ne (h.beta_nonneg b) (Ne.symm ne0)
  exact lt_of_le_of_ne (h.one_le_of_pos hb b) (Ne.symm ne1)

end LengthVec

end Eigenvalue

end Subst

end PisotSpec
