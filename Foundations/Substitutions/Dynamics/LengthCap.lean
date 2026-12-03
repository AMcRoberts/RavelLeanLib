import Foundations.Substitutions.Dynamics.AlgebraicOverlapCarrier

/-!
# A universal cap on integral eigenlength coefficients

The blind field-first generator enumerates integral length tuples in a coefficient box `A`. This file
derives such a box from the image-length bound alone, so the generator's length domain is complete.

For an integer matrix `M` with entries in `[0, L]`:

* `adjugate_left_null`: at a root `t` of `charpoly M`, every row of `adj(t I - M)` is a left null
  vector of `t I - M`, i.e. an eigenlength row for `t`.
* `value_reduce`: the power-basis coefficients of `f mod p` evaluate to `f` at every root of `p`.
* `adj_eval_bound`: every entry of `adj(z I - M)` has modulus at most `n! (1 + |z| + L)^n`.
* `length_cap`: the power-basis coefficients (modulo a monic `p` of degree `d` with distinct roots)
  of every entry of `adj(X I - M)` lie in Codex's explicit integer box
  `coordinateRadius roots (fun k => n! (1 + |root_k| + L)^n)`.

No substitution, census or NC data enters; the box depends on `n`, `L` and the roots of `p` only.
Conversion to the generator's normalisation (first length a rational integer, primitive tuple) is a
further step, not done here.
-/

namespace PisotSpec.LengthCap

open Polynomial PisotSpec.AlgebraicOverlapCarrier Classical

variable {n d : ℕ}

/-- `ℤ[X] → ℂ`: map the coefficients and evaluate at `z`. -/
noncomputable def evalAt (z : ℂ) : ℤ[X] →+* ℂ :=
  (Polynomial.evalRingHom z).comp (Polynomial.mapRingHom (Int.castRingHom ℂ))

theorem evalAt_apply (z : ℂ) (f : ℤ[X]) : evalAt z f = (f.map (Int.castRingHom ℂ)).eval z := rfl

/-- Power-basis coefficients of the remainder of `f` modulo `p`. -/
noncomputable def reduceCoeffs (p : ℤ[X]) (d : ℕ) (f : ℤ[X]) : ZCoord d :=
  fun j => (f %ₘ p).coeff j.val

theorem value_reduce {p : ℤ[X]} (hp : p.Monic) (hd : p.natDegree = d) (f : ℤ[X]) {z : ℂ}
    (hz : evalAt z p = 0) : value (reduceCoeffs p d f) z = evalAt z f := by
  have hsplit := modByMonic_add_div f p
  have hf : evalAt z f = evalAt z (f %ₘ p) := by
    conv_lhs => rw [← hsplit]
    rw [map_add, map_mul, hz, zero_mul, add_zero]
  rw [hf]
  have hdeg : (f %ₘ p).natDegree < d ∨ f %ₘ p = 0 := by
    by_cases h0 : f %ₘ p = 0
    · exact Or.inr h0
    · left
      have hp1 : p ≠ 1 := by
        intro h1
        apply h0
        rw [h1, modByMonic_one]
      have := natDegree_modByMonic_lt f hp hp1
      omega
  rcases hdeg with hlt | h0
  · have hlt' : ((f %ₘ p).map (Int.castRingHom ℂ)).natDegree < d :=
      lt_of_le_of_lt (natDegree_map_le) hlt
    rw [evalAt_apply, eval_eq_sum_range' hlt', ← Fin.sum_univ_eq_sum_range]
    simp [value, reduceCoeffs, coeff_map]
  · simp [value, reduceCoeffs, h0, evalAt_apply]

/-- At a root of the characteristic polynomial, the adjugate's rows are left null vectors. -/
theorem adjugate_left_null (M : Matrix (Fin n) (Fin n) ℤ) {z : ℂ}
    (hz : evalAt z M.charpoly = 0) :
    ((M.charmatrix.map (evalAt z)).adjugate) * M.charmatrix.map (evalAt z) = 0 := by
  have hdet : (M.charmatrix.map (evalAt z)).det = evalAt z M.charpoly :=
    (RingHom.map_det (evalAt z) M.charmatrix).symm
  rw [Matrix.adjugate_mul, hdet, hz, zero_smul]

theorem charmatrix_eval_entry (M : Matrix (Fin n) (Fin n) ℤ) (z : ℂ) (a b : Fin n) :
    M.charmatrix.map (evalAt z) a b = (if a = b then z else 0) - ((M a b : ℤ) : ℂ) := by
  simp only [Matrix.map_apply, Matrix.charmatrix_apply, map_sub, Matrix.diagonal_apply]
  split_ifs <;> simp [evalAt_apply]

theorem charmatrix_eval_norm (M : Matrix (Fin n) (Fin n) ℤ) (L : ℕ) (hM : ∀ a b, 0 ≤ M a b ∧ M a b ≤ L)
    (z : ℂ) (a b : Fin n) : ‖M.charmatrix.map (evalAt z) a b‖ ≤ ‖z‖ + L := by
  have hL : ‖((M a b : ℤ) : ℂ)‖ ≤ L := by
    rw [Complex.norm_intCast]
    have := hM a b
    have h2 : |((M a b : ℤ) : ℝ)| = ((M a b : ℤ) : ℝ) := abs_of_nonneg (by exact_mod_cast this.1)
    rw [h2]; exact_mod_cast this.2
  rw [charmatrix_eval_entry]
  calc ‖(if a = b then z else 0) - ((M a b : ℤ) : ℂ)‖
      ≤ ‖(if a = b then z else 0)‖ + ‖((M a b : ℤ) : ℂ)‖ := norm_sub_le _ _
    _ ≤ ‖z‖ + L := by
        have : ‖(if a = b then z else 0)‖ ≤ ‖z‖ := by split_ifs <;> simp
        linarith

/-- **Entry bound for the adjugate at any complex point.** -/
theorem adj_eval_bound (M : Matrix (Fin n) (Fin n) ℤ) (L : ℕ) (hM : ∀ a b, 0 ≤ M a b ∧ M a b ≤ L)
    (z : ℂ) (i j : Fin n) :
    ‖evalAt z (M.charmatrix.adjugate i j)‖ ≤ (n.factorial : ℝ) * (1 + ‖z‖ + L) ^ n := by
  have hmap : evalAt z (M.charmatrix.adjugate i j) = (M.charmatrix.map (evalAt z)).adjugate i j := by
    have := congrFun (congrFun (RingHom.map_adjugate (evalAt z) M.charmatrix) i) j
    simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using this
  rw [hmap, Matrix.adjugate_apply]
  let abv : AbsoluteValue ℂ ℝ := IsAbsoluteValue.toAbsoluteValue (norm : ℂ → ℝ)
  have hx : ∀ a b, abv ((M.charmatrix.map (evalAt z)).updateRow j (Pi.single i 1) a b) ≤
      1 + ‖z‖ + L := by
    intro a b
    show ‖((M.charmatrix.map (evalAt z)).updateRow j (Pi.single i 1) a b)‖ ≤ 1 + ‖z‖ + L
    by_cases ha : a = j
    · subst ha
      rw [Matrix.updateRow_self]
      by_cases hb : b = i
      · subst hb; simp; linarith [norm_nonneg z, (Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
      · rw [Pi.single_eq_of_ne hb]; simp; linarith [norm_nonneg z, (Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
    · rw [Matrix.updateRow_ne ha]
      linarith [charmatrix_eval_norm M L hM z a b]
  have := Matrix.det_le hx
  simp only [Fintype.card_fin, nsmul_eq_mul] at this
  exact this

/-- **Universal length cap.** Power-basis coefficients of every adjugate entry, reduced modulo a monic
`p` with distinct complex roots, lie in an explicit integer box depending only on `n`, `L`, the roots. -/
theorem length_cap {p : ℤ[X]} (hp : p.Monic) (hd : p.natDegree = d) (roots : Fin d → ℂ)
    (distinct : Function.Injective roots) (hroots : ∀ k, evalAt (roots k) p = 0)
    (M : Matrix (Fin n) (Fin n) ℤ) (L : ℕ) (hM : ∀ a b, 0 ≤ M a b ∧ M a b ≤ L) (i j : Fin n) :
    reduceCoeffs p d (M.charmatrix.adjugate i j) ∈
      coefficientBox (coordinateRadius roots
        (fun k => (n.factorial : ℝ) * (1 + ‖roots k‖ + L) ^ n)) := by
  apply mem_coefficientBox roots distinct
  · intro k; positivity
  · intro k
    rw [value_reduce hp hd _ (hroots k)]
    exact adj_eval_bound M L hM (roots k) i j

/-- Real evaluation at `t`. -/
noncomputable def evalR (t : ℝ) : ℤ[X] →+* ℝ :=
  (Polynomial.evalRingHom t).comp (Polynomial.mapRingHom (Int.castRingHom ℝ))

theorem evalAt_ofReal (t : ℝ) (f : ℤ[X]) : evalAt (t : ℂ) f = ((evalR t f : ℝ) : ℂ) := by
  have : (evalAt (t : ℂ)) = Complex.ofRealHom.comp (evalR t) := by
    apply Polynomial.ringHom_ext
    · intro a; simp [evalAt, evalR]
    · simp [evalAt, evalR]
  rw [this]; rfl

/-- **Ray completeness of the length box** (Perron–Frobenius facts as explicit hypotheses).
`H1`: every real left null vector of `β I - M` is a real multiple of `ℓ`; `H2`: some entry of
`adj(β I - M)` is nonzero. Both hold for primitive `M` by Perron–Frobenius (not formalised here).
Then the length ray of `ℓ` has an integral power-basis representative inside the explicit box. -/
theorem ray_in_box {p : ℤ[X]} (hp : p.Monic) (hd : p.natDegree = d) (roots : Fin d → ℂ)
    (distinct : Function.Injective roots) (hroots : ∀ k, evalAt (roots k) p = 0)
    (M : Matrix (Fin n) (Fin n) ℤ) (L : ℕ) (hM : ∀ a b, 0 ≤ M a b ∧ M a b ≤ L)
    (β : ℝ) (k₀ : Fin d) (hk₀ : roots k₀ = β) (hβ : evalR β M.charpoly = 0) (ℓ : Fin n → ℝ)
    (H1 : ∀ u : Fin n → ℝ, Matrix.vecMul u (M.charmatrix.map (evalR β)) = 0 → ∃ c : ℝ, u = c • ℓ)
    (H2 : ∃ i j, evalR β (M.charmatrix.adjugate i j) ≠ 0) :
    ∃ z : Fin n → ZCoord d,
      (∀ a, z a ∈ coefficientBox (coordinateRadius roots
        (fun k => (n.factorial : ℝ) * (1 + ‖roots k‖ + L) ^ n))) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ a, realValue (z a) β = c * ℓ a := by
  obtain ⟨i, j, hij⟩ := H2
  set R := coordinateRadius roots (fun k => (n.factorial : ℝ) * (1 + ‖roots k‖ + L) ^ n)
  -- the i-th adjugate row at β is a left null vector
  have hmap : ∀ a, evalR β (M.charmatrix.adjugate i a) = (M.charmatrix.map (evalR β)).adjugate i a := by
    intro a
    have := congrFun (congrFun (RingHom.map_adjugate (evalR β) M.charmatrix) i) a
    simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using this
  set u : Fin n → ℝ := fun a => evalR β (M.charmatrix.adjugate i a)
  have hnull : Matrix.vecMul u (M.charmatrix.map (evalR β)) = 0 := by
    have hdet : (M.charmatrix.map (evalR β)).det = evalR β M.charpoly :=
      (RingHom.map_det (evalR β) M.charmatrix).symm
    have hzero : (M.charmatrix.map (evalR β)).adjugate * M.charmatrix.map (evalR β) = 0 := by
      rw [Matrix.adjugate_mul, hdet, hβ, zero_smul]
    funext b
    have := congrFun (congrFun hzero i) b
    simp only [Matrix.mul_apply, Matrix.zero_apply] at this
    simp only [Matrix.vecMul, dotProduct, u, hmap, Pi.zero_apply]
    exact this
  obtain ⟨c, hc⟩ := H1 u hnull
  have hc0 : c ≠ 0 := by
    intro h0
    apply hij
    have := congrFun hc j
    simp [h0] at this
    simpa [u] using this
  have hval : ∀ a, realValue (reduceCoeffs p d (M.charmatrix.adjugate i a)) β = u a := by
    intro a
    have h1 := value_reduce hp hd (M.charmatrix.adjugate i a) (hroots k₀)
    rw [hk₀, value_real, evalAt_ofReal] at h1
    exact_mod_cast h1
  have hbox : ∀ a, reduceCoeffs p d (M.charmatrix.adjugate i a) ∈ coefficientBox R :=
    fun a => length_cap hp hd roots distinct hroots M L hM i a
  rcases lt_or_gt_of_ne hc0 with hneg | hpos
  · refine ⟨fun a => -reduceCoeffs p d (M.charmatrix.adjugate i a), fun a => ?_, -c, by linarith, fun a => ?_⟩
    · have := hbox a
      simp only [coefficientBox, Fintype.mem_piFinset, Finset.mem_Icc] at this ⊢
      intro k
      have hk := this k
      simp only [Pi.neg_apply]
      constructor <;> linarith [hk.1, hk.2]
    · have hneg' : realValue (-reduceCoeffs p d (M.charmatrix.adjugate i a)) β =
          -realValue (reduceCoeffs p d (M.charmatrix.adjugate i a)) β := by
        simp [realValue, Finset.sum_neg_distrib, neg_mul]
      rw [hneg', hval a, congrFun hc a]
      simp
  · refine ⟨fun a => reduceCoeffs p d (M.charmatrix.adjugate i a), hbox, c, hpos, fun a => ?_⟩
    rw [hval a, congrFun hc a]
    simp

/-! ### The Perron–Frobenius facts, proved here (finite ratio minimum, as in `PerronPositiveRay`) -/

/-- **Left Perron ray uniqueness.** If some power of `Mr` is entrywise positive and `ℓ > 0` is a left
eigenvector for `β`, every left eigenvector for `β` is a multiple of `ℓ`. -/
theorem left_parallel_of_primitive [Nonempty (Fin n)] (Mr : Matrix (Fin n) (Fin n) ℝ) (k : ℕ)
    (hk : ∀ a b, 0 < (Mr ^ k) a b) (β : ℝ) (ℓ : Fin n → ℝ) (hpos : ∀ a, 0 < ℓ a)
    (hℓ : Matrix.vecMul ℓ Mr = β • ℓ) (u : Fin n → ℝ) (hu : Matrix.vecMul u Mr = β • u) :
    ∃ c : ℝ, u = c • ℓ := by
  obtain ⟨b, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun a => u a / ℓ a) Finset.univ_nonempty
  set c := u b / ℓ b
  set w : Fin n → ℝ := u - c • ℓ with hw
  have hnn : ∀ a, 0 ≤ w a := by
    intro a
    have hm := hmin a (Finset.mem_univ a)
    have : c * ℓ a ≤ u a := (le_div_iff₀ (hpos a)).mp hm
    simp only [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hwb : w b = 0 := by
    simp only [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c]
    rw [div_mul_cancel₀ _ (hpos b).ne', sub_self]
  have heig : Matrix.vecMul w Mr = β • w := by
    rw [hw, Matrix.sub_vecMul, Matrix.smul_vecMul, hu, hℓ, smul_sub, smul_comm]
  have hpow : ∀ m : ℕ, Matrix.vecMul w (Mr ^ m) = β ^ m • w := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.smul_vecMul, heig, smul_smul, pow_succ]
  have hb := congrFun (hpow k) b
  simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, hwb, mul_zero] at hb
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a (_ : a ∈ (Finset.univ : Finset (Fin n))) => mul_nonneg (hnn a) (hk a b).le)).mp hb
  refine ⟨c, funext fun a => ?_⟩
  have ha := (mul_eq_zero.mp (hz a (Finset.mem_univ a))).resolve_right (hk a b).ne'
  simp only [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ha
  simp only [Pi.smul_apply, smul_eq_mul]
  linarith

/-- **Nonzero adjugate.** If the left null space of `A` is spanned by a positive vector, `adj A ≠ 0`. -/
theorem adjugate_ne_zero_of_parallel [Nonempty (Fin n)] (A : Matrix (Fin n) (Fin n) ℝ)
    (ℓ : Fin n → ℝ) (hpos : ∀ a, 0 < ℓ a) (hnull : Matrix.vecMul ℓ A = 0)
    (H1 : ∀ u : Fin n → ℝ, Matrix.vecMul u A = 0 → ∃ c : ℝ, u = c • ℓ) :
    ∃ i j, A.adjugate i j ≠ 0 := by
  by_contra hall
  push_neg at hall
  have hℓ0 : ℓ ≠ 0 := fun h => by have := hpos (Classical.arbitrary _); simp [h] at this
  have hdet : A.det = 0 := Matrix.exists_vecMul_eq_zero_iff.mp ⟨ℓ, hℓ0, hnull⟩
  obtain ⟨ω, hω0, hω⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hω0
  funext k
  let j : Fin n := Classical.arbitrary _
  set B := A.updateRow j (Pi.single k 1)
  have hB : B.det = 0 := by rw [← Matrix.adjugate_apply]; exact hall k j
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hB
  have huj : u j ≠ 0 := by
    intro h0
    have hA : Matrix.vecMul u A = 0 := by
      rw [← hu]
      funext b
      simp only [Matrix.vecMul, dotProduct, B]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i = j
      · subst hi; simp [h0]
      · rw [Matrix.updateRow_ne hi]
    obtain ⟨c, hc⟩ := H1 u hA
    have : c * ℓ j = 0 := by
      have hcj := congrFun hc j
      simp only [Pi.smul_apply, smul_eq_mul] at hcj
      rw [h0] at hcj; exact hcj.symm
    have hc0 : c = 0 := (mul_eq_zero.mp this).resolve_right (hpos j).ne'
    exact hu0 (by rw [hc, hc0, zero_smul])
  have hdot : dotProduct u (B.mulVec ω) = 0 := by rw [Matrix.dotProduct_mulVec, hu, zero_dotProduct]
  have hBω : B.mulVec ω = Pi.single j (ω k) := by
    funext i
    by_cases hi : i = j
    · subst hi
      simp [B, Matrix.mulVec, dotProduct, Matrix.updateRow_self, Pi.single_apply]
    · have := congrFun hω i
      simp only [B, Matrix.mulVec, Matrix.updateRow_ne hi, Pi.zero_apply] at this ⊢
      rw [Pi.single_eq_of_ne hi]
      exact this
  rw [hBω, dotProduct_single] at hdot
  simp only [Pi.zero_apply]
  exact (mul_eq_zero.mp hdot).resolve_left huj

theorem charmatrix_evalR_entry (M : Matrix (Fin n) (Fin n) ℤ) (t : ℝ) (a b : Fin n) :
    evalR t (M.charmatrix a b) = (if a = b then t else 0) - ((M a b : ℤ) : ℝ) := by
  simp only [Matrix.charmatrix_apply, map_sub, Matrix.diagonal_apply]
  split_ifs <;> simp [evalR]

theorem vecMul_charmatrix_eq_zero (M : Matrix (Fin n) (Fin n) ℤ) (t : ℝ) (u : Fin n → ℝ) :
    Matrix.vecMul u (M.charmatrix.map (evalR t)) = 0 ↔
      Matrix.vecMul u (M.map (Int.cast : ℤ → ℝ)) = t • u := by
  constructor <;> intro h <;> funext b <;> have hb := congrFun h b <;>
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, charmatrix_evalR_entry, Pi.zero_apply,
      Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hb ⊢ <;> linarith

/-- **Ray completeness of the length box for primitive matrices.** No Perron–Frobenius hypothesis:
positivity of some power of `M` and a positive length vector suffice. -/
theorem ray_in_box_primitive [Nonempty (Fin n)] {p : ℤ[X]} (hp : p.Monic) (hd : p.natDegree = d)
    (roots : Fin d → ℂ) (distinct : Function.Injective roots) (hroots : ∀ k, evalAt (roots k) p = 0)
    (M : Matrix (Fin n) (Fin n) ℤ) (L : ℕ) (hM : ∀ a b, 0 ≤ M a b ∧ M a b ≤ L)
    (k : ℕ) (hk : ∀ a b, 0 < ((M.map (Int.cast : ℤ → ℝ)) ^ k) a b)
    (β : ℝ) (k₀ : Fin d) (hk₀ : roots k₀ = β) (ℓ : Fin n → ℝ) (hpos : ∀ a, 0 < ℓ a)
    (hℓ : ∀ b, ℓ b * β = ∑ a, ℓ a * (M a b : ℝ)) :
    ∃ z : Fin n → ZCoord d,
      (∀ a, z a ∈ coefficientBox (coordinateRadius roots
        (fun k => (n.factorial : ℝ) * (1 + ‖roots k‖ + L) ^ n))) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ a, realValue (z a) β = c * ℓ a := by
  set Mr := M.map (Int.cast : ℤ → ℝ)
  have hℓv : Matrix.vecMul ℓ Mr = β • ℓ := by
    funext b
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, Mr, Matrix.map_apply]
    rw [← hℓ b]; ring
  have H1 : ∀ u : Fin n → ℝ, Matrix.vecMul u (M.charmatrix.map (evalR β)) = 0 → ∃ c : ℝ, u = c • ℓ :=
    fun u hu => left_parallel_of_primitive Mr k hk β ℓ hpos hℓv u
      ((vecMul_charmatrix_eq_zero M β u).mp hu)
  have hnull : Matrix.vecMul ℓ (M.charmatrix.map (evalR β)) = 0 :=
    (vecMul_charmatrix_eq_zero M β ℓ).mpr hℓv
  have hβ : evalR β M.charpoly = 0 := by
    have hℓ0 : ℓ ≠ 0 := fun h => by have := hpos (Classical.arbitrary _); simp [h] at this
    have hdet := Matrix.exists_vecMul_eq_zero_iff.mp ⟨ℓ, hℓ0, hnull⟩
    exact (RingHom.map_det (evalR β) M.charmatrix).trans hdet
  have H2 : ∃ i j, evalR β (M.charmatrix.adjugate i j) ≠ 0 := by
    obtain ⟨i, j, hij⟩ := adjugate_ne_zero_of_parallel _ ℓ hpos hnull H1
    refine ⟨i, j, ?_⟩
    have := congrFun (congrFun (RingHom.map_adjugate (evalR β) M.charmatrix) i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at this
    rw [this]; exact hij
  exact ray_in_box hp hd roots distinct hroots M L hM β k₀ hk₀ hβ ℓ H1 H2

end PisotSpec.LengthCap
