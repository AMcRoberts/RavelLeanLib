import Foundations.Substitutions.Dynamics.WedgeRigidity

/-! # Primitivity from a separating ghost row

Let `charpoly M = X * q` with `q(0) ≠ 0` and Pisot root `β`. If the left null row `ψ` of `M`
separates two prefix cuts of images, every letter reaches every letter (`reach_of_ghost`).
The letters reachable from one letter carry the left Perron vector, so `q` divides the
characteristic polynomial of their block and at most one letter is missing. A missing letter
occurs in no image (its diagonal entry would be an integer root of `q`), `ψ` is supported on
it, and every cut height vanishes.

Primitivity then gives exact letter counts with explicit constants: at depth
`m + primDepth σ`, every letter occurs at least `ℓ_b β^m / ∑ ℓ` times in `σ^{m+N}(b)`. -/

namespace PisotSpec.GhostPrimitive

open Polynomial Matrix Subst WedgeRigidity

theorem reach_of_ghost {p : ℕ} {sigma : Subst (p+1)} {beta : ℝ} {ell : Fin (p+1) → ℝ}
    (hp : 2 ≤ p) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) {q : ℤ[X]} (hpq : sigma.mat.charpoly = X * q)
    (hq0 : q.coeff 0 ≠ 0) {ψ : Fin (p+1) → ℤ} (pm : ψ ᵥ* sigma.mat = 0)
    (sep : ∃ (j₁ j₂ : Fin (p+1)) (t₁ t₂ : ℕ),
      ψ ⬝ᵥ ab ((sigma.img j₁).take t₁) ≠ ψ ⬝ᵥ ab ((sigma.img j₂).take t₂))
    (a b : Fin (p+1)) : ∃ k, a ∈ sigma.iter k b := by
  classical
  by_contra no
  push Not at no
  obtain ⟨qm, qdeg, qirr, qβ⟩ := pisot_q_data pisot hpq hq0
  let S : Finset (Fin (p+1)) := Finset.univ.filter fun c => ∃ k, c ∈ sigma.iter k b
  have memS (c : Fin (p+1)) : c ∈ S ↔ ∃ k, c ∈ sigma.iter k b := by simp [S]
  have closed (c : Fin (p+1)) (hc : c ∈ S) (d : Fin (p+1)) (hd : sigma.mat d c ≠ 0) : d ∈ S := by
    obtain ⟨k, hk⟩ := (memS c).mp hc
    have pos : 0 < (sigma.mat^1) d c := by
      rw [pow_one]; exact lt_of_le_of_ne (sigma.mat_nonneg d c) (Ne.symm hd)
    exact (memS d).mpr ⟨k+1, sigma.mem_iter_trans hk ((sigma.mat_pow_pos_iff 1 d c).mp pos)⟩
  have aS : a ∉ S := fun h => by obtain ⟨k, hk⟩ := (memS a).mp h; exact no k hk
  have bS : b ∈ S := (memS b).mpr ⟨0, by simp [Subst.iter]⟩
  let MS : Matrix {c // c ∈ S} {c // c ∈ S} ℤ := sigma.mat.submatrix Subtype.val Subtype.val
  -- the left Perron vector restricts to the block
  have root : (MS.charpoly.map (Int.castRingHom ℝ)).eval beta = 0 := by
    rw [← Matrix.charpoly_map, Matrix.eval_charpoly]
    apply Matrix.exists_vecMul_eq_zero_iff.mp
    refine ⟨fun c => ell c.1, fun h => (lengths.1 b).ne' (congrFun h ⟨b, bS⟩), ?_⟩
    funext c
    have split : ∑ d : {x // x ∈ S}, ell d.1 * (sigma.mat d.1 c.1 : ℝ) = ∑ d, ell d * (sigma.mat d c.1 : ℝ) := by
      rw [Finset.sum_coe_sort S (fun d => ell d * (sigma.mat d c.1 : ℝ))]
      refine Finset.sum_subset (Finset.subset_univ _) fun d _ hd => ?_
      have : sigma.mat d c.1 = 0 := by by_contra h; exact hd (closed c.1 c.2 d h)
      simp [this]
    have e := lengths.2 c.1
    have diagS : ∑ d : {x // x ∈ S}, ell d.1 * (Matrix.scalar {x // x ∈ S} beta) d c =
        ell c.1 * beta := by
      rw [Finset.sum_eq_single c]
      · rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq]
      · intro d _ hd; rw [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hd, mul_zero]
      · simp
    simp only [Matrix.vecMul, dotProduct, Matrix.sub_apply, Matrix.map_apply,
      mul_sub, Finset.sum_sub_distrib, Pi.zero_apply]
    rw [diagS]
    change ell c.1 * beta - ∑ d : {x // x ∈ S}, ell d.1 * ((sigma.mat d.1 c.1 : ℤ) : ℝ) = 0
    rw [split, ← e, sub_self]
  have dvd : q.map (Int.castRingHom ℚ) ∣ MS.charpoly.map (Int.castRingHom ℚ) := by
    by_contra nd
    obtain ⟨u, w, huw⟩ := qirr.coprime_iff_not_dvd.2 nd
    have e := congrArg (fun f : ℚ[X] => (f.map (algebraMap ℚ ℝ)).eval beta) huw
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_one, Polynomial.map_map] at e
    have h1 : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ := RingHom.ext_int _ _
    rw [h1, qβ, root] at e
    simp at e
  have mon : (MS.charpoly.map (Int.castRingHom ℚ)).Monic := (Matrix.charpoly_monic MS).map _
  have degS : (MS.charpoly.map (Int.castRingHom ℚ)).natDegree = S.card := by
    rw [(Matrix.charpoly_monic MS).natDegree_map, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_coe]
  have degq : (q.map (Int.castRingHom ℚ)).natDegree = p := by rw [qm.natDegree_map, qdeg]
  have big : p ≤ S.card := by
    have h := Polynomial.natDegree_le_of_dvd dvd mon.ne_zero
    rwa [degq, degS] at h
  have sub : S ⊆ Finset.univ.erase a := fun c hc =>
    Finset.mem_erase.mpr ⟨fun e => aS (e ▸ hc), Finset.mem_univ _⟩
  have Seq : S = Finset.univ.erase a := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega)
  have memAll (c : Fin (p+1)) (hc : c ≠ a) : c ∈ S := by
    rw [Seq]; exact Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩
  have rowOff (c : Fin (p+1)) (hc : c ≠ a) : sigma.mat a c = 0 := by
    by_contra h; exact aS (closed c (memAll c hc) a h)
  -- the missing letter does not occur in its own image either
  have diag : sigma.mat a a = 0 := by
    by_contra h
    have ev : (sigma.mat.charpoly).eval (sigma.mat a a) = 0 := by
      rw [Matrix.eval_charpoly]
      apply Matrix.exists_vecMul_eq_zero_iff.mp
      refine ⟨Pi.single a 1, fun e => by simpa using congrFun e a, ?_⟩
      funext c
      rw [Matrix.single_one_vecMul, Pi.zero_apply]
      change (Matrix.scalar (Fin (p+1)) (sigma.mat a a) - sigma.mat) a c = 0
      rw [Matrix.sub_apply, Matrix.scalar_apply]
      by_cases e : a = c
      · subst e; rw [Matrix.diagonal_apply_eq, sub_self]
      · rw [Matrix.diagonal_apply_ne _ e, rowOff c (Ne.symm e), sub_zero]
    rw [hpq, eval_mul, eval_X] at ev
    have qz : q.eval (sigma.mat a a) = 0 := (mul_eq_zero.mp ev).resolve_left h
    have r : IsRoot (q.map (Int.castRingHom ℚ)) (sigma.mat a a : ℚ) := by
      rw [IsRoot.def, Polynomial.eval_map, Polynomial.eval₂_at_intCast, Int.cast_id, qz, map_zero]
    have d1 := Polynomial.degree_eq_one_of_irreducible_of_root qirr r
    rw [Polynomial.degree_eq_natDegree (qm.map _).ne_zero, degq] at d1
    norm_cast at d1
    omega
  -- the block is invertible
  have eqq : MS.charpoly.map (Int.castRingHom ℚ) = q.map (Int.castRingHom ℚ) :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (qm.map _) mon dvd (by
      rw [degS, degq, Seq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]; omega)
  have detS : MS.det ≠ 0 := by
    rw [Matrix.det_eq_sign_charpoly_coeff]
    refine mul_ne_zero (pow_ne_zero _ (by norm_num)) fun h0 => ?_
    have := congrArg (fun f => f.coeff 0) eqq
    simp only [Polynomial.coeff_map, h0, map_zero] at this
    exact hq0 (by simpa using this.symm)
  have ψS : (fun c : {x // x ∈ S} => ψ c.1) ᵥ* MS = 0 := by
    funext c
    have e := congrFun pm c.1
    have ca : c.1 ≠ a := fun h => aS (h ▸ c.2)
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at e ⊢
    change ∑ d : {x // x ∈ S}, ψ d.1 * sigma.mat d.1 c.1 = 0
    rw [Finset.sum_coe_sort S (fun d => ψ d * sigma.mat d c.1)]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a), ← Seq, rowOff c.1 ca, mul_zero,
      add_zero] at e
    exact e
  have zeroS (c : Fin (p+1)) (hc : c ≠ a) : ψ c = 0 := by
    by_contra h
    exact detS (Matrix.exists_vecMul_eq_zero_iff.mp
      ⟨_, fun e => h (by simpa using congrFun e ⟨c, memAll c hc⟩), ψS⟩)
  -- every cut height vanishes
  have noA (j : Fin (p+1)) : a ∉ sigma.img j := by
    intro h
    have : sigma.mat a j ≠ 0 := by
      simp only [Subst.mat]
      exact_mod_cast (List.count_pos_iff.mpr h).ne'
    by_cases e : j = a
    · subst e; exact this diag
    · exact this (rowOff j e)
  have height (j : Fin (p+1)) (t : ℕ) : ψ ⬝ᵥ ab ((sigma.img j).take t) = 0 := by
    unfold dotProduct
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases e : c = a
    · subst e
      have : ab ((sigma.img j).take t) c = 0 := by
        simp only [ab]
        exact_mod_cast List.count_eq_zero.mpr (fun m => noA j (List.mem_of_mem_take m))
      rw [this, mul_zero]
    · rw [zeroS c e, zero_mul]
  obtain ⟨j₁, j₂, t₁, t₂, ne⟩ := sep
  exact ne ((height j₁ t₁).trans (height j₂ t₂).symm)

/-- **Primitivity from a separating ghost row.** -/
theorem primitive_of_ghost {p : ℕ} {sigma : Subst (p+1)} {beta : ℝ} {ell : Fin (p+1) → ℝ}
    (hp : 2 ≤ p) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) {q : ℤ[X]} (hpq : sigma.mat.charpoly = X * q)
    (hq0 : q.coeff 0 ≠ 0) {ψ : Fin (p+1) → ℤ} (pm : ψ ᵥ* sigma.mat = 0)
    (sep : ∃ (j₁ j₂ : Fin (p+1)) (t₁ t₂ : ℕ),
      ψ ⬝ᵥ ab ((sigma.img j₁).take t₁) ≠ ψ ⬝ᵥ ab ((sigma.img j₂).take t₂)) :
    sigma.mat.IsPrimitive :=
  sigma.mat_isPrimitive_of_reach (reach_of_ghost hp pisot lengths hpq hq0 pm sep)
    (sigma.img_ne_nil_of_lengths lengths (zero_lt_one.trans pisot.2.1)) pisot

open Classical in
/-- The primitivity depth: the least `N` with every letter in every `σ^N(b)`. -/
noncomputable def primDepth {n : ℕ} (sigma : Subst n) : ℕ :=
  if h : ∃ N, ∀ a b, a ∈ sigma.iter N b then Nat.find h else 0

theorem primDepth_mem {n : ℕ} {sigma : Subst n} (h : sigma.mat.IsPrimitive) (a b : Fin n) :
    a ∈ sigma.iter (primDepth sigma) b := by
  have ex := sigma.iter_mem_of_isPrimitive h
  unfold primDepth
  rw [dif_pos ex]
  exact Nat.find_spec ex a b

/-- **Exact letter counts.** If every letter occurs in every `σ^N(b)`, then at depth `m + N`
every letter occurs at least `ℓ_b β^m / ∑ ℓ` times. -/
theorem letter_density {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) {N : ℕ} (prim : ∀ a b, a ∈ sigma.iter N b)
    (m : ℕ) (a b : Fin n) :
    ell b * beta^m ≤ (∑ c, ell c) * ((sigma.iter (m+N) b).count a : ℝ) := by
  set w := sigma.iter m b with hw
  have cnt : w.length ≤ (sigma.iter (m+N) b).count a := by
    have h := List.length_le_sum_of_one_le (w.map fun c => (sigma.iter N c).count a) (by
      intro i hi
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hi
      exact List.count_pos_iff.mpr (prim a c))
    rw [List.length_map] at h
    rw [sigma.iter_add, List.count_flatMap, ← hw]
    simpa [Function.comp_def] using h
  have len : ell b * beta^m = (w.map ell).sum := by
    rw [mul_comm]; exact (sigma.len_iter lengths m b).symm
  have bound : (w.map ell).sum ≤ w.length * ∑ c, ell c := by
    have := List.sum_le_card_nsmul (w.map ell) (∑ c, ell c) (by
      intro x hx
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
      exact Finset.single_le_sum (fun i _ => (lengths.1 i).le) (Finset.mem_univ c))
    simpa [nsmul_eq_mul] using this
  calc ell b * beta^m = (w.map ell).sum := len
    _ ≤ w.length * ∑ c, ell c := bound
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast cnt)
        (Finset.sum_nonneg fun i _ => (lengths.1 i).le)

end PisotSpec.GhostPrimitive
