import Foundations.Substitutions.Dynamics.WedgeRigidity

/-!
# Aligned and straddling states of a trap

An overlap `(x, y, u)` is a **aligned state** when tile `y` sits exactly over tile `x`: `u = 0` and
`ℓ x = ℓ y`. Every other overlap is a **straddling state**: a boundary of one tiling falls strictly
inside a tile of the other, so the tile `x` sits over `y` and at least one further tile of the
other tiling (any number of them), or the other way round.

Perfect non-coincidence, a trap made only of aligned states, is the Thue–Morse mechanism: every
column changes at every level and the class of the merged letters is mapped onto itself
column by column. Its difference vector `e_x - e_y` is a ghost, so it dies under `M^n`
(`GhostsDie`). For a split Pisot substitution (`charpoly = X * q`, `q(0) ≠ 0`) the ghosts form a
line, so only one pair `{x, y}` can sit exactly over each other, the substitution maps `{x, y}`
into itself and `β = |σ(x)|` is an integer, impossible for `p ≥ 2`.

* `exists_cover`: every point of `[0, |w|)` is covered by a tile of `w`.
* `eq_or_eq_of_ghost_pair`: two ghost differences `e_x - e_y`, `e_{x'} - e_{y'}` share their
  letters.
* `trap_has_straddling_state`: every trap of a split Pisot substitution with `p ≥ 2` contains
  a straddling state (every `p ≥ 2`, every `q(0) ≠ 0`, no unit, primitivity or other hypothesis).
-/

open Matrix Polynomial

namespace PisotSpec.TileStates

open Subst

variable {n : ℕ}

theorem pos_cons (ℓ : Fin n → ℝ) (a : Fin n) (w : List (Fin n)) (k : ℕ) :
    pos ℓ (a :: w) (k + 1) = ℓ a + pos ℓ w k := by
  simp [pos, List.take_succ_cons]

theorem sum_map_eq_sum_count (ℓ : Fin n → ℝ) (w : List (Fin n)) :
    (w.map ℓ).sum = ∑ a, ℓ a * (w.count a : ℝ) := by
  induction w with
  | nil => simp
  | cons b w ih =>
    simp only [List.map_cons, List.sum_cons, List.count_cons, ih, Nat.cast_add, mul_add,
      Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    simp [beq_iff_eq]

theorem len_img {beta : ℝ} {ℓ : Fin n → ℝ} {sigma : Subst n} (lengths : sigma.LengthVec beta ℓ)
    (b : Fin n) : ((sigma.img b).map ℓ).sum = beta * ℓ b := by
  rw [sum_map_eq_sum_count, mul_comm, lengths.2 b]
  rfl

theorem pos_lt_sum {ℓ : Fin n → ℝ} (hℓ : ∀ a, 0 < ℓ a) (w : List (Fin n)) {j : ℕ}
    (hj : j < w.length) : pos ℓ w j + ℓ w[j] ≤ (w.map ℓ).sum := by
  induction w generalizing j with
  | nil => simp at hj
  | cons a w ih =>
    cases j with
    | zero =>
      simp only [pos, List.take_zero, List.map_nil, List.sum_nil, zero_add,
        List.getElem_cons_zero, List.map_cons, List.sum_cons]
      have : 0 ≤ (w.map ℓ).sum := List.sum_nonneg fun x hx => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact (hℓ y).le
      linarith
    | succ j =>
      rw [pos_cons]
      have := ih (j := j) (by simpa using hj)
      simp only [List.getElem_cons_succ, List.map_cons, List.sum_cons]
      linarith

/-- Every point of `[0, |w|)` lies in a tile of `w`. -/
theorem exists_cover {ℓ : Fin n → ℝ} (w : List (Fin n)) {t : ℝ}
    (h0 : 0 ≤ t) (ht : t < (w.map ℓ).sum) :
    ∃ k, ∃ hk : k < w.length, pos ℓ w k ≤ t ∧ t < pos ℓ w k + ℓ w[k] := by
  induction w generalizing t with
  | nil => simp at ht; linarith
  | cons a w ih =>
    by_cases hta : t < ℓ a
    · exact ⟨0, by simp, by simp [pos, h0], by simpa [pos] using hta⟩
    · push Not at hta
      simp only [List.map_cons, List.sum_cons] at ht
      obtain ⟨k, hk, h1, h2⟩ := ih (t := t - ℓ a) (by linarith) (by linarith)
      refine ⟨k + 1, by simpa using hk, ?_, ?_⟩
      · rw [pos_cons]; linarith
      · rw [pos_cons]; simp only [List.getElem_cons_succ]; linarith

/-- Two ghost differences share their letters: if `e_x - e_y` and `e_{x'} - e_{y'}` both lie in
the kernel of a real matrix of rank at least `p` on `p + 1` coordinates, `x ≠ y` and `x' ≠ y'`,
then `x' ∈ {x, y}`. -/
theorem eq_or_eq_of_ghost_pair {p : ℕ} (A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (hA : p ≤ A.rank) {x y x' y' : Fin (p + 1)} (hxy : x ≠ y) (hxy' : x' ≠ y')
    (hv : A *ᵥ (Pi.single x 1 - Pi.single y 1) = 0)
    (hv' : A *ᵥ (Pi.single x' 1 - Pi.single y' 1) = 0) : x' = x ∨ x' = y := by
  classical
  by_contra hne
  push Not at hne
  set v : Fin (p + 1) → ℝ := Pi.single x 1 - Pi.single y 1
  set v' : Fin (p + 1) → ℝ := Pi.single x' 1 - Pi.single y' 1
  have hli : LinearIndependent ℝ ![v, v'] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have hx' := congrFun hab x'
    have hb : b = 0 := by
      simpa [v, v', Pi.single_apply, hne.1, hne.2, hxy'] using hx'
    subst hb
    have hx := congrFun hab x
    refine ⟨?_, rfl⟩
    simpa [v, v', Pi.single_apply, hxy] using hx
  have hle : Submodule.span ℝ (Set.range ![v, v']) ≤ LinearMap.ker A.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · simpa [Matrix.mulVecLin_apply] using hv
    · simpa [Matrix.mulVecLin_apply] using hv'
  have h2 : 2 ≤ Module.finrank ℝ (LinearMap.ker A.mulVecLin) := by
    have := Submodule.finrank_mono hle
    rw [finrank_span_eq_card hli] at this
    simpa using this
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  have hr : A.rank = Module.finrank ℝ (LinearMap.range A.mulVecLin) := rfl
  omega

/-- **Every trap of a split Pisot substitution contains a straddling state** (every `p ≥ 2`,
`charpoly = X * q`, every `q(0) ≠ 0`, no unit, primitivity or other hypothesis). A finite set of
overlaps closed under `IsChild` with no coincidence contains an overlap `(x, y, u)` with `u ≠ 0`
or `ℓ x ≠ ℓ y`: perfect non-coincidence (only aligned states, as in Thue–Morse) would force
`β = |σ(x)|` to be an integer. -/
theorem trap_has_straddling_state {p : ℕ} (hp2 : 2 ≤ p) {sigma : Subst (p + 1)} {beta : ℝ}
    {ell : Fin (p + 1) → ℝ} (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) {q : ℤ[X]} (hpq : sigma.mat.charpoly = X * q)
    (hq0 : q.coeff 0 ≠ 0) (T : Finset (Overlap (p + 1))) (hT : T.Nonempty)
    (hnc : ∀ o ∈ T, IsOverlap ell o ∧ ¬ coincident o)
    (hcl : ∀ o ∈ T, ∀ c, sigma.IsChild beta ell o c → c ∈ T) :
    ∃ o ∈ T, o.2.2 ≠ 0 ∨ ell o.1 ≠ ell o.2.1 := by
  classical
  by_contra hall
  push Not at hall
  have hℓ := lengths.1
  -- aligned states join distinct letters
  have hne : ∀ o ∈ T, o.1 ≠ o.2.1 := fun o ho h => (hnc o ho).2 ⟨h, (hall o ho).1⟩
  -- their difference vectors are ghosts
  have nil := PisotSpec.SplitSlow.ghostsDie_of_pisot pisot lengths
  set A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
    (sigma.mat ^ (p + 1)).map (Int.castRingHom ℝ)
  have hA : p ≤ A.rank :=
    PisotSpec.SupportGeometry.rank_mat_pow_ge_of_charpoly_X_mul_q sigma.mat hpq hq0 (by omega)
  have hghost : ∀ o ∈ T, A *ᵥ (Pi.single o.1 1 - Pi.single o.2.1 1) = 0 := by
    intro o ho
    have hobs : PisotSpec.NonunitReturnSeparation.observedLength ell
        (Pi.single o.1 1 - Pi.single o.2.1 1) = 0 := by
      simp only [PisotSpec.NonunitReturnSeparation.observedLength, Pi.sub_apply, Int.cast_sub,
        mul_sub, Finset.sum_sub_distrib]
      simp [Pi.single_apply, (hall o ho).2]
    have hz := nil _ hobs
    funext i
    have hi := congrFun hz i
    have e : (fun j => (((Pi.single o.1 (1 : ℤ) - Pi.single o.2.1 (1 : ℤ) : Fin (p + 1) → ℤ) j : ℤ) : ℝ)) =
        (Pi.single o.1 1 - Pi.single o.2.1 1 : Fin (p + 1) → ℝ) := by
      funext j; simp [Pi.single_apply]
    rw [← e]
    simp only [A, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply, Int.coe_castRingHom] at hi ⊢
    exact_mod_cast hi
  obtain ⟨o₀, ho₀⟩ := hT
  -- every letter of a trap overlap is one of the two letters of `o₀`
  have hpair : ∀ c ∈ T, c.1 = o₀.1 ∨ c.1 = o₀.2.1 := fun c hc =>
    eq_or_eq_of_ghost_pair A hA (hne o₀ ho₀) (hne c hc) (hghost o₀ ho₀) (hghost c hc)
  -- every letter of `σ(o₀.1)` is the first letter of a child of `o₀`, hence in `{x₀, y₀}`
  have hlen : ((sigma.img o₀.1).map ell).sum = ((sigma.img o₀.2.1).map ell).sum := by
    rw [len_img lengths, len_img lengths, (hall o₀ ho₀).2]
  have hletters : ∀ a ∈ sigma.img o₀.1, ell a = ell o₀.1 := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ha
    set t := pos ell (sigma.img o₀.1) j
    have ht0 : 0 ≤ t := List.sum_nonneg fun z hz => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz; exact (hℓ y).le
    have htl : t < ((sigma.img o₀.2.1).map ell).sum := by
      have := pos_lt_sum hℓ (sigma.img o₀.1) hj
      have := hℓ (sigma.img o₀.1)[j]
      rw [← hlen]; linarith
    obtain ⟨k, hk, hk1, hk2⟩ := exists_cover (sigma.img o₀.2.1) ht0 htl
    set c : Overlap (p + 1) := ((sigma.img o₀.1)[j], (sigma.img o₀.2.1)[k],
      beta * o₀.2.2 + pos ell (sigma.img o₀.2.1) k - pos ell (sigma.img o₀.1) j)
    have hov : IsOverlap ell c := by
      have hu : o₀.2.2 = 0 := (hall o₀ ho₀).1
      refine ⟨?_, ?_⟩
      · show beta * o₀.2.2 + pos ell (sigma.img o₀.2.1) k - t < ell (sigma.img o₀.1)[j]
        rw [hu, mul_zero, zero_add]
        have := hℓ (sigma.img o₀.1)[j]
        linarith
      · show -ell (sigma.img o₀.2.1)[k] < beta * o₀.2.2 + pos ell (sigma.img o₀.2.1) k - t
        rw [hu, mul_zero, zero_add]
        linarith
    have hc : c ∈ T := hcl o₀ ho₀ c ⟨j, k, hj, hk, rfl, hov⟩
    rcases hpair c hc with h | h
    · exact congrArg ell h
    · rw [show c.1 = (sigma.img o₀.1)[j] from rfl] at h
      rw [h, (hall o₀ ho₀).2]
  -- so `β ℓ x₀ = |σ(x₀)| ℓ x₀`
  have hβ : beta = ((sigma.img o₀.1).length : ℝ) := by
    have h1 := len_img lengths o₀.1
    rw [List.map_congr_left hletters, List.map_const', List.sum_replicate, nsmul_eq_mul] at h1
    exact (mul_right_cancel₀ (hℓ o₀.1).ne' h1).symm
  -- an integer root of an irreducible `q` of degree `p ≥ 2`
  obtain ⟨-, hqd, hqi, hqβ⟩ := PisotSpec.WedgeRigidity.pisot_q_data pisot hpq hq0
  set N : ℕ := (sigma.img o₀.1).length
  have hroot : (q.map (Int.castRingHom ℚ)).IsRoot (N : ℚ) := by
    have h1 : (Rat.castHom ℝ) ((q.map (Int.castRingHom ℚ)).eval (N : ℚ)) =
        (q.map (Int.castRingHom ℝ)).eval beta := by
      rw [Polynomial.eval_map, Polynomial.hom_eval₂, Polynomial.eval_map, hβ,
        RingHom.ext_int ((Rat.castHom ℝ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℝ)]
      simp [N]
    rw [hqβ] at h1
    exact (Rat.castHom ℝ).injective (h1.trans (map_zero _).symm)
  have hdeg := Polynomial.degree_eq_one_of_irreducible_of_root hqi hroot
  have hdeg' : (q.map (Int.castRingHom ℚ)).natDegree = p := by
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _), hqd]
  rw [Polynomial.degree_eq_natDegree (Polynomial.ne_zero_of_degree_gt (n := 0)
    (by rw [hdeg]; norm_num)), hdeg'] at hdeg
  have : p = 1 := by exact_mod_cast hdeg
  omega

end PisotSpec.TileStates
