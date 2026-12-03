import Foundations.Substitutions.Dynamics.SheetTransferRank

/-!
# Two sheets from a free involution

A matrix `A` on a finite set `X` commuting with a fixed-point-free involution
`ι` is a 2-sheet cover of its orbit matrix `M₀` on `X/ι`. The fold `Q`, the
diagonal `P`, a section `R`, and a retraction `L` satisfy the hypotheses of
`SheetTransferRank.two_mul_natDegree_le_rank` with `m = 2`.

In the application `X` is a swap-closed overlap trap and
`ι (x, y, u) = (y, x, -u)`. A fixed point would be a coincidence.
-/

namespace SwapSheetRank

open Matrix

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The orbit relation of an involution. -/
def orbitSetoid (ι : X → X) (hι : ∀ x, ι (ι x) = x) : Setoid X where
  r x y := y = x ∨ y = ι x
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := by
        rintro x y (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (hι x).symm
      trans := by
        rintro x y z (rfl | rfl) (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (hι x) }

variable (ι : X → X) (hι : ∀ x, ι (ι x) = x)

/-- The orbit space. -/
abbrev Orb := Quotient (orbitSetoid ι hι)

noncomputable instance : Fintype (Orb ι hι) := by classical exact Quotient.fintype _

noncomputable instance : DecidableEq (Orb ι hι) := by classical exact inferInstance

/-- A chosen representative of each orbit. -/
noncomputable def rep (q : Orb ι hι) : X := q.out

theorem mk_rep (q : Orb ι hι) : (Quotient.mk _ (rep ι hι q) : Orb ι hι) = q := q.out_eq

theorem mk_eq_mk_iff (x y : X) :
    (Quotient.mk (orbitSetoid ι hι) x = Quotient.mk _ y) ↔ (y = x ∨ y = ι x) :=
  Quotient.eq

theorem mk_iota (x : X) :
    (Quotient.mk (orbitSetoid ι hι) (ι x) : Orb ι hι) = Quotient.mk _ x :=
  (mk_eq_mk_iff ι hι _ _).2 (Or.inr (hι x).symm)

/-- Fold: sum over the two sheets. -/
noncomputable def fold : Matrix (Orb ι hι) X ℤ := fun q x => if Quotient.mk _ x = q then 1 else 0

/-- Diagonal: put a base vector on both sheets. -/
noncomputable def diag : Matrix X (Orb ι hι) ℤ := fun x q => if Quotient.mk _ x = q then 1 else 0

/-- Section of the fold: the chosen representative. -/
noncomputable def sect : Matrix X (Orb ι hι) ℤ := fun x q => if x = rep ι hι q then 1 else 0

/-- Retraction of the diagonal: read the chosen representative. -/
noncomputable def retr : Matrix (Orb ι hι) X ℤ := fun q x => if x = rep ι hι q then 1 else 0

/-- The orbit matrix. -/
noncomputable def orbitMat (A : Matrix X X ℤ) : Matrix (Orb ι hι) (Orb ι hι) ℤ :=
  fun q q' => A (rep ι hι q) (rep ι hι q') + A (ι (rep ι hι q)) (rep ι hι q')

variable {ι hι}

theorem fold_mul_sect : fold ι hι * sect ι hι = 1 := by
  ext q q'
  simp only [mul_apply, fold, sect, one_apply]
  rw [Finset.sum_eq_single (rep ι hι q')]
  · simp [mk_rep, eq_comm]
  · intro x _ hx; simp [hx]
  · simp

theorem retr_mul_diag : retr ι hι * diag ι hι = 1 := by
  ext q q'
  simp only [mul_apply, retr, diag, one_apply]
  rw [Finset.sum_eq_single (rep ι hι q)]
  · simp [mk_rep]
  · intro x _ hx; simp [hx]
  · simp

theorem card_orbit (hfree : ∀ x, ι x ≠ x) (q : Orb ι hι) :
    (Finset.univ.filter fun x => (Quotient.mk (orbitSetoid ι hι) x : Orb ι hι) = q).card = 2 := by
  set r := rep ι hι q
  have hset : (Finset.univ.filter fun x => (Quotient.mk (orbitSetoid ι hι) x : Orb ι hι) = q) =
      {r, ι r} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [← mk_rep ι hι q, mk_eq_mk_iff]
    constructor
    · rintro (h | h)
      · left; exact h.symm
      · right
        simp only [r, h, hι]
    · rintro (h | h)
      · left; exact h.symm
      · right; simp only [r] at h; rw [h, hι]
  rw [hset, Finset.card_pair (fun h => hfree r h.symm)]

theorem fold_mul_diag (hfree : ∀ x, ι x ≠ x) :
    fold ι hι * diag ι hι = (2 : ℤ) • (1 : Matrix (Orb ι hι) (Orb ι hι) ℤ) := by
  ext q q'
  simp only [mul_apply, fold, diag, Matrix.smul_apply, one_apply, smul_eq_mul]
  have h1 : ∀ x : X, ((if (Quotient.mk (orbitSetoid ι hι) x : Orb ι hι) = q then (1 : ℤ) else 0) *
      if (Quotient.mk (orbitSetoid ι hι) x : Orb ι hι) = q' then 1 else 0) =
      if (Quotient.mk (orbitSetoid ι hι) x : Orb ι hι) = q ∧
        (Quotient.mk (orbitSetoid ι hι) x : Orb ι hι) = q' then 1 else 0 := by
    intro x
    by_cases ha : (Quotient.mk (orbitSetoid ι hι) x : Orb ι hι) = q <;>
      by_cases hb : (Quotient.mk (orbitSetoid ι hι) x : Orb ι hι) = q' <;> simp [ha, hb]
  simp_rw [h1]
  rw [Finset.sum_boole]
  by_cases hq : q = q'
  · subst hq
    simp only [and_self, if_true, mul_one]
    rw [card_orbit hfree]; rfl
  · rw [if_neg hq, mul_zero]
    have : (Finset.univ.filter fun x => (Quotient.mk (orbitSetoid ι hι) x : Orb ι hι) = q ∧
        (Quotient.mk (orbitSetoid ι hι) x : Orb ι hι) = q') = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      intro h h'; exact hq (h.symm.trans h')
    rw [this]; rfl


theorem rep_mk_cases (x : X) :
    rep ι hι (Quotient.mk _ x) = x ∨ rep ι hι (Quotient.mk _ x) = ι x := by
  have h := mk_rep ι hι (Quotient.mk (orbitSetoid ι hι) x)
  generalize rep ι hι (Quotient.mk _ x) = r at h ⊢
  rw [mk_eq_mk_iff] at h
  rcases h with h | h
  · left; exact h.symm
  · right; rw [h, hι]

theorem orbit_filter (q : Orb ι hι) :
    (Finset.univ.filter fun x => (Quotient.mk (orbitSetoid ι hι) x : Orb ι hι) = q) =
      {rep ι hι q, ι (rep ι hι q)} := by
  have hq := mk_rep ι hι q
  generalize rep ι hι q = r at hq ⊢
  subst hq
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  rw [mk_eq_mk_iff]
  constructor
  · rintro (h | h)
    · left; exact h.symm
    · right; rw [h, hι]
  · rintro (h | h)
    · left; exact h.symm
    · right; rw [h, hι]

theorem sum_orbit {R : Type*} [AddCommMonoid R] (hfree : ∀ x, ι x ≠ x) (f : X → R)
    (q : Orb ι hι) :
    ∑ x ∈ Finset.univ.filter (fun x => (Quotient.mk (orbitSetoid ι hι) x : Orb ι hι) = q), f x =
      f (rep ι hι q) + f (ι (rep ι hι q)) := by
  rw [orbit_filter, Finset.sum_pair (fun h => hfree _ h.symm)]

theorem sum_by_orbits {R : Type*} [AddCommMonoid R] (hfree : ∀ x, ι x ≠ x) (f : X → R) :
    ∑ x, f x = ∑ q : Orb ι hι, (f (rep ι hι q) + f (ι (rep ι hι q))) := by
  rw [← Finset.sum_fiberwise Finset.univ (fun x => (Quotient.mk (orbitSetoid ι hι) x : Orb ι hι)) f]
  exact Finset.sum_congr rfl fun q _ => sum_orbit hfree f q

theorem fold_mul (hfree : ∀ x, ι x ≠ x) (A : Matrix X X ℤ) (hA : ∀ x y, A (ι x) (ι y) = A x y) :
    fold ι hι * A = orbitMat ι hι A * fold ι hι := by
  ext q y
  simp only [mul_apply, fold]
  have hl : (∑ x, (if (Quotient.mk (orbitSetoid ι hι) x : Orb ι hι) = q then (1 : ℤ) else 0) * A x y) =
      ∑ x ∈ Finset.univ.filter (fun x => (Quotient.mk (orbitSetoid ι hι) x : Orb ι hι) = q), A x y := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  rw [hl, sum_orbit hfree, Finset.sum_eq_single (Quotient.mk (orbitSetoid ι hι) y)]
  · simp only [if_true, mul_one, orbitMat]
    rcases rep_mk_cases (hι := hι) y with h | h <;> rw [h]
    rw [← hA (rep ι hι q) (ι y), hι, ← hA (ι (rep ι hι q)) (ι y), hι, hι, add_comm]
  · intro q' _ hq'; rw [if_neg (fun h => hq' h.symm), mul_zero]
  · simp

theorem mul_diag (A : Matrix X X ℤ) (hA : ∀ x y, A (ι x) (ι y) = A x y) (hfree : ∀ x, ι x ≠ x) :
    A * diag ι hι = diag ι hι * orbitMat ι hι A := by
  ext x q'
  simp only [mul_apply, diag]
  have hl : (∑ y, A x y * if (Quotient.mk (orbitSetoid ι hι) y : Orb ι hι) = q' then (1 : ℤ) else 0) =
      ∑ y ∈ Finset.univ.filter (fun y => (Quotient.mk (orbitSetoid ι hι) y : Orb ι hι) = q'), A x y := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
  rw [hl, sum_orbit hfree, Finset.sum_eq_single (Quotient.mk (orbitSetoid ι hι) x)]
  · simp only [if_true, one_mul, orbitMat]
    have hs : A (ι x) (rep ι hι q') = A x (ι (rep ι hι q')) := by
      rw [← hA x (ι (rep ι hι q')), hι]
    rcases rep_mk_cases (hι := hι) x with h | h <;> rw [h]
    · rw [hs]
    · rw [hι, add_comm, hs]
  · intro q _ hq; rw [if_neg (fun h => hq h.symm), zero_mul]
  · simp

include hι in
/-- **Swap-sheet rank.** A matrix commuting with a free involution, whose
orbit matrix carries a real eigenvalue `β` (through an `ι`-invariant left
eigenvector) with odd-constant monic irreducible minimal polynomial `g`, has
rational rank at least `2 deg g` in every power. -/
theorem swap_rank (hfree : ∀ x, ι x ≠ x) (A : Matrix X X ℤ) (hA : ∀ x y, A (ι x) (ι y) = A x y)
    {β : ℝ} (v : X → ℝ) (hv0 : v ≠ 0) (hvι : ∀ x, v (ι x) = v x)
    (heig : ∀ y, ∑ x, v x * (A x y : ℝ) = β * v y)
    {g : Polynomial ℤ} (hgm : g.Monic) (hgirr : Irreducible (g.map (Int.castRingHom ℚ)))
    (hgβ : Polynomial.aeval β g = 0) (hodd : ¬ (2 : ℤ) ∣ g.coeff 0) (k : ℕ) :
    2 * g.natDegree ≤ ((A ^ k).map (Int.castRingHom ℚ)).rank := by
  classical
  set M₀ := orbitMat ι hι A
  -- β is a root of the orbit matrix's characteristic polynomial
  let w : Orb ι hι → ℝ := fun q => v (rep ι hι q)
  have hw0 : w ≠ 0 := by
    intro h
    apply hv0
    funext x
    have := congrFun h (Quotient.mk (orbitSetoid ι hι) x)
    simp only [w, Pi.zero_apply] at this
    rcases rep_mk_cases (hι := hι) x with hx | hx <;> rw [hx] at this
    · exact this
    · rwa [hvι] at this
  have hvec : w ᵥ* (Matrix.scalar _ β - M₀.map (Int.castRingHom ℝ)) = 0 := by
    funext q'
    rw [Matrix.vecMul_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero, Matrix.scalar_apply,
      Matrix.vecMul_diagonal]
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, M₀, orbitMat, w]
    have hs := heig (rep ι hι q')
    rw [sum_by_orbits (hι := hι) hfree] at hs
    rw [mul_comm, ← hs]
    apply Finset.sum_congr rfl
    intro q _
    rw [hvι, map_add, eq_intCast, eq_intCast]; ring
  have hdet : (Matrix.scalar _ β - M₀.map (Int.castRingHom ℝ)).det = 0 :=
    Matrix.exists_vecMul_eq_zero_iff.mp ⟨w, hw0, hvec⟩
  have hroot : Polynomial.aeval β M₀.charpoly = 0 := by
    rw [← Matrix.eval_charpoly, Matrix.charpoly_map, Polynomial.eval_map] at hdet
    rw [Polynomial.aeval_def, algebraMap_int_eq]; exact hdet
  -- the minimal polynomial of β is g, and it divides charpoly M₀
  have hgQ : g.map (Int.castRingHom ℚ) = minpoly ℚ β := by
    apply minpoly.eq_of_irreducible_of_monic hgirr _ (hgm.map _)
    rw [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]; exact hgβ
  have hdvdQ : g.map (Int.castRingHom ℚ) ∣ M₀.charpoly.map (Int.castRingHom ℚ) := by
    rw [hgQ]
    apply minpoly.dvd
    rw [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]; exact hroot
  have hdvd : g ∣ M₀.charpoly :=
    (Polynomial.map_dvd_map (Int.castRingHom ℚ) Int.cast_injective hgm).mp hdvdQ
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact SheetTransferRank.two_mul_natDegree_le_rank A M₀ (fold ι hι) (diag ι hι) (sect ι hι)
    (retr ι hι) fold_mul_sect retr_mul_diag (fold_mul hfree A hA) (mul_diag A hA hfree) 2
    (fold_mul_diag hfree) 2 (by norm_num) hgm hdvd (by exact_mod_cast hodd) k

#print axioms swap_rank

end SwapSheetRank
