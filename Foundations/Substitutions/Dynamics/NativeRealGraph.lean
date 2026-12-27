import Foundations.Substitutions.Dynamics.NativeIntervalGraph

/-! # The real trap graph: every closed legal trap, no spectral hypothesis

The states are the real overlaps of a finite closed legal family `T` themselves, so no
original-coordinate lift (and no faithfulness of the length functional) is needed. The
edges are the COMPLETE indexed overlapping children, with multiplicity. Interval
conservation makes the overlap masses a positive real `β`-eigenvector of the child-count
matrix, for every substitution, every length vector and every closed legal family:

* `realGraph_mass_eigen`: `G · mass = β · mass`;
* `minpoly_dvd_realGraph_charpoly`: `minpoly ℚ β ∣ charpoly G`;
* `minpoly_natDegree_le_trap`: `deg β ≤ |T|`.

Under original irreducibility the minimal polynomial is the original characteristic
polynomial (`minpoly_eq_original_of_irreducible`), giving `charpoly σ ∣ charpoly G` and
`n ≤ |T|` as corollaries. -/
namespace PisotSpec

open PairedOccurrenceEnumeration
variable {n : ℕ}

/-- A real overlap as a pair state at the origin. -/
def realState (o : Subst.Overlap n) : PairState (Fin n) ℝ := ⟨o.1, o.2.1, 0, o.2.2⟩

/-- The overlap mass of a real overlap. -/
noncomputable def realMass (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ)
    (o : Subst.Overlap n) : ℝ :=
  stateMass (nativeGeometry sigma beta ell) (realState o)

/-- The normalized real child at an index pair. -/
noncomputable def realChild (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ)
    (o : Subst.Overlap n) (j k : ℕ) (hj : j < (sigma.img o.1).length)
    (hk : k < (sigma.img o.2.1).length) : Subst.Overlap n :=
  ((sigma.img o.1)[j], (sigma.img o.2.1)[k],
    beta * o.2.2 + Subst.pos ell (sigma.img o.2.1) k - Subst.pos ell (sigma.img o.1) j)

theorem interval_translate (P Q a b : ℝ) :
    intervalOverlap P (P + a) Q (Q + b) = intervalOverlap 0 a (Q - P) (Q - P + b) := by
  unfold intervalOverlap
  have h1 : min (P + a) (Q + b) = min a (Q - P + b) + P := by
    rw [← min_add_add_right]; congr 1 <;> ring
  have h2 : max P Q = max 0 (Q - P) + P := by
    rw [← max_add_add_right]; congr 1 <;> ring
  rw [h1, h2]
  congr 1
  ring

/-- The absolute indexed child cell has the mass of the normalized real child. -/
theorem rawChildMass_realChild (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ)
    (o : Subst.Overlap n) (j k : ℕ) (hj : j < (sigma.img o.1).length)
    (hk : k < (sigma.img o.2.1).length) :
    rawChildMass (nativeGeometry sigma beta ell) (realState o) (j, k) =
      realMass sigma beta ell (realChild sigma beta ell o j k hj hk) := by
  simp only [rawChildMass, childAt, nativeGeometry, realState, List.getElem?_eq_getElem hj,
    List.getElem?_eq_getElem hk, realMass, realChild, stateMass, prefixOffset_eq_pos,
    mul_zero, zero_add]
  exact interval_translate _ _ _ _

theorem realMass_pos (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ)
    (lengths : sigma.LengthVec beta ell) (o : Subst.Overlap n)
    (legal : Subst.IsOverlap ell o) : 0 < realMass sigma beta ell o := by
  have geometric : InteriorOverlap (nativeGeometry sigma beta ell) (realState o) := by
    dsimp only [InteriorOverlap, nativeGeometry, realState]
    have := legal
    unfold Subst.IsOverlap at this
    constructor <;> linarith [this.1, this.2]
  exact overlap_mass_positive (nativeGeometry sigma beta ell) lengths.1 (realState o) geometric

theorem realMass_zero (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ)
    (o : Subst.Overlap n) (notOverlap : ¬Subst.IsOverlap ell o) :
    realMass sigma beta ell o = 0 := by
  have no : ¬InteriorOverlap (nativeGeometry sigma beta ell) (realState o) := by
    intro geometric
    apply notOverlap
    dsimp only [InteriorOverlap, nativeGeometry, realState] at geometric
    unfold Subst.IsOverlap
    constructor <;> linarith [geometric.1, geometric.2]
  exact nonoverlap_mass_zero (nativeGeometry sigma beta ell) (realState o) no

/-- A closed legal real family: every overlapping child stays inside. -/
def RealClosed (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ)
    (T : Finset (Subst.Overlap n)) : Prop :=
  ∀ o ∈ T, ∀ c, sigma.IsChild beta ell o c → c ∈ T

noncomputable def realChildOption (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ)
    (T : Finset (Subst.Overlap n)) (closed : RealClosed sigma beta ell T)
    (o : T) (jk : ℕ × ℕ) : Option T := by
  classical
  exact if hj : jk.1 < (sigma.img o.val.1).length then
    if hk : jk.2 < (sigma.img o.val.2.1).length then
      if overlap : Subst.IsOverlap ell (realChild sigma beta ell o.val jk.1 jk.2 hj hk) then
        some ⟨realChild sigma beta ell o.val jk.1 jk.2 hj hk,
          closed o.val o.property _ ⟨jk.1, jk.2, hj, hk, rfl, overlap⟩⟩
      else none
    else none
  else none

/-- The COMPLETE indexed overlapping children of a state, with multiplicity. -/
noncomputable def realChildren (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ)
    (T : Finset (Subst.Overlap n)) (closed : RealClosed sigma beta ell T) (o : T) : List T :=
  (allIndexPairs (nativeGeometry sigma beta ell) (realState o.val)).filterMap
    (realChildOption sigma beta ell T closed o)

theorem realChildOption_mass (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ)
    (T : Finset (Subst.Overlap n)) (closed : RealClosed sigma beta ell T)
    (o : T) (jk : ℕ × ℕ) :
    (((realChildOption sigma beta ell T closed o jk).toList).map
      (fun t => realMass sigma beta ell t.val)).sum =
      rawChildMass (nativeGeometry sigma beta ell) (realState o.val) jk := by
  classical
  obtain ⟨j, k⟩ := jk
  unfold realChildOption
  split_ifs with hj hk overlap
  · simp only [Option.toList_some, List.map_singleton, List.sum_singleton]
    rw [rawChildMass_realChild sigma beta ell o.val j k hj hk]
  · simp only [Option.toList_none, List.map_nil, List.sum_nil]
    rw [rawChildMass_realChild sigma beta ell o.val j k hj hk,
      realMass_zero sigma beta ell _ overlap]
  · have hb := List.getElem?_eq_none (Nat.le_of_not_gt hk)
    simp [rawChildMass, childAt, nativeGeometry, realState, hb]
  · have ha := List.getElem?_eq_none (Nat.le_of_not_gt hj)
    simp [rawChildMass, childAt, nativeGeometry, realState, ha]

/-- **Every closed family, no spectral hypothesis.** Interval conservation on the real
children. -/
theorem realChildren_mass_sum (sigma : Subst n) (beta : ℝ) (beta_nonnegative : 0 ≤ beta)
    (ell : Fin n → ℝ) (lengths : sigma.LengthVec beta ell)
    (T : Finset (Subst.Overlap n)) (closed : RealClosed sigma beta ell T) (o : T) :
    ((realChildren sigma beta ell T closed o).map (fun t => realMass sigma beta ell t.val)).sum =
      beta * realMass sigma beta ell o.val := by
  have sum (xs : List (ℕ × ℕ)) :
      ((xs.filterMap (realChildOption sigma beta ell T closed o)).map
        (fun t => realMass sigma beta ell t.val)).sum =
      (xs.map (rawChildMass (nativeGeometry sigma beta ell) (realState o.val))).sum := by
    induction xs with
    | nil => rfl
    | cons jk xs ih =>
      have term := realChildOption_mass sigma beta ell T closed o jk
      cases h : realChildOption sigma beta ell T closed o jk with
      | none =>
        simp only [h, Option.toList_none, List.map_nil, List.sum_nil] at term
        simp only [List.filterMap_cons, h, List.map_cons, List.sum_cons, ih]
        rw [← term, zero_add]
      | some t =>
        simp only [h, Option.toList_some, List.map_singleton, List.sum_singleton] at term
        simp only [List.filterMap_cons, h, List.map_cons, List.sum_cons, ih]
        rw [term]
  rw [realChildren, sum, raw_sum_eq_word_sum]
  exact full_child_mass (nativeGeometry sigma beta ell) (fun a => (lengths.1 a).le)
    beta_nonnegative (native_geometry_lengths sigma beta ell lengths) (realState o.val)

/-- The complete child-count matrix of the real trap graph. -/
noncomputable def realGraphMatrix (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ)
    (T : Finset (Subst.Overlap n)) (closed : RealClosed sigma beta ell T) : Matrix T T ℤ := by
  classical
  exact fun o t => ((realChildren sigma beta ell T closed o).count t : ℤ)

/-- **Every closed family, no spectral hypothesis.** The overlap masses are a real
`β`-eigenvector of the complete child-count matrix. -/
theorem realGraph_mass_eigen (sigma : Subst n) (beta : ℝ) (beta_nonnegative : 0 ≤ beta)
    (ell : Fin n → ℝ) (lengths : sigma.LengthVec beta ell)
    (T : Finset (Subst.Overlap n)) (closed : RealClosed sigma beta ell T) :
    ((realGraphMatrix sigma beta ell T closed).map (Int.castRingHom ℝ)).mulVec
        (fun o : T => realMass sigma beta ell o.val) =
      beta • (fun o : T => realMass sigma beta ell o.val) := by
  classical
  funext o
  change (∑ t, (((realChildren sigma beta ell T closed o).count t : ℤ) : ℝ) *
      realMass sigma beta ell t.val) = beta * realMass sigma beta ell o.val
  rw [← realChildren_mass_sum sigma beta beta_nonnegative ell lengths T closed o]
  simpa [List.count_eq_countP, beq_eq_decide] using
    list_weighted_count_real (X := T) (realChildren sigma beta ell T closed o)
      (fun t => realMass sigma beta ell t.val)

/-- **Every nonempty closed legal family, no spectral hypothesis.** The minimal polynomial
of `β` over `ℚ` divides the characteristic polynomial of the real trap graph. -/
theorem minpoly_dvd_realGraph_charpoly (sigma : Subst n) (beta : ℝ)
    (beta_nonnegative : 0 ≤ beta) (ell : Fin n → ℝ) (lengths : sigma.LengthVec beta ell)
    (T : Finset (Subst.Overlap n)) (nonempty : T.Nonempty)
    (legal : ∀ o ∈ T, Subst.IsOverlap ell o) (closed : RealClosed sigma beta ell T) :
    minpoly ℚ beta ∣ (realGraphMatrix sigma beta ell T closed).charpoly.map (Int.castRingHom ℚ) := by
  classical
  set G := realGraphMatrix sigma beta ell T closed
  set x : T → ℝ := fun o => realMass sigma beta ell o.val with hx
  have eig := realGraph_mass_eigen sigma beta beta_nonnegative ell lengths T closed
  obtain ⟨o, ho⟩ := nonempty
  have x0 : x ≠ 0 := by
    intro h
    have p := realMass_pos sigma beta ell lengths o (legal o ho)
    have e := congrFun h ⟨o, ho⟩
    simp only [hx, Pi.zero_apply] at e
    linarith
  have hdet : (Matrix.scalar T beta - G.map (Int.castRingHom ℝ)).det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨x, x0, ?_⟩
    rw [Matrix.sub_mulVec, eig]
    ext i
    simp [hx, Matrix.scalar_apply]
  have root : Polynomial.aeval beta (G.charpoly.map (Int.castRingHom ℚ)) = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_map,
      RingHom.ext_int ((algebraMap ℚ ℝ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℝ),
      ← Matrix.charpoly_map, Matrix.eval_charpoly]
    exact hdet
  exact minpoly.dvd ℚ beta root

/-- **Every nonempty closed legal family, no spectral hypothesis.** It has at least
`deg β` states. -/
theorem minpoly_natDegree_le_trap (sigma : Subst n) (beta : ℝ)
    (beta_nonnegative : 0 ≤ beta) (ell : Fin n → ℝ) (lengths : sigma.LengthVec beta ell)
    (T : Finset (Subst.Overlap n)) (nonempty : T.Nonempty)
    (legal : ∀ o ∈ T, Subst.IsOverlap ell o) (closed : RealClosed sigma beta ell T) :
    (minpoly ℚ beta).natDegree ≤ T.card := by
  classical
  have d := minpoly_dvd_realGraph_charpoly sigma beta beta_nonnegative ell lengths T
    nonempty legal closed
  have mon := (Matrix.charpoly_monic (realGraphMatrix sigma beta ell T closed)).map
    (Int.castRingHom ℚ)
  have le := Polynomial.natDegree_le_of_dvd d mon.ne_zero
  rw [(Matrix.charpoly_monic _).natDegree_map, Matrix.charpoly_natDegree_eq_dim] at le
  simpa using le

/-- Under original irreducibility: the original characteristic polynomial divides that of
the real trap graph. -/
theorem original_charpoly_dvd_realGraph_charpoly (sigma : Subst n)
    (irreducible : Irreducible (sigma.mat.charpoly.map (Int.castRingHom ℚ)))
    (beta : ℝ) (beta_nonnegative : 0 ≤ beta) (ell : Fin n → ℝ)
    (lengths : sigma.LengthVec beta ell)
    (T : Finset (Subst.Overlap n)) (nonempty : T.Nonempty)
    (legal : ∀ o ∈ T, Subst.IsOverlap ell o) (closed : RealClosed sigma beta ell T) :
    sigma.mat.charpoly.map (Int.castRingHom ℚ) ∣
      (realGraphMatrix sigma beta ell T closed).charpoly.map (Int.castRingHom ℚ) := by
  obtain ⟨o, ho⟩ := nonempty
  rw [← minpoly_eq_original_of_irreducible sigma irreducible beta ell lengths o.1]
  exact minpoly_dvd_realGraph_charpoly sigma beta beta_nonnegative ell lengths T ⟨o, ho⟩
    legal closed

/-- Under original irreducibility: a nonempty closed legal family has at least `n` states. -/
theorem original_le_trap_card (sigma : Subst n)
    (irreducible : Irreducible (sigma.mat.charpoly.map (Int.castRingHom ℚ)))
    (beta : ℝ) (beta_nonnegative : 0 ≤ beta) (ell : Fin n → ℝ)
    (lengths : sigma.LengthVec beta ell)
    (T : Finset (Subst.Overlap n)) (nonempty : T.Nonempty)
    (legal : ∀ o ∈ T, Subst.IsOverlap ell o) (closed : RealClosed sigma beta ell T) :
    n ≤ T.card := by
  obtain ⟨o, ho⟩ := nonempty
  have le := minpoly_natDegree_le_trap sigma beta beta_nonnegative ell lengths T ⟨o, ho⟩
    legal closed
  rwa [minpoly_eq_original_of_irreducible sigma irreducible beta ell lengths o.1,
    (Matrix.charpoly_monic _).natDegree_map, Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin] at le

end PisotSpec
