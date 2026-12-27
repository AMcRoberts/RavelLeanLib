import Foundations.Substitutions.Dynamics.TileStates

/-!
# Twin merging: trap freedom through a letter factor

A *letter factor* of `σ` onto `τ` is a relabelling `π` of letters with `π (σ c) = τ (π c)`
letter by letter. Overlaps are transported along `π`, children and real overlaps included, and a
trap of `σ` either maps to a trap of `τ` or contains a closed, coincidence-free set of
`π`-aligned states (offset `0`, `π`-equal letters) (`trap_factor`).

For a split singular Pisot substitution (`charpoly M = X * q`, `q(0) ≠ 0`, `p ≥ 2`) two letters
`a ≠ b` whose images agree letter by letter once `b` is renamed `a` merge into a substitution on
`p` letters with characteristic polynomial `q` (`charpoly_merged`). That substitution is
invertible Pisot, so trap free (`SplitSlow.no_real_trap_of_det_ne_zero`), and the merged states
are aligned twins, which carry no trap (`TileStates.trap_has_straddling_state`). Hence
`trapFree_of_twin_images`: no unit, irreducibility or split assumption.
-/

open Polynomial Matrix

namespace PisotSpec.TwinMerge

open Subst PisotSpec PisotSpec.SplitSlow

section Factor

variable {n m : ℕ}

/-- `π` is a letter factor of `σ` onto `τ`. -/
def IsLetterFactor (σ : Subst n) (τ : Subst m) (π : Fin n → Fin m) : Prop :=
  ∀ c, (σ.img c).map π = τ.img (π c)

/-- An overlap relabelled along `π`. -/
def ovMap (π : Fin n → Fin m) (o : Overlap n) : Overlap m := (π o.1, π o.2.1, o.2.2)

theorem pos_map {π : Fin n → Fin m} {ℓ : Fin n → ℝ} {ℓ' : Fin m → ℝ}
    (hℓ : ∀ c, ℓ' (π c) = ℓ c) (w : List (Fin n)) (i : ℕ) :
    pos ℓ' (w.map π) i = pos ℓ w i := by
  unfold pos
  rw [← List.map_take, List.map_map]
  congr 2
  funext c
  exact hℓ c

theorem iter_map {σ : Subst n} {τ : Subst m} {π : Fin n → Fin m} (hf : IsLetterFactor σ τ π)
    (k : ℕ) (c : Fin n) : (σ.iter k c).map π = τ.iter k (π c) := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    simp only [iter]
    rw [List.map_flatMap, ← ih, List.flatMap_map]
    congr 1
    funext x
    exact hf x

theorem isOverlap_map {π : Fin n → Fin m} {ℓ : Fin n → ℝ} {ℓ' : Fin m → ℝ}
    (hℓ : ∀ c, ℓ' (π c) = ℓ c) (o : Overlap n) :
    IsOverlap ℓ' (ovMap π o) ↔ IsOverlap ℓ o := by
  simp [IsOverlap, ovMap, hℓ]

theorem getElem_map_of_lt {π : Fin n → Fin m} {l : List (Fin n)} {l' : List (Fin m)}
    (e : l.map π = l') {j : ℕ} (h : j < l'.length) : ∃ h' : j < l.length, l'[j] = π l[j] := by
  subst e
  exact ⟨by simpa using h, by simp⟩

theorem getElem_map_of_lt' {π : Fin n → Fin m} {l : List (Fin n)} {l' : List (Fin m)}
    (e : l.map π = l') {j : ℕ} (h : j < l.length) : ∃ h' : j < l'.length, l'[j] = π l[j] := by
  subst e
  exact ⟨by simpa using h, by simp⟩

/-- Every child of a relabelled overlap is the relabelling of a child. -/
theorem child_lift {σ : Subst n} {τ : Subst m} {π : Fin n → Fin m} (hf : IsLetterFactor σ τ π)
    {β : ℝ} {ℓ : Fin n → ℝ} {ℓ' : Fin m → ℝ} (hℓ : ∀ c, ℓ' (π c) = ℓ c) {o : Overlap n}
    {c' : Overlap m} (h : τ.IsChild β ℓ' (ovMap π o) c') :
    ∃ c, σ.IsChild β ℓ o c ∧ ovMap π c = c' := by
  obtain ⟨j, k, hj, hk, rfl, hov⟩ := h
  obtain ⟨hj', ej⟩ := getElem_map_of_lt (hf o.1) hj
  obtain ⟨hk', ek⟩ := getElem_map_of_lt (hf o.2.1) hk
  have e : ovMap π ((σ.img o.1)[j], (σ.img o.2.1)[k],
      β * o.2.2 + pos ℓ (σ.img o.2.1) k - pos ℓ (σ.img o.1) j) =
      ((τ.img (ovMap π o).1)[j], (τ.img (ovMap π o).2.1)[k],
        β * (ovMap π o).2.2 + pos ℓ' (τ.img (ovMap π o).2.1) k -
          pos ℓ' (τ.img (ovMap π o).1) j) := by
    refine Prod.ext ej.symm (Prod.ext ek.symm ?_)
    show _ = β * o.2.2 + pos ℓ' (τ.img (π o.2.1)) k - pos ℓ' (τ.img (π o.1)) j
    rw [← hf o.1, ← hf o.2.1, pos_map hℓ, pos_map hℓ]
    rfl
  refine ⟨_, ⟨j, k, hj', hk', rfl, ?_⟩, e⟩
  rw [← isOverlap_map hℓ, e]
  exact hov

/-- Real overlaps relabel to real overlaps. -/
theorem real_map {σ : Subst n} {τ : Subst m} {π : Fin n → Fin m} (hf : IsLetterFactor σ τ π)
    {β : ℝ} {ℓ : Fin n → ℝ} {ℓ' : Fin m → ℝ} (hℓ : ∀ c, ℓ' (π c) = ℓ c) {o : Overlap n}
    (h : σ.RealOverlap β ℓ o) : τ.RealOverlap β ℓ' (ovMap π o) := by
  obtain ⟨k, a, i, j, r₁, r₂, hi, hj, h₁, h₂, e₁, e₂, e₃, e₄, hov⟩ := h
  have hw := iter_map hf k a
  obtain ⟨hi', ei⟩ := getElem_map_of_lt' hw hi
  obtain ⟨hj', ej⟩ := getElem_map_of_lt' hw hj
  obtain ⟨h₁', er₁⟩ := getElem_map_of_lt' hw h₁
  obtain ⟨h₂', er₂⟩ := getElem_map_of_lt' hw h₂
  refine ⟨k, π a, i, j, r₁, r₂, hi', hj', h₁', h₂', ?_, ?_, ?_, ?_, ?_⟩
  · rw [er₁, er₂, e₁]
  · simp only [ovMap]; rw [ei, e₂]
  · simp only [ovMap]; rw [ej, e₃]
  · simp only [ovMap]
    rw [← hw, pos_map hℓ, pos_map hℓ, pos_map hℓ, pos_map hℓ]
    exact e₄
  · exact (isOverlap_map hℓ o).mpr hov

theorem pos_le_succ {ℓ : Fin n → ℝ} (hpos : ∀ c, 0 < ℓ c) (w : List (Fin n)) (k : ℕ) :
    pos ℓ w k ≤ pos ℓ w (k + 1) := by
  unfold pos
  rw [List.take_add_one, List.map_append, List.sum_append]
  have : 0 ≤ ((w[k]?.toList).map ℓ).sum := by
    cases w[k]? with
    | none => simp
    | some x => simpa using (hpos x).le
  linarith

theorem pos_mono {ℓ : Fin n → ℝ} (hpos : ∀ c, 0 < ℓ c) (w : List (Fin n)) {i j : ℕ}
    (h : i ≤ j) : pos ℓ w i ≤ pos ℓ w j :=
  monotone_nat_of_le_succ (fun k => pos_le_succ hpos w k) h

theorem pos_succ (ℓ : Fin n → ℝ) (w : List (Fin n)) {i : ℕ} (h : i < w.length) :
    pos ℓ w (i + 1) = pos ℓ w i + ℓ w[i] := by
  unfold pos
  rw [List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem h]
  simp

/-- The children of a `π`-aligned state are `π`-aligned. -/
theorem aligned_child {σ : Subst n} {τ : Subst m} {π : Fin n → Fin m} (hf : IsLetterFactor σ τ π)
    {β : ℝ} {ℓ : Fin n → ℝ} {ℓ' : Fin m → ℝ} (hℓ : ∀ c, ℓ' (π c) = ℓ c) (hpos : ∀ c, 0 < ℓ c)
    {o : Overlap n} (hπ : π o.1 = π o.2.1) (h0 : o.2.2 = 0) {c : Overlap n}
    (hc : σ.IsChild β ℓ o c) : π c.1 = π c.2.1 ∧ c.2.2 = 0 := by
  obtain ⟨j, k, hj, hk, rfl, hov⟩ := hc
  have euv : (σ.img o.1).map π = (σ.img o.2.1).map π := by rw [hf, hf, hπ]
  have hlen : (σ.img o.1).length = (σ.img o.2.1).length := by
    simpa using congrArg List.length euv
  have hpu : ∀ i, pos ℓ (σ.img o.1) i = pos ℓ (σ.img o.2.1) i := fun i => by
    rw [← pos_map hℓ (σ.img o.1) i, ← pos_map hℓ (σ.img o.2.1) i, euv]
  have hlu : ∀ i (hi : i < (σ.img o.1).length),
      π (σ.img o.1)[i] = π ((σ.img o.2.1)[i]'(hlen ▸ hi)) := fun i hi => by
    have := List.getElem_of_eq euv (by simpa using hi)
    simpa using this
  have hℓu : ∀ i (hi : i < (σ.img o.1).length),
      ℓ (σ.img o.1)[i] = ℓ ((σ.img o.2.1)[i]'(hlen ▸ hi)) := fun i hi => by
    rw [← hℓ, hlu i hi, hℓ]
  obtain ⟨hov1, hov2⟩ := hov
  simp only [h0, mul_zero, zero_add] at hov1 hov2 ⊢
  rcases lt_trichotomy j k with hjk | rfl | hjk
  · exfalso
    have m1 := pos_mono hpos (σ.img o.2.1) (Nat.succ_le_of_lt hjk)
    rw [pos_succ ℓ _ (hlen ▸ hj), ← hpu, ← hℓu j hj] at m1
    linarith
  · exact ⟨hlu j hj, by rw [hpu]; ring⟩
  · exfalso
    have m1 := pos_mono hpos (σ.img o.1) (Nat.succ_le_of_lt hjk)
    rw [pos_succ ℓ _ (hlen ▸ hk), hpu, hℓu k (hlen ▸ hk)] at m1
    linarith

/-- **Trap transport along a letter factor.** A trap of `σ` through a real overlap either maps to
a trap of `τ` through a real overlap, or contains a nonempty closed coincidence-free set of
`π`-aligned states. -/
theorem trap_factor {σ : Subst n} {τ : Subst m} {π : Fin n → Fin m} (hf : IsLetterFactor σ τ π)
    {β : ℝ} {ℓ : Fin n → ℝ} {ℓ' : Fin m → ℝ} (hℓ : ∀ c, ℓ' (π c) = ℓ c) (hpos : ∀ c, 0 < ℓ c)
    {T : Finset (Overlap n)} (trap : σ.IsTrapSet β ℓ T) {o : Overlap n} (ho : o ∈ T)
    (real : σ.RealOverlap β ℓ o) :
    (∃ T' : Finset (Overlap m), τ.IsTrapSet β ℓ' T' ∧ ∃ o' ∈ T', τ.RealOverlap β ℓ' o') ∨
      ∃ T' : Finset (Overlap n), T'.Nonempty ∧ σ.IsTrapSet β ℓ T' ∧
        ∀ o ∈ T', π o.1 = π o.2.1 ∧ o.2.2 = 0 := by
  classical
  by_cases hA : ∃ o ∈ T, π o.1 = π o.2.1 ∧ o.2.2 = 0
  · right
    obtain ⟨o₀, ho₀, h₀⟩ := hA
    refine ⟨T.filter (fun o => π o.1 = π o.2.1 ∧ o.2.2 = 0),
      ⟨o₀, Finset.mem_filter.mpr ⟨ho₀, h₀⟩⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro o h
      exact trap.overlap o (Finset.mem_filter.mp h).1
    · intro o h
      exact trap.noncoin o (Finset.mem_filter.mp h).1
    · intro o h c hc
      obtain ⟨hT, h1, h2⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨trap.closed o hT c hc, aligned_child hf hℓ hpos h1 h2 hc⟩
    · intro o h
      exact (Finset.mem_filter.mp h).2
  · left
    refine ⟨T.image (ovMap π), ⟨?_, ?_, ?_⟩, ovMap π o, Finset.mem_image_of_mem _ ho,
      real_map hf hℓ real⟩
    · intro o' h
      obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp h
      exact (isOverlap_map hℓ o).mpr (trap.overlap o ho)
    · intro o' h
      obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp h
      rintro ⟨h1, h2⟩
      exact hA ⟨o, ho, h1, h2⟩
    · intro o' h c' hc'
      obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨c, hc, rfl⟩ := child_lift hf hℓ hc'
      exact Finset.mem_image_of_mem _ (trap.closed o ho c hc)

end Factor

section Twin

variable {p : ℕ}

/-- Rename `b` to `a`. -/
def twinMap (a b : Fin (p + 1)) (x : Fin (p + 1)) : Fin (p + 1) := if x = b then a else x

/-- The letters other than `b`, enumerated. -/
noncomputable def offB (b : Fin (p + 1)) : {x : Fin (p + 1) // x ≠ b} ≃ Fin p :=
  Fintype.equivFinOfCardEq (by simp)

/-- Merging `b` into `a`. -/
noncomputable def mergeMap {a b : Fin (p + 1)} (hab : a ≠ b) (x : Fin (p + 1)) : Fin p :=
  if h : x = b then offB b ⟨a, hab⟩ else offB b ⟨x, h⟩

/-- The section of `mergeMap` that avoids `b`. -/
noncomputable def sect (b : Fin (p + 1)) (A : Fin p) : Fin (p + 1) := ((offB b).symm A).1

theorem sect_ne (b : Fin (p + 1)) (A : Fin p) : sect b A ≠ b := ((offB b).symm A).2

theorem merge_sect {a b : Fin (p + 1)} (hab : a ≠ b) (A : Fin p) :
    mergeMap hab (sect b A) = A := by
  unfold mergeMap
  rw [dif_neg (sect_ne b A)]
  simp [sect]

theorem sect_merge {a b : Fin (p + 1)} (hab : a ≠ b) (x : Fin (p + 1)) :
    sect b (mergeMap hab x) = twinMap a b x := by
  unfold mergeMap twinMap
  split_ifs <;> simp [sect]

theorem merge_twinMap {a b : Fin (p + 1)} (hab : a ≠ b) (x : Fin (p + 1)) :
    mergeMap hab (twinMap a b x) = mergeMap hab x := by
  unfold twinMap
  split_ifs with h
  · rw [h]
    unfold mergeMap
    rw [dif_neg hab, dif_pos rfl]
  · rfl

/-- The substitution on `p` letters obtained by merging `b` into `a`. -/
noncomputable def merged (σ : Subst (p + 1)) {a b : Fin (p + 1)} (hab : a ≠ b) : Subst p :=
  ⟨fun A => (σ.img (sect b A)).map (mergeMap hab)⟩

theorem merged_factor {σ : Subst (p + 1)} {a b : Fin (p + 1)} (hab : a ≠ b)
    (twin : (σ.img a).map (twinMap a b) = (σ.img b).map (twinMap a b)) :
    IsLetterFactor σ (merged σ hab) (mergeMap hab) := by
  intro c
  show (σ.img c).map (mergeMap hab) = (σ.img (sect b (mergeMap hab c))).map (mergeMap hab)
  rw [sect_merge]
  have hc : mergeMap hab ∘ twinMap a b = mergeMap hab := funext (merge_twinMap hab)
  by_cases h : c = b
  · rw [h]
    unfold twinMap
    rw [if_pos rfl]
    have := congrArg (List.map (mergeMap hab)) twin
    simp only [List.map_map, hc] at this
    exact this.symm
  · unfold twinMap
    rw [if_neg h]

end Twin

section Count

variable {n m : ℕ}

theorem count_map_eq_sum (π : Fin n → Fin m) (l : List (Fin n)) (A : Fin m) :
    ((l.map π).count A : ℤ) = ∑ x, (if π x = A then 1 else 0) * (l.count x : ℤ) := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.map_cons, List.count_cons, Nat.cast_add, ih, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · simp

/-- The pushforward of letter counts along `π`. -/
def pushMat (π : Fin n → Fin m) : Matrix (Fin m) (Fin n) ℤ := fun A x => if π x = A then 1 else 0

theorem pushMat_mul_mat {σ : Subst n} {τ : Subst m} {π : Fin n → Fin m}
    (hf : IsLetterFactor σ τ π) : pushMat π * σ.mat = τ.mat * pushMat π := by
  ext A c
  simp only [Matrix.mul_apply, pushMat, Subst.mat]
  rw [← count_map_eq_sum, hf c]
  simp [mul_ite]

end Count

section Main

variable {p : ℕ}

/-- The twin vector `e_a - e_b`. -/
def twinVec (a b : Fin (p + 1)) : Fin (p + 1) → ℤ := Pi.single a 1 - Pi.single b 1

theorem merge_a_eq_b {a b : Fin (p + 1)} (hab : a ≠ b) : mergeMap hab a = mergeMap hab b := by
  have := merge_twinMap hab b
  unfold twinMap at this
  rw [if_pos rfl] at this
  exact this

theorem merge_eq_iff {a b : Fin (p + 1)} (hab : a ≠ b) (x y : Fin (p + 1)) :
    mergeMap hab x = mergeMap hab y ↔ twinMap a b x = twinMap a b y := by
  constructor
  · intro h
    rw [← sect_merge hab, h, sect_merge]
  · intro h
    rw [← merge_twinMap hab x, h, merge_twinMap]

theorem pushMat_twinVec {a b : Fin (p + 1)} (hab : a ≠ b) :
    pushMat (mergeMap hab) *ᵥ twinVec a b = 0 := by
  funext A
  simp only [Matrix.mulVec, dotProduct, pushMat, twinVec, Pi.sub_apply, Pi.zero_apply, mul_sub]
  rw [Finset.sum_sub_distrib]
  simp [Pi.single_apply, merge_a_eq_b hab]

theorem eq_smul_twinVec_of_pushMat {a b : Fin (p + 1)} (hab : a ≠ b) {w : Fin (p + 1) → ℤ}
    (hw : pushMat (mergeMap hab) *ᵥ w = 0) : w = w a • twinVec a b := by
  funext x
  have h := congrFun hw (mergeMap hab x)
  simp only [Matrix.mulVec, dotProduct, pushMat, Pi.zero_apply, ite_mul, one_mul, zero_mul] at h
  simp only [Pi.smul_apply, twinVec, Pi.sub_apply, smul_eq_mul]
  by_cases hxa : x = a
  · subst hxa
    simp [hab]
  by_cases hxb : x = b
  · subst hxb
    rw [Fintype.sum_eq_add a x hab] at h
    · rw [if_pos (merge_a_eq_b hab), if_pos rfl] at h
      simp [hab]
      linarith
    · intro y ⟨hya, hyb⟩
      rw [if_neg]
      rw [merge_eq_iff]
      unfold twinMap
      rw [if_neg hyb, if_pos rfl]
      exact hya
  · rw [Finset.sum_eq_single x] at h
    · rw [if_pos rfl] at h
      simp [hxa, hxb, h]
    · intro y _ hyx
      rw [if_neg]
      rw [merge_eq_iff]
      unfold twinMap
      rw [if_neg hxb]
      split_ifs with hyb
      · exact fun h => hxa h.symm
      · exact hyx
    · simp

/-- **The twin vector is a ghost.** Images that agree letter by letter after renaming `b` to `a`
make `e_a - e_b` an eigenvector with an integer eigenvalue, which must be `0` since `q` is
irreducible of degree `p ≥ 2`. -/
theorem mat_twinVec_eq_zero (hp2 : 2 ≤ p) {σ : Subst (p + 1)} {β : ℝ}
    (pisot : IsPisotPoly σ.mat.charpoly β) {q : ℤ[X]} (hpq : σ.mat.charpoly = X * q)
    (hq0 : q.coeff 0 ≠ 0) {a b : Fin (p + 1)} (hab : a ≠ b)
    (twin : (σ.img a).map (twinMap a b) = (σ.img b).map (twinMap a b)) :
    σ.mat *ᵥ twinVec a b = 0 := by
  have hf := merged_factor hab twin
  have hker : pushMat (mergeMap hab) *ᵥ (σ.mat *ᵥ twinVec a b) = 0 := by
    rw [Matrix.mulVec_mulVec, pushMat_mul_mat hf, ← Matrix.mulVec_mulVec, pushMat_twinVec hab,
      Matrix.mulVec_zero]
  have heig := eq_smul_twinVec_of_pushMat hab hker
  set k := (σ.mat *ᵥ twinVec a b) a with hk_def
  by_cases hk : k = 0
  · rw [heig, hk, zero_smul]
  exfalso
  have hv0 : twinVec a b ≠ 0 := fun h => by
    have := congrFun h a
    simp [twinVec, hab] at this
  have hdet : (Matrix.scalar (Fin (p + 1)) k - σ.mat).det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨twinVec a b, hv0, ?_⟩
    rw [Matrix.sub_mulVec, heig]
    funext x
    simp
  have hev : (X * q).eval k = 0 := by rw [← hpq, Matrix.eval_charpoly, hdet]
  rw [Polynomial.eval_mul, Polynomial.eval_X] at hev
  have hqk : q.eval k = 0 := (mul_eq_zero.mp hev).resolve_left hk
  obtain ⟨-, hqd, hqi, -⟩ := PisotSpec.WedgeRigidity.pisot_q_data pisot hpq hq0
  have hroot : (q.map (Int.castRingHom ℚ)).IsRoot (k : ℚ) := by
    show (q.map (Int.castRingHom ℚ)).eval ((Int.castRingHom ℚ) k) = 0
    rw [Polynomial.eval_map, Polynomial.eval₂_hom, hqk, map_zero]
  have hdeg := Polynomial.degree_eq_one_of_irreducible_of_root hqi hroot
  have hdeg' : (q.map (Int.castRingHom ℚ)).natDegree = p := by
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _), hqd]
  rw [Polynomial.degree_eq_natDegree (Polynomial.ne_zero_of_degree_gt (n := 0)
    (by rw [hdeg]; norm_num)), hdeg'] at hdeg
  have : p = 1 := by exact_mod_cast hdeg
  omega

end Main

section Charpoly

variable {p : ℕ}

/-- **Characteristic polynomial of the merge**: `charpoly M = charpoly (merged) * X`, by the
unimodular change of basis `[S | e_a - e_b]`, which makes `M` block lower triangular. -/
theorem charpoly_merged {σ : Subst (p + 1)} {a b : Fin (p + 1)} (hab : a ≠ b)
    (twin : (σ.img a).map (twinMap a b) = (σ.img b).map (twinMap a b))
    (hMv : σ.mat *ᵥ twinVec a b = 0) :
    σ.mat.charpoly = (merged σ hab).mat.charpoly * X := by
  classical
  have hf := merged_factor hab twin
  set M := σ.mat
  set N := (merged σ hab).mat
  set R := pushMat (mergeMap hab)
  let S : Matrix (Fin (p + 1)) (Fin p) ℤ := Matrix.of fun x A => if x = sect b A then 1 else 0
  let vc : Matrix (Fin (p + 1)) Unit ℤ := Matrix.of fun x _ => twinVec a b x
  let ψr : Matrix Unit (Fin (p + 1)) ℤ := Matrix.of fun _ x => if x = b then -1 else 0
  have hRS : R * S = 1 := by
    ext A' A
    simp only [R, S, pushMat, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp [merge_sect, eq_comm]
  have hRv : R * vc = 0 := by
    ext A u
    have := congrFun (pushMat_twinVec hab) A
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, R, vc, Matrix.of_apply] using this
  have hψS : ψr * S = 0 := by
    ext u A
    simp [ψr, S, Matrix.mul_apply, Matrix.of_apply, eq_comm]
    exact fun h => sect_ne b A h.symm
  have hψv : ψr * vc = 1 := by
    ext u u'
    simp [ψr, vc, Matrix.mul_apply, Matrix.of_apply, twinVec, Pi.single_apply]
    exact fun h => hab h.symm
  have hMvc : M * vc = 0 := by
    ext x u
    have := congrFun hMv x
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, vc, Matrix.of_apply] using this
  have hRM : R * M = N * R := pushMat_mul_mat hf
  let Tm : Matrix (Fin (p + 1)) (Fin p ⊕ Unit) ℤ := Matrix.fromCols S vc
  let Ti : Matrix (Fin p ⊕ Unit) (Fin (p + 1)) ℤ := Matrix.fromRows R ψr
  have hTT : Ti * Tm = 1 := by
    simp only [Ti, Tm, Matrix.fromRows_mul_fromCols, hRS, hRv, hψS, hψv, Matrix.fromBlocks_one]
  have hblock : Ti * M * Tm = Matrix.fromBlocks N 0 (ψr * (M * S)) 0 := by
    simp only [Ti, Tm]
    rw [Matrix.mul_assoc, Matrix.mul_fromCols, Matrix.fromRows_mul_fromCols, hMvc,
      Matrix.mul_zero, Matrix.mul_zero, ← Matrix.mul_assoc R M S, hRM, Matrix.mul_assoc, hRS,
      Matrix.mul_one]
  let E : Fin p ⊕ Unit ≃ Fin (p + 1) := Fintype.equivOfCardEq (by simp)
  let Ai : Matrix (Fin (p + 1)) (Fin (p + 1)) ℤ := Ti.submatrix E.symm id
  let Bt : Matrix (Fin (p + 1)) (Fin (p + 1)) ℤ := Tm.submatrix id E.symm
  have hAB : Ai * Bt = 1 := by
    have : (Ti * Tm).submatrix E.symm E.symm = Ai * Bt :=
      Matrix.submatrix_mul Ti Tm E.symm id E.symm Function.bijective_id
    rw [← this, hTT, Matrix.submatrix_one_equiv]
  have hBA : Bt * Ai = 1 := mul_eq_one_comm.mp hAB
  have hre : Matrix.reindex E E (Ti * M * Tm) = Ai * (M * Bt) := by
    rw [Matrix.reindex_apply, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_id_id,
      Matrix.mul_assoc]
  calc M.charpoly = (M * (Bt * Ai)).charpoly := by rw [hBA, Matrix.mul_one]
    _ = (Ai * (M * Bt)).charpoly := by rw [← Matrix.mul_assoc, Matrix.charpoly_mul_comm]
    _ = (Ti * M * Tm).charpoly := by rw [← hre, Matrix.charpoly_reindex]
    _ = N.charpoly * X := by
      rw [hblock, Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_zero]
      simp

/-- The Pisot data of `X * q` restrict to `q`. -/
theorem isPisotPoly_of_X_mul {q : ℤ[X]} {β : ℝ} (h : IsPisotPoly (X * q) β) :
    IsPisotPoly q β := by
  obtain ⟨hmon, hβ, hmult, hroots⟩ := h
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hmon
  have hmap : (X * q).map (Int.castRingHom ℂ) = X * q.map (Int.castRingHom ℂ) := by
    simp [Polynomial.map_mul]
  have hne : X * q.map (Int.castRingHom ℂ) ≠ 0 :=
    mul_ne_zero X_ne_zero ((Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hq0)
  refine ⟨Polynomial.Monic.of_mul_monic_left Polynomial.monic_X hmon, hβ, ?_, ?_⟩
  · rw [hmap, Polynomial.rootMultiplicity_mul hne] at hmult
    have h0 : Polynomial.rootMultiplicity (β : ℂ) (X : ℂ[X]) = 0 := by
      rw [show (X : ℂ[X]) = X - C 0 by simp, Polynomial.rootMultiplicity_X_sub_C]
      have : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      simp [this]
    omega
  · intro z hz hzβ
    apply hroots z _ hzβ
    rw [hmap, Polynomial.roots_mul hne]
    exact Multiset.mem_add.mpr (Or.inr hz)

/-- **Trap freedom from twin images.** For a Pisot substitution on `p + 1 ≥ 3` letters with
`charpoly M = X * q`, `q(0) ≠ 0`, two letters `a ≠ b` whose images agree letter by letter once `b`
is renamed `a` force trap freedom: the merge onto `p` letters is invertible Pisot with
characteristic polynomial `q`, hence trap free, and what the merge forgets are aligned twin
states, which carry no trap. No unit, irreducibility or split assumption. -/
theorem trapFree_of_twin_images (hp2 : 2 ≤ p) {sigma : Subst (p + 1)} {beta : ℝ}
    {ell : Fin (p + 1) → ℝ} (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) {q : ℤ[X]} (hpq : sigma.mat.charpoly = X * q)
    (hq0 : q.coeff 0 ≠ 0) {a b : Fin (p + 1)} (hab : a ≠ b)
    (twin : (sigma.img a).map (twinMap a b) = (sigma.img b).map (twinMap a b)) :
    TrapFree sigma beta ell := by
  intro T trap o ho real
  have hf := merged_factor hab twin
  have hMv := mat_twinVec_eq_zero hp2 pisot hpq hq0 hab twin
  have hlab : ell a = ell b := by
    have hcol : ∀ y, (sigma.mat y a : ℝ) = sigma.mat y b := fun y => by
      have := congrFun hMv y
      simp only [Matrix.mulVec, dotProduct, twinVec, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true] at this
      exact_mod_cast sub_eq_zero.mp this
    have : ell a * beta = ell b * beta := by
      rw [lengths.2 a, lengths.2 b]
      simp [hcol]
    exact mul_right_cancel₀ (zero_lt_one.trans pisot.2.1).ne' this
  set ℓ' : Fin p → ℝ := fun A => ell (sect b A) with hℓ'
  have hℓ : ∀ c, ℓ' (mergeMap hab c) = ell c := fun c => by
    simp only [ℓ', sect_merge]
    unfold twinMap
    split_ifs with h
    · rw [h, hlab]
    · rfl
  have hq : (merged sigma hab).mat.charpoly = q := by
    have h := charpoly_merged hab twin hMv
    rw [hpq, mul_comm _ X] at h
    exact (mul_left_cancel₀ X_ne_zero h).symm
  have pisotτ : IsPisotPoly (merged sigma hab).mat.charpoly beta := by
    rw [hq]
    exact isPisotPoly_of_X_mul (hpq ▸ pisot)
  have detτ : (merged sigma hab).mat.det ≠ 0 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, hq]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hq0
  have lenτ : (merged sigma hab).LengthVec beta ℓ' := by
    refine ⟨fun A => lengths.1 _, fun B => ?_⟩
    have h1 := TileStates.sum_map_eq_sum_count ℓ' ((merged sigma hab).img B)
    have h2 : (((merged sigma hab).img B).map ℓ').sum = beta * ℓ' B := by
      show (((sigma.img (sect b B)).map (mergeMap hab)).map ℓ').sum = beta * ell (sect b B)
      rw [List.map_map, show ℓ' ∘ mergeMap hab = ell from funext hℓ]
      exact TileStates.len_img lengths (sect b B)
    rw [mul_comm, ← h2, h1]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp [Subst.mat]
  rcases trap_factor hf hℓ lengths.1 trap ho real with
    ⟨T', trap', o', ho', real'⟩ | ⟨T', hne, trap', hal⟩
  · exact no_real_trap_of_det_ne_zero pisotτ lenτ detτ T' trap' o' ho' real'
  · obtain ⟨o₁, h₁, hs⟩ := TileStates.trap_has_straddling_state hp2 pisot lengths hpq hq0 T' hne
      (fun o h => ⟨trap'.overlap o h, trap'.noncoin o h⟩) trap'.closed
    obtain ⟨hπ, h0⟩ := hal o₁ h₁
    rcases hs with hs | hs
    · exact hs h0
    · exact hs (by rw [← hℓ o₁.1, ← hℓ o₁.2.1, hπ])

end Charpoly

end PisotSpec.TwinMerge
