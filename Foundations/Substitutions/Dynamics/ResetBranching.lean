import Foundations.Substitutions.Dynamics.BoundaryLocalization

/-! Ordered resets of finitely many placed letters.

A placed letter is a letter with an integer displacement. Its refinement is
the literal image word, with the displacement inflated by the incidence matrix.
The current tiles of a pairwise free family are followed from one reset to the
next. If the reset state always fixed the next letters, one exact displacement
would repeat arbitrarily often, which the contracted coordinates forbid. So two
equal states have different continuations inside the same refined family. The
new letter is then placed as one more tile. No words are concatenated. -/

namespace PisotSpec.ResetBranching

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance RareJointZero

variable {n : ℕ}

abbrev Tile (n : ℕ) := Fin n × (Fin n → ℤ)

/-- A tile of the literal depth `m` image of a placed letter. -/
def Below (sigma : Subst n) (m : ℕ) (P Q : Tile n) : Prop :=
  ∃ (i : ℕ) (h : i < (sigma.iter m P.1).length),
    Q = ((sigma.iter m P.1)[i], (sigma.mat^m) *ᵥ P.2 + cut (sigma.iter m P.1) i)

def shift (v : Fin n → ℤ) (Q : Tile n) : Tile n := (Q.1, Q.2+v)

/-- Left and right end. -/
noncomputable def lft (ell : Fin n → ℝ) (Q : Tile n) : ℝ := observedLength ell Q.2
noncomputable def rgt (ell : Fin n → ℝ) (Q : Tile n) : ℝ := observedLength ell Q.2 + ell Q.1

theorem length_pow {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (k : ℕ) (E : Fin n → ℤ) :
    observedLength ell ((sigma.mat^k) *ᵥ E) = beta^k * observedLength ell E := by
  have one (D : Fin n → ℤ) : observedLength ell (sigma.mat *ᵥ D) = beta * observedLength ell D := by
    simp only [observedLength, Matrix.mulVec, dotProduct]
    push_cast
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := lengths.2 b
    calc
      _ = (∑ a, ell a * (sigma.mat a b : ℝ)) * D b := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
      _ = _ := by rw [← this]; ring
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, one, ih, pow_succ']; ring

theorem length_single (ell : Fin n → ℝ) (a : Fin n) :
    observedLength ell (Pi.single a 1) = ell a := by
  classical
  unfold observedLength
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ h; simp [h]
  · simp

theorem below_refl (sigma : Subst n) (P : Tile n) : Below sigma 0 P P :=
  ⟨0, by simp [Subst.iter], by simp [Subst.iter, cut, ab_nil]⟩

theorem below_trans {sigma : Subst n} {m k : ℕ} {P Q A : Tile n}
    (h₁ : Below sigma m P Q) (h₂ : Below sigma k Q A) : Below sigma (m+k) P A := by
  obtain ⟨i,hi,rfl⟩ := h₁
  obtain ⟨j,hj,rfl⟩ := h₂
  obtain ⟨V,hV⟩ : ∃ V, sigma.iter m P.1 = V := ⟨_,rfl⟩
  simp only [hV] at hi hj ⊢
  have whole : sigma.iter (m+k) P.1 = V.flatMap (sigma.iter k) := by rw [sigma.iter_add, hV]
  have t := takeAt sigma k V i hi j hj.le
  have t' := takeAt sigma k V i hi (j+1) hj
  have top : st sigma k V (i+1) ≤ (V.flatMap (sigma.iter k)).length := by
    rw [← st_whole]; exact st_mono sigma k V hi
  rw [st_step sigma k V i hi] at top
  have bound : st sigma k V i + j < (V.flatMap (sigma.iter k)).length := by omega
  refine ⟨st sigma k V i + j, by rw [whole]; exact bound, ?_⟩
  simp only [whole]
  have letter : (V.flatMap (sigma.iter k))[st sigma k V i + j] = (sigma.iter k V[i])[j] := by
    rw [← add_assoc, List.take_succ_eq_append_getElem bound,
      List.take_succ_eq_append_getElem hj, t, List.append_assoc] at t'
    have := List.append_cancel_left (List.append_cancel_left t')
    simpa using this
  rw [letter]
  congr 1
  have c : cut (V.flatMap (sigma.iter k)) (st sigma k V i + j) =
      (sigma.mat^k) *ᵥ cut V i + cut (sigma.iter k V[i]) j := by
    unfold cut
    rw [t, ab_append, ab_flatMap_iter]
  rw [c, pow_add, (Commute.pow_pow_self sigma.mat m k).eq, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_add]
  abel

theorem below_shift {sigma : Subst n} {m : ℕ} {P Q : Tile n} (v : Fin n → ℤ)
    (h : Below sigma m P Q) : Below sigma m (shift v P) (shift ((sigma.mat^m) *ᵥ v) Q) := by
  obtain ⟨i,hi,rfl⟩ := h
  refine ⟨i,hi,?_⟩
  simp only [shift, Matrix.mulVec_add]
  congr 1
  abel

section Geometry

variable {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

theorem lft_shift (v : Fin n → ℤ) (Q : Tile n) :
    lft ell (shift v Q) = lft ell Q + observedLength ell v := by
  simp only [lft, shift, length_add]

theorem rgt_shift (v : Fin n → ℤ) (Q : Tile n) :
    rgt ell (shift v Q) = rgt ell Q + observedLength ell v := by
  simp only [rgt, shift, length_add]; ring

theorem lft_index (lengths : sigma.LengthVec beta ell) (m : ℕ) (P : Tile n) (i : ℕ) (x : Fin n) :
    lft ell (x, (sigma.mat^m) *ᵥ P.2 + cut (sigma.iter m P.1) i) =
      beta^m * lft ell P + pos ell (sigma.iter m P.1) i := by
  simp only [lft, length_add, length_pow lengths, pos_cut]

theorem below_unique (lengths : sigma.LengthVec beta ell) {m : ℕ} {P A B : Tile n} {t : ℝ}
    (hA : Below sigma m P A) (hB : Below sigma m P B) (a₁ : lft ell A ≤ t) (a₂ : t < rgt ell A)
    (b₁ : lft ell B ≤ t) (b₂ : t < rgt ell B) : A = B := by
  obtain ⟨i,hi,rfl⟩ := hA
  obtain ⟨j,hj,rfl⟩ := hB
  have r (i : ℕ) (hi : i < (sigma.iter m P.1).length) :
      rgt ell ((sigma.iter m P.1)[i], (sigma.mat^m) *ᵥ P.2 + cut (sigma.iter m P.1) i) =
        beta^m * lft ell P + pos ell (sigma.iter m P.1) (i+1) := by
    rw [pos_succ ell _ i hi]
    have := lft_index lengths m P i (sigma.iter m P.1)[i]
    simp only [lft, rgt] at this ⊢
    rw [this]; ring
  rw [lft_index lengths] at a₁ b₁
  rw [r i hi] at a₂
  rw [r j hj] at b₂
  have e : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · have := pos_mono ell lengths.1 (sigma.iter m P.1) (Nat.succ_le_of_lt h)
      rw [Nat.succ_eq_add_one] at this
      linarith
    · exact h
    · have := pos_mono ell lengths.1 (sigma.iter m P.1) (Nat.succ_le_of_lt h)
      rw [Nat.succ_eq_add_one] at this
      linarith
  subst e
  rfl

theorem below_exists (lengths : sigma.LengthVec beta ell) {m : ℕ} {P : Tile n} {t : ℝ}
    (h₁ : beta^m * lft ell P ≤ t) (h₂ : t < beta^m * rgt ell P) :
    ∃ Q, Below sigma m P Q ∧ lft ell Q ≤ t ∧ t < rgt ell Q := by
  classical
  let W := sigma.iter m P.1
  have whole : pos ell W W.length = beta^m * ell P.1 := by
    rw [pos_length]; exact sigma.len_iter lengths m P.1
  let i := Nat.findGreatest (fun i => beta^m * lft ell P + pos ell W i ≤ t) W.length
  have hi : beta^m * lft ell P + pos ell W i ≤ t :=
    Nat.findGreatest_spec (P := fun i => beta^m * lft ell P + pos ell W i ≤ t) (m := 0)
      (Nat.zero_le _) (by rw [pos_zero]; linarith)
  have il : i < W.length := by
    by_contra! ge
    have e : i = W.length := le_antisymm (Nat.findGreatest_le _) ge
    rw [e, whole] at hi
    simp only [rgt] at h₂
    simp only [lft] at hi
    exact (h₂.trans_le (by linear_combination hi)).false
  have next : t < beta^m * lft ell P + pos ell W (i+1) := by
    by_contra! ge
    exact Nat.findGreatest_is_greatest
      (P := fun i => beta^m * lft ell P + pos ell W i ≤ t) (Nat.lt_succ_self _) il ge
  refine ⟨_,⟨i,il,rfl⟩,?_,?_⟩
  · rw [lft_index lengths]; exact hi
  · rw [pos_succ ell W i il] at next
    have := lft_index lengths m P i (sigma.iter m P.1)[i]
    simp only [lft, rgt] at this next ⊢
    rw [this]
    linarith

/-- The next tile of the same image word. -/
theorem below_next (lengths : sigma.LengthVec beta ell) {m : ℕ} {P A : Tile n}
    (hA : Below sigma m P A) (inside : rgt ell A < beta^m * rgt ell P) :
    ∃ B, Below sigma m P B ∧ B.2 = A.2 + Pi.single A.1 1 := by
  obtain ⟨i,hi,rfl⟩ := hA
  have r : rgt ell ((sigma.iter m P.1)[i], (sigma.mat^m) *ᵥ P.2 + cut (sigma.iter m P.1) i) =
        beta^m * lft ell P + pos ell (sigma.iter m P.1) (i+1) := by
    rw [pos_succ ell _ i hi]
    have := lft_index lengths m P i (sigma.iter m P.1)[i]
    simp only [lft, rgt] at this ⊢
    rw [this]; ring
  rw [r] at inside
  have whole : pos ell (sigma.iter m P.1) (sigma.iter m P.1).length = beta^m * ell P.1 := by
    rw [pos_length]; exact sigma.len_iter lengths m P.1
  have next : i+1 < (sigma.iter m P.1).length := by
    by_contra! ge
    have e : i+1 = (sigma.iter m P.1).length := by omega
    rw [e, whole] at inside
    simp only [rgt, lft] at inside
    exact lt_irrefl (0:ℝ) (by linear_combination inside)
  refine ⟨_,⟨i+1,next,rfl⟩,?_⟩
  simp only
  rw [cut_succ _ i hi, add_assoc]

/-- Every tile lies inside its ancestor. -/
theorem below_inside (lengths : sigma.LengthVec beta ell) {m : ℕ} {P A : Tile n}
    (hA : Below sigma m P A) : beta^m * lft ell P ≤ lft ell A ∧ rgt ell A ≤ beta^m * rgt ell P := by
  obtain ⟨i,hi,rfl⟩ := hA
  have whole : pos ell (sigma.iter m P.1) (sigma.iter m P.1).length = beta^m * ell P.1 := by
    rw [pos_length]; exact sigma.len_iter lengths m P.1
  have a := lft_index lengths m P i (sigma.iter m P.1)[i]
  have b := pos_mono ell lengths.1 (sigma.iter m P.1) (Nat.succ_le_of_lt hi)
  rw [Nat.succ_eq_add_one, pos_succ ell _ i hi, whole] at b
  have c := pos_nonneg ell lengths.1 (sigma.iter m P.1) i
  constructor
  · rw [a]; linarith
  · simp only [lft, rgt] at a ⊢
    rw [a]; linarith

end Geometry

/-- The tile of the depth `m` image over the point `t`. -/
noncomputable def tileAt (sigma : Subst n) (ell : Fin n → ℝ) (m : ℕ) (t : ℝ) (P : Tile n) : Tile n :=
  open Classical in
  if h : ∃ Q, Below sigma m P Q ∧ lft ell Q ≤ t ∧ t < rgt ell Q then h.choose else P

/-- All current tiles at `t`. -/
noncomputable def cfg (sigma : Subst n) (ell : Fin n → ℝ) (S : Finset (Tile n)) (m : ℕ) (t : ℝ) :
    Finset (Tile n) :=
  open Classical in S.image (tileAt sigma ell m t)

/-- Placed letters over one interval, with no forbidden common start strictly
inside it at any depth. -/
structure Family (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ) (R : Fin n → Fin n → Prop)
    (lo hi : ℝ) (S : Finset (Tile n)) : Prop where
  room : lo < hi
  inside : ∀ P ∈ S, lft ell P ≤ lo ∧ hi ≤ rgt ell P
  free : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → ∀ m A B, Below sigma m P A → Below sigma m Q B →
    beta^m*lo < lft ell A → lft ell A < beta^m*hi → A.2 = B.2 → ¬ R A.1 B.1

section Sweep

variable {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ} {R : Fin n → Fin n → Prop}
  {lo hi : ℝ} {S : Finset (Tile n)}

theorem tileAt_spec (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (F : Family sigma beta ell R lo hi S) {m : ℕ} {t : ℝ}
    (h₁ : beta^m*lo ≤ t) (h₂ : t < beta^m*hi) {P : Tile n} (hP : P ∈ S) :
    Below sigma m P (tileAt sigma ell m t P) ∧ lft ell (tileAt sigma ell m t P) ≤ t ∧
      t < rgt ell (tileAt sigma ell m t P) := by
  obtain ⟨a,b⟩ := F.inside P hP
  have pb := pow_pos hb m
  have ex : ∃ Q, Below sigma m P Q ∧ lft ell Q ≤ t ∧ t < rgt ell Q :=
    below_exists lengths ((mul_le_mul_of_nonneg_left a pb.le).trans h₁)
      (h₂.trans_le (mul_le_mul_of_nonneg_left b pb.le))
  unfold tileAt
  rw [dif_pos ex]
  exact ex.choose_spec

theorem mem_cfg (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (F : Family sigma beta ell R lo hi S) {m : ℕ} {t : ℝ}
    (h₁ : beta^m*lo ≤ t) (h₂ : t < beta^m*hi) (Q : Tile n) :
    Q ∈ cfg sigma ell S m t ↔ ∃ P ∈ S, Below sigma m P Q ∧ lft ell Q ≤ t ∧ t < rgt ell Q := by
  classical
  unfold cfg
  rw [Finset.mem_image]
  constructor
  · rintro ⟨P,hP,rfl⟩
    exact ⟨P,hP,tileAt_spec lengths hb F h₁ h₂ hP⟩
  · rintro ⟨P,hP,b,x,y⟩
    obtain ⟨b',x',y'⟩ := tileAt_spec lengths hb F h₁ h₂ hP
    exact ⟨P,hP,below_unique lengths b' b x' y' x y⟩

/-- Deep images have tile starts in every subinterval of a placed letter. -/
theorem deep_start (lengths : sigma.LengthVec beta ell) (expands : 1 < beta) (P : Tile n)
    {u w : ℝ} (hu : lft ell P ≤ u) (huw : u < w) (hw : w ≤ rgt ell P) :
    ∃ m A, Below sigma m P A ∧ beta^m*u < lft ell A ∧ lft ell A < beta^m*w := by
  have hb := zero_lt_one.trans expands
  have cap (a : Fin n) : ell a ≤ ∑ a, ell a :=
    Finset.single_le_sum (fun b _ => (lengths.1 b).le) (Finset.mem_univ a)
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ((∑ a, ell a)/(w-u)) expands
  rw [div_lt_iff₀ (by linarith)] at hm
  have pb := pow_pos hb m
  obtain ⟨Q,q₁,q₂,q₃⟩ := below_exists (m := m) (t := beta^m*u) lengths
    (mul_le_mul_of_nonneg_left hu pb.le)
    (mul_lt_mul_of_pos_left (huw.trans_le hw) pb)
  have up : rgt ell Q < beta^m*w := by
    have := cap Q.1
    simp only [rgt, lft] at q₂ ⊢
    linear_combination q₂ + this + hm
  obtain ⟨A,a₁,a₂⟩ := below_next lengths q₁ (up.trans_le (mul_le_mul_of_nonneg_left hw pb.le))
  have e : lft ell A = rgt ell Q := by
    simp only [lft, rgt]; rw [a₂, length_add, length_single]
  exact ⟨m,A,a₁,by rw [e]; exact q₃,by rw [e]; exact up⟩

/-- Distinct members have distinct current tiles. -/
theorem tiles_distinct (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (refl : ∀ a, R a a) (F : Family sigma beta ell R lo hi S) {m : ℕ} {t : ℝ}
    (h₁ : beta^m*lo ≤ t) (h₂ : t < beta^m*hi) {P Q A : Tile n} (hP : P ∈ S) (hQ : Q ∈ S)
    (a : Below sigma m P A) (b : Below sigma m Q A) (x : lft ell A ≤ t) (y : t < rgt ell A) : P = Q := by
  by_contra ne
  have hb := zero_lt_one.trans expands
  obtain ⟨k,C,c₁,c₂,c₃⟩ := deep_start (u := t) (w := min (rgt ell A) (beta^m*hi)) lengths expands A x
    (lt_min y h₂) (min_le_left _ _)
  have pk := pow_pos hb k
  refine F.free P hP Q hQ ne (m+k) C C (below_trans a c₁) (below_trans b c₁) ?_ ?_ rfl (refl _)
  · rw [pow_add]
    have := mul_le_mul_of_nonneg_left h₁ pk.le
    linear_combination this + c₂
  · rw [pow_add]
    have := mul_le_mul_of_nonneg_left (min_le_right (rgt ell A) (beta^m*hi)) pk.le
    linear_combination c₃ + this

/-- **Positional freeness.** In a family with no letter constraint, tiles of two different
members never start at the same point of the window. Their vectors differ by a length-zero
ghost, which `Mⁿ` kills (`ghosts_die`), so their first depth-`n` descendants coincide. -/
theorem Family.free_lft (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (F : Family sigma beta ell (fun _ _ => True) lo hi S)
    {P Q : Tile n} (hP : P ∈ S) (hQ : Q ∈ S) (ne : P ≠ Q) {m : ℕ} {A B : Tile n}
    (a : Below sigma m P A) (b : Below sigma m Q B) (x : beta^m*lo < lft ell A)
    (y : lft ell A < beta^m*hi) (e : lft ell A = lft ell B) : False := by
  have hb := zero_lt_one.trans pisot.2.1
  have ne0 (C : Tile n) : 0 < (sigma.iter n C.1).length := by
    by_contra! h
    have l := sigma.len_iter lengths n C.1
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp h)] at l
    simp only [len, List.map_nil, List.sum_nil] at l
    linarith [mul_pos (pow_pos hb n) (lengths.1 C.1)]
  have first (C : Tile n) :
      Below sigma n C ((sigma.iter n C.1)[0]'(ne0 C), (sigma.mat^n) *ᵥ C.2) :=
    ⟨0, ne0 C, by simp [cut, ab_nil]⟩
  have ghost : (sigma.mat^n) *ᵥ A.2 = (sigma.mat^n) *ᵥ B.2 := by
    have g := ghosts_die pisot lengths (A.2 - B.2) (by simp only [lft] at e; rw [length_sub, e, sub_self])
    rwa [Matrix.mulVec_sub, sub_eq_zero] at g
  have pn := pow_pos hb n
  have l : lft ell ((sigma.iter n A.1)[0]'(ne0 A), (sigma.mat^n) *ᵥ A.2) = beta^n * lft ell A := by
    simp only [lft]; exact length_pow lengths n A.2
  refine F.free P hP Q hQ ne (m+n) _ _ (below_trans a (first A)) (below_trans b (first B)) ?_ ?_ ghost trivial
  · rw [l, pow_add, mul_comm (beta^m), mul_assoc]; exact mul_lt_mul_of_pos_left x pn
  · rw [l, pow_add, mul_comm (beta^m), mul_assoc]; exact mul_lt_mul_of_pos_left y pn

theorem cfg_card (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (refl : ∀ a, R a a) (F : Family sigma beta ell R lo hi S) {m : ℕ} {t : ℝ}
    (h₁ : beta^m*lo ≤ t) (h₂ : t < beta^m*hi) : (cfg sigma ell S m t).card = S.card := by
  classical
  have hb := zero_lt_one.trans expands
  unfold cfg
  apply Finset.card_image_of_injOn
  intro P hP Q hQ e
  obtain ⟨p₁,p₂,p₃⟩ := tileAt_spec lengths hb F h₁ h₂ hP
  obtain ⟨q₁,_,_⟩ := tileAt_spec lengths hb F h₁ h₂ hQ
  rw [← e] at q₁
  exact tiles_distinct lengths expands refl F h₁ h₂ hP hQ p₁ q₁ p₂ p₃

/-- Pairs of current tiles stay free, at any later time they share. -/
theorem cfg_free (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (F : Family sigma beta ell R lo hi S) {m : ℕ} {t : ℝ}
    (h₁ : beta^m*lo ≤ t) (h₂ : t < beta^m*hi) {C D : Tile n} (hC : C ∈ cfg sigma ell S m t)
    (hD : D ∈ cfg sigma ell S m t) (ne : C ≠ D) (k : ℕ) (A B : Tile n)
    (a : Below sigma k C A) (b : Below sigma k D B) (x : beta^k*t < lft ell A)
    (y : lft ell A < beta^k*(beta^m*hi)) (e : A.2 = B.2) : ¬ R A.1 B.1 := by
  obtain ⟨P,hP,p₁,p₂,p₃⟩ := (mem_cfg lengths hb F h₁ h₂ C).mp hC
  obtain ⟨Q,hQ,q₁,q₂,q₃⟩ := (mem_cfg lengths hb F h₁ h₂ D).mp hD
  have pk := pow_pos hb k
  refine F.free P hP Q hQ ?_ (m+k) A B (below_trans p₁ a) (below_trans q₁ b) ?_ ?_ e
  · rintro rfl
    exact ne (below_unique lengths p₁ q₁ p₂ p₃ q₂ q₃)
  · rw [pow_add]
    have := mul_le_mul_of_nonneg_left h₁ pk.le
    linear_combination this + x
  · rw [pow_add]; linarith

theorem cfg_family (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (F : Family sigma beta ell R lo hi S) {m : ℕ} {t u w : ℝ}
    (h₁ : beta^m*lo ≤ t) (h₂ : t < beta^m*hi) (tu : t ≤ u) (uw : u < w) (top : w ≤ beta^m*hi)
    (ends : ∀ Q ∈ cfg sigma ell S m t, w ≤ rgt ell Q) :
    Family sigma beta ell R u w (cfg sigma ell S m t) := by
  refine ⟨uw,fun Q hQ => ⟨?_,ends Q hQ⟩,?_⟩
  · obtain ⟨_,_,_,x,_⟩ := (mem_cfg lengths hb F h₁ h₂ Q).mp hQ
    exact x.trans tu
  · intro C hC D hD ne k A B a b x y e
    have pk := pow_pos hb k
    refine cfg_free lengths hb F h₁ h₂ hC hD ne k A B a b ?_ ?_ e
    · have := mul_le_mul_of_nonneg_left tu pk.le
      linarith
    · have := mul_le_mul_of_nonneg_left top pk.le
      linarith

end Sweep

set_option maxHeartbeats 1000000 in
/-- The contracted coordinates used below, for every Pisot characteristic polynomial
`χ = Xᵏ · q`: bounded on literal cuts, finite on bounded sets, vanishing only on
`β`-eigenvectors, and blind only to ghosts (`ℓ D = 0` forces `Mⁿ D = 0`). -/
theorem contracted_data (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ} (letter : Fin n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) :
    ∃ (I : Type) (_ : Fintype I) (H : (Fin n → ℤ) →+ (I → ℂ)) (B : ℝ), 0 ≤ B ∧
      (∀ m r i, ‖H (cut (sigma.iter m r) i)‖ ≤ B) ∧
      (∀ N : Fin n → ℤ, ∃ M, ∀ m, M ≤ m → ‖H ((sigma.mat^m) *ᵥ N)‖ ≤ 1) ∧
      (∀ r s : ℝ, {D : Fin n → ℤ | |observedLength ell D| ≤ r ∧ ‖H D‖ ≤ s}.Finite) ∧
      (∀ v, H v = 0 → ∀ a, ((sigma.mat *ᵥ v) a : ℝ) = beta * v a) ∧
      ∀ D, observedLength ell D = 0 → (sigma.mat^n) *ᵥ D = 0 := by
  classical
  obtain ⟨I,fI,H,θ,θ0,θ1,shrink,split⟩ := full_split sigma letter pisot lengths
  let B := cutRadius sigma H θ
  obtain ⟨⟨B0,hB⟩,contract⟩ := contraction_data sigma H θ θ0 θ1 shrink
  have coord (a : Fin n) : ∃ (c W : ℝ) (φ : (Fin n → ℤ) →+ ℝ), 0 ≤ W ∧
      (∀ E, |φ E| ≤ W * ‖H E‖) ∧ ∀ E : Fin n → ℤ, (E a : ℝ) = c * observedLength ell E + φ E := by
    obtain ⟨c,W,φ,W0,hφ,s⟩ := split (Pi.single a 1)
    refine ⟨c,W,φ,W0,hφ,fun E => ?_⟩
    rw [← s E]
    congr 1
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ h; simp [h]
    · simp
  choose c W φ W0 hφ hs using coord
  refine ⟨I,fI,H,B,B0,fun m r i => by simpa using hB 0 m r i,
    fun N => ⟨_, fun _ hm => contract_le_one sigma H θ0 θ1 contract N hm⟩,?_,?_,
    ghosts_die pisot lengths⟩
  · intro r s
    let K : ℝ := ∑ a, (|c a| * |r| + W a * |s|)
    have part (a : Fin n) : |c a| * |r| + W a * |s| ≤ K :=
      Finset.single_le_sum (f := fun a => |c a| * |r| + W a * |s|)
        (fun b _ => add_nonneg (by positivity) (mul_nonneg (W0 b) (abs_nonneg _))) (Finset.mem_univ a)
    refine (Finset.finite_toSet (Finset.Icc (fun _ : Fin n => -⌈K⌉) (fun _ => ⌈K⌉))).subset ?_
    rintro D ⟨h₁,h₂⟩
    have bound (a : Fin n) : |(D a : ℝ)| ≤ K := by
      rw [hs a D]
      refine (abs_add_le _ _).trans (le_trans ?_ (part a))
      refine add_le_add ?_ ?_
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (h₁.trans (le_abs_self r)) (abs_nonneg _)
      · exact (hφ a D).trans (mul_le_mul_of_nonneg_left (h₂.trans (le_abs_self s)) (W0 a))
    have up (a : Fin n) : D a ≤ ⌈K⌉ := by
      have := (le_abs_self _).trans ((bound a).trans (Int.le_ceil K))
      exact_mod_cast this
    have down (a : Fin n) : -⌈K⌉ ≤ D a := by
      have := (neg_abs_le _).trans' (neg_le_neg ((bound a).trans (Int.le_ceil K)))
      exact_mod_cast this
    rw [Finset.coe_Icc]
    exact ⟨fun a => down a,fun a => up a⟩
  · intro v z a
    have zφ (E : Fin n → ℤ) (hE : ‖H E‖ = 0) (a) : φ a E = 0 := by
      have := hφ a E
      rw [hE, mul_zero] at this
      exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
    have v0 : ‖H v‖ = 0 := by rw [z, norm_zero]
    have Mv0 : ‖H (sigma.mat *ᵥ v)‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      have := shrink v
      rwa [v0, mul_zero] at this
    have l := length_pow lengths 1 v
    rw [pow_one, pow_one] at l
    rw [hs a, hs a v, zφ _ Mv0, zφ _ v0, l]
    ring

/-- A nonzero integer vector on which the contracted coordinates vanish is an integer
`β`-eigenvector, so `β` is rational. -/
theorem rational_of_contracted_zero {I : Type*} {sigma : Subst n} {beta : ℝ} {H : (Fin n → ℤ) →+ (I → ℂ)}
    (nz : ∀ v, H v = 0 → ∀ a, ((sigma.mat *ᵥ v) a : ℝ) = beta * v a)
    {v : Fin n → ℤ} (ne : v ≠ 0) (z : H v = 0) : ∃ q : ℚ, (q : ℝ) = beta := by
  obtain ⟨a₀,ha₀⟩ : ∃ a, v a ≠ 0 := by
    by_contra! h
    exact ne (funext h)
  refine ⟨((sigma.mat *ᵥ v) a₀ : ℚ) / v a₀, ?_⟩
  have : (v a₀ : ℝ) ≠ 0 := by exact_mod_cast ha₀
  push_cast
  rw [nz v z a₀]
  field_simp

/-- Under an irrational inflation the contracted coordinates see every nonzero integer vector. -/
theorem contracted_pos {I : Type*} [Fintype I] {sigma : Subst n} {beta : ℝ} {H : (Fin n → ℤ) →+ (I → ℂ)}
    (nz : ∀ v, H v = 0 → ∀ a, ((sigma.mat *ᵥ v) a : ℝ) = beta * v a)
    (irrational : Irrational beta) {v : Fin n → ℤ} (ne : v ≠ 0) : 0 < ‖H v‖ := by
  rw [norm_pos_iff]
  intro z
  obtain ⟨q,hq⟩ := rational_of_contracted_zero nz ne z
  exact irrational ⟨q,hq⟩

/-- **Faithful lengths force an irrational inflation.** If no nonzero integer vector has length
zero, then `β = p/q` would make `ℓ` kill the image of `q M - p`, so `M = β · 1`, whose
characteristic polynomial `(X - β)ⁿ` has `β` as a root of multiplicity `n ≥ 2`. -/
theorem irrational_of_faithful (hn : 2 ≤ n) {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (faithful : ∀ D, observedLength ell D = 0 → D = 0) : Irrational beta := by
  classical
  rintro ⟨r, hr⟩
  have Mlen (u : Fin n → ℤ) : observedLength ell (sigma.mat *ᵥ u) = beta * observedLength ell u := by
    have l := length_pow lengths 1 u
    rwa [pow_one, pow_one] at l
  let A : Matrix (Fin n) (Fin n) ℤ := (r.den : ℤ) • sigma.mat - r.num • 1
  have den0 : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have hβ : beta * r.den = r.num := by
    rw [← hr]; exact_mod_cast Rat.mul_den_eq_num r
  have kill (u : Fin n → ℤ) : A *ᵥ u = 0 := by
    apply faithful
    have e : A *ᵥ u = (r.den : ℤ) • (sigma.mat *ᵥ u) - r.num • u := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    have lin (k : ℤ) (w : Fin n → ℤ) : observedLength ell (k • w) = k * observedLength ell w := by
      simp [observedLength, Finset.mul_sum, mul_left_comm]
    have sub (w z : Fin n → ℤ) : observedLength ell (w - z) = observedLength ell w - observedLength ell z := by
      simp [observedLength, mul_sub, Finset.sum_sub_distrib]
    rw [e, sub, lin, lin, Mlen]
    push_cast
    linear_combination (observedLength ell u) * hβ
  have entry (a b : Fin n) : (r.den : ℤ) * sigma.mat a b = if a = b then r.num else 0 := by
    have h := congrFun (kill (Pi.single b 1)) a
    simp only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply] at h
    simp only [A, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
    split_ifs at h ⊢ <;> linarith
  let a₀ : Fin n := ⟨0, by omega⟩
  have scalar : sigma.mat = Matrix.diagonal fun _ => sigma.mat a₀ a₀ := by
    ext a b
    have hd : (r.den : ℤ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    by_cases h : a = b
    · subst h
      have e₁ := entry a a
      have e₀ := entry a₀ a₀
      simp only [if_true] at e₁ e₀
      rw [Matrix.diagonal_apply_eq]
      exact mul_left_cancel₀ hd (e₁.trans e₀.symm)
    · rw [Matrix.diagonal_apply_ne _ h]
      have e := entry a b
      rw [if_neg h] at e
      exact (mul_eq_zero.mp e).resolve_left hd
  have cβ : ((sigma.mat a₀ a₀ : ℤ) : ℝ) = beta := by
    have e := entry a₀ a₀
    rw [if_pos rfl] at e
    have e' : ((r.den : ℤ) : ℝ) * ((sigma.mat a₀ a₀ : ℤ) : ℝ) = r.num := by exact_mod_cast e
    push_cast at e'
    apply mul_left_cancel₀ den0
    linarith
  have mult := pisot.2.2.1
  rw [scalar, Matrix.charpoly_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at mult
  have cc : (Int.castRingHom ℂ) (sigma.mat a₀ a₀) = ((beta : ℝ) : ℂ) := by
    simp only [Int.coe_castRingHom]
    exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) cβ
  rw [cc, Polynomial.rootMultiplicity_X_sub_C_pow] at mult
  omega

section Branch

variable {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ} {R : Fin n → Fin n → Prop}
  {lo hi : ℝ} {S : Finset (Tile n)}

/-- One displacement repeated `q` times inside one family is short in every
contracted coordinate: a reset cycle has bounded multiplicity. -/
theorem repeat_bound {I : Type} [Fintype I] (H : (Fin n → ℤ) →+ (I → ℂ)) (B : ℝ)
    (cutB : ∀ m r i, ‖H (cut (sigma.iter m r) i)‖ ≤ B) (m : ℕ)
    (small : ∀ P ∈ S, ‖H ((sigma.mat^m) *ᵥ P.2)‖ ≤ 1) {Q : Tile n} (v : Fin n → ℤ) (q : ℕ)
    (a : ∃ P ∈ S, Below sigma m P Q) (b : ∃ P ∈ S, Below sigma m P (shift (q • v) Q)) :
    (q:ℝ) * ‖H v‖ ≤ 2*(1+B) := by
  have size (A : Tile n) (h : ∃ P ∈ S, Below sigma m P A) : ‖H A.2‖ ≤ 1+B := by
    obtain ⟨P,hP,i,hi,rfl⟩ := h
    simp only [map_add]
    exact (norm_add_le _ _).trans (add_le_add (small P hP) (cutB _ _ _))
  have e : H (q • v) = H (shift (q • v) Q).2 - H Q.2 := by
    simp only [shift, map_add]; abel
  have l : ‖H (q • v)‖ = q * ‖H v‖ := by
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
  rw [← l, e]
  have := norm_sub_le (H (shift (q • v) Q).2) (H Q.2)
  linarith [size _ a, size _ b]

set_option maxHeartbeats 2000000 in
/-- A genuine reset branch. Two equal reset states (all letters and all exact
displacements, up to one common translation `v`) in one family have different
continuations at the next reset. -/
theorem forced_branch (letter : Fin n) (hn : 2 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irr : Irrational beta)
    (lengths : sigma.LengthVec beta ell)
    (F : Family sigma beta ell R lo hi S) (some : S.Nonempty) :
    ∃ M, ∀ m, M ≤ m → ∃ (t t' e : ℝ) (v : Fin n → ℤ),
      beta^m*lo < t ∧ t < e ∧ e < beta^m*hi ∧ beta^m*lo < t' ∧ t' < e + observedLength ell v ∧
      e + observedLength ell v < beta^m*hi ∧
      (∀ Q, Q ∈ cfg sigma ell S m t ↔ shift v Q ∈ cfg sigma ell S m t') ∧
      (∀ Q ∈ cfg sigma ell S m t, e ≤ rgt ell Q) ∧
      (∃ Q ∈ cfg sigma ell S m t, rgt ell Q = e) ∧
      ¬ ∀ Q, Q ∈ cfg sigma ell S m e ↔ shift v Q ∈ cfg sigma ell S m (e + observedLength ell v) := by
  classical
  have expands := pisot.2.1
  have hb := zero_lt_one.trans expands
  obtain ⟨I,fI,H,B,B0,cutB,decay,fin,nz,_⟩ :=
    contracted_data sigma letter pisot lengths
  let roof := ∑ a : Fin n, ell a
  have cap (a : Fin n) : ell a ≤ roof :=
    Finset.single_le_sum (fun b _ => (lengths.1 b).le) (Finset.mem_univ a)
  have roof0 : 0 < roof := (lengths.1 letter).trans_le (cap _)
  let U : Finset (Tile n) := Finset.univ ×ˢ (fin roof (2*(1+B))).toFinset
  let N₀ := U.powerset.card
  let G : Finset (Fin n → ℤ) := ((fin ((N₀+1)*roof) (2*(1+B))).toFinset).erase 0
  obtain ⟨h₀,h₀0,h₀G⟩ : ∃ h : ℝ, 0 < h ∧ ∀ v ∈ G, h ≤ ‖H v‖ := by
    rcases G.eq_empty_or_nonempty with e | ne
    · exact ⟨1,one_pos,by simp [e]⟩
    · obtain ⟨v,hv,least⟩ := Finset.exists_min_image G (fun v => ‖H v‖) ne
      exact ⟨‖H v‖,contracted_pos nz irr
        (Finset.ne_of_mem_erase hv),least⟩
  obtain ⟨q,hq⟩ := exists_nat_gt (2*(1+B)/h₀)
  rw [div_lt_iff₀ h₀0] at hq
  let X := (N₀+1)*(q+2)
  choose Md hMd using decay
  let M₁ := S.sup fun P => Md P.2
  obtain ⟨M₂,hM₂⟩ := pow_unbounded_of_one_lt (((X+3)*roof)/(hi-lo)) expands
  refine ⟨max M₁ M₂,fun m hm => ?_⟩
  have small : ∀ P ∈ S, ‖H ((sigma.mat^m) *ᵥ P.2)‖ ≤ 1 := fun P hP =>
    hMd P.2 m ((Finset.le_sup (f := fun P => Md P.2) hP).trans ((le_max_left _ _).trans hm))
  have long : beta^m*lo + (X+3)*roof < beta^m*hi := by
    have := hM₂.trans_le (pow_le_pow_right₀ expands.le ((le_max_right _ _).trans hm))
    rw [div_lt_iff₀ (by linarith [F.room])] at this
    linarith
  have pb := pow_pos hb m
  have nextEnd (t : ℝ) (h₁ : beta^m*lo ≤ t) (h₂ : t < beta^m*hi) :
      ∃ e, t < e ∧ e ≤ t+roof ∧ (∀ Q ∈ cfg sigma ell S m t, e ≤ rgt ell Q) ∧
        ∃ Q ∈ cfg sigma ell S m t, rgt ell Q = e := by
    have ne : (cfg sigma ell S m t).Nonempty := by
      unfold cfg; exact some.image _
    obtain ⟨Q,hQ,least⟩ := Finset.exists_min_image _ (rgt ell) ne
    obtain ⟨P,_,_,x,y⟩ := (mem_cfg lengths hb F h₁ h₂ Q).mp hQ
    refine ⟨rgt ell Q,y,?_,least,Q,hQ,rfl⟩
    have := cap Q.1
    simp only [rgt, lft] at x ⊢
    linarith
  let nx : ℝ → ℝ := fun t =>
    if h : beta^m*lo ≤ t ∧ t < beta^m*hi then (nextEnd t h.1 h.2).choose else t
  let τ : ℕ → ℝ := fun s => nx^[s] (beta^m*lo + roof)
  have τs (s) : τ (s+1) = nx (τ s) := Function.iterate_succ_apply' _ _ _
  have nxs (t : ℝ) (h₁ : beta^m*lo ≤ t) (h₂ : t < beta^m*hi) : t < nx t ∧ nx t ≤ t+roof ∧
      (∀ Q ∈ cfg sigma ell S m t, nx t ≤ rgt ell Q) ∧ ∃ Q ∈ cfg sigma ell S m t, rgt ell Q = nx t := by
    have e : nx t = (nextEnd t h₁ h₂).choose := dif_pos ⟨h₁,h₂⟩
    rw [e]
    exact (nextEnd t h₁ h₂).choose_spec
  have range (s : ℕ) (hs : s ≤ X+1) : beta^m*lo < τ s ∧ τ s ≤ beta^m*lo + (s+1)*roof := by
    induction s with
    | zero => simp only [τ, Function.iterate_zero, id]; push_cast; constructor <;> linarith
    | succ s ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      have top : τ s < beta^m*hi := by
        have : ((s:ℝ)+1)*roof ≤ (X+3)*roof :=
          mul_le_mul_of_nonneg_right (by have : (s:ℝ)+1 ≤ X+1 := by exact_mod_cast hs
                                         linarith) roof0.le
        linarith
      obtain ⟨x,y,_,_⟩ := nxs _ a.le top
      rw [τs]
      push_cast
      constructor <;> linarith
  have top (s : ℕ) (hs : s ≤ X+1) : τ s < beta^m*hi := by
    have : ((s:ℝ)+1)*roof ≤ (X+3)*roof :=
      mul_le_mul_of_nonneg_right (by have : (s:ℝ) ≤ X+1 := by exact_mod_cast hs
                                     linarith) roof0.le
    linarith [(range s hs).2]
  have stepUp (s : ℕ) (hs : s ≤ X) : τ s < τ (s+1) := by
    rw [τs]; exact (nxs _ (range s (by omega)).1.le (top s (by omega))).1
  have mono (s k : ℕ) (h : s+k ≤ X+1) : τ s ≤ τ (s+k) := by
    induction k with
    | zero => simp
    | succ k ih => exact (ih (by omega)).trans (by rw [← add_assoc]; exact (stepUp _ (by omega)).le)
  have mem (s : ℕ) (hs : s ≤ X+1) (Q : Tile n) := mem_cfg (m := m) (t := τ s) lengths hb F (range s hs).1.le (top s hs) Q
  obtain ⟨P₀,hP₀⟩ := some
  let a : ℕ → Tile n := fun s => tileAt sigma ell m (τ s) P₀
  have aspec (s : ℕ) (hs : s ≤ X+1) := tileAt_spec (m := m) (t := τ s) lengths hb F (range s hs).1.le (top s hs) hP₀
  have amem (s : ℕ) : a s ∈ cfg sigma ell S m (τ s) := Finset.mem_image_of_mem _ hP₀
  have size (A : Tile n) (h : ∃ P ∈ S, Below sigma m P A) : ‖H A.2‖ ≤ 1+B := by
    obtain ⟨P,hP,i,hi,rfl⟩ := h
    simp only [map_add]
    exact (norm_add_le _ _).trans (add_le_add (small P hP) (cutB _ _ _))
  let key : ℕ → Finset (Tile n) := fun s => (cfg sigma ell S m (τ s)).image (shift (-(a s).2))
  have keyU (s : ℕ) (hs : s ≤ X+1) : key s ∈ U.powerset := by
    rw [Finset.mem_powerset]
    intro A hA
    obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨P,hP,q₁,q₂,q₃⟩ := (mem s hs Q).mp hQ
    obtain ⟨p₁,p₂,p₃⟩ := aspec s hs
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _,?_⟩
    rw [Set.Finite.mem_toFinset]
    have cQ := cap Q.1
    have cA := cap (a s).1
    have e : Q.2 + -(a s).2 = Q.2 - (a s).2 := by abel
    simp only [shift, e]
    refine ⟨?_,?_⟩
    · rw [length_sub, abs_le]
      simp only [lft, rgt] at q₂ q₃ p₂ p₃
      constructor
      · have : observedLength ell (a s).2 ≤ τ s := p₂
        linarith
      · have : τ s < observedLength ell (a s).2 + ell (a s).1 := p₃
        linarith
    · rw [map_sub]
      have := norm_sub_le (H Q.2) (H (a s).2)
      linarith [size Q ⟨P,hP,q₁⟩,size (a s) ⟨P₀,hP₀,p₁⟩]
  have N₀X : N₀+1 ≤ X := by
    exact Nat.le_mul_of_pos_right (N₀+1) (by omega)
  obtain ⟨s,s',hs',lt,same⟩ : ∃ s s', s' < N₀+1 ∧ s < s' ∧ key s = key s' := by
    obtain ⟨x,hx,y,hy,ne,same⟩ : ∃ x ∈ Finset.range (N₀+1), ∃ y ∈ Finset.range (N₀+1), x ≠ y ∧ key x = key y :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to (t := U.powerset) (by rw [Finset.card_range]; exact Nat.lt_succ_self _)
        (fun x hx => keyU x (by have : x < N₀+1 := Finset.mem_range.mp hx
                                omega))
    have hx : x < N₀+1 := Finset.mem_range.mp hx
    have hy : y < N₀+1 := Finset.mem_range.mp hy
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨x,y,hy,h,same⟩
    · exact ⟨y,x,hx,h,same.symm⟩
  obtain ⟨v,hv⟩ : ∃ v, v = (a s').2 - (a s).2 := ⟨_,rfl⟩
  have base (Q : Tile n) : Q ∈ cfg sigma ell S m (τ s) ↔ shift v Q ∈ cfg sigma ell S m (τ s') := by
    have inj (w : Fin n → ℤ) : Function.Injective (shift w) := by
      intro x y h
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      simp only [shift] at h₁ h₂
      exact Prod.ext h₁ (add_right_cancel h₂)
    have e : shift (-(a s).2) Q = shift (-(a s').2) (shift v Q) := by
      simp only [shift, hv]
      congr 1
      abel
    rw [← (inj (-(a s).2)).mem_finset_image, ← (inj (-(a s').2)).mem_finset_image (s := cfg sigma ell S m (τ s')), ← e]
    change _ ∈ key s ↔ _ ∈ key s'
    rw [same]
  have v0 : v ≠ 0 := by
    intro z
    obtain ⟨_,_,_,Q,hQ,hr⟩ := nxs (τ s) (range s (by omega)).1.le (top s (by omega))
    have Q' := (base Q).mp hQ
    rw [z] at Q'
    have e : shift (0 : Fin n → ℤ) Q = Q := by simp [shift]
    rw [e] at Q'
    obtain ⟨_,_,_,_,y⟩ := (mem s' (by omega) Q).mp Q'
    rw [hr, ← τs] at y
    have := mono (s+1) (s'-(s+1)) (by omega)
    rw [Nat.add_sub_cancel' (by omega)] at this
    linarith
  by_contra! none
  obtain ⟨p,hp⟩ : ∃ p, s' = s+p := ⟨s'-s,by omega⟩
  have follow (j : ℕ) (hj : s'+j ≤ X) (Q : Tile n) :
      Q ∈ cfg sigma ell S m (τ (s+j)) ↔ shift v Q ∈ cfg sigma ell S m (τ (s'+j)) := by
    induction j generalizing Q with
    | zero => exact base Q
    | succ j ih =>
      have ih := ih (by omega)
      have r₁ := range (s+j) (by omega)
      have r₂ := range (s'+j) (by omega)
      have t₁ := top (s+j) (by omega)
      have t₂ := top (s'+j) (by omega)
      obtain ⟨x₁,_,x₃,Q₁,hQ₁,y₁⟩ := nxs _ r₁.1.le t₁
      obtain ⟨z₁,_,z₃,Q₂,hQ₂,w₁⟩ := nxs _ r₂.1.le t₂
      have e : nx (τ (s'+j)) = nx (τ (s+j)) + observedLength ell v := by
        apply le_antisymm
        · have := z₃ _ ((ih Q₁).mp hQ₁)
          rwa [rgt_shift, y₁] at this
        · have back : shift v (shift (-v) Q₂) = Q₂ := by simp [shift]
          have := x₃ (shift (-v) Q₂) ((ih _).mpr (by rw [back]; exact hQ₂))
          have l := rgt_shift (ell := ell) v (shift (-v) Q₂)
          rw [back] at l
          linarith
      have n₁ := top (s+j+1) (by omega)
      have n₂ := top (s'+j+1) (by omega)
      rw [τs] at n₁ n₂
      have key := none (τ (s+j)) (τ (s'+j)) (nx (τ (s+j))) v r₁.1 x₁ n₁ r₂.1 (by rw [← e]; exact z₁)
        (by rw [← e]; exact n₂) ih x₃ ⟨Q₁,hQ₁,y₁⟩ Q
      rw [← e] at key
      rw [← add_assoc, ← add_assoc, τs, τs]
      exact key
  have chain (k : ℕ) (hk : k ≤ q) : shift (k • v) (a s) ∈ cfg sigma ell S m (τ (s+k*p)) := by
    induction k with
    | zero =>
      have e : shift (0 • v) (a s) = a s := by simp [shift]
      rw [e, zero_mul, add_zero]
      exact amem s
    | succ k ih =>
      have room : s'+k*p ≤ X := by
        have : p ≤ N₀+1 := by omega
        have : k*p ≤ q*(N₀+1) := Nat.mul_le_mul (by omega) this
        simp only [X]
        calc s'+k*p ≤ (N₀+1) + q*(N₀+1) := Nat.add_le_add hs'.le this
          _ = q*(N₀+1) + (N₀+1) := Nat.add_comm _ _
          _ ≤ q*(N₀+1) + (N₀+1) + (N₀+1) := Nat.le_add_right _ _
          _ = (N₀+1)*(q+2) := by ring
      have h := (follow (k*p) room _).mp (ih (by omega))
      have e₁ : shift v (shift (k • v) (a s)) = shift ((k+1) • v) (a s) := by
        simp only [shift, succ_nsmul]
        congr 1
        abel
      have e₂ : s'+k*p = s+(k+1)*p := by rw [hp]; ring
      rw [e₁, e₂] at h
      exact h
  have last : s+q*p ≤ X := by
    have : p ≤ N₀+1 := by omega
    have : q*p ≤ q*(N₀+1) := Nat.mul_le_mul le_rfl this
    simp only [X]
    calc s+q*p ≤ (N₀+1) + q*(N₀+1) := Nat.add_le_add (lt.trans hs').le this
      _ = q*(N₀+1) + (N₀+1) := Nat.add_comm _ _
      _ ≤ q*(N₀+1) + (N₀+1) + (N₀+1) := Nat.le_add_right _ _
      _ = (N₀+1)*(q+2) := by ring
  obtain ⟨Pq,hPq,bq,_,_⟩ := (mem _ (by omega) _).mp (chain q le_rfl)
  have bound := repeat_bound H B cutB m small v q ⟨P₀,hP₀,(aspec s (by omega)).1⟩ ⟨Pq,hPq,bq⟩
  have vG : v ∈ G := by
    refine Finset.mem_erase.mpr ⟨v0,?_⟩
    rw [Set.Finite.mem_toFinset]
    obtain ⟨p₁,p₂,p₃⟩ := aspec s (by omega)
    obtain ⟨q₁,q₂,q₃⟩ := aspec s' (by omega)
    have cA := cap (a s).1
    have cB := cap (a s').1
    have ord := mono s p (by omega)
    rw [← hp] at ord
    have gapU : τ s' ≤ τ s + (s'-s : ℕ)*roof := by
      have g (k : ℕ) (hk : s+k ≤ X+1) : τ (s+k) ≤ τ s + k*roof := by
        induction k with
        | zero => simp
        | succ k ih =>
          have := (nxs _ (range (s+k) (by omega)).1.le (top (s+k) (by omega))).2.1
          rw [← add_assoc, τs]
          push_cast
          linarith [ih (by omega)]
      have := g (s'-s) (by omega)
      rwa [Nat.add_sub_cancel' lt.le] at this
    have cnt : ((s'-s : ℕ):ℝ)*roof ≤ N₀*roof :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : s'-s ≤ N₀)) roof0.le
    have x₁ : observedLength ell (a s).2 ≤ τ s := p₂
    have x₂ : τ s < observedLength ell (a s).2 + ell (a s).1 := p₃
    have y₁ : observedLength ell (a s').2 ≤ τ s' := q₂
    have y₂ : τ s' < observedLength ell (a s').2 + ell (a s').1 := q₃
    have Nr : 0 ≤ (N₀:ℝ)*roof := mul_nonneg (Nat.cast_nonneg _) roof0.le
    refine ⟨?_,?_⟩
    · rw [hv, length_sub, abs_le]
      constructor <;> linarith
    · rw [hv, map_sub]
      have := norm_sub_le (H (a s').2) (H (a s).2)
      linarith [size (a s') ⟨P₀,hP₀,q₁⟩,size (a s) ⟨P₀,hP₀,p₁⟩]
  have := mul_le_mul_of_nonneg_left (h₀G v vG) (Nat.cast_nonneg (α := ℝ) q)
  linarith

/-- Two placed letters have an allowed common start strictly between the
inflated ends at some depth. -/
def Meet (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ) (R : Fin n → Fin n → Prop)
    (u w : ℝ) (P Q : Tile n) : Prop :=
  ∃ m A B, Below sigma m P A ∧ Below sigma m Q B ∧ beta^m*u < lft ell A ∧
    lft ell A < beta^m*w ∧ A.2 = B.2 ∧ R A.1 B.1

theorem Meet.mono {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ} {R : Fin n → Fin n → Prop}
    {u z u' z' : ℝ} {P Q : Tile n} (hb : 0 ≤ beta) (h : Meet sigma beta ell R u z P Q)
    (lo : u' ≤ u) (hi : z ≤ z') : Meet sigma beta ell R u' z' P Q := by
  obtain ⟨k,A,B,b₁,b₂,b₃,b₄,b₅⟩ := h
  exact ⟨k,A,B,b₁,b₂,(mul_le_mul_of_nonneg_left lo (pow_nonneg hb k)).trans_lt b₃,
    b₄.trans_le (mul_le_mul_of_nonneg_left hi (pow_nonneg hb k)),b₅⟩

/-- The reset at `e` in one family, with the second continuation read from the
equal state translated by `v`. `γ` is the new second letter. -/
structure Branch (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ) (lo hi : ℝ) (S : Finset (Tile n))
    (m : ℕ) (e w : ℝ) (v : Fin n → ℤ) (γ : Tile n) : Prop where
  inside : beta^m*lo < e
  room : e < w
  top : w ≤ beta^m*hi
  inside' : beta^m*lo < e + observedLength ell v
  top' : w + observedLength ell v ≤ beta^m*hi
  ends : ∀ Q ∈ cfg sigma ell S m e, w ≤ rgt ell Q
  endγ : w ≤ rgt ell γ
  start : lft ell γ = e
  fresh : γ ∉ cfg sigma ell S m e
  licensed : shift v γ ∈ cfg sigma ell S m (e + observedLength ell v)
  first : ∃ α ∈ cfg sigma ell S m e, lft ell α = e
  twin : ∃ α ∈ cfg sigma ell S m e, α.2 = γ.2
  kept : ∀ δ ∈ cfg sigma ell S m e, lft ell δ = e ∨
    (lft ell δ < e ∧ shift v δ ∈ cfg sigma ell S m (e + observedLength ell v))

set_option maxHeartbeats 1000000 in
theorem branch_tile (letter : Fin n) (hn : 2 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irr : Irrational beta)
    (lengths : sigma.LengthVec beta ell) (refl : ∀ a, R a a)
    (F : Family sigma beta ell R lo hi S) (some : S.Nonempty) :
    ∃ M, ∀ m, M ≤ m → ∃ e w v γ, Branch sigma beta ell lo hi S m e w v γ := by
  classical
  have expands := pisot.2.1
  have hb := zero_lt_one.trans expands
  obtain ⟨M,main⟩ := forced_branch letter hn pisot irr lengths F some
  refine ⟨M,fun m hm => ?_⟩
  obtain ⟨t,t',e,v,t₁,t₂,t₃,t₁',t₂',t₃',same,ends,last,differ⟩ := main m hm
  have M₀ (Q) := mem_cfg (m := m) (t := t) lengths hb F t₁.le (t₂.trans t₃) Q
  have M₀' (Q) := mem_cfg (m := m) (t := t') lengths hb F t₁'.le (t₂'.trans t₃') Q
  have M₁ (Q) := mem_cfg (m := m) (t := e) lengths hb F (t₁.trans t₂).le t₃ Q
  have M₁' (Q) := mem_cfg (m := m) (t := e + observedLength ell v) lengths hb F (t₁'.trans t₂').le t₃' Q
  have pb := pow_pos hb m
  -- one step of a sheet across a reset time
  have step (s f : ℝ) (s₁ : beta^m*lo ≤ s) (sf : s < f) (f₂ : f < beta^m*hi)
      (lim : ∀ Q ∈ cfg sigma ell S m s, f ≤ rgt ell Q) (δ) (hδ : δ ∈ cfg sigma ell S m f) :
      lft ell δ = f ∨ δ ∈ cfg sigma ell S m s := by
    obtain ⟨P,hP,d₁,d₂,d₃⟩ := (mem_cfg lengths hb F (s₁.trans sf.le) f₂ δ).mp hδ
    obtain ⟨q₁,q₂,q₃⟩ := tileAt_spec lengths hb F s₁ (sf.trans f₂) hP
    have qm : tileAt sigma ell m s P ∈ cfg sigma ell S m s := Finset.mem_image_of_mem _ hP
    obtain ⟨Q,hQ⟩ : ∃ Q, tileAt sigma ell m s P = Q := ⟨_,rfl⟩
    rw [hQ] at q₁ q₂ q₃ qm
    rcases eq_or_lt_of_le (lim Q qm) with h | h
    · left
      obtain ⟨C,c₁,c₂⟩ := below_next lengths q₁ (by
        rw [← h]
        exact f₂.trans_le (mul_le_mul_of_nonneg_left (F.inside P hP).2 pb.le))
      have l : lft ell C = f := by
        rw [h]; simp only [lft, rgt]; rw [c₂, length_add, length_single]
      have r : f < rgt ell C := by
        have := lengths.1 C.1
        simp only [lft, rgt] at l ⊢
        linarith
      rw [below_unique lengths d₁ c₁ d₂ d₃ l.le r]
      exact l
    · right
      rw [below_unique lengths d₁ q₁ d₂ d₃ (q₂.trans sf.le) h]
      exact qm
  have unshift (Q : Tile n) : shift v (shift (-v) Q) = Q := by simp [shift]
  have lim' : ∀ Q ∈ cfg sigma ell S m t', e + observedLength ell v ≤ rgt ell Q := by
    intro Q hQ
    have := ends (shift (-v) Q) ((same _).mpr (by rw [unshift]; exact hQ))
    have l := rgt_shift (ell := ell) v (shift (-v) Q)
    rw [unshift] at l
    linarith
  -- the second continuation has a tile the first one does not have
  obtain ⟨γ',hγ',fresh'⟩ : ∃ γ' ∈ cfg sigma ell S m (e + observedLength ell v),
      γ' ∉ (cfg sigma ell S m e).image (shift v) := by
    by_contra! sub
    have inj : Function.Injective (shift v : Tile n → Tile n) := by
      intro x y h
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      simp only [shift] at h₁ h₂
      exact Prod.ext h₁ (add_right_cancel h₂)
    have eq := Finset.eq_of_subset_of_card_le (s := cfg sigma ell S m (e + observedLength ell v))
      (t := (cfg sigma ell S m e).image (shift v)) sub (by
        rw [Finset.card_image_of_injective _ inj,
          cfg_card lengths expands refl F (t₁.trans t₂).le t₃,
          cfg_card lengths expands refl F (t₁'.trans t₂').le t₃'])
    apply differ
    intro Q
    rw [eq, inj.mem_finset_image]
  obtain ⟨γ,rfl⟩ : ∃ γ, shift v γ = γ' := ⟨shift (-v) γ',unshift _⟩
  have fresh : γ ∉ cfg sigma ell S m e := fun h => fresh' (Finset.mem_image_of_mem _ h)
  have start : lft ell γ = e := by
    rcases step t' _ t₁'.le t₂' t₃' lim' _ hγ' with h | h
    · rw [lft_shift] at h; linarith
    · exfalso
      apply fresh
      obtain ⟨P,hP,b,x,_⟩ := (M₀ γ).mp ((same γ).mpr h)
      obtain ⟨_,_,_,_,y⟩ := (M₁' _).mp hγ'
      rw [rgt_shift] at y
      exact (M₁ γ).mpr ⟨P,hP,b,x.trans t₂.le,by linarith⟩
  have endγ : e < rgt ell γ := by
    have := lengths.1 γ.1
    simp only [lft, rgt] at start ⊢
    linarith
  -- the fresh tile is the successor of a reset tile of the second state; the successor of the
  -- matching reset tile of the first state has the same displacement
  have twin : ∃ α ∈ cfg sigma ell S m e, α.2 = γ.2 := by
    obtain ⟨P,hP,d₁,d₂,d₃⟩ := (M₁' _).mp hγ'
    obtain ⟨q₁,q₂,q₃⟩ := tileAt_spec lengths hb F t₁'.le (t₂'.trans t₃') hP
    have qm : tileAt sigma ell m t' P ∈ cfg sigma ell S m t' := Finset.mem_image_of_mem _ hP
    obtain ⟨Q,hQ⟩ : ∃ Q, tileAt sigma ell m t' P = Q := ⟨_,rfl⟩
    rw [hQ] at q₁ q₂ q₃ qm
    have lγ' : lft ell (shift v γ) = e + observedLength ell v := by rw [lft_shift, start]
    have hr : rgt ell Q = e + observedLength ell v := by
      rcases eq_or_lt_of_le (lim' Q qm) with h | h
      · exact h.symm
      · exfalso
        have e₁ := congrArg (lft ell) (below_unique lengths d₁ q₁ d₂ d₃ (q₂.trans t₂'.le) h)
        rw [lγ'] at e₁
        linarith
    obtain ⟨C,c₁,c₂⟩ := below_next lengths q₁ (by
      rw [hr]; exact t₃'.trans_le (mul_le_mul_of_nonneg_left (F.inside P hP).2 pb.le))
    have lC : lft ell C = e + observedLength ell v := by
      rw [← hr]; simp only [lft, rgt]; rw [c₂, length_add, length_single]
    have rC : e + observedLength ell v < rgt ell C := by
      have := lengths.1 C.1
      simp only [lft, rgt] at lC ⊢
      linarith
    have eC : shift v γ = C := below_unique lengths d₁ c₁ d₂ d₃ lC.le rC
    have hQ₀ : shift (-v) Q ∈ cfg sigma ell S m t := (same _).mpr (by rw [unshift]; exact qm)
    obtain ⟨P₀,hP₀,b₀,_,_⟩ := (M₀ _).mp hQ₀
    have r₀ : rgt ell (shift (-v) Q) = e := by
      have := rgt_shift (ell := ell) v (shift (-v) Q)
      rw [unshift, hr] at this
      linarith
    obtain ⟨C₀,c₀₁,c₀₂⟩ := below_next lengths b₀ (by
      rw [r₀]; exact t₃.trans_le (mul_le_mul_of_nonneg_left (F.inside P₀ hP₀).2 pb.le))
    have lC₀ : lft ell C₀ = e := by
      rw [← r₀]; simp only [lft, rgt]; rw [c₀₂, length_add, length_single]
    refine ⟨C₀,(M₁ C₀).mpr ⟨P₀,hP₀,c₀₁,lC₀.le,?_⟩,?_⟩
    · have := lengths.1 C₀.1
      simp only [lft, rgt] at lC₀ ⊢
      linarith
    · have h₂ := congrArg Prod.snd eC
      simp only [shift] at h₂
      rw [c₂] at h₂
      rw [c₀₂, eq_sub_of_add_eq h₂]
      simp only [shift]
      abel
  obtain ⟨Z,hZ,least⟩ := Finset.exists_min_image (insert γ (cfg sigma ell S m e)) (rgt ell)
    (Finset.insert_nonempty _ _)
  have Ze : e < rgt ell Z := by
    rcases Finset.mem_insert.mp hZ with rfl | h
    · exact endγ
    · obtain ⟨_,_,_,_,y⟩ := (M₁ Z).mp h
      exact y
  refine ⟨e,min (rgt ell Z) (min (beta^m*hi) (beta^m*hi - observedLength ell v)),v,γ,
    ⟨t₁.trans t₂,lt_min Ze (lt_min t₃ (by linarith)),(min_le_right _ _).trans (min_le_left _ _),
      t₁'.trans t₂',?_,?_,?_,start,fresh,hγ',?_,twin,?_⟩⟩
  · have := (min_le_right (rgt ell Z) (min (beta^m*hi) (beta^m*hi - observedLength ell v))).trans
      (min_le_right _ _)
    linarith
  · exact fun Q hQ => (min_le_left _ _).trans (least Q (Finset.mem_insert_of_mem hQ))
  · exact (min_le_left _ _).trans (least γ (Finset.mem_insert_self _ _))
  · obtain ⟨Q,hQ,hr⟩ := last
    obtain ⟨P,hP,b,x,y⟩ := (M₀ Q).mp hQ
    obtain ⟨C,c₁,c₂⟩ := below_next lengths b (by
      rw [hr]
      exact t₃.trans_le (mul_le_mul_of_nonneg_left (F.inside P hP).2 pb.le))
    have l : lft ell C = e := by
      rw [← hr]; simp only [lft, rgt]; rw [c₂, length_add, length_single]
    refine ⟨C,(M₁ C).mpr ⟨P,hP,c₁,l.le,?_⟩,l⟩
    have := lengths.1 C.1
    simp only [lft, rgt] at l ⊢
    linarith
  · intro δ hδ
    rcases step t e t₁.le t₂ t₃ ends δ hδ with h | h
    · exact Or.inl h
    · right
      obtain ⟨_,_,_,x,_⟩ := (M₀ δ).mp h
      obtain ⟨_,_,_,_,y⟩ := (M₁ δ).mp hδ
      obtain ⟨P,hP,b,x',_⟩ := (M₀' _).mp ((same δ).mp h)
      exact ⟨x.trans_lt t₂,(M₁' _).mpr ⟨P,hP,b,x'.trans t₂'.le,by rw [rgt_shift]; linarith⟩⟩

/-- Either the second letter is one more free tile, or it meets a first letter
placed at the same start. Both options use current tiles of one family; the
second letter's other comparisons are read in its own equal state. -/
theorem extend_or_meet (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (symm : ∀ a b, R a b → R b a)
    (F : Family sigma beta ell R lo hi S) {m : ℕ} {e w : ℝ} {v : Fin n → ℤ} {γ : Tile n}
    (br : Branch sigma beta ell lo hi S m e w v γ) {u z : ℝ} (eu : e ≤ u) (uz : u < z) (zw : z ≤ w) :
    Family sigma beta ell R u z (open Classical in insert γ (cfg sigma ell S m e)) ∨
      ∃ α ∈ cfg sigma ell S m e, lft ell α = lft ell γ ∧ α ≠ γ ∧ Meet sigma beta ell R u z α γ := by
  classical
  by_contra! no
  obtain ⟨nofam,nomeet⟩ := no
  have e₂ : e < beta^m*hi := br.room.trans_le br.top
  have base := cfg_family (m := m) (t := e) lengths hb F br.inside.le e₂ eu uz (zw.trans br.top)
    (fun Q hQ => zw.trans (br.ends Q hQ))
  have against (α) (hα : α ∈ cfg sigma ell S m e) (k A B) (a : Below sigma k α A)
      (b : Below sigma k γ B) (x : beta^k*u < lft ell A) (y : lft ell A < beta^k*z)
      (eq : A.2 = B.2) : ¬ R A.1 B.1 := by
    intro r
    have pk := pow_pos hb k
    rcases br.kept α hα with h | ⟨_,h⟩
    · refine nomeet α hα (by rw [h, br.start]) ?_ ⟨k,A,B,a,b,x,y,eq,r⟩
      rintro rfl
      exact br.fresh hα
    · have ne : shift v α ≠ shift v γ := by
        intro h
        have h₁ := congrArg Prod.fst h
        have h₂ := congrArg Prod.snd h
        simp only [shift] at h₁ h₂
        apply br.fresh
        have : α = γ := Prod.ext h₁ (add_right_cancel h₂)
        rwa [← this]
      have le' : e + observedLength ell v < beta^m*hi := by linarith [br.room, br.top']
      refine cfg_free (m := m) lengths hb F br.inside'.le le' h br.licensed ne k _ _
        (below_shift v a) (below_shift v b) ?_ ?_ ?_ r
      · rw [lft_shift, length_pow lengths]
        have := mul_le_mul_of_nonneg_left eu pk.le
        linarith
      · rw [lft_shift, length_pow lengths]
        have h₁ := mul_le_mul_of_nonneg_left zw pk.le
        have h₂ := mul_le_mul_of_nonneg_left br.top' pk.le
        linarith
      · simp only [shift, eq]
  apply nofam
  refine ⟨uz,?_,?_⟩
  · intro Q hQ
    rcases Finset.mem_insert.mp hQ with rfl | h
    · exact ⟨br.start.le.trans eu,zw.trans br.endγ⟩
    · exact base.inside Q h
  · intro C hC D hD ne k A B a b x y eq r
    rcases Finset.mem_insert.mp hC with rfl | hC'
    · rcases Finset.mem_insert.mp hD with rfl | hD
      · exact ne rfl
      · have l : lft ell A = lft ell B := by simp only [lft, eq]
        exact against D hD k B A b a (by rwa [← l]) (by rwa [← l]) eq.symm (symm _ _ r)
    · rcases Finset.mem_insert.mp hD with rfl | hD'
      · exact against C hC' k A B a b x y eq r
      · exact base.free C hC' D hD' ne k A B a b x y eq r

/-- Free families have bounded size. -/
theorem family_bound (letter : Fin n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (refl : ∀ a, R a a) :
    ∃ K, ∀ lo hi S, Family sigma beta ell R lo hi S → S.card ≤ K := by
  classical
  have expands := pisot.2.1
  have hb := zero_lt_one.trans expands
  obtain ⟨I,fI,H,B,B0,cutB,decay,fin,_,_⟩ := contracted_data sigma letter pisot lengths
  let roof := ∑ a : Fin n, ell a
  have cap (a : Fin n) : ell a ≤ roof :=
    Finset.single_le_sum (fun b _ => (lengths.1 b).le) (Finset.mem_univ a)
  let U : Finset (Tile n) := Finset.univ ×ˢ (fin roof (2*(1+B))).toFinset
  refine ⟨U.card,fun lo hi S F => ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨P₀,hP₀⟩
  · simp
  choose Md hMd using decay
  let m := S.sup fun P => Md P.2
  have small : ∀ P ∈ S, ‖H ((sigma.mat^m) *ᵥ P.2)‖ ≤ 1 := fun P hP =>
    hMd P.2 m (Finset.le_sup (f := fun P => Md P.2) hP)
  have size (A : Tile n) (h : ∃ P ∈ S, Below sigma m P A) : ‖H A.2‖ ≤ 1+B := by
    obtain ⟨P,hP,i,hi,rfl⟩ := h
    simp only [map_add]
    exact (norm_add_le _ _).trans (add_le_add (small P hP) (cutB _ _ _))
  have h₂ : beta^m*lo < beta^m*hi := mul_lt_mul_of_pos_left F.room (pow_pos hb m)
  obtain ⟨p₁,p₂,p₃⟩ := tileAt_spec (m := m) lengths hb F le_rfl h₂ hP₀
  obtain ⟨a,ha⟩ : ∃ a, tileAt sigma ell m (beta^m*lo) P₀ = a := ⟨_,rfl⟩
  rw [ha] at p₁ p₂ p₃
  rw [← cfg_card lengths expands refl F (m := m) le_rfl h₂]
  have inj : Function.Injective (shift (-a.2) : Tile n → Tile n) := by
    intro x y h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp only [shift] at h₁ h₂
    exact Prod.ext h₁ (add_right_cancel h₂)
  rw [← Finset.card_image_of_injective _ inj]
  apply Finset.card_le_card
  intro A hA
  obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨P,hP,q₁,q₂,q₃⟩ := (mem_cfg lengths hb F le_rfl h₂ Q).mp hQ
  refine Finset.mem_product.mpr ⟨Finset.mem_univ _,?_⟩
  rw [Set.Finite.mem_toFinset]
  have cQ := cap Q.1
  have cA := cap a.1
  have e : Q.2 + -a.2 = Q.2 - a.2 := by abel
  simp only [shift, e]
  refine ⟨?_,?_⟩
  · rw [length_sub, abs_le]
    simp only [lft, rgt] at q₂ q₃ p₂ p₃
    constructor <;> linarith
  · rw [map_sub]
    have := norm_sub_le (H Q.2) (H a.2)
    linarith [size Q ⟨P,hP,q₁⟩,size a ⟨P₀,hP₀,p₁⟩]

/-- One of finitely many tiles meets `γ` in every part of some interval. -/
theorem dense_choice (hb : 0 < beta) (γ : Tile n) (N : Finset (Tile n)) :
    ∀ x y : ℝ, x < y → (∀ u z, x ≤ u → u < z → z ≤ y → ∃ α ∈ N, Meet sigma beta ell R u z α γ) →
      ∃ α ∈ N, ∃ x' y', x ≤ x' ∧ x' < y' ∧ y' ≤ y ∧
        ∀ u z, x' ≤ u → u < z → z ≤ y' → Meet sigma beta ell R u z α γ := by
  classical
  induction N using Finset.induction_on with
  | empty =>
    intro x y xy h
    obtain ⟨_,h,_⟩ := h x y le_rfl xy le_rfl
    simp at h
  | insert a N _ ih =>
    intro x y xy h
    by_cases dense : ∀ u z, x ≤ u → u < z → z ≤ y → Meet sigma beta ell R u z a γ
    · exact ⟨a,Finset.mem_insert_self _ _,x,y,le_rfl,xy,le_rfl,dense⟩
    · push Not at dense
      obtain ⟨u,z,xu,uz,zy,none⟩ := dense
      obtain ⟨α,hα,x',y',h₁,h₂,h₃,h₄⟩ := ih u z uz (fun u' z' a₁ a₂ a₃ => by
        obtain ⟨α,hα,m⟩ := h u' z' (xu.trans a₁) a₂ (a₃.trans zy)
        rcases Finset.mem_insert.mp hα with rfl | hα
        · exfalso
          apply none
          exact m.mono hb.le a₁ a₃
        · exact ⟨α,hα,m⟩)
      exact ⟨α,Finset.mem_insert_of_mem hα,x',y',xu.trans h₁,h₂,h₃.trans zy,h₄⟩

set_option maxHeartbeats 1000000 in
/-- If some family has two members, a largest family (chosen among all families,
not built from the given one) has a branch whose two letters meet in every part
of an interval. The two equal states are read in that same largest family. -/
theorem branch_meets (letter : Fin n) (hn : 2 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irr : Irrational beta)
    (lengths : sigma.LengthVec beta ell) (refl : ∀ a, R a a) (symm : ∀ a b, R a b → R b a)
    (F : Family sigma beta ell R lo hi S) (two : 2 ≤ S.card) :
    ∃ (lo hi : ℝ) (S : Finset (Tile n)) (m : ℕ) (e w : ℝ) (v : Fin n → ℤ) (γ α : Tile n) (x y : ℝ),
      Family sigma beta ell R lo hi S ∧ 2 ≤ S.card ∧ Branch sigma beta ell lo hi S m e w v γ ∧
      α ∈ cfg sigma ell S m e ∧ lft ell α = lft ell γ ∧ α ≠ γ ∧ e ≤ x ∧ x < y ∧ y ≤ w ∧
      ∀ u z, x ≤ u → u < z → z ≤ y → Meet sigma beta ell R u z α γ := by
  classical
  have expands := pisot.2.1
  have hb := zero_lt_one.trans expands
  obtain ⟨K,bound⟩ := family_bound (R := R) letter pisot lengths refl
  let Good : ℕ → Prop := fun k => ∃ lo hi S, Family sigma beta ell R lo hi S ∧ S.card = k
  have g₀ : Good S.card := ⟨lo,hi,S,F,rfl⟩
  have le₀ : S.card ≤ K := bound lo hi S F
  let k := Nat.findGreatest Good K
  obtain ⟨lo',hi',S',F',card⟩ : Good k := Nat.findGreatest_spec (P := Good) le₀ g₀
  have big : S.card ≤ k := Nat.le_findGreatest le₀ g₀
  have none : ¬ Good (k+1) := by
    rintro ⟨l,h,X,FX,cX⟩
    have : k+1 ≤ k := Nat.le_findGreatest (P := Good) (by rw [← cX]; exact bound l h X FX) ⟨l,h,X,FX,cX⟩
    omega
  have two' : 2 ≤ S'.card := by omega
  obtain ⟨M,br⟩ := branch_tile letter hn pisot irr lengths refl F' (Finset.card_pos.mp (by omega))
  obtain ⟨e,w,v,γ,br⟩ := br M le_rfl
  have each (u z) (eu : e ≤ u) (uz : u < z) (zw : z ≤ w) :
      ∃ α ∈ (cfg sigma ell S' M e).filter (fun α => lft ell α = lft ell γ ∧ α ≠ γ), Meet sigma beta ell R u z α γ := by
    rcases extend_or_meet lengths hb symm F' br eu uz zw with h | ⟨α,hα,a,b,c⟩
    · exfalso
      refine none ⟨u,z,_,h,?_⟩
      rw [Finset.card_insert_of_notMem br.fresh,
        cfg_card lengths expands refl F' br.inside.le (br.room.trans_le br.top), card]
    · exact ⟨α,Finset.mem_filter.mpr ⟨hα,a,b⟩,c⟩
  obtain ⟨α,hα,x,y,h₁,h₂,h₃,h₄⟩ := dense_choice hb γ _ e w br.room each
  obtain ⟨hα,a,b⟩ := Finset.mem_filter.mp hα
  exact ⟨lo',hi',S',M,e,w,v,γ,α,x,y,F',two',br,hα,a,b,h₁,h₂,h₃,h₄⟩

/-- If every common start is forbidden, exactly one sheet resets: all the
other current tiles started earlier and are the same in both equal states. -/
theorem one_sided (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (F : Family sigma beta ell (fun _ _ => True) lo hi S) {m : ℕ} {e w : ℝ} {v : Fin n → ℤ}
    {γ α : Tile n} (br : Branch sigma beta ell lo hi S m e w v γ)
    (hα : α ∈ cfg sigma ell S m e) (same : α.2 = γ.2) (δ : Tile n)
    (hδ : δ ∈ cfg sigma ell S m e) (ne : δ ≠ α) :
    lft ell δ < e ∧ shift v δ ∈ cfg sigma ell S m (e + observedLength ell v) := by
  rcases br.kept δ hδ with h | h
  · exfalso
    have top := br.room.trans_le br.top
    have hαe : lft ell α = e := by have := br.start; simp only [lft] at this ⊢; rw [same, this]
    obtain ⟨P,hP,p₁,p₂,p₃⟩ := (mem_cfg lengths hb F br.inside.le top δ).mp hδ
    obtain ⟨Q,hQ,q₁,q₂,q₃⟩ := (mem_cfg lengths hb F br.inside.le top α).mp hα
    refine F.free_lft pisot lengths hP hQ ?_ p₁ q₁ (by rw [h]; exact br.inside) (by rw [h]; exact top)
      (by rw [h, hαe])
    rintro rfl
    exact ne (below_unique lengths p₁ q₁ p₂ p₃ q₂ q₃)
  · exact h

/-- The two actual letters of a realized class form a free family. Both lie in
one literal word and the displacement is the same-letter return anchor. -/
theorem placed_return_family (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (refl : ∀ a, R a a) (symm : ∀ a b, R a b → R b a)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T)
    (bad : ∀ a ∈ T, a.2.2 = 0 → ¬ R a.1 a.2.1)
    (o : Overlap n) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o) :
    ∃ (d : ℕ) (root : Fin n) (i j r s : Fin (sigma.iter d root).length) (P Q : Tile n) (lo hi : ℝ),
      (sigma.iter d root).get r = (sigma.iter d root).get s ∧
      P = ((sigma.iter d root).get i, cut (sigma.iter d root) i) ∧
      Q = ((sigma.iter d root).get j, cut (sigma.iter d root) j +
        (cut (sigma.iter d root) s - cut (sigma.iter d root) r)) ∧
      P.1 = o.1 ∧ Q.1 = o.2.1 ∧ lft ell Q = lft ell P + o.2.2 ∧
      lo = max (lft ell P) (lft ell Q) ∧ hi = min (rgt ell P) (rgt ell Q) ∧
      P ≠ Q ∧ Family sigma beta ell R lo hi (open Classical in {P,Q}) := by
  classical
  have initial := trap.overlap o ho
  obtain ⟨d,root,i,j,r,s,hi,hj,hr,hs,same,x,y,off,_⟩ := id real
  obtain ⟨W,hW⟩ : ∃ W, sigma.iter d root = W := ⟨_,rfl⟩
  simp only [hW] at hi hj hr hs same x y off
  let P : Tile n := (W[i], cut W i)
  let Q : Tile n := (W[j], cut W j + (cut W s - cut W r))
  have lP : lft ell P = pos ell W i := by simp only [lft, P, pos_cut]
  have lQ : lft ell Q = lft ell P + o.2.2 := by
    simp only [lft, P, Q, length_add, length_sub, ← pos_cut]
    rw [off]; ring
  have eP : ell P.1 = ell o.1 := by simp only [P]; rw [x]
  have eQ : ell Q.1 = ell o.2.1 := by simp only [Q]; rw [y]
  have inside (m : ℕ) : ∀ c ∈ wordIter (sigma.trapSub beta ell) m o, c ∈ T := by
    induction m with
    | zero => intro c hc; simp only [wordIter, List.mem_singleton] at hc; exact hc ▸ ho
    | succ m ih =>
      intro c hc
      obtain ⟨b,hb',hc⟩ := List.mem_flatMap.mp hc
      exact trap.closed b (ih b hb') c (sigma.trapSub_mem lengths hb (trap.overlap b (ih b hb')) hc)
  have P1 : P.1 = o.1 := x.symm
  have Q1 : Q.1 = o.2.1 := y.symm
  have hit (m : ℕ) (A B : Tile n) (a : Below sigma m P A) (b : Below sigma m Q B)
      (e : A.2 = B.2) : ¬ R A.1 B.1 := by
    obtain ⟨pairs,complete,_,labels⟩ := indexed_literal_sweep_every_depth sigma lengths hb o initial m
    obtain ⟨p,hp,rfl⟩ := a
    obtain ⟨q,hq,rfl⟩ := b
    have l := lft_index lengths m P p (sigma.iter m P.1)[p]
    have l' := lft_index lengths m Q q (sigma.iter m Q.1)[q]
    simp only [lft] at l l'
    simp only at e
    rw [e] at l
    rw [l] at l'
    simp only [P1] at hp l' ⊢
    simp only [Q1] at hq l' ⊢
    simp only [lft] at lQ
    let z : Pair (sigma.iter m o.1) (sigma.iter m o.2.1) := (⟨p,hp⟩,⟨q,hq⟩)
    have flat : (OrderedSourceRefinement.read ell (beta^m*o.2.2) z).2.2 = 0 := by
      simp only [OrderedSourceRefinement.read, z]
      rw [lQ] at l'
      linarith
    have legal : IsOverlap ell (OrderedSourceRefinement.read ell (beta^m*o.2.2) z) := by
      refine ⟨?_,?_⟩
      · rw [flat]; exact lengths.1 _
      · rw [flat]; linarith [lengths.1 (OrderedSourceRefinement.read ell (beta^m*o.2.2) z).2.1]
    have inT : OrderedSourceRefinement.read ell (beta^m*o.2.2) z ∈ T := by
      apply inside m
      rw [← labels]
      exact List.mem_map.mpr ⟨⟨z,legal⟩,complete _,rfl⟩
    exact bad _ inT flat
  have ne : P ≠ Q := by
    intro h
    have z : o.2.2 = 0 := by rw [← h] at lQ; linarith
    refine bad o ho z ?_
    rw [← P1, ← Q1, h]
    exact refl _
  subst hW
  refine ⟨d,root,⟨i,hi⟩,⟨j,hj⟩,⟨r,hr⟩,⟨s,hs⟩,P,Q,max (lft ell P) (lft ell Q),
    min (rgt ell P) (rgt ell Q),same,rfl,rfl,P1,Q1,lQ,rfl,rfl,ne,?_⟩
  have rP : rgt ell P = lft ell P + ell o.1 := by rw [← eP]; rfl
  have rQ : rgt ell Q = lft ell Q + ell o.2.1 := by rw [← eQ]; rfl
  have p₁ := lengths.1 o.1
  have p₂ := lengths.1 o.2.1
  refine ⟨?_,?_,?_⟩
  · rw [rP, rQ, lQ]
    exact max_lt (lt_min (by linarith) (by linarith [initial.2]))
      (lt_min (by linarith [initial.1]) (by linarith))
  · intro Z hZ
    rcases Finset.mem_insert.mp hZ with rfl | hZ
    · exact ⟨le_max_left _ _,min_le_left _ _⟩
    · rw [Finset.mem_singleton.mp hZ]
      exact ⟨le_max_right _ _,min_le_right _ _⟩
  · intro C hC D hD nCD m A B a b _ _ e
    rcases Finset.mem_insert.mp hC with hC | hC <;> rcases Finset.mem_insert.mp hD with hD | hD
    · exact absurd (hC.trans hD.symm) nCD
    · rw [hC] at a; rw [Finset.mem_singleton.mp hD] at b
      exact hit m A B a b e
    · rw [Finset.mem_singleton.mp hC] at a; rw [hD] at b
      exact fun h => hit m B A b a e.symm (symm _ _ h)
    · exact absurd ((Finset.mem_singleton.mp hC).trans (Finset.mem_singleton.mp hD).symm) nCD

/-- Projection to the original indexed return-family statement. -/
theorem return_family (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (refl : ∀ a, R a a) (symm : ∀ a b, R a b → R b a)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T)
    (bad : ∀ a ∈ T, a.2.2 = 0 → ¬ R a.1 a.2.1)
    (o : Overlap n) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o) :
    ∃ (d : ℕ) (root : Fin n) (i j r s : Fin (sigma.iter d root).length) (P Q : Tile n) (lo hi : ℝ),
      (sigma.iter d root).get r = (sigma.iter d root).get s ∧
      P = ((sigma.iter d root).get i, cut (sigma.iter d root) i) ∧
      Q = ((sigma.iter d root).get j, cut (sigma.iter d root) j +
        (cut (sigma.iter d root) s - cut (sigma.iter d root) r)) ∧
      P ≠ Q ∧ Family sigma beta ell R lo hi (open Classical in {P,Q}) := by
  obtain ⟨d,root,i,j,r,s,P,Q,lo,hi,eq,left,right,_,_,_,_,_,ne,F⟩ :=
    placed_return_family lengths hb refl symm trap bad o ho real
  exact ⟨d,root,i,j,r,s,P,Q,lo,hi,eq,left,right,ne,F⟩

/-- On the actual return pair itself, at every deep level: two equal reset
states have different next letters, and either these letters meet on the given
interval or the three actual tiles are mutually free there. -/
theorem return_row_branches (hn : 2 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irr : Irrational beta)
    (lengths : sigma.LengthVec beta ell) (refl : ∀ a, R a a) (symm : ∀ a b, R a b → R b a)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T)
    (bad : ∀ a ∈ T, a.2.2 = 0 → ¬ R a.1 a.2.1)
    (o : Overlap n) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o) :
    ∃ (d : ℕ) (root : Fin n) (i j r s : Fin (sigma.iter d root).length) (P Q : Tile n) (lo hi : ℝ)
      (M : ℕ), (sigma.iter d root).get r = (sigma.iter d root).get s ∧
      P = ((sigma.iter d root).get i, cut (sigma.iter d root) i) ∧
      Q = ((sigma.iter d root).get j, cut (sigma.iter d root) j +
        (cut (sigma.iter d root) s - cut (sigma.iter d root) r)) ∧
      ∀ m, M ≤ m → ∃ e w v γ, Branch sigma beta ell lo hi (open Classical in {P,Q}) m e w v γ ∧
        ∀ u z, e ≤ u → u < z → z ≤ w →
          Family sigma beta ell R u z (open Classical in insert γ (cfg sigma ell {P,Q} m e)) ∨
          ∃ α ∈ cfg sigma ell (open Classical in {P,Q}) m e, lft ell α = lft ell γ ∧ α ≠ γ ∧
            Meet sigma beta ell R u z α γ := by
  classical
  have hb := zero_lt_one.trans pisot.2.1
  obtain ⟨d,root,i,j,r,s,P,Q,lo,hi,same,hP,hQ,_,F⟩ := return_family lengths hb refl symm trap bad o ho real
  obtain ⟨M,br⟩ := branch_tile o.1 hn pisot irr lengths refl F ⟨P,Finset.mem_insert_self _ _⟩
  refine ⟨d,root,i,j,r,s,P,Q,lo,hi,M,same,hP,hQ,fun m hm => ?_⟩
  obtain ⟨e,w,v,γ,b⟩ := br m hm
  exact ⟨e,w,v,γ,b,fun u z h₁ h₂ h₃ => extend_or_meet lengths hb symm F b h₁ h₂ h₃⟩

/-- Letter form: a realized class forces two different placed letters `(a,0)` and `(c,g)` at one
start, `g` a length-zero ghost, whose images have allowed common cuts in every part of an
interval: the cut `i` of `σᵐ a` is the cut `j` of `σᵐ c` moved by `Mᵐ g`. When `ℓ` separates
integer vectors, `g = 0`, `a ≠ c` and `i = j`. With `R = (· = ·)` the tiles at the common cuts
are equal. -/
theorem forced_letters (hn : 2 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irr : Irrational beta)
    (lengths : sigma.LengthVec beta ell) (refl : ∀ a, R a a) (symm : ∀ a b, R a b → R b a)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T)
    (bad : ∀ a ∈ T, a.2.2 = 0 → ¬ R a.1 a.2.1)
    (o : Overlap n) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o) :
    ∃ (a c : Fin n) (g : Fin n → ℤ) (x y : ℝ), observedLength ell g = 0 ∧ ((a, 0) : Tile n) ≠ (c, g) ∧
      0 ≤ x ∧ x < y ∧ y ≤ min (ell a) (ell c) ∧
      ∀ u z, x ≤ u → u < z → z ≤ y → ∃ (m i j : ℕ) (hi : i < (sigma.iter m a).length)
        (hj : j < (sigma.iter m c).length),
        cut (sigma.iter m a) i = (sigma.mat^m) *ᵥ g + cut (sigma.iter m c) j ∧
        beta^m*u < pos ell (sigma.iter m a) i ∧ pos ell (sigma.iter m a) i < beta^m*z ∧
        R (sigma.iter m a)[i] (sigma.iter m c)[j] := by
  classical
  have hb := zero_lt_one.trans pisot.2.1
  obtain ⟨d,root,i,j,r,s,P,Q,lo,hi,_,_,_,ne,F⟩ := return_family lengths hb refl symm trap bad o ho real
  obtain ⟨lo',hi',S,m,e,w,v,γ,α,x,y,F',_,br,hα,same,differ,ex,xy,yw,meet⟩ :=
    branch_meets o.1 hn pisot irr lengths refl symm F (by rw [Finset.card_pair ne])
  have eγ : observedLength ell γ.2 = e := br.start
  have lα : lft ell α = e := same.trans br.start
  have eα : observedLength ell α.2 = e := lα
  have endα := br.ends α hα
  have endγ := br.endγ
  simp only [rgt] at endα endγ
  rw [eα] at endα
  rw [eγ] at endγ
  refine ⟨α.1,γ.1,γ.2 - α.2,x-e,y-e,by rw [length_sub, eα, eγ, sub_self],?_,by linarith,by linarith,
    le_min (by linarith) (by linarith),fun u z h₁ h₂ h₃ => ?_⟩
  · intro h
    apply differ
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp only at h₁ h₂
    exact Prod.ext h₁ (sub_eq_zero.mp h₂.symm).symm
  obtain ⟨k,A,B,⟨p,hp,hA⟩,⟨q,hq,hB⟩,l₁,l₂,l₃,l₄⟩ := meet (e+u) (e+z) (by linarith) (by linarith) (by linarith)
  rw [hA] at l₁ l₂ l₃ l₄
  rw [hB] at l₃ l₄
  simp only at l₃ l₄
  have cuts : cut (sigma.iter k α.1) p = (sigma.mat^k) *ᵥ (γ.2 - α.2) + cut (sigma.iter k γ.1) q := by
    rw [Matrix.mulVec_sub]
    have h := congrArg (fun z => z - (sigma.mat^k) *ᵥ α.2) l₃
    simp only [add_sub_cancel_left] at h
    rw [h]; abel
  rw [lft_index lengths] at l₁ l₂
  rw [lα] at l₁ l₂
  exact ⟨k,p,q,hp,hq,cuts,by linarith,by linarith,l₄⟩

end Branch

end PisotSpec.ResetBranching
