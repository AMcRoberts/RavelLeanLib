import Foundations.Substitutions.Dynamics.RightCorridor

/-! One chart around the old lap centre.

`Itin` packages every fact of one replayed itinerary, so that all statements
below are about the same four indexed lines. The signed distance to the centre,
times `beta^k - 1`, is `ctr`. A lap multiplies it by `beta^k`. Contacts and common
tiles both scale about this one centre, so a contact avoids a common tile at
every relative lap. The whole right side reduces to one fundamental interval. -/

namespace PisotSpec.CentreChart

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance RareJointZero ResetBranching ForkPersistence ForkItinerary LapCentres
open CentreExclusion RightCorridor

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

/-- All facts of one replayed itinerary on the pair `P,Q`. -/
structure Itin (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ) (P Q : Tile n) (B lo hi : ℝ) (m k : ℕ)
    (X Y X' Y' : Tile n) (g : ℕ → Rec n) (U U' : List (Fin n)) (D : Fin n → ℤ) : Prop where
  ne : P ≠ Q
  family : Family sigma beta ell (fun _ _ => True) lo hi (open Classical in {P,Q})
  k0 : 0 < k
  arms : X = P ∧ Y = Q ∨ X = Q ∧ Y = P
  arms' : X' = P ∧ Y' = Q ∨ X' = Q ∧ Y' = P
  lap : (sigma.mat^k) *ᵥ D - D = ab U - ab U'
  short : len ell U < (beta^k-1)*B
  adv : ∀ N, Adv sigma ell (m+N*k) X Y X' Y' (g N)
  covers : ∀ N, Covers ell B (g N)
  room : ∀ N, Room beta ell lo hi B (m+N*k) (g N)
  collar : ∀ N, SameCollar ell B (g 0) (g N)
  link : ∀ N, LinkW sigma k (g N) (g (N+1)) U U'
  disp : ∀ N, (g N).y - (g N).x = D
  laps : ∀ N, D = (sigma.mat^(N*k)) *ᵥ D + (ab (laps sigma k U' N) - ab (laps sigma k U N))
  past : ∀ N Z Z', Z <:+ ForkItinerary.laps sigma k U N → Z' <:+ ForkItinerary.laps sigma k U' N → ab Z' - ab Z ≠ D

theorem itin_exists (hn : 2 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T)
    (noSeam : ∀ a ∈ T, a.2.2 ≠ 0)
    (o : Overlap n) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o) (B₀ : ℝ) :
    ∃ (d : ℕ) (root : Fin n) (i j r s : Fin (sigma.iter d root).length) (P Q : Tile n) (B lo hi : ℝ),
      (sigma.iter d root).get r = (sigma.iter d root).get s ∧
      P = ((sigma.iter d root).get i, cut (sigma.iter d root) i) ∧
      Q = ((sigma.iter d root).get j, cut (sigma.iter d root) j +
        (cut (sigma.iter d root) s - cut (sigma.iter d root) r)) ∧ B₀ ≤ B ∧
      ∀ D₀, ∃ m k X Y X' Y' g U U' D, D₀ ≤ m ∧
        Itin sigma beta ell P Q B lo hi m k X Y X' Y' g U U' D := by
  classical
  obtain ⟨d,root,i,j,r,s,P,Q,B,lo,hi,same,hP,hQ,hB,PQ,F,main⟩ :=
    replay hn pisot irreducible lengths trap noSeam o ho real B₀
  refine ⟨d,root,i,j,r,s,P,Q,B,lo,hi,same,hP,hQ,hB,fun D₀ => ?_⟩
  obtain ⟨m,k,X,Y,X',Y',g,U,U',hm,k0,hXY,hXY',UU,sU,eqn,run⟩ := main D₀
  exact ⟨m,k,X,Y,X',Y',g,U,U',_,hm,⟨PQ,F,k0,hXY,hXY',eqn,UU.trans sU,fun N => (run N).1,fun N => (run N).2.1,
    fun N => (run N).2.2.1,fun N => (run N).2.2.2.1,fun N => (run N).2.2.2.2.1,
    fun N => (run N).2.2.2.1.2.2.2.2.symm,fun N => (run N).2.2.2.2.2.2.1,fun N => (run N).2.2.2.2.2.2.2⟩⟩

/-- Distance to the lap centre, times `beta^k - 1`. -/
noncomputable def ctr (beta : ℝ) (ell : Fin n → ℝ) (k : ℕ) (U : List (Fin n)) (E : Fin n → ℤ) : ℝ :=
  (beta^k-1) * observedLength ell E - len ell U

/-- One of the four lines, at every lap, in the fork coordinate. -/
structure Track (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ) (k : ℕ) (U : List (Fin n)) (B : ℝ)
    (w : ℕ → List (Fin n)) (O : Fin n → ℤ) : Prop where
  flat : ∀ b j, ∃ L, (w b).flatMap (sigma.iter (j*k)) = L ++ w (b+j) ∧
    (sigma.mat^(j*k)) *ᵥ O + ab L = ab (laps sigma k U j) + O
  neg : observedLength ell O ≤ 0
  same : ∀ b, capw ell B (w 0) = capw ell B (w b)
  cov : ∀ b, B ≤ len ell (w b)

variable {P Q X Y X' Y' : Tile n} {B lo hi : ℝ} {m k : ℕ} {g : ℕ → Rec n} {U U' : List (Fin n)} {D : Fin n → ℤ}

theorem Itin.big (expands : 1 < beta) (I : Itin sigma beta ell P Q B lo hi m k X Y X' Y' g U U' D) : 1 < beta^k :=
  one_lt_pow₀ expands (Nat.pos_iff_ne_zero.mp I.k0)

theorem Itin.negD (I : Itin sigma beta ell P Q B lo hi m k X Y X' Y' g U U' D) : observedLength ell D ≤ 0 := by
  rw [← I.disp 0, length_sub]; linarith [(I.adv 0).lt]

theorem zero_len (ell : Fin n → ℝ) : observedLength ell (0 : Fin n → ℤ) = 0 := by
  rw [show (0 : Fin n → ℤ) = ab [] from ab_nil.symm, ← len_ab, len_nil]

theorem Itin.links (I : Itin sigma beta ell P Q B lo hi m k X Y X' Y' g U U' D) (b j : ℕ) :
    LinkW sigma (j*k) (g b) (g (b+j)) (ForkItinerary.laps sigma k U j) (ForkItinerary.laps sigma k U' j) :=
  laps_link (g := fun i => g (b+i)) (fun i => I.link (b+i)) j

/-- The four tracks: `τ,τ'` started at `0`, `υ,υ'` started at `D`. -/
theorem Itin.tracks (I : Itin sigma beta ell P Q B lo hi m k X Y X' Y' g U U' D) :
    Track sigma beta ell k U B (fun N => (g N).τ) 0 ∧ Track sigma beta ell k U B (fun N => (g N).τ') 0 ∧
      Track sigma beta ell k U B (fun N => (g N).υ) D ∧ Track sigma beta ell k U B (fun N => (g N).υ') D := by
  have oA (j : ℕ) : (sigma.mat^(j*k)) *ᵥ (0 : Fin n → ℤ) + ab (ForkItinerary.laps sigma k U j) =
      ab (ForkItinerary.laps sigma k U j) + 0 := by rw [Matrix.mulVec_zero]; abel
  have oB (j : ℕ) : (sigma.mat^(j*k)) *ᵥ D + ab (ForkItinerary.laps sigma k U' j) =
      ab (ForkItinerary.laps sigma k U j) + D := by nth_rewrite 2 [I.laps j]; abel
  exact ⟨⟨fun b j => ⟨_,(I.links b j).2.2.2.1,oA j⟩,(zero_len ell).le,fun b => (I.collar b).1,fun b => (I.covers b).1⟩,
    ⟨fun b j => ⟨_,(I.links b j).2.2.2.2.1,oA j⟩,(zero_len ell).le,fun b => (I.collar b).2.1,fun b => (I.covers b).2.1⟩,
    ⟨fun b j => ⟨_,(I.links b j).2.2.2.2.2.1,oB j⟩,I.negD,fun b => (I.collar b).2.2.1,fun b => (I.covers b).2.2.1⟩,
    ⟨fun b j => ⟨_,(I.links b j).2.2.2.2.2.2,oB j⟩,I.negD,fun b => (I.collar b).2.2.2.1,fun b => (I.covers b).2.2.2⟩⟩

/-- The original pairs have no common cut, in the growing window. -/
theorem Itin.orig (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (I : Itin sigma beta ell P Q B lo hi m k X Y X' Y' g U U' D) (N : ℕ) (E : Fin n → ℤ)
    (W : Win sigma beta ell k U B N E) :
    ¬ (Cuts (g N).τ 0 E ∧ Cuts (g N).υ D E) ∧ ¬ (Cuts (g N).τ' 0 E ∧ Cuts (g N).υ' D E) := by
  classical
  have inS (Z : Tile n) (h : Z = P ∨ Z = Q) : Z ∈ ({P,Q} : Finset (Tile n)) := by
    rw [Finset.mem_insert, Finset.mem_singleton]; exact h
  have arms (X Y : Tile n) (h : X = P ∧ Y = Q ∨ X = Q ∧ Y = P) :
      X ∈ ({P,Q} : Finset (Tile n)) ∧ Y ∈ ({P,Q} : Finset (Tile n)) ∧ X ≠ Y := by
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨inS _ (Or.inl rfl),inS _ (Or.inr rfl),I.ne⟩
    · exact ⟨inS _ (Or.inr rfl),inS _ (Or.inl rfl),I.ne.symm⟩
  obtain ⟨hX,hY,ne⟩ := arms X Y I.arms
  obtain ⟨hX',hY',ne'⟩ := arms X' Y' I.arms'
  have room := I.room 0
  rw [zero_mul, add_zero] at room
  obtain ⟨s₁,s₂,s₃,s₄,_⟩ := I.adv N
  have l := I.links 0 N
  rw [zero_add] at l
  have p₁ := congrArg (observedLength ell) l.2.1
  have p₂ := congrArg (observedLength ell) l.1
  rw [length_add, length_pow lengths] at p₁
  rw [length_pow lengths] at p₂
  have pN := pow_pos hb (N*k)
  have t₁ := mul_le_mul_of_nonneg_left room.2.2.1 pN.le
  have t₂ := mul_le_mul_of_nonneg_left room.2.2.2 pN.le
  have e : beta^(m+N*k) = beta^(N*k) * beta^m := by rw [pow_add, mul_comm]
  have R := I.room N
  constructor
  · rintro ⟨a,b⟩
    refine row_free lengths hb I.family hX hY ne s₁ s₂ a (by rw [I.disp]; exact b) R.1 ?_
    rw [e, mul_assoc, p₁]
    linarith [W.2]
  · rintro ⟨a,b⟩
    refine row_free lengths hb I.family hX' hY' ne' s₃ s₄ a ?_ (by rw [length_add]; exact R.2.1) ?_
    · rw [add_sub_add_right_eq_sub, I.disp]; exact b
    · rw [length_add, e, mul_assoc, p₁, p₂]
      linarith [W.2]

/-- A shared cut of one advancing and one retained line, from the same or from
different occurrences, is not left of the centre. -/
theorem Itin.contact_right (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (I : Itin sigma beta ell P Q B lo hi m k X Y X' Y' g U U' D) {w w' : List (Fin n)}
    (hw : w = (g 0).τ ∨ w = (g 0).τ') (hw' : w' = (g 0).υ ∨ w' = (g 0).υ') {E : Fin n → ℤ}
    (c : Cuts w 0 E) (c' : Cuts w' D E) : 0 ≤ ctr beta ell k U E := by
  by_contra! lt
  obtain ⟨Z,z,rfl⟩ := c
  obtain ⟨Z',z',e⟩ := c'
  rw [zero_add] at e lt
  unfold ctr at lt
  rw [← len_ab] at lt
  refine left_free lengths (zero_lt_one.trans expands) (I.big expands) (w := w) (w' := w') ?_ I.laps I.past z z'
    (by linarith) (by rw [e]; abel)
  intro j
  have l := I.links 0 j
  rw [zero_add] at l
  obtain ⟨_,_,_,x₁,x₂,x₃,x₄⟩ := l
  obtain ⟨_,_,_,_,_,_,_,_,b,t,t',_,_,_,eυ,eυ',_,hl⟩ := I.adv j
  have hl' : -observedLength ell D < ell b := by
    rw [← I.disp j, length_sub]; linarith
  rw [eυ] at x₃
  rw [eυ'] at x₄
  rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl
  · exact ⟨_,b,t,x₁,x₃,hl'⟩
  · exact ⟨_,b,t',x₁,x₄,hl'⟩
  · exact ⟨_,b,t,x₂,x₃,hl'⟩
  · exact ⟨_,b,t',x₂,x₄,hl'⟩

theorem laps_ctr (lengths : sigma.LengthVec beta ell) {k : ℕ} (_big : 1 < beta^k) (U : List (Fin n)) (j : ℕ) (E : Fin n → ℤ) :
    ctr beta ell k U ((sigma.mat^(j*k)) *ᵥ E - ab (laps sigma k U j)) = beta^(j*k) * ctr beta ell k U E := by
  unfold ctr
  rw [length_sub, length_pow lengths, ← len_ab]
  have := laps_len lengths k U j
  linear_combination -this

/-- A cut inside the collar is there at every lap. -/
theorem Track.cut_at (lengths : sigma.LengthVec beta ell) {w : ℕ → List (Fin n)} {O E : Fin n → ℤ}
    (t : Track sigma beta ell k U B w O) (c : Cuts (w 0) O E)
    (in_room : observedLength ell E - observedLength ell O ≤ B) (b : ℕ) : Cuts (w b) O E := by
  obtain ⟨Z,z,rfl⟩ := c
  refine ⟨Z,?_,rfl⟩
  rw [length_add, ← len_ab] at in_room
  refine List.IsPrefix.trans ?_ (capw_prefix ell B (w b))
  rw [← t.same b]
  exact prefix_of_len lengths.1 z (capw_prefix _ _ _) (by linarith [capw_len (t.cov 0)])

theorem Track.tile_at (lengths : sigma.LengthVec beta ell) {w : ℕ → List (Fin n)} {O E : Fin n → ℤ} {l : Fin n}
    (t : Track sigma beta ell k U B w O) (c : TileAt (w 0) O l E)
    (in_room : observedLength ell E + ell l - observedLength ell O ≤ B) (b : ℕ) : TileAt (w b) O l E := by
  obtain ⟨Z,z,rfl⟩ := c
  refine ⟨Z,?_,rfl⟩
  rw [length_add, ← len_ab] at in_room
  refine List.IsPrefix.trans ?_ (capw_prefix ell B (w b))
  rw [← t.same b]
  refine prefix_of_len lengths.1 z (capw_prefix _ _ _) ?_
  rw [len_append, len_cons, len_nil]
  linarith [capw_len (t.cov 0)]

/-- A cut at or after the centre is carried by every lap. -/
theorem Track.forward (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) (big : 1 < beta^k)
    {w : ℕ → List (Fin n)} {O E : Fin n → ℤ} (t : Track sigma beta ell k U B w O) (b j : ℕ) (c : Cuts (w b) O E)
    (right : 0 ≤ ctr beta ell k U E) :
    Cuts (w (b+j)) O ((sigma.mat^(j*k)) *ᵥ E - ab (laps sigma k U j)) := by
  have pos := lengths.1
  have bk : 0 < beta^k-1 := by linarith
  obtain ⟨L,e,hO⟩ := t.flat b j
  obtain ⟨Z,⟨r,hr⟩,rfl⟩ := c
  have hc := laps_ctr lengths big U j (O + ab Z)
  have pj := pow_pos hb (j*k)
  have nn : 0 ≤ observedLength ell ((sigma.mat^(j*k)) *ᵥ (O + ab Z) - ab (laps sigma k U j)) := by
    have h : 0 ≤ ctr beta ell k U ((sigma.mat^(j*k)) *ᵥ (O + ab Z) - ab (laps sigma k U j)) := by
      rw [hc]; exact mul_nonneg pj.le right
    unfold ctr at h
    by_contra! lt
    nlinarith [len_nonneg pos U, mul_neg_of_pos_of_neg bk lt]
  rw [length_sub, length_pow lengths, length_add, ← len_ab, ← len_ab] at nn
  have l := congrArg (observedLength ell) hO
  rw [length_add, length_add, length_pow lengths, ← len_ab, ← len_ab] at l
  have img : Z.flatMap (sigma.iter (j*k)) <+: L ++ w (b+j) := by
    rw [← e, ← hr]; exact ⟨r.flatMap (sigma.iter (j*k)),by simp⟩
  obtain ⟨Z₁,h₁⟩ : L <+: Z.flatMap (sigma.iter (j*k)) := by
    refine prefix_of_len pos (List.prefix_append _ _) img ?_
    rw [len_image lengths]
    have := t.neg
    nlinarith
  rw [← h₁] at img
  refine ⟨Z₁,(List.prefix_append_right_inj L).mp img,?_⟩
  have a := congrArg ab h₁
  rw [ab_append, ab_flatMap_iter] at a
  rw [Matrix.mulVec_add, ← a]
  have : (sigma.mat^(j*k)) *ᵥ O = ab (laps sigma k U j) + O - ab L := by rw [← hO]; abel
  rw [this]; abel

/-- The main comparison, in one chart. `w₁,w₂` share the cut `E`; `w₁,w₃` share the
tile `l` at `E₀`; `w₃,w₂` is an original pair. Then the cut, moved by any number of
laps, avoids the closed interval of the tile moved by any other number of laps. -/
theorem clash (lengths : sigma.LengthVec beta ell) (expands : 1 < beta) {k : ℕ} (big : 1 < beta^k) {B : ℝ}
    {U : List (Fin n)} {w₁ w₂ w₃ : ℕ → List (Fin n)} {O₁ O₂ O₃ E E₀ : Fin n → ℤ} {l : Fin n}
    (t₁ : Track sigma beta ell k U B w₁ O₁) (t₂ : Track sigma beta ell k U B w₂ O₂) (t₃ : Track sigma beta ell k U B w₃ O₃)
    (diag : ∀ N E, Win sigma beta ell k U B N E → Cuts (w₃ N) O₃ E → Cuts (w₂ N) O₂ E → False)
    (c₁ : Cuts (w₁ 0) O₁ E) (c₂ : Cuts (w₂ 0) O₂ E)
    (r₁ : observedLength ell E - observedLength ell O₁ ≤ B) (r₂ : observedLength ell E - observedLength ell O₂ ≤ B)
    (rE : observedLength ell E < B)
    (right : 0 ≤ ctr beta ell k U E) (s₁ : ∀ b, TileAt (w₁ b) O₁ l E₀) (s₃ : ∀ b, TileAt (w₃ b) O₃ l E₀) (i j : ℕ) :
    ¬ (beta^(j*k) * ctr beta ell k U E₀ ≤ beta^(i*k) * ctr beta ell k U E ∧
      beta^(i*k) * ctr beta ell k U E ≤ beta^(j*k) * (ctr beta ell k U E₀ + (beta^k-1) * ell l)) := by
  rintro ⟨lo,hi⟩
  have hb := zero_lt_one.trans expands
  have pos := lengths.1
  have bk : 0 < beta^k-1 := by linarith
  have f₁ := t₁.forward lengths hb big j i (t₁.cut_at lengths c₁ r₁ j) right
  have f₂ := t₂.forward lengths hb big j i (t₂.cut_at lengths c₂ r₂ j) right
  have a₁ := s₁ i
  have a₃ := s₃ i
  obtain ⟨L₁,e₁,h₁⟩ := t₁.flat i j
  obtain ⟨L₃,e₃,h₃⟩ := t₃.flat i j
  obtain ⟨E₁,hE₁⟩ : ∃ E₁, E₁ = (sigma.mat^(i*k)) *ᵥ E - ab (laps sigma k U i) := ⟨_,rfl⟩
  have hc := laps_ctr lengths big U i E
  rw [← hE₁] at f₁ f₂ hc
  rw [show j+i = i+j by omega] at f₁ f₂
  have Lj := laps_len lengths k U j
  have Lij := laps_len lengths k U (i+j)
  have pi := pow_pos hb (i*k)
  have pj := pow_pos hb (j*k)
  have hc' : (beta^k-1) * observedLength ell E₁ - len ell U = beta^(i*k) * ((beta^k-1) * observedLength ell E - len ell U) := hc
  have nn : 0 ≤ observedLength ell E₁ := by
    have : 0 ≤ beta^(i*k) * ctr beta ell k U E := mul_nonneg pi.le right
    unfold ctr at this
    rw [← hc'] at this
    by_contra! lt
    nlinarith [len_nonneg pos U, mul_neg_of_pos_of_neg bk lt]
  have r : Cuts (w₃ (i+j)) O₃ E₁ := by
    refine transfer lengths e₁ e₃ h₁ h₃ t₃.neg a₁ a₃ f₁ nn ?_ ?_
    · refine le_of_mul_le_mul_left ?_ bk
      rw [← len_ab, mul_add, Lj]
      unfold ctr at lo
      rw [← hc'] at lo
      linarith
    · refine le_of_mul_le_mul_left ?_ bk
      rw [← len_ab, mul_add, Lj]
      unfold ctr at hi
      rw [← hc'] at hi
      linarith
  refine diag (i+j) E₁ ⟨nn,?_⟩ r f₂
  refine lt_of_mul_lt_mul_left ?_ bk.le
  rw [← len_ab, mul_add, Lij]
  have pij : beta^((i+j)*k) = beta^(i*k) * beta^(j*k) := by rw [add_mul, pow_add]
  have one : 1 ≤ beta^(j*k) := one_le_pow₀ expands.le
  unfold ctr at right
  have x := mul_lt_mul_of_pos_left rE (mul_pos bk (mul_pos pi pj))
  have y := mul_nonneg (mul_nonneg pi.le (sub_nonneg.mpr one)) right
  rw [pij]
  nlinarith

/-- A shared cut of C and B, or of A and B'. -/
def Mixed (g : ℕ → Rec n) (D E : Fin n → ℤ) : Prop :=
  Cuts (g 0).τ' 0 E ∧ Cuts (g 0).υ D E ∨ Cuts (g 0).τ 0 E ∧ Cuts (g 0).υ' D E

/-- A labelled tile shared by the two advancing or by the two retained lines. -/
def Common (g : ℕ → Rec n) (D : Fin n → ℤ) (l : Fin n) (E : Fin n → ℤ) : Prop :=
  TileAt (g 0).τ 0 l E ∧ TileAt (g 0).τ' 0 l E ∨ TileAt (g 0).υ D l E ∧ TileAt (g 0).υ' D l E

/-- A common tile present at every lap. -/
def CommonAll (g : ℕ → Rec n) (D : Fin n → ℤ) (l : Fin n) (E : Fin n → ℤ) : Prop :=
  (∀ b, TileAt (g b).τ 0 l E ∧ TileAt (g b).τ' 0 l E) ∨ ∀ b, TileAt (g b).υ D l E ∧ TileAt (g b).υ' D l E

theorem Itin.common_all (lengths : sigma.LengthVec beta ell)
    (I : Itin sigma beta ell P Q B lo hi m k X Y X' Y' g U U' D) {E₀ : Fin n → ℤ} {l : Fin n} (s : Common g D l E₀)
    (q : observedLength ell E₀ + ell l - observedLength ell D ≤ B) : CommonAll g D l E₀ := by
  obtain ⟨tA,tC,tB,tB'⟩ := I.tracks
  have neg := I.negD
  have q0 : observedLength ell E₀ + ell l - observedLength ell (0 : Fin n → ℤ) ≤ B := by
    rw [zero_len]; linarith
  rcases s with ⟨x,y⟩ | ⟨x,y⟩
  · exact Or.inl fun b => ⟨tA.tile_at lengths x q0 b,tC.tile_at lengths y q0 b⟩
  · exact Or.inr fun b => ⟨tB.tile_at lengths x q b,tB'.tile_at lengths y q b⟩

/-- Exact scale restriction: a mixed contact avoids every common tile at every
relative lap. The two exponents are independent. -/
theorem mixed_avoids_common (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (I : Itin sigma beta ell P Q B lo hi m k X Y X' Y' g U U' D) {E E₀ : Fin n → ℤ} {l : Fin n}
    (c : Mixed g D E) (s : CommonAll g D l E₀)
    (r : observedLength ell E - observedLength ell D ≤ B) (rE : observedLength ell E < B) (i j : ℕ) :
    ¬ (beta^(j*k) * ctr beta ell k U E₀ ≤ beta^(i*k) * ctr beta ell k U E ∧
      beta^(i*k) * ctr beta ell k U E ≤ beta^(j*k) * (ctr beta ell k U E₀ + (beta^k-1) * ell l)) := by
  have hb := zero_lt_one.trans expands
  have big := I.big expands
  obtain ⟨tA,tC,tB,tB'⟩ := I.tracks
  have o := I.orig lengths hb
  have z := zero_len ell
  have neg := I.negD
  have r0 : observedLength ell E - observedLength ell (0 : Fin n → ℤ) ≤ B := by rw [z]; linarith
  rcases c with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases s with s | s
  · exact clash lengths expands big tC tB tA (fun N E W u v => (o N E W).1 ⟨u,v⟩) a b r0 r rE
      (I.contact_right lengths expands (Or.inr rfl) (Or.inl rfl) a b) (fun b => (s b).2) (fun b => (s b).1) i j
  · exact clash lengths expands big tB tC tB' (fun N E W u v => (o N E W).2 ⟨v,u⟩) b a r r0 rE
      (I.contact_right lengths expands (Or.inr rfl) (Or.inl rfl) a b) (fun b => (s b).1) (fun b => (s b).2) i j
  · exact clash lengths expands big tA tB' tC (fun N E W u v => (o N E W).2 ⟨u,v⟩) a b r0 r rE
      (I.contact_right lengths expands (Or.inl rfl) (Or.inr rfl) a b) (fun b => (s b).1) (fun b => (s b).2) i j
  · exact clash lengths expands big tB' tA tB (fun N E W u v => (o N E W).1 ⟨v,u⟩) b a r r0 rE
      (I.contact_right lengths expands (Or.inl rfl) (Or.inr rfl) a b) (fun b => (s b).2) (fun b => (s b).1) i j

/-- Reverse restriction. A labelled tile shared by a mixed pair is avoided, at
every relative lap, by the cuts at or after the centre shared by the two
advancing lines, and by those shared by the two retained lines. -/
theorem same_side_avoids_mixed (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (I : Itin sigma beta ell P Q B lo hi m k X Y X' Y' g U U' D) {E E₀ : Fin n → ℤ} {l : Fin n}
    (c : Cuts (g 0).τ 0 E ∧ Cuts (g 0).τ' 0 E ∨ Cuts (g 0).υ D E ∧ Cuts (g 0).υ' D E)
    (s : TileAt (g 0).τ' 0 l E₀ ∧ TileAt (g 0).υ D l E₀ ∨ TileAt (g 0).τ 0 l E₀ ∧ TileAt (g 0).υ' D l E₀)
    (right : 0 ≤ ctr beta ell k U E)
    (r : observedLength ell E - observedLength ell D ≤ B) (rE : observedLength ell E < B)
    (q : observedLength ell E₀ + ell l - observedLength ell D ≤ B) (i j : ℕ) :
    ¬ (beta^(j*k) * ctr beta ell k U E₀ ≤ beta^(i*k) * ctr beta ell k U E ∧
      beta^(i*k) * ctr beta ell k U E ≤ beta^(j*k) * (ctr beta ell k U E₀ + (beta^k-1) * ell l)) := by
  have hb := zero_lt_one.trans expands
  have big := I.big expands
  obtain ⟨tA,tC,tB,tB'⟩ := I.tracks
  have o := I.orig lengths hb
  have z := zero_len ell
  have neg := I.negD
  have r0 : observedLength ell E - observedLength ell (0 : Fin n → ℤ) ≤ B := by rw [z]; linarith
  have q0 : observedLength ell E₀ + ell l - observedLength ell (0 : Fin n → ℤ) ≤ B := by rw [z]; linarith
  rcases c with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases s with ⟨x,y⟩ | ⟨x,y⟩
  · exact clash lengths expands big tC tA tB (fun N E W u v => (o N E W).1 ⟨v,u⟩) b a r0 r0 rE right (tC.tile_at lengths x q0) (tB.tile_at lengths y q) i j
  · exact clash lengths expands big tA tC tB' (fun N E W u v => (o N E W).2 ⟨v,u⟩) a b r0 r0 rE right (tA.tile_at lengths x q0) (tB'.tile_at lengths y q) i j
  · exact clash lengths expands big tB tB' tC (fun N E W u v => (o N E W).2 ⟨u,v⟩) a b r r rE right (tB.tile_at lengths y q) (tC.tile_at lengths x q0) i j
  · exact clash lengths expands big tB' tB tA (fun N E W u v => (o N E W).1 ⟨u,v⟩) b a r r rE right (tB'.tile_at lengths y q) (tA.tile_at lengths x q0) i j

/-- Finite covering test. If the common tiles in the collars cover one interval
`[z, beta^k z]` to the right of the centre, no mixed contact in the collars is
strictly right of the centre. -/
theorem no_mixed_of_cover (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (I : Itin sigma beta ell P Q B lo hi m k X Y X' Y' g U U' D) {z : ℝ} (z0 : 0 < z)
    (cover : ∀ t, z ≤ t → t ≤ beta^k * z → ∃ l E₀, Common g D l E₀ ∧
      observedLength ell E₀ + ell l - observedLength ell D ≤ B ∧
      ctr beta ell k U E₀ ≤ t ∧ t ≤ ctr beta ell k U E₀ + (beta^k-1) * ell l)
    {E : Fin n → ℤ} (c : Mixed g D E) (r : observedLength ell E - observedLength ell D ≤ B)
    (rE : observedLength ell E < B) : ctr beta ell k U E ≤ 0 := by
  by_contra! s0
  have big := I.big expands
  have b0 := zero_lt_one.trans big
  obtain ⟨p,hp₁,hp₂⟩ := exists_mem_Ico_zpow (div_pos s0 z0) big
  rw [le_div_iff₀ z0] at hp₁
  rw [div_lt_iff₀ z0] at hp₂
  have pw (j : ℕ) : beta^(j*k) = (beta^k)^j := by rw [mul_comm, pow_mul]
  obtain ⟨i,j,hij⟩ : ∃ i j : ℕ, p = j - i := by
    rcases Int.eq_nat_or_neg p with ⟨a,rfl | rfl⟩
    · exact ⟨0,a,by simp⟩
    · exact ⟨a,0,by simp⟩
  obtain ⟨t,ht⟩ : ∃ t, t = (beta^k)^i * ctr beta ell k U E / (beta^k)^j := ⟨_,rfl⟩
  have pj : 0 < (beta^k)^j := pow_pos b0 j
  have pi : 0 < (beta^k)^i := pow_pos b0 i
  have tj : (beta^k)^j * t = (beta^k)^i * ctr beta ell k U E := by rw [ht]; field_simp
  have zp : (beta^k)^p = (beta^k)^j / (beta^k)^i := by
    rw [hij, zpow_sub₀ b0.ne', zpow_natCast, zpow_natCast]
  have h₁ : z ≤ t := by
    rw [zp] at hp₁
    refine le_of_mul_le_mul_left ?_ pj
    rw [tj]
    have := mul_le_mul_of_nonneg_left hp₁ pi.le
    calc (beta^k)^j * z = (beta^k)^i * ((beta^k)^j / (beta^k)^i * z) := by field_simp
      _ ≤ _ := this
  have h₂ : t ≤ beta^k * z := by
    rw [zpow_add₀ b0.ne', zpow_one, zp] at hp₂
    refine le_of_mul_le_mul_left ?_ pj
    rw [tj]
    have := mul_le_mul_of_nonneg_left hp₂.le pi.le
    calc (beta^k)^i * ctr beta ell k U E ≤ (beta^k)^i * ((beta^k)^j / (beta^k)^i * beta^k * z) := this
      _ = (beta^k)^j * (beta^k * z) := by field_simp
  obtain ⟨l,E₀,s,q,x,y⟩ := cover t h₁ h₂
  refine mixed_avoids_common lengths expands I c (I.common_all lengths s q) r rE i j ⟨?_,?_⟩
  · rw [pw, pw, ← tj]; exact mul_le_mul_of_nonneg_left x pj.le
  · rw [pw, pw, ← tj]; exact mul_le_mul_of_nonneg_left y pj.le

/-- If one common tile reaches over the centre, there is no mixed contact at all
in the collars. This is the case of a shared retained centre. -/
theorem no_mixed_of_shared (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (I : Itin sigma beta ell P Q B lo hi m k X Y X' Y' g U U' D) {l : Fin n} {E₀ : Fin n → ℤ}
    (s : CommonAll g D l E₀)
    (a : ctr beta ell k U E₀ ≤ 0) (b : 0 < ctr beta ell k U E₀ + (beta^k-1) * ell l) {E : Fin n → ℤ}
    (r : observedLength ell E - observedLength ell D ≤ B) (rE : observedLength ell E < B) : ¬ Mixed g D E := by
  intro c
  have big := I.big expands
  have right : 0 ≤ ctr beta ell k U E := by
    rcases c with ⟨x,y⟩ | ⟨x,y⟩
    · exact I.contact_right lengths expands (Or.inr rfl) (Or.inl rfl) x y
    · exact I.contact_right lengths expands (Or.inl rfl) (Or.inr rfl) x y
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (ctr beta ell k U E / (ctr beta ell k U E₀ + (beta^k-1) * ell l)) big
  rw [div_lt_iff₀ b] at hj
  have pw : beta^(j*k) = (beta^k)^j := by rw [mul_comm, pow_mul]
  refine mixed_avoids_common lengths expands I c s r rE 0 j ⟨?_,?_⟩
  · rw [zero_mul, pow_zero, one_mul]
    exact (mul_nonpos_of_nonneg_of_nonpos (pow_pos (zero_lt_one.trans expands) _).le a).trans right
  · rw [zero_mul, pow_zero, one_mul, pw]; exact hj.le

/-- The shared centre of `LapCentres` is such a tile. So mixed contacts occur only
when the two retained centres are different. -/
theorem no_mixed_of_centre (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (I : Itin sigma beta ell P Q B lo hi m k X Y X' Y' g U U' D) {p u v u' v' : List (Fin n)} {q : Fin n}
    (C : Centre sigma beta ell k U' (g 0).υ p q u v) (C' : Centre sigma beta ell k U' (g 0).υ' p q u' v')
    {E : Fin n → ℤ} (r : observedLength ell E - observedLength ell D ≤ B)
    (rE : observedLength ell E < B) : ¬ Mixed g D E := by
  have l := congrArg (observedLength ell) I.lap
  rw [length_sub, length_sub, length_pow lengths, ← len_ab, ← len_ab] at l
  have e : ctr beta ell k U (D + ab p) = (beta^k-1) * len ell p - len ell U' := by
    unfold ctr
    rw [length_add, ← len_ab]
    linarith
  refine no_mixed_of_shared lengths expands I (l := q) (E₀ := D + ab p) (Or.inr fun b => ?_)
    ?_ ?_ r rE
  · have a := centre_grow (w := fun N => (g N).υ) C (fun N => (I.link N).2.2.2.2.2.1) b
    have a' := centre_grow (w := fun N => (g N).υ') C' (fun N => (I.link N).2.2.2.2.2.2) b
    have pre (f : List (Fin n)) : p ++ [q] <+: p ++ q::f := ⟨f,by simp⟩
    exact ⟨⟨p,(pre _).trans a,rfl⟩,⟨p,(pre _).trans a',rfl⟩⟩
  · rw [e]; linarith [C.lo]
  · rw [e]; linarith [C.hi]

theorem laps_add (sigma : Subst n) (k : ℕ) (U : List (Fin n)) (j i : ℕ) :
    ab (laps sigma k U (j+i)) = (sigma.mat^(i*k)) *ᵥ ab (laps sigma k U j) + ab (laps sigma k U i) := by
  induction i with
  | zero => simp [laps, ab_nil]
  | succ i ih =>
    rw [← add_assoc]
    simp only [laps]
    rw [ab_append, ab_append, ab_flatMap_iter, ab_flatMap_iter, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_add,
      add_mul, one_mul, add_comm k]
    abel

/-- The translation made by the two dilations. Recurring contacts `i` and `i+j`
differ by `M^(ik) W`, with `W` fixed. Its length grows like the known patches, so
the number of copies inside one patch does not grow, and it vanishes only when the
contact is at the old centre. -/
theorem two_centres (lengths : sigma.LengthVec beta ell) (big : 1 < beta^k) (U : List (Fin n)) (E : Fin n → ℤ) (i j : ℕ) :
    ((sigma.mat^((j+i)*k)) *ᵥ E - ab (laps sigma k U (j+i))) - ((sigma.mat^(i*k)) *ᵥ E - ab (laps sigma k U i)) =
        (sigma.mat^(i*k)) *ᵥ ((sigma.mat^(j*k)) *ᵥ E - ab (laps sigma k U j) - E) ∧
      (beta^k-1) * observedLength ell ((sigma.mat^(j*k)) *ᵥ E - ab (laps sigma k U j) - E) =
        (beta^(j*k)-1) * ctr beta ell k U E := by
  constructor
  · rw [laps_add, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← pow_add, add_mul, add_comm (j*k)]
    abel
  · have h := laps_ctr lengths big U j E
    unfold ctr at h ⊢
    rw [length_sub]
    linarith

end PisotSpec.CentreChart
