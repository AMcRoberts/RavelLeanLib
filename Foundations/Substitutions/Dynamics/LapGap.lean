import Foundations.Substitutions.Dynamics.CentreChart

/-! The lap gap of a cut, and the bracket inside the common retained tile.

A lap carries each cut to another cut of the same line. The literal word between
them, the lap gap, fixes the cut: two cuts of any two of the four lines are equal
exactly when their lap gaps have equal letter counts. The displacement and both
emitted words have cancelled. The first unmatched advancing cut is then compared
with the same retained tile on both sweeps. -/

namespace PisotSpec.LapGap

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance RareJointZero ResetBranching ForkPersistence ForkItinerary LapCentres
open CentreExclusion RightCorridor CentreChart

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

/-- Right of the centre. `G` is the word of the same line, read at the next lap
immediately after the cut; its length is exactly the scaled distance to the centre. -/
theorem gap_right (lengths : sigma.LengthVec beta ell) {k : ℕ} {U : List (Fin n)} {B : ℝ}
    {w : ℕ → List (Fin n)} {O : Fin n → ℤ} (t : Track sigma beta ell k U B w O) {Y : List (Fin n)} (y : Y <+: w 0)
    (room : len ell Y ≤ B) (right : 0 ≤ ctr beta ell k U (O + ab Y)) :
    ∃ L G, (w 0).flatMap (sigma.iter k) = L ++ w 1 ∧ Y.flatMap (sigma.iter k) = L ++ (Y ++ G) ∧ Y ++ G <+: w 1 ∧
      len ell G = ctr beta ell k U (O + ab Y) ∧
      (sigma.mat^k) *ᵥ (O + ab Y) - (O + ab Y) = ab U + ab G := by
  have pos := lengths.1
  obtain ⟨L,e,hO⟩ := t.flat 0 1
  rw [one_mul, zero_add] at e
  simp only [one_mul, laps, List.flatMap_nil, List.nil_append] at hO
  have l := congrArg (observedLength ell) hO
  rw [length_add, length_add, length_pow lengths, ← len_ab, ← len_ab] at l
  unfold ctr at right ⊢
  rw [length_add, ← len_ab] at right ⊢
  have y₁ : Y <+: w 1 := by
    obtain ⟨Z,z,h⟩ := t.cut_at lengths ⟨Y,y,rfl⟩ (by rw [length_add, ← len_ab]; linarith) 1
    refine List.IsPrefix.trans ?_ (capw_prefix ell B (w 1))
    rw [← t.same 1]
    exact prefix_of_len pos y (capw_prefix _ _ _) (room.trans (capw_len (t.cov 0)))
  have a : L ++ Y <+: (w 0).flatMap (sigma.iter k) := by
    rw [e]; exact (List.prefix_append_right_inj L).mpr y₁
  have b : Y.flatMap (sigma.iter k) <+: (w 0).flatMap (sigma.iter k) := by
    obtain ⟨r,hr⟩ := y
    exact ⟨r.flatMap (sigma.iter k),by rw [← hr]; simp⟩
  obtain ⟨G,hG⟩ := prefix_of_len pos a b (by rw [len_append, len_image lengths]; linarith)
  have lG := congrArg (len ell) hG
  rw [len_append, len_append, len_image lengths] at lG
  have c := congrArg ab hG
  rw [ab_append, ab_append, ab_flatMap_iter] at c
  refine ⟨L,G,e,by rw [← hG, List.append_assoc],?_,by linarith,?_⟩
  · rw [← hG, e, List.append_assoc] at b
    exact (List.prefix_append_right_inj L).mp b
  · have h : (sigma.mat^k) *ᵥ O = ab U + O - ab L := by rw [← hO]; abel
    rw [Matrix.mulVec_add, ← c, h]
    abel

/-- Left of the centre. `G` is the word of the same line that ends at the cut. -/
theorem gap_left (lengths : sigma.LengthVec beta ell) {k : ℕ} {U : List (Fin n)} {B : ℝ}
    {w : ℕ → List (Fin n)} {O : Fin n → ℤ} (t : Track sigma beta ell k U B w O) {Y : List (Fin n)} (y : Y <+: w 0)
    (room : len ell Y ≤ B) (left : ctr beta ell k U (O + ab Y) ≤ 0) :
    ∃ L G, (w 0).flatMap (sigma.iter k) = L ++ w 1 ∧ L ++ Y = Y.flatMap (sigma.iter k) ++ G ∧
      len ell G = -ctr beta ell k U (O + ab Y) ∧
      (sigma.mat^k) *ᵥ (O + ab Y) - (O + ab Y) = ab U - ab G := by
  have pos := lengths.1
  obtain ⟨L,e,hO⟩ := t.flat 0 1
  rw [one_mul, zero_add] at e
  simp only [one_mul, laps, List.flatMap_nil, List.nil_append] at hO
  have l := congrArg (observedLength ell) hO
  rw [length_add, length_add, length_pow lengths, ← len_ab, ← len_ab] at l
  unfold ctr at left ⊢
  rw [length_add, ← len_ab] at left ⊢
  have y₁ : Y <+: w 1 := by
    refine List.IsPrefix.trans ?_ (capw_prefix ell B (w 1))
    rw [← t.same 1]
    exact prefix_of_len pos y (capw_prefix _ _ _) (room.trans (capw_len (t.cov 0)))
  have a : L ++ Y <+: (w 0).flatMap (sigma.iter k) := by
    rw [e]; exact (List.prefix_append_right_inj L).mpr y₁
  have b : Y.flatMap (sigma.iter k) <+: (w 0).flatMap (sigma.iter k) := by
    obtain ⟨r,hr⟩ := y
    exact ⟨r.flatMap (sigma.iter k),by rw [← hr]; simp⟩
  obtain ⟨G,hG⟩ := prefix_of_len pos b a (by rw [len_append, len_image lengths]; linarith)
  have lG := congrArg (len ell) hG
  rw [len_append, len_append, len_image lengths] at lG
  have c := congrArg ab hG
  rw [ab_append, ab_append, ab_flatMap_iter] at c
  refine ⟨L,G,e,hG.symm,by linarith,?_⟩
  have h : (sigma.mat^k) *ᵥ O = ab U + O - ab L := by rw [← hO]; abel
  have h₂ : (sigma.mat^k) *ᵥ ab Y = ab L + ab Y - ab G := by rw [← c]; abel
  rw [Matrix.mulVec_add, h, h₂]
  abel

theorem lap_injective (lengths : sigma.LengthVec beta ell) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    {k : ℕ} (big : 1 < beta^k) {E : Fin n → ℤ} (h : (sigma.mat^k) *ᵥ E - E = 0) : E = 0 := by
  have l := congrArg (observedLength ell) h
  rw [length_sub, length_pow lengths, zero_len] at l
  have : (beta^k-1) * observedLength ell E = 0 := by linarith
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at big)
  exact periodic_ghost_zero pisot lengths hk (sub_eq_zero.mp h)
    ((mul_eq_zero.mp this).resolve_left (by linarith))

/-- The residual of two cuts, read only from the two literal gap words. They are
equal cuts exactly when the gaps have equal counts: no `D`, `U` or `U'` is left. -/
theorem gap_residual (lengths : sigma.LengthVec beta ell) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    {k : ℕ} (big : 1 < beta^k) {U G G' : List (Fin n)} {E E' : Fin n → ℤ}
    (h : (sigma.mat^k) *ᵥ E - E = ab U + ab G) (h' : (sigma.mat^k) *ᵥ E' - E' = ab U + ab G') :
    (sigma.mat^k) *ᵥ (E' - E) - (E' - E) = ab G' - ab G ∧ (E' = E ↔ ab G' = ab G) := by
  have e : (sigma.mat^k) *ᵥ (E' - E) - (E' - E) = ab G' - ab G := by
    rw [Matrix.mulVec_sub]
    have : (sigma.mat^k) *ᵥ E' - (sigma.mat^k) *ᵥ E - (E' - E) =
        ((sigma.mat^k) *ᵥ E' - E') - ((sigma.mat^k) *ᵥ E - E) := by abel
    rw [this, h, h']; abel
  refine ⟨e,fun q => ?_,fun q => ?_⟩
  · subst q
    rw [sub_self, Matrix.mulVec_zero, sub_zero] at e
    exact (sub_eq_zero.mp e.symm)
  · rw [q, sub_self] at e
    exact sub_eq_zero.mp (lap_injective lengths pisot big e)

/-- Nonunit form on any finite set of cuts: one modulus decides equality of cuts
from the counts of their gaps. -/
theorem gap_residue (deep : NoDivisible sigma.mat) (k : ℕ) (S : Finset (Fin n → ℤ)) :
    ∃ s : ℕ, ∀ E ∈ S, ∀ E' ∈ S, ∀ U G G' : List (Fin n),
      (sigma.mat^k) *ᵥ E - E = ab U + ab G → (sigma.mat^k) *ᵥ E' - E' = ab U + ab G' →
      ((∃ D, (sigma.mat^s) *ᵥ D = ab G' - ab G) ↔ ab G' = ab G) := by
  classical
  let V := (S ×ˢ S).image fun p => (sigma.mat^k) *ᵥ (p.2-p.1) - (p.2-p.1)
  obtain ⟨s,test⟩ := finite_envelope_alignment sigma.mat deep V
  refine ⟨s,fun E hE E' hE' U G G' h h' => ?_⟩
  have e : (sigma.mat^k) *ᵥ (E' - E) - (E' - E) = ab G' - ab G := by
    rw [Matrix.mulVec_sub]
    have : (sigma.mat^k) *ᵥ E' - (sigma.mat^k) *ᵥ E - (E' - E) =
        ((sigma.mat^k) *ᵥ E' - E') - ((sigma.mat^k) *ᵥ E - E) := by abel
    rw [this, h, h']; abel
  have inV : ab G' - ab G ∈ V := by
    rw [← e]
    exact Finset.mem_image.mpr ⟨(E,E'),Finset.mem_product.mpr ⟨hE,hE'⟩,rfl⟩
  rw [test _ inV, sub_eq_zero]

/-- Equal bracket errors at the first unmatched pair are impossible: no integer
cut is halfway between the cuts after two different letters. -/
theorem no_midpoint {a a' : Fin n} (ne : a ≠ a') (E : Fin n → ℤ) : E + E ≠ ab [a] + ab [a'] := by
  intro h
  have := congrFun h a
  simp [ab, ne.symm] at this
  omega

/-- Equal errors at later prefixes force the prefixes to agree modulo two. -/
theorem midpoint_parity {Y Y' : List (Fin n)} {E : Fin n → ℤ} (h : E + E = ab Y + ab Y') (c : Fin n) :
    ab Y c % 2 = ab Y' c % 2 := by
  have := congrFun h c
  simp only [Pi.add_apply] at this
  omega

variable {P Q X Y X' Y' : Tile n} {B lo hi : ℝ} {m k : ℕ} {g : ℕ → Rec n} {U U' : List (Fin n)} {D : Fin n → ℤ}

/-- The original pairs have no common cut position in the growing window (`row_free_pos`). -/
theorem _root_.PisotSpec.CentreChart.Itin.origP (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (I : Itin sigma beta ell P Q B lo hi m k X Y X' Y' g U U' D) (N : ℕ) (E : Fin n → ℤ)
    (W : Win sigma beta ell k U B N E) :
    (∀ Z Z', Z <+: (g N).τ → Z' <+: (g N).υ → observedLength ell E = len ell Z →
        observedLength ell E = observedLength ell (D + ab Z') → False) ∧
      (∀ Z Z', Z <+: (g N).τ' → Z' <+: (g N).υ' → observedLength ell E = len ell Z →
        observedLength ell E = observedLength ell (D + ab Z') → False) := by
  classical
  have hb := zero_lt_one.trans pisot.2.1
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
  · intro Z Z' z z' c c'
    refine row_free_pos pisot lengths I.family hX hY ne s₁ s₂ z z' c (by rw [I.disp]; exact c') R.1 ?_
    rw [e, mul_assoc, p₁]
    linarith [W.2]
  · intro Z Z' z z' c c'
    refine row_free_pos pisot lengths I.family hX' hY' ne' s₃ s₄ z z' c ?_ (by rw [length_add]; exact R.2.1) ?_
    · rw [add_sub_add_right_eq_sub, I.disp]; exact c'
    · rw [length_add, e, mul_assoc, p₁, p₂]
      linarith [W.2]

/-- The strict retained straddler of an advancing cut of the first occurrence: an
actual indexed tile `q` after the prefix `Z`, with both integer residuals nonzero. -/
theorem straddler (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (I : Itin sigma beta ell P Q B lo hi m k X Y X' Y' g U U' D) {E : Fin n → ℤ}
    (W : Win sigma beta ell k U B 0 E) (c : Cuts (g 0).τ 0 E) :
    ∃ Z q, Z ++ [q] <+: (g 0).υ ∧ observedLength ell (D + ab Z) < observedLength ell E ∧
      observedLength ell E < observedLength ell (D + ab (Z ++ [q])) ∧ D + ab Z - E ≠ 0 ∧ D + ab (Z ++ [q]) - E ≠ 0 := by
  have free := (I.orig lengths hb 0 E W).1
  have freeP := (I.origP pisot lengths 0 E W).1
  obtain ⟨E0,top⟩ := W
  simp only [laps, zero_mul, pow_zero, one_mul] at top
  rw [← len_ab, len_nil, zero_add] at top
  obtain ⟨Z,q,h,x,y⟩ := crossing lengths.1 (g 0).υ (observedLength ell E - observedLength ell D)
    (by linarith [I.negD]) (by
      -- the retained word reaches past every cut of the window
      obtain ⟨s₁,s₂,_⟩ := I.adv 0
      have r := I.room 0
      rw [zero_mul, add_zero] at r s₁ s₂
      have e₂ := s₂.end_pos lengths
      have inS : Y ∈ (open Classical in ({P,Q} : Finset (Tile n))) := by
        classical
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases I.arms with h | h <;> simp [h.2]
      have i := mul_le_mul_of_nonneg_left (I.family.inside Y inS).2 (pow_pos hb m).le
      have d := I.disp 0
      have ld := congrArg (observedLength ell) d
      rw [length_sub] at ld
      linarith [r.2.2.1])
  have l₁ : observedLength ell (D + ab Z) ≤ observedLength ell E := by rw [length_add, ← len_ab]; linarith
  have l₂ : observedLength ell E < observedLength ell (D + ab (Z ++ [q])) := by
    rw [length_add, ← len_ab, len_append, len_cons, len_nil]; linarith
  have ne : D + ab Z - E ≠ 0 := fun z => free ⟨c,Z,(List.prefix_append Z [q]).trans h,(sub_eq_zero.mp z).symm⟩
  have apart : observedLength ell (D + ab Z) ≠ observedLength ell E := by
    intro e
    obtain ⟨Zc,zc,hE⟩ := c
    exact freeP Zc Z zc ((List.prefix_append Z [q]).trans h)
      (by rw [hE, zero_add, ← len_ab]) e.symm
  refine ⟨Z,q,h,lt_of_le_of_ne l₁ apart,l₂,ne,fun z => ?_⟩
  have := sub_eq_zero.mp z
  rw [this] at l₂
  exact lt_irrefl _ l₂

/-- The bridge at the fork itself cannot fire. With the first advancing tile and
the covering tile as its two windows, its outer cut is the end of the covering
tile, which lies strictly after the fork. -/
theorem fork_bridge (origin : observedLength ell (0 : Fin n → ℤ) = 0)
    (I : Itin sigma beta ell P Q B lo hi m k X Y X' Y' g U U' D) :
    ∃ b t, (g 0).υ = b::t ∧ 0 < observedLength ell (D + ab [b]) ∧ D + ab [b] ≠ 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,b,t,_,_,_,_,eυ,_,_,h⟩ := I.adv 0
  have l : 0 < observedLength ell (D + ab [b]) := by
    rw [length_add, ← len_ab, len_cons, len_nil, ← I.disp 0, length_sub]; linarith
  exact ⟨b,t,eυ,l,fun z => by rw [z, origin] at l; exact lt_irrefl _ l⟩

/-- The two ordered sweeps against the same retained tile `q`, at the first
unmatched advancing cut. Let `a` be the shorter first letter and `a'` the longer.
While both occurrences read the same retained word up to `q`, the residual of the
first sweep has received the digit `a` and the second has not. The retained tile
`q` strictly contains the cut after `a` in both; in the second sweep it lies over
the advancing tile `a'`. Any retained cut between the two boundaries is never
their midpoint. -/
theorem first_discrepancy (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (I : Itin sigma beta ell P Q B lo hi m k X Y X' Y' g U U' D) {a a' : Fin n} {s s' : List (Fin n)}
    (hA : (g 0).τ = a::s) (hC : (g 0).τ' = a'::s') (short : ell a < ell a') (room : ell a < B) :
    ∃ Z q, Z ++ [q] <+: (g 0).υ ∧
      observedLength ell (D + ab Z) < ell a ∧ ell a < observedLength ell (D + ab (Z ++ [q])) ∧
      D + ab Z - ab [a] ≠ 0 ∧ D + ab (Z ++ [q]) - ab [a] ≠ 0 ∧
      -- the second sweep has only its starting cut at or before this time
      (∀ E, Cuts (g 0).τ' 0 E → observedLength ell E ≤ ell a → E = 0) ∧
      ∀ E, Cuts (g 0).υ D E → E + E ≠ ab [a] + ab [a'] := by
  have ne : a ≠ a' := fun h => by rw [h] at short; exact lt_irrefl _ short
  have la : observedLength ell (ab [a]) = ell a := by rw [← len_ab, len_cons, len_nil, add_zero]
  have c : Cuts (g 0).τ 0 (ab [a]) := ⟨[a],by rw [hA]; simp,by simp⟩
  have W : Win sigma beta ell k U B 0 (ab [a]) := by
    refine ⟨by rw [la]; exact (lengths.1 a).le,?_⟩
    simp only [laps, zero_mul, pow_zero, one_mul]
    rw [← len_ab, len_nil, zero_add, la]; exact room
  obtain ⟨Z,q,h,x,y,n₁,n₂⟩ := straddler lengths hb pisot I W c
  rw [la] at x y
  refine ⟨Z,q,h,x,y,n₁,n₂,?_,fun E _ => no_midpoint ne E⟩
  rintro E ⟨T,hT,rfl⟩ le
  rw [zero_add] at le ⊢
  rw [← len_ab] at le
  cases T with
  | nil => exact ab_nil
  | cons t T =>
    exfalso
    rw [hC, List.cons_prefix_cons] at hT
    rw [len_cons, hT.1] at le
    linarith [len_nonneg lengths.1 T]

/-- Refinement of the two sweeps with the same retained parent. Below one retained
occurrence the child residuals use the same retained digit `r`; the two sweeps
differ only by the two literal advancing digits. -/
theorem sweep_update (j : ℕ) (D : Fin n → ℤ) (r u u' : List (Fin n)) :
    let eA := (sigma.mat^j) *ᵥ D + ab r - ab u
    let eC := (sigma.mat^j) *ᵥ D + ab r - ab u'
    eA - eC = ab u' - ab u ∧ (eA = eC ↔ ab u = ab u') := by
  intro eA eC
  have e : eA - eC = ab u' - ab u := by simp only [eA, eC]; abel
  refine ⟨e,fun h => ?_,fun h => ?_⟩
  · rw [h, sub_self] at e
    exact (sub_eq_zero.mp e.symm).symm
  · rw [h, sub_self] at e
    exact sub_eq_zero.mp e

/-- The original contact test in literal words. A cut of the first advancing line
and a cut of its own retained line, both right of the centre, are equal exactly
when the words following them at the next lap, each as long as its scaled distance
to the centre, have equal counts. The original pair therefore never shows such a
pair of equal-count words inside the window. -/
theorem original_gap (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) (expands : 1 < beta)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (I : Itin sigma beta ell P Q B lo hi m k X Y X' Y' g U U' D) {Y₀ Z : List (Fin n)}
    (y : Y₀ <+: (g 0).τ) (z : Z <+: (g 0).υ) (ry : len ell Y₀ < B) (rz : len ell Z ≤ B)
    (cy : 0 ≤ ctr beta ell k U (0 + ab Y₀)) (cz : 0 ≤ ctr beta ell k U (D + ab Z)) :
    ∃ G G', Y₀ ++ G <+: (g 1).τ ∧ Z ++ G' <+: (g 1).υ ∧ len ell G = ctr beta ell k U (0 + ab Y₀) ∧
      len ell G' = ctr beta ell k U (D + ab Z) ∧
      (sigma.mat^k) *ᵥ (D + ab Z - (0 + ab Y₀)) - (D + ab Z - (0 + ab Y₀)) = ab G' - ab G ∧ ab G' ≠ ab G := by
  obtain ⟨tA,_,tB,_⟩ := I.tracks
  obtain ⟨_,G,_,_,p,l,e⟩ := gap_right lengths tA y ry.le cy
  obtain ⟨_,G',_,_,p',l',e'⟩ := gap_right lengths tB z rz cz
  obtain ⟨r,i⟩ := gap_residual lengths pisot (I.big expands) e e'
  refine ⟨G,G',p,p',l,l',r,fun q => ?_⟩
  have eq := i.mpr q
  refine (I.orig lengths hb 0 (0 + ab Y₀) ⟨?_,?_⟩).1 ⟨⟨Y₀,y,rfl⟩,⟨Z,z,eq.symm⟩⟩
  · rw [zero_add, ← len_ab]; exact len_nonneg lengths.1 Y₀
  · simp only [laps, zero_mul, pow_zero, one_mul]
    rw [← len_ab, len_nil, zero_add, zero_add, ← len_ab]; exact ry

end PisotSpec.LapGap
