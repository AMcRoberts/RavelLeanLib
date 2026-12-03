import Foundations.Substitutions.Dynamics.LapCentres

/-! What the common past excludes before the centre of a lap.

A shared cut of two of the four lines moves away from the centre under a lap. If
it starts left of the centre it reaches the past of the fork, where both
occurrences are the same. So no advancing line of either occurrence meets a
retained line of either occurrence before the centre. The two advancing lines
themselves do share labelled tiles there, so their centre overlap always merges. -/

namespace PisotSpec.CentreExclusion

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance RareJointZero ResetBranching ForkPersistence ForkItinerary LapCentres

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

/-- A shared cut after the emitted words is carried to a shared cut of the next
lap. For `U = U'` and `D = 0` this is a rejoining of the two advancing arms. -/
theorem contact_forward (lengths : sigma.LengthVec beta ell) {k : ℕ}
    {w w' U U' w₁ w₁' Z Z' : List (Fin n)} {D : Fin n → ℤ}
    (e : w.flatMap (sigma.iter k) = U ++ w₁) (e' : w'.flatMap (sigma.iter k) = U' ++ w₁')
    (lap : (sigma.mat^k) *ᵥ D - D = ab U - ab U') (z : Z <+: w) (z' : Z' <+: w')
    (meet : ab Z - ab Z' = D) (hb : 0 < beta) (neg : observedLength ell D ≤ 0)
    (past : len ell U ≤ beta^k * len ell Z) :
    ∃ Z₁ Z₁', Z₁ <+: w₁ ∧ Z₁' <+: w₁' ∧ Z.flatMap (sigma.iter k) = U ++ Z₁ ∧
      Z'.flatMap (sigma.iter k) = U' ++ Z₁' ∧ ab Z₁ - ab Z₁' = D ∧
      len ell Z₁ = beta^k * len ell Z - len ell U := by
  have pos := lengths.1
  have img {Z w U w₁ : List (Fin n)} (e : w.flatMap (sigma.iter k) = U ++ w₁) (z : Z <+: w)
      (l : len ell U ≤ beta^k * len ell Z) : ∃ Z₁, Z₁ <+: w₁ ∧ Z.flatMap (sigma.iter k) = U ++ Z₁ := by
    obtain ⟨t,rfl⟩ := z
    have a : U <+: (Z ++ t).flatMap (sigma.iter k) := ⟨w₁,e.symm⟩
    have b : Z.flatMap (sigma.iter k) <+: (Z ++ t).flatMap (sigma.iter k) := ⟨t.flatMap (sigma.iter k),by simp⟩
    obtain ⟨Z₁,h⟩ := prefix_of_len pos a b (by rw [len_image lengths]; exact l)
    refine ⟨Z₁,?_,h.symm⟩
    rw [e, ← h] at b
    exact (List.prefix_append_right_inj U).mp b
  have l := congrArg (observedLength ell) lap
  rw [length_sub, length_sub, length_pow lengths, ← len_ab, ← len_ab] at l
  have m := congrArg (observedLength ell) meet
  rw [length_sub, ← len_ab, ← len_ab] at m
  have m' : beta^k * len ell Z - beta^k * len ell Z' = beta^k * observedLength ell D := by rw [← m]; ring
  obtain ⟨Z₁,p₁,h₁⟩ := img e z past
  have l₁ := congrArg (len ell) h₁
  rw [len_image lengths, len_append] at l₁
  have q : len ell U' ≤ beta^k * len ell Z' := by
    have := mul_nonpos_of_nonneg_of_nonpos (pow_pos hb k).le neg
    nlinarith
  · obtain ⟨Z₁',p₁',h₁'⟩ := img e' z' q
    refine ⟨Z₁,Z₁',p₁,p₁',h₁,h₁',?_,by linarith⟩
    have a := congrArg ab h₁
    have a' := congrArg ab h₁'
    rw [ab_append, ab_flatMap_iter] at a a'
    have M := congrArg (fun E => (sigma.mat^k) *ᵥ E) meet
    simp only [Matrix.mulVec_sub] at M
    rw [a, a'] at M
    have g : (sigma.mat^k) *ᵥ D = ab U - ab U' + D := by rw [← lap]; abel
    rw [g] at M
    have e₁ : ab Z₁ - ab Z₁' = (ab U + ab Z₁ - (ab U' + ab Z₁')) - (ab U - ab U') := by abel
    rw [e₁, M]; abel

/-- Gap for rejoining. A shared cut of the advancing arms strictly between the
end of the first emitted word's preimage and the centre has an earlier one. -/
theorem rejoin_descends (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {k : ℕ} {B : ℝ}
    {w w' U w₁ w₁' Z Z' : List (Fin n)}
    (e : w.flatMap (sigma.iter k) = U ++ w₁) (e' : w'.flatMap (sigma.iter k) = U ++ w₁')
    (same : capw ell B w = capw ell B w₁) (same' : capw ell B w' = capw ell B w₁')
    (cov : B ≤ len ell w) (cov' : B ≤ len ell w')
    (z : Z <+: w) (z' : Z' <+: w') (meet : ab Z = ab Z')
    (lo : len ell U < beta^k * len ell Z) (hi : (beta^k-1) * len ell Z < len ell U)
    (short : len ell Z ≤ B) :
    ∃ Z₁ Z₁', Z₁ <+: w ∧ Z₁' <+: w' ∧ ab Z₁ = ab Z₁' ∧ 0 < len ell Z₁ ∧ len ell Z₁ < len ell Z := by
  have pos := lengths.1
  obtain ⟨Z₁,Z₁',p,p',_,_,m,l⟩ := contact_forward (D := 0) lengths e e' (by simp) z z' (sub_eq_zero.mpr meet) hb
    (by rw [show (0 : Fin n → ℤ) = ab [] from ab_nil.symm, ← len_ab, len_nil]) lo.le
  have m := sub_eq_zero.mp m
  have l' : len ell Z₁' = len ell Z₁ := by rw [len_ab, len_ab, m]
  have back {w w₁ Z : List (Fin n)} (same : capw ell B w = capw ell B w₁) (cov : B ≤ len ell w) (p : Z <+: w₁)
      (s : len ell Z ≤ B) : Z <+: w := by
    refine List.IsPrefix.trans ?_ (capw_prefix ell B w)
    exact prefix_of_len pos p (same ▸ capw_prefix ell B w₁) (s.trans (capw_len cov))
  exact ⟨Z₁,Z₁',back same cov p (by linarith),back same' cov' p' (by linarith),m,by linarith,by linarith⟩

/-- Strict exclusion. `w` is any advancing word and `w'` any retained word whose
images pass the emitted words; the two words may come from different occurrences.
No shared cut lies before the centre. -/
theorem left_free (lengths : sigma.LengthVec beta ell) (_hb : 0 < beta) {k : ℕ} (big : 1 < beta^k)
    {U U' w w' Z Z' : List (Fin n)} {D : Fin n → ℤ}
    (run : ∀ j, ∃ t b t', w.flatMap (sigma.iter (j*k)) = laps sigma k U j ++ t ∧
      w'.flatMap (sigma.iter (j*k)) = laps sigma k U' j ++ b::t' ∧ -observedLength ell D < ell b)
    (lap : ∀ j, D = (sigma.mat^(j*k)) *ᵥ D + (ab (laps sigma k U' j) - ab (laps sigma k U j)))
    (free : ∀ j Y Y', Y <:+ laps sigma k U j → Y' <:+ laps sigma k U' j → ab Y' - ab Y ≠ D)
    (z : Z <+: w) (z' : Z' <+: w') (before : (beta^k-1) * len ell Z < len ell U) : ab Z - ab Z' ≠ D := by
  intro meet
  have pos := lengths.1
  have bk : 0 < beta^k-1 := by linarith
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (len ell U / (len ell U - (beta^k-1) * len ell Z)) big
  rw [div_lt_iff₀ (by linarith)] at hN
  have pw : beta^(N*k) = (beta^k)^N := by rw [mul_comm, pow_mul]
  obtain ⟨t,b,t',h,h',hD⟩ := run N
  have L := laps_len lengths k U N
  have shortZ : beta^(N*k) * len ell Z ≤ len ell (laps sigma k U N) := by
    refine le_of_mul_le_mul_left ?_ bk
    rw [L, pw]
    nlinarith
  have m := congrArg (observedLength ell) meet
  rw [length_sub, ← len_ab, ← len_ab] at m
  have g := congrArg (observedLength ell) (lap N)
  rw [length_add, length_sub, length_pow lengths, ← len_ab, ← len_ab] at g
  have img {Z w : List (Fin n)} (z : Z <+: w) : Z.flatMap (sigma.iter (N*k)) <+: w.flatMap (sigma.iter (N*k)) := by
    obtain ⟨t,rfl⟩ := z
    exact ⟨t.flatMap (sigma.iter (N*k)),by simp⟩
  have i := img z
  have i' := img z'
  rw [h] at i
  rw [h'] at i'
  obtain ⟨Y,hY⟩ := prefix_of_len pos i (List.prefix_append _ _) (by rw [len_image lengths]; exact shortZ)
  have i₂ : Z'.flatMap (sigma.iter (N*k)) <+: laps sigma k U' N ++ [b] := by
    refine prefix_of_len pos i' ⟨t',by simp⟩ ?_
    rw [len_image lengths, len_append, len_cons, len_nil]
    have : beta^(N*k) * len ell Z' = beta^(N*k) * len ell Z - beta^(N*k) * observedLength ell D := by
      rw [← m]; ring
    linarith
  have i₃ : Z'.flatMap (sigma.iter (N*k)) <+: laps sigma k U' N := by
    rcases List.prefix_concat_iff.mp i₂ with q | q
    · exfalso
      have l := congrArg (len ell) q
      rw [len_image lengths, len_append, len_cons, len_nil] at l
      have : beta^(N*k) * len ell Z' = beta^(N*k) * len ell Z - beta^(N*k) * observedLength ell D := by
        rw [← m]; ring
      linarith
    · exact q
  obtain ⟨Y',hY'⟩ := i₃
  refine free N Y Y' ⟨_,hY⟩ ⟨_,hY'⟩ ?_
  have a := congrArg ab hY
  have a' := congrArg ab hY'
  rw [ab_append, ab_flatMap_iter] at a a'
  have M := congrArg (fun E => (sigma.mat^(N*k)) *ᵥ E) meet
  simp only [Matrix.mulVec_sub] at M
  have e₁ : ab Y' - ab Y = ((sigma.mat^(N*k)) *ᵥ ab Z - (sigma.mat^(N*k)) *ᵥ ab Z') +
      (ab (laps sigma k U' N) - ab (laps sigma k U N)) := by
    rw [← a, ← a']; abel
  rw [e₁, M]
  exact (lap N).symm

theorem centre_past {k : ℕ} {U w h e f : List (Fin n)} {c : Fin n} (C : Centre sigma beta ell k U w h c e f) (N : ℕ) :
    laps sigma k U N ++ h = h.flatMap (sigma.iter (N*k)) ++ laps sigma k e N ∧
      sigma.iter (N*k) c = laps sigma k e N ++ c::right sigma k f N := by
  have word (w : List (Fin n)) (N : ℕ) : w.flatMap (sigma.iter ((N+1)*k)) =
      (w.flatMap (sigma.iter (N*k))).flatMap (sigma.iter k) := by
    rw [List.flatMap_assoc, add_mul, one_mul]
    congr 1
    funext a
    exact sigma.iter_add (N*k) k a
  have one (a : Fin n) (N : ℕ) : sigma.iter ((N+1)*k) a = (sigma.iter (N*k) a).flatMap (sigma.iter k) := by
    rw [add_mul, one_mul, sigma.iter_add]
  induction N with
  | zero => simp [laps, right, Subst.iter]
  | succ N ih =>
    obtain ⟨a,b⟩ := ih
    constructor
    · simp only [laps]
      rw [List.append_assoc, C.word, ← List.append_assoc, ← List.flatMap_append, a, word,
        List.flatMap_append, List.append_assoc]
    · rw [one, b]
      simp only [laps, right, List.flatMap_append, List.flatMap_cons]
      rw [C.fix]
      simp

/-- The two advancing centres merge. If both begin left of the fixed point, the
images of the two centre tiles contain the same labelled tile at the same place:
its distance to each centre is that of the fork prefix `h`, `h'`. -/
theorem advancing_centres_merge (lengths : sigma.LengthVec beta ell) {k : ℕ} (big : 1 < beta^k)
    {U w w' h e f h' e' f' : List (Fin n)} {c c' : Fin n} (C : Centre sigma beta ell k U w h c e f)
    (C' : Centre sigma beta ell k U w' h' c' e' f')
    (s : (beta^k-1) * len ell h < len ell U) (s' : (beta^k-1) * len ell h' < len ell U) :
    ∃ N l y y', sigma.iter (N*k) c = y ++ l::(h ++ c::right sigma k f N) ∧
      sigma.iter (N*k) c' = y' ++ l::(h' ++ c'::right sigma k f' N) := by
  have pos := lengths.1
  have bk : 0 < beta^k-1 := by linarith
  have far (h e f w : List (Fin n)) (c : Fin n) (C : Centre sigma beta ell k U w h c e f)
      (s : (beta^k-1) * len ell h < len ell U) : ∃ N₀, ∀ N, N₀ ≤ N → len ell h < len ell (laps sigma k e N) := by
    have le := congrArg (len ell) C.word
    rw [len_append, len_append, len_image lengths] at le
    have e0 : 0 < len ell e := by linarith
    obtain ⟨N₀,hN⟩ := pow_unbounded_of_one_lt ((beta^k-1) * len ell h / len ell e + 1) big
    refine ⟨N₀,fun N hN' => ?_⟩
    have g := hN.trans_le (pow_le_pow_right₀ big.le hN')
    have g : (beta^k-1) * len ell h / len ell e < (beta^k)^N - 1 := by linarith
    rw [div_lt_iff₀ e0] at g
    refine lt_of_mul_lt_mul_left ?_ bk.le
    rw [laps_len lengths, mul_comm N k, pow_mul]
    exact g
  obtain ⟨N₁,f₁⟩ := far h e f w c C s
  obtain ⟨N₂,f₂⟩ := far h' e' f' w' c' C' s'
  let N := max N₁ N₂
  have cutoff (h e f w : List (Fin n)) (c : Fin n) (C : Centre sigma beta ell k U w h c e f)
      (g : len ell h < len ell (laps sigma k e N)) :
      ∃ y, y ≠ [] ∧ y <:+ laps sigma k U N ∧ laps sigma k e N = y ++ h := by
    obtain ⟨a,_⟩ := centre_past C N
    have sh : h <:+ laps sigma k U N ++ h := List.suffix_append _ _
    have sl : laps sigma k e N <:+ laps sigma k U N ++ h := by rw [a]; exact List.suffix_append _ _
    rcases List.suffix_or_suffix_of_suffix sh sl with ⟨y,hy⟩ | ⟨y,hy⟩
    · refine ⟨y,?_,?_,hy.symm⟩
      · rintro rfl
        rw [← hy, List.nil_append] at g
        exact lt_irrefl _ g
      · rw [← hy, ← List.append_assoc] at a
        exact ⟨_,(List.append_cancel_right a).symm⟩
    · exfalso
      rw [← hy, len_append] at g
      linarith [len_nonneg pos y]
  obtain ⟨y,ny,sy,ey⟩ := cutoff h e f w c C (f₁ N (le_max_left _ _))
  obtain ⟨y',ny',sy',ey'⟩ := cutoff h' e' f' w' c' C' (f₂ N (le_max_right _ _))
  obtain ⟨p,l,rfl⟩ : ∃ p l, y = p ++ [l] := by
    rcases List.eq_nil_or_concat y with h | ⟨p,l,h⟩
    · exact absurd h ny
    · exact ⟨p,l,by simpa using h⟩
  obtain ⟨p',l',rfl⟩ : ∃ p l, y' = p ++ [l] := by
    rcases List.eq_nil_or_concat y' with h | ⟨p,l,h⟩
    · exact absurd h ny'
    · exact ⟨p,l,by simpa using h⟩
  have ll : l = l' := by
    have a := (List.suffix_append p [l]).trans sy
    have b := (List.suffix_append p' [l']).trans sy'
    have := (List.suffix_of_suffix_length_le a b (by simp)).eq_of_length (by simp)
    simpa using this
  subst ll
  refine ⟨N,l,p,p',?_,?_⟩
  · rw [(centre_past C N).2, ey]; simp
  · rw [(centre_past C' N).2, ey']; simp

/-- Difference of the two centre equations when the retained centre is shared. -/
theorem shared_difference {k : ℕ} {U w w' h e f h' e' f' : List (Fin n)} {c c' : Fin n}
    (C : Centre sigma beta ell k U w h c e f) (C' : Centre sigma beta ell k U w' h' c' e' f') :
    (sigma.mat^k) *ᵥ (ab h' - ab h) - (ab h' - ab h) = ab e - ab e' := by
  have := centre_equation (D := 0) C C' (by simp)
  simpa using this

set_option maxHeartbeats 2000000 in
/-- All four lines of the replayed fork on the original return pair, in one
window around the centre. Neither advancing word meets either retained word
before the centre, including the words of the other occurrence. The four centre
tiles therefore give four nonzero displacements, except that a mixed pair can
start together exactly at the centre. The advancing centres differ and, when both
begin before the centre, their images share a labelled tile. Any shared cut at
or after the centre is carried outward to every later lap. -/
theorem centre_exclusion (hn : 2 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T)
    (noSeam : ∀ a ∈ T, a.2.2 ≠ 0)
    (o : Overlap n) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o) :
    ∃ (d : ℕ) (root : Fin n) (i j r s : Fin (sigma.iter d root).length) (P Q : Tile n),
      (sigma.iter d root).get r = (sigma.iter d root).get s ∧
      P = ((sigma.iter d root).get i, cut (sigma.iter d root) i) ∧
      Q = ((sigma.iter d root).get j, cut (sigma.iter d root) j +
        (cut (sigma.iter d root) s - cut (sigma.iter d root) r)) ∧
      ∀ D₀, ∃ (m k : ℕ) (X Y X' Y' : Tile n) (g : ℕ → Rec n) (U U' : List (Fin n)) (D : Fin n → ℤ)
        (h e f h' e' f' p u v p' u' v' : List (Fin n)) (c c' q q' : Fin n),
        D₀ ≤ m ∧ 0 < k ∧ (X = P ∧ Y = Q ∨ X = Q ∧ Y = P) ∧ (X' = P ∧ Y' = Q ∨ X' = Q ∧ Y' = P) ∧
        (sigma.mat^k) *ᵥ D - D = ab U - ab U' ∧
        (∀ N, Adv sigma ell (m+N*k) X Y X' Y' (g N) ∧ LinkW sigma k (g N) (g (N+1)) U U' ∧
          (g N).y - (g N).x = D) ∧
        Centre sigma beta ell k U (g 0).τ h c e f ∧ Centre sigma beta ell k U (g 0).τ' h' c' e' f' ∧
        Centre sigma beta ell k U' (g 0).υ p q u v ∧ Centre sigma beta ell k U' (g 0).υ' p' q' u' v' ∧
        h ++ [c] ≠ h' ++ [c'] ∧
        -- strict exclusion before the centre, all four pairings, every lap
        (∀ N w w', (w = (g N).τ ∨ w = (g N).τ') → (w' = (g N).υ ∨ w' = (g N).υ') →
          ∀ Z Z', Z <+: w → Z' <+: w' → (beta^k-1) * len ell Z < len ell U → ab Z - ab Z' ≠ D) ∧
        -- the two mixed centre displacements
        (D + ab p' - ab h = 0 → e = [] ∧ u' = []) ∧ (D + ab p - ab h' = 0 → e' = [] ∧ u = []) ∧
        -- the two advancing centres merge
        ((beta^k-1) * len ell h < len ell U → (beta^k-1) * len ell h' < len ell U →
          ∃ N l y y', sigma.iter (N*k) c = y ++ l::(h ++ c::right sigma k f N) ∧
            sigma.iter (N*k) c' = y' ++ l::(h' ++ c'::right sigma k f' N)) ∧
        (sigma.mat^k) *ᵥ (ab h' - ab h) - (ab h' - ab h) = ab e - ab e' ∧
        -- a mixed contact persists, and the rejoin gap
        (∀ N Z Z', Z <+: (g N).τ' → Z' <+: (g N).υ → ab Z - ab Z' = D →
          ∃ Z₁ Z₁', Z₁ <+: (g (N+1)).τ' ∧ Z₁' <+: (g (N+1)).υ ∧ ab Z₁ - ab Z₁' = D ∧
            len ell Z₁ = beta^k * len ell Z - len ell U) ∧
        (∀ N Z Z', Z <+: (g N).τ → Z' <+: (g N).υ' → ab Z - ab Z' = D →
          ∃ Z₁ Z₁', Z₁ <+: (g (N+1)).τ ∧ Z₁' <+: (g (N+1)).υ' ∧ ab Z₁ - ab Z₁' = D ∧
            len ell Z₁ = beta^k * len ell Z - len ell U) ∧
        ∀ Z Z', Z <+: (g 0).τ → Z' <+: (g 0).τ' → ab Z = ab Z' →
          len ell U < beta^k * len ell Z → (beta^k-1) * len ell Z < len ell U →
          ∃ Z₁ Z₁', Z₁ <+: (g 0).τ ∧ Z₁' <+: (g 0).τ' ∧ ab Z₁ = ab Z₁' ∧ 0 < len ell Z₁ ∧
            len ell Z₁ < len ell Z := by
  classical
  have expands := pisot.2.1
  have hb := zero_lt_one.trans expands
  have pos := lengths.1
  obtain ⟨_,_,_,_,_,_,_,_,_,faithful⟩ := contracted_data sigma o.1 hn pisot irreducible lengths
  obtain ⟨d,root,i,j,r,s,P,Q,B,lo,hi,same,hP,hQ,_,PQ,F,main⟩ :=
    replay hn pisot irreducible lengths trap noSeam o ho real 0
  refine ⟨d,root,i,j,r,s,P,Q,same,hP,hQ,fun D₀ => ?_⟩
  obtain ⟨m,k,X,Y,X',Y',g,U,U',hm,k0,hXY,hXY',UU,sU,eqn,run⟩ := main D₀
  have big : 1 < beta^k := one_lt_pow₀ expands (by omega)
  have bk : 0 < beta^k-1 := by linarith
  obtain ⟨A0,cov,_,_,_⟩ := run 0
  obtain ⟨c₁,c₂,c₃,c₄,_⟩ := (run 1).2.2.2.1
  obtain ⟨_,_,_,w₁,w₂,w₃,w₄⟩ := (run 0).2.2.2.2.1
  obtain ⟨h,c,e,f,C₁⟩ := centre lengths big c₁ cov.1 w₁ (UU.trans sU)
  obtain ⟨h',c',e',f',C₂⟩ := centre lengths big c₂ cov.2.1 w₂ (UU.trans sU)
  obtain ⟨p,q,u,v,C₃⟩ := centre lengths big c₃ cov.2.2.1 w₃ sU
  obtain ⟨p',q',u',v',C₄⟩ := centre lengths big c₄ cov.2.2.2 w₄ sU
  obtain ⟨D,hD⟩ : ∃ D, D = (g 0).y-(g 0).x := ⟨_,rfl⟩
  rw [← hD] at eqn
  have disp (N : ℕ) : (g N).y - (g N).x = D := by rw [hD]; exact (run N).2.2.2.1.2.2.2.2.symm
  have lapD (j : ℕ) : D = (sigma.mat^(j*k)) *ᵥ D + (ab (laps sigma k U' j) - ab (laps sigma k U j)) := by
    have := (run j).2.2.2.2.2.2.1
    rw [← hD] at this
    exact this
  have neg : observedLength ell D ≤ 0 := by rw [hD, length_sub]; linarith [A0.lt]
  have sound (N : ℕ) (w w' : List (Fin n)) (hw : w = (g N).τ ∨ w = (g N).τ') (hw' : w' = (g N).υ ∨ w' = (g N).υ')
      (Z Z' : List (Fin n)) (z : Z <+: w) (z' : Z' <+: w') (before : (beta^k-1) * len ell Z < len ell U) :
      ab Z - ab Z' ≠ D := by
    refine left_free lengths hb big ?_ lapD ?_ z z' before
    · intro j
      have l := laps_link (g := fun i => g (N+i)) (fun i => (run (N+i)).2.2.2.2.1) j
      simp only [add_zero] at l
      obtain ⟨_,_,_,x₁,x₂,x₃,x₄⟩ := l
      obtain ⟨_,_,_,_,_,_,_,_,b,t,t',_,_,_,eυ,eυ',_,hl⟩ := (run (N+j)).1
      have hl' : -observedLength ell D < ell b := by
        rw [← disp (N+j), length_sub]; linarith
      rw [eυ] at x₃
      rw [eυ'] at x₄
      rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl
      · exact ⟨_,b,t,x₁,x₃,hl'⟩
      · exact ⟨_,b,t',x₁,x₄,hl'⟩
      · exact ⟨_,b,t,x₂,x₃,hl'⟩
      · exact ⟨_,b,t',x₂,x₄,hl'⟩
    · intro j Y Y' a a'
      have := (run j).2.2.2.2.2.2.2 Y Y' a a'
      rw [← hD] at this
      exact this
  -- a mixed centre displacement vanishes only at the fixed point itself
  have mixed (w w' h e f p u v : List (Fin n)) (c q : Fin n) (hw : w = (g 0).τ ∨ w = (g 0).τ')
      (hw' : w' = (g 0).υ ∨ w' = (g 0).υ') (C : Centre sigma beta ell k U w h c e f)
      (C' : Centre sigma beta ell k U' w' p q u v) (z : D + ab p - ab h = 0) : e = [] ∧ u = [] := by
    have meet : ab h - ab p = D := by
      have := congrArg (fun E => ab h - ab p + E) z
      simp only [add_zero] at this
      rw [← this]; abel
    have ge : len ell U ≤ (beta^k-1) * len ell h := by
      by_contra! lt
      exact sound 0 w w' hw hw' h p ((List.prefix_append h [c]).trans C.start)
        ((List.prefix_append p [q]).trans C'.start) lt meet
    have l := congrArg (len ell) C.word
    rw [len_append, len_append, len_image lengths] at l
    have e0 : len ell e = 0 := le_antisymm (by linarith [C.lo]) (len_nonneg pos e)
    have zero (e : List (Fin n)) (h : len ell e = 0) : e = [] := by
      cases e with
      | nil => rfl
      | cons a e => rw [len_cons] at h; linarith [pos a, len_nonneg pos e]
    have en := zero e e0
    refine ⟨en,zero u ?_⟩
    have E := centre_equation C C' eqn
    rw [z, Matrix.mulVec_zero, sub_zero, en] at E
    have E := sub_eq_zero.mp E.symm
    rw [len_ab, ← E, ← len_ab, len_nil]
  have carry (N : ℕ) (w w' w₁ w₁' : List (Fin n)) (hw : w = (g N).τ ∨ w = (g N).τ')
      (hw' : w' = (g N).υ ∨ w' = (g N).υ') (a : w.flatMap (sigma.iter k) = U ++ w₁)
      (a' : w'.flatMap (sigma.iter k) = U' ++ w₁') (Z Z' : List (Fin n)) (z : Z <+: w) (z' : Z' <+: w')
      (meet : ab Z - ab Z' = D) : ∃ Z₁ Z₁', Z₁ <+: w₁ ∧ Z₁' <+: w₁' ∧ ab Z₁ - ab Z₁' = D ∧
        len ell Z₁ = beta^k * len ell Z - len ell U := by
    have ge : len ell U ≤ (beta^k-1) * len ell Z := by
      by_contra! lt
      exact sound N w w' hw hw' Z Z' z z' lt meet
    obtain ⟨Z₁,Z₁',x,x',_,_,y,l⟩ := contact_forward lengths a a' eqn z z' meet hb neg
      (by linarith [len_nonneg pos Z])
    exact ⟨Z₁,Z₁',x,x',y,l⟩
  refine ⟨m,k,X,Y,X',Y',g,U,U',D,h,e,f,h',e',f',p,u,v,p',u',v',c,c',q,q',hm,k0,hXY,hXY',eqn,
    fun N => ⟨(run N).1,(run N).2.2.2.2.1,disp N⟩,C₁,C₂,C₃,C₄,?_,sound,
    mixed _ _ _ _ _ _ _ _ _ _ (Or.inl rfl) (Or.inr rfl) C₁ C₄,
    mixed _ _ _ _ _ _ _ _ _ _ (Or.inr rfl) (Or.inl rfl) C₂ C₃,
    advancing_centres_merge lengths big C₁ C₂,shared_difference C₁ C₂,?_,?_,?_⟩
  · obtain ⟨_,_,_,_,a,s,a',s',b,t,t',eτ,eτ',aa,_⟩ := A0
    intro eq
    have x := C₁.start
    have y := C₂.start
    rw [eτ] at x
    rw [eτ', ← eq] at y
    cases h with
    | nil =>
      rw [List.nil_append, List.cons_prefix_cons] at x y
      exact aa (x.1.symm.trans y.1)
    | cons l h =>
      rw [List.cons_append, List.cons_prefix_cons] at x y
      exact aa (x.1.symm.trans y.1)
  · intro N Z Z' z z' meet
    obtain ⟨_,_,_,_,y₂,y₃,_⟩ := (run N).2.2.2.2.1
    exact carry N _ _ _ _ (Or.inr rfl) (Or.inl rfl) y₂ y₃ Z Z' z z' meet
  · intro N Z Z' z z' meet
    obtain ⟨_,_,_,y₁,_,_,y₄⟩ := (run N).2.2.2.2.1
    exact carry N _ _ _ _ (Or.inl rfl) (Or.inr rfl) y₁ y₄ Z Z' z z' meet
  · intro Z Z' z z' meet a b
    refine rejoin_descends lengths hb w₁ w₂ c₁ c₂ cov.1 cov.2.1 z z' meet a b ?_
    have : (beta^k-1) * len ell Z < (beta^k-1) * B := by linarith
    exact (lt_of_mul_lt_mul_left this bk.le).le

end PisotSpec.CentreExclusion
