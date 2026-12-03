import Foundations.Substitutions.Dynamics.NativeReturnConsistency
import Foundations.Substitutions.Dynamics.TrapAlignedPeriodic

/-! A common cut in a finite recurrent overlap class gives a uniform
geometric spacing bound for common cuts in the actual descendants. -/

namespace PisotSpec.Subst

open Foundations.FiniteAdelicCarrier.Fourier

variable {n : ℕ} (sigma : Subst n)

theorem aligned_walk_at_each_depth {beta : ℝ} {ell : Fin n → ℝ}
    (hb : 0 < beta) (lengths : sigma.LengthVec beta ell)
    {o : Overlap n} (aligned : o.2.2 = 0) (r : ℕ) :
    ∃ t : Overlap n, ∃ W : List (Overlap n × (ℕ × ℕ)),
      sigma.IndexedOverlapWalk beta ell o W t ∧ W.length = r ∧ t.2.2 = 0 := by
  induction r with
  | zero => exact ⟨o, [], .nil o, rfl, aligned⟩
  | succ r ih =>
    obtain ⟨t, W, path, depth, atZero⟩ := ih
    have nonempty (a : Fin n) : 0 < (sigma.img a).length := by
      have w := sigma.len_img lengths a
      have positive : 0 < beta * ell a := mul_pos hb (lengths.1 a)
      by_contra! gone
      rw [List.length_eq_zero_iff.mp (by omega : (sigma.img a).length = 0)] at w
      exact positive.ne' (by simpa [len] using w.symm)
    let next := sigma.childAt beta ell t 0 0
    have offset : next.2.2 = 0 := by simp [next, childAt, pos_zero, atZero]
    have legal : IsOverlap ell next := by
      change next.2.2 < ell next.1 ∧ -ell next.2.1 < next.2.2
      rw [offset]
      exact ⟨lengths.1 _, neg_neg_of_pos (lengths.1 _)⟩
    have one : sigma.IndexedOverlapWalk beta ell t [(t,0,0)] next :=
      .cons (nonempty _) (nonempty _) legal (.nil _)
    exact ⟨next, W ++ [(t,0,0)], path.append sigma one, by simp [depth], offset⟩

/-- In a finite strongly connected class with an aligned overlap, one
bounded depth brings every parent cell to a common cut. Padding uses
the first aligned child and preserves the common cut. -/
theorem recurrent_trap_uniform_alignment {beta : ℝ} {ell : Fin n → ℝ}
    (hb : 0 < beta) (lengths : sigma.LengthVec beta ell)
    (T : Finset (Overlap n))
    (connected : ∀ s ∈ T, ∀ t ∈ T, Relation.ReflTransGen (sigma.IsChild beta ell) s t)
    {o : Overlap n} (ho : o ∈ T) (aligned : o.2.2 = 0) :
    ∃ h : ℕ, ∀ s ∈ T, ∃ t W,
      sigma.IndexedOverlapWalk beta ell s W t ∧ W.length = h ∧ t.2.2 = 0 := by
  classical
  have each (s : T) := indexed_of_reachable sigma (connected s.val s.property o ho)
  choose paths actual using each
  let h := (Finset.univ : Finset T).sup (fun s => (paths s).length)
  refine ⟨h, fun s hs => ?_⟩
  let S : T := ⟨s, hs⟩
  have hpath : (paths S).length ≤ h := Finset.le_sup (f := fun s => (paths s).length) (Finset.mem_univ S)
  obtain ⟨t, R, extend, depth, atZero⟩ :=
    sigma.aligned_walk_at_each_depth hb lengths aligned (h - (paths S).length)
  exact ⟨t, paths S ++ R, (actual S).append sigma extend,
    by simp only [List.length_append, depth]; omega, atZero⟩

private theorem aligned_walk_local_cuts {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell)
    {s t : Overlap n} {W : List (Overlap n × (ℕ × ℕ))}
    (path : sigma.IndexedOverlapWalk beta ell s W t) (aligned : t.2.2 = 0) :
    ∃ (i : Fin (sigma.iter W.length s.1).length) (j : Fin (sigma.iter W.length s.2.1).length),
      pos ell (sigma.iter W.length s.1) i =
        beta ^ W.length * s.2.2 + pos ell (sigma.iter W.length s.2.1) j := by
  obtain ⟨xp, hxp⟩ := path.iter_eq_indexedPrefixWord_append sigma true
  obtain ⟨yp, hyp⟩ := path.iter_eq_indexedPrefixWord_append sigma false
  change sigma.iter W.length s.1 = _ at hxp
  change sigma.iter W.length s.2.1 = _ at hyp
  let p := sigma.indexedPrefixWord true W
  let q := sigma.indexedPrefixWord false W
  have iFits : p.length < (sigma.iter W.length s.1).length := by
    rw [hxp]
    simp [p]
  have jFits : q.length < (sigma.iter W.length s.2.1).length := by
    rw [hyp]
    simp [q]
  have cutX : pos ell (sigma.iter W.length s.1) p.length = len ell p := by
    rw [hxp, pos_append_le _ _ _ _ (by simp [p]), pos_length]
  have cutY : pos ell (sigma.iter W.length s.2.1) q.length = len ell q := by
    rw [hyp, pos_append_le _ _ _ _ (by simp [q]), pos_length]
  have displacement : t.2.2 = beta ^ W.length * s.2.2 + len ell q - len ell p := by
    dsimp only [p,q]
    rw [len_indexedPrefixWord sigma lengths, len_indexedPrefixWord sigma lengths]
    exact path.offset_eq_prefixTranslations sigma
  refine ⟨⟨p.length,iFits⟩, ⟨q.length,jFits⟩, ?_⟩
  change pos ell _ p.length = beta ^ W.length * s.2.2 + pos ell _ q.length
  rw [cutX, cutY]
  linarith

/-- Every point in the joint support at generation `m+h` is within
`beta^h L` of a literal common cut, where `L` bounds the tile lengths.
This is uniform in the depth and in the two parent tiles. -/
theorem recurrent_trap_common_cut_nearby {beta : ℝ} {ell : Fin n → ℝ}
    (hb : 0 < beta) (lengths : sigma.LengthVec beta ell)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T)
    {h : ℕ} (alignment : ∀ s ∈ T, ∃ t W,
      sigma.IndexedOverlapWalk beta ell s W t ∧ W.length = h ∧ t.2.2 = 0)
    {L : ℝ} (bound : ∀ a, ell a ≤ L) {s : Overlap n} (hs : s ∈ T) (m : ℕ) (t : ℝ)
    (plus : 0 ≤ t ∧ t < len ell (sigma.iter m s.1))
    (minus : beta ^ m * s.2.2 ≤ t ∧ t < beta ^ m * s.2.2 + len ell (sigma.iter m s.2.1)) :
    ∃ i : Fin (sigma.iter (m + h) s.1).length, ∃ j : Fin (sigma.iter (m + h) s.2.1).length,
      pos ell (sigma.iter (m + h) s.1) i =
        beta ^ (m + h) * s.2.2 + pos ell (sigma.iter (m + h) s.2.1) j ∧
      |pos ell (sigma.iter (m + h) s.1) i - beta ^ h * t| ≤ beta ^ h * L := by
  let X := sigma.iter m s.1
  let Y := sigma.iter m s.2.1
  let delta := beta ^ m * s.2.2
  obtain ⟨i, _, hi, ile, ilt⟩ := exists_tile_of_mem ell lengths.1 X
    (k₁ := 0) (k₂ := X.length) (t := t)
    (by simpa only [pos_zero] using plus.1) (by simpa only [pos_length] using plus.2)
  obtain ⟨j, _, hj, jle, jlt⟩ := exists_tile_of_mem ell lengths.1 Y
    (k₁ := 0) (k₂ := Y.length) (t := t - delta)
    (by rw [pos_zero]; dsimp [delta]; linarith [minus.1])
    (by rw [pos_length]; dsimp [delta,Y]; linarith [minus.2])
  let c : Overlap n := (X[i], Y[j], delta + pos ell Y j - pos ell X i)
  have cLegal : IsOverlap ell c := by
    have a := pos_succ ell X i hi
    have b := pos_succ ell Y j hj
    constructor <;> dsimp only [c] <;> linarith
  have cMember : c ∈ T :=
    (sigma.descendant lengths hb (↑T : Set (Overlap n)) trap.closed
      (fun _ => 0) 0 (by simp) s hs m i j hi hj cLegal).1
  obtain ⟨target, W, path, depth, common⟩ := alignment c cMember
  obtain ⟨u, v, exactCut⟩ := sigma.aligned_walk_local_cuts lengths path common
  subst h
  obtain ⟨I,hI,_,ip⟩ := flatMap_tile_mk ell (sigma.iter W.length) (beta ^ W.length) (sigma.len_iter lengths W.length)
    X i u hi u.isLt
  obtain ⟨J,hJ,_,jp⟩ := flatMap_tile_mk ell (sigma.iter W.length) (beta ^ W.length) (sigma.len_iter lengths W.length)
    Y j v hj v.isLt
  have Xeq : sigma.iter (m + W.length) s.1 = X.flatMap (sigma.iter W.length) := sigma.iter_add m W.length _
  have Yeq : sigma.iter (m + W.length) s.2.1 = Y.flatMap (sigma.iter W.length) := sigma.iter_add m W.length _
  let ix : Fin (sigma.iter (m + W.length) s.1).length := ⟨I, by rwa [Xeq]⟩
  let iy : Fin (sigma.iter (m + W.length) s.2.1).length := ⟨J, by rwa [Yeq]⟩
  refine ⟨ix,iy,?_,?_⟩
  · change pos ell _ I = beta ^ (m + W.length) * s.2.2 + pos ell _ J
    rw [Xeq, Yeq, ip, jp, pow_add, exactCut]
    dsimp [c, delta]
    ring
  · change |pos ell _ I - beta ^ W.length * t| ≤ beta ^ W.length * L
    rw [Xeq, ip]
    have start := pos_nonneg ell lengths.1 (sigma.iter W.length X[i]) u
    have finish := pos_le_len ell lengths.1 (sigma.iter W.length X[i]) u
    rw [sigma.len_iter lengths] at finish
    have hplus := pos_succ ell X i hi
    have scale : 0 ≤ beta ^ W.length := pow_nonneg hb.le _
    have nearRight := mul_le_mul_of_nonneg_left ile scale
    have nearLeft := mul_le_mul_of_nonneg_left ilt.le scale
    have cap := mul_le_mul_of_nonneg_left (bound X[i]) scale
    rw [hplus, mul_add] at nearLeft
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A gap in common cuts at deep generations is at most twice the
uniform radius. Endpoints may be either common cuts or the boundaries
of the joint support. -/
theorem recurrent_trap_common_cut_gap_bound {beta : ℝ} {ell : Fin n → ℝ}
    (hb : 0 < beta) (lengths : sigma.LengthVec beta ell)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T)
    {h : ℕ} (alignment : ∀ s ∈ T, ∃ t W,
      sigma.IndexedOverlapWalk beta ell s W t ∧ W.length = h ∧ t.2.2 = 0)
    {L : ℝ} (bound : ∀ a, ell a ≤ L) {s : Overlap n} (hs : s ∈ T)
    (m : ℕ) {a b : ℝ} (ordered : a < b)
    (plus : 0 ≤ a ∧ b ≤ len ell (sigma.iter (m + h) s.1))
    (minus : beta ^ (m + h) * s.2.2 ≤ a ∧
      b ≤ beta ^ (m + h) * s.2.2 + len ell (sigma.iter (m + h) s.2.1))
    (noCut : ∀ (i : Fin (sigma.iter (m + h) s.1).length)
      (j : Fin (sigma.iter (m + h) s.2.1).length),
      pos ell (sigma.iter (m + h) s.1) i =
        beta ^ (m + h) * s.2.2 + pos ell (sigma.iter (m + h) s.2.1) j →
      ¬ (a < pos ell (sigma.iter (m + h) s.1) i ∧ pos ell (sigma.iter (m + h) s.1) i < b)) :
    b - a ≤ 2 * (beta ^ h * L) := by
  let scale := beta ^ h
  have scalePos : 0 < scale := pow_pos hb _
  let t := (a + b) / (2 * scale)
  have midpoint : scale * t = (a + b) / 2 := by
    dsimp [t]
    field_simp
  have width (c : Fin n) : len ell (sigma.iter (m + h) c) = scale * len ell (sigma.iter m c) := by
    rw [sigma.len_iter lengths, sigma.len_iter lengths, pow_add]
    dsimp [scale]
    ring
  have shift : beta ^ (m + h) * s.2.2 = scale * (beta ^ m * s.2.2) := by
    rw [pow_add]
    dsimp [scale]
    ring
  have plusAtT : 0 ≤ t ∧ t < len ell (sigma.iter m s.1) := by
    have upper := plus.2
    rw [width] at upper
    constructor
    · apply (mul_le_mul_iff_of_pos_left scalePos).mp
      rw [mul_zero, midpoint]
      linarith [plus.1]
    · apply (mul_lt_mul_iff_of_pos_left scalePos).mp
      rw [midpoint]
      linarith
  have minusAtT : beta ^ m * s.2.2 ≤ t ∧
      t < beta ^ m * s.2.2 + len ell (sigma.iter m s.2.1) := by
    have lower := minus.1
    have upper := minus.2
    rw [shift] at lower
    rw [shift, width] at upper
    constructor
    · apply (mul_le_mul_iff_of_pos_left scalePos).mp
      rw [midpoint]
      linarith
    · apply (mul_lt_mul_iff_of_pos_left scalePos).mp
      rw [midpoint, mul_add]
      linarith
  obtain ⟨i,j,cut,near⟩ :=
    sigma.recurrent_trap_common_cut_nearby hb lengths trap alignment bound hs m t plusAtT minusAtT
  rw [show beta ^ h * t = (a + b)/2 from midpoint] at near
  by_contra! tooLong
  have sides := abs_le.mp near
  exact noCut i j cut ⟨by linarith [sides.1], by linarith [sides.2]⟩

end PisotSpec.Subst
