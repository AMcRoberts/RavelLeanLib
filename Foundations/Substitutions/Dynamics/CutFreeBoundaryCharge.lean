import Foundations.Substitutions.Dynamics.TrapSubstitution
import Foundations.Substitutions.Dynamics.IndexedReturnWords
import Foundations.Substitutions.Dynamics.TrapSegmentBalance
import Foundations.Substitutions.Dynamics.TrapOwnership
import Foundations.Substitutions.Dynamics.TrapSwapRank
import Foundations.Substitutions.Dynamics.NativeWordRealization
import Foundations.Substitutions.Dynamics.OrderedSignatureNoErasure

/-! In the cut-free branch the left-to-right subdivision has an exact
odd boundary charge with eigenvalue one, obtained from cut ownership. -/

namespace PisotSpec.Subst

open Matrix Foundations.Substitutions.Dynamics.WordSystemBoundary

variable {n : ℕ} (sigma : Subst n)

noncomputable def leftOwner (o : Overlap n) : ℂ :=
  if o.2.2 < 0 then 1 else -1

noncomputable def rightOwner (ell : Fin n → ℝ) (o : Overlap n) : ℂ :=
  if ell o.1 < o.2.2 + ell o.2.1 then 1 else -1

/-- As long as the endpoint owners stay fixed, the signed charge is
minus twice the slope of the overlap length in the translation direction. -/
theorem overlap_length_translation_response {ell : Fin n → ℝ}
    (o : Overlap n) (shift : ℝ)
    (left : o.2.2 + shift < 0 ↔ o.2.2 < 0)
    (right : ell o.1 < o.2.2 + shift + ell o.2.1 ↔ ell o.1 < o.2.2 + ell o.2.1) :
    (ovLen ell (o.1,o.2.1,o.2.2 + shift) : ℂ) =
      (ovLen ell o : ℂ) - (shift : ℂ) * (rightOwner ell o - leftOwner o) / 2 := by
  by_cases l : o.2.2 < 0
  · have ls := left.mpr l
    by_cases r : ell o.1 < o.2.2 + ell o.2.1
    · have rs := right.mpr r
      simp [ovLen,min_eq_left r.le,min_eq_left rs.le,max_eq_left l.le,max_eq_left ls.le,
        leftOwner,rightOwner,l,r]
    · have rs := not_congr right |>.mpr r
      simp [ovLen,min_eq_right (le_of_not_gt r),min_eq_right (le_of_not_gt rs),
        max_eq_left l.le,max_eq_left ls.le,leftOwner,rightOwner,l,r]
      ring
  · have ls := not_congr left |>.mpr l
    by_cases r : ell o.1 < o.2.2 + ell o.2.1
    · have rs := right.mpr r
      simp [ovLen,min_eq_left r.le,min_eq_left rs.le,max_eq_right (le_of_not_gt l),
        max_eq_right (le_of_not_gt ls),leftOwner,rightOwner,l,r]
      ring
    · have rs := not_congr right |>.mpr r
      simp [ovLen,min_eq_right (le_of_not_gt r),min_eq_right (le_of_not_gt rs),
        max_eq_right (le_of_not_gt l),max_eq_right (le_of_not_gt ls),leftOwner,rightOwner,l,r]

theorem boundary_charge_swap {ell : Fin n → ℝ} (o : Overlap n)
    (left : o.2.2 ≠ 0) (right : ell o.1 ≠ o.2.2 + ell o.2.1) :
    rightOwner ell (swapO o) - leftOwner (swapO o) =
      -(rightOwner ell o - leftOwner o) := by
  have swapLeft : leftOwner (swapO o) = -leftOwner o := by
    rcases lt_or_gt_of_ne left with h | h
    · have opposite : ¬ -o.2.2 < 0 := by linarith
      simp [leftOwner, swapO, h, opposite]
    · have opposite : -o.2.2 < 0 := by linarith
      simp [leftOwner, swapO, h.not_gt, opposite]
  have swapRight : rightOwner ell (swapO o) = -rightOwner ell o := by
    rcases lt_or_gt_of_ne right with h | h
    · have opposite : ¬ ell o.2.1 < -o.2.2 + ell o.1 := by linarith
      simp [rightOwner, swapO, h, opposite]
    · have opposite : ell o.2.1 < -o.2.2 + ell o.1 := by linarith
      simp [rightOwner, swapO, h.not_gt, opposite]
  rw [swapLeft, swapRight]
  ring

theorem owners_agree_at_adjacent_cut {ell : Fin n → ℝ} {a b : Overlap n}
    (adjacent : Adj ell a b) (separate : b.2.2 ≠ 0) :
    rightOwner ell a = leftOwner b := by
  obtain ⟨hover, cut | cut | cut⟩ := adjacent
  · obtain ⟨_, d, right⟩ := cut
    have left : b.2.2 < 0 := by rw [d]; linarith [hover.1]
    simp [rightOwner, leftOwner, right, left]
  · obtain ⟨_, d, right⟩ := cut
    have left : ¬ b.2.2 < 0 := by rw [d]; linarith [hover.2]
    have notRight : ¬ ell a.1 < a.2.2 + ell a.2.1 := by linarith
    simp [rightOwner, leftOwner, notRight, left]
  · exact (separate cut.2).elim

/-- The sign of the ending cut of the last child determines the ending
sheet of its parent whenever the child ends strictly on one sheet. -/
private theorem terminal_child_end_order {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {o : Overlap n} {j k : ℕ}
    (candidate : sigma.SInv beta ell o j k)
    (terminal : ¬ sigma.InRange o (sigma.nxt beta ell o j k)) :
    (sigma.endX ell o j < sigma.endY beta ell o k →
      ell o.1 < o.2.2 + ell o.2.1) ∧
    (sigma.endY beta ell o k < sigma.endX ell o j →
      o.2.2 + ell o.2.1 < ell o.1) := by
  obtain ⟨⟨hj,hk⟩,_,_⟩ := candidate
  constructor
  · intro order
    have final : j + 1 = (sigma.img o.1).length := by
      unfold nxt at terminal
      rw [if_pos order] at terminal
      unfold InRange at terminal
      simp only at terminal
      by_contra unequal
      exact terminal ⟨by omega,hk⟩
    have xend : sigma.endX ell o j = beta * ell o.1 := by
      unfold endX
      rw [final, pos_length, sigma.len_img lengths]
    have yend : sigma.endY beta ell o k ≤ beta * (o.2.2 + ell o.2.1) := by
      unfold endY
      have b := pos_le_len ell lengths.1 (sigma.img o.2.1) (k + 1)
      rw [sigma.len_img lengths] at b
      linarith
    rw [xend] at order
    exact lt_of_mul_lt_mul_left (order.trans_le yend) hb.le
  · intro order
    have notOther : ¬ sigma.endX ell o j < sigma.endY beta ell o k := by linarith
    have final : k + 1 = (sigma.img o.2.1).length := by
      unfold nxt at terminal
      rw [if_neg notOther, if_pos order] at terminal
      unfold InRange at terminal
      simp only at terminal
      by_contra unequal
      exact terminal ⟨hj,by omega⟩
    have yend : sigma.endY beta ell o k = beta * (o.2.2 + ell o.2.1) := by
      unfold endY
      rw [final, pos_length, sigma.len_img lengths]
      ring
    have xend : sigma.endX ell o j ≤ beta * ell o.1 := by
      unfold endX
      have b := pos_le_len ell lengths.1 (sigma.img o.1) (j + 1)
      rwa [sigma.len_img lengths] at b
    rw [yend] at order
    exact lt_of_mul_lt_mul_left (order.trans_le xend) hb.le

/-- Exact cut-ownership charge on the complete ordered subdivision.
Here cut-free means both endpoint comparisons are strict for each
cell, including the last cell of a refinement. -/
theorem cut_free_boundary_charge_fixed {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {T : Finset (Overlap n)}
    (trap : sigma.IsTrapSet beta ell T)
    (noLeft : ∀ o ∈ T, o.2.2 ≠ 0)
    (noRight : ∀ o ∈ T, ell o.1 ≠ o.2.2 + ell o.2.1) :
    let W := sigma.trapWord lengths hb T
      (fun o ho => ⟨trap.overlap o ho,trap.noncoin o ho⟩) trap.closed
    let P : T → ℂ := fun v => leftOwner v.val
    let N : T → ℂ := fun v => rightOwner ell v.val
    WordSystem.bdry P N ᵥ* W.mat = WordSystem.bdry P N := by
  let W := sigma.trapWord lengths hb T
    (fun o ho => ⟨trap.overlap o ho,trap.noncoin o ho⟩) trap.closed
  let P : T → ℂ := fun v => leftOwner v.val
  let N : T → ℂ := fun v => rightOwner ell v.val
  have chain : ∀ s : T, WordSystem.ChainAdj (fun a b : T => Adj ell a.val b.val) (W.img s) := by
    intro s
    apply chainAdj_val
    change WordSystem.ChainAdj (Adj ell) ((sigma.trapImg lengths hb T
      (fun o ho => ⟨trap.overlap o ho,trap.noncoin o ho⟩) trap.closed s).map Subtype.val)
    rw [trapImg_val]
    exact sigma.trapSub_chain lengths hb (trap.overlap s.val s.property)
  have matching : ∀ a b : T, Adj ell a.val b.val → N a = P b :=
    fun a b h => owners_agree_at_adjacent_cut h (noLeft b.val b.property)
  have leftFixed : P ∘ W.firstL = P := by
    funext s
    by_cases neg : s.val.2.2 < 0
    · have sign := sigma.trapWord_first_off_nonpos lengths hb T
        (fun o ho => ⟨trap.overlap o ho,trap.noncoin o ho⟩) trap.closed s neg.le
      have strict : (W.firstL s).val.2.2 < 0 :=
        lt_of_le_of_ne sign (noLeft _ (W.firstL s).property)
      simp [P, leftOwner, strict, neg]
    · have sign := sigma.trapWord_first_off_nonneg lengths hb T
        (fun o ho => ⟨trap.overlap o ho,trap.noncoin o ho⟩) trap.closed s (le_of_not_gt neg)
      have weak : 0 ≤ (W.firstL s).val.2.2 := sign
      simp [P, leftOwner, not_lt_of_ge weak, neg]
  have rightFixed : N ∘ W.lastL = N := by
    funext s
    obtain ⟨j,k,inv,last,seen⟩ := sigma.trapSub_last lengths hb (trap.overlap s.val s.property)
    have atChild : (W.lastL s).val = sigma.pairChild beta ell s.val j k :=
      sigma.trapWord_lastL lengths hb T (fun o ho => ⟨trap.overlap o ho,trap.noncoin o ho⟩)
        trap.closed seen
    have hj : j < (sigma.img s.val.1).length := inv.1.1
    have hk : k < (sigma.img s.val.2.1).length := inv.1.2
    have ex := sigma.endX_eq (ℓ := ell) (o := s.val) hj
    have ey := sigma.endY_eq (β := beta) (ℓ := ell) (o := s.val) hk
    have marker := noRight (W.lastL s).val (W.lastL s).property
    rw [atChild, pairChild_fst hj, pairChild_snd hk, pairChild_off] at marker
    have ⟨fromPlus,fromMinus⟩ := sigma.terminal_child_end_order lengths hb inv last
    change rightOwner ell (W.lastL s).val = rightOwner ell s.val
    rw [atChild]
    unfold rightOwner
    rw [pairChild_fst hj, pairChild_snd hk, pairChild_off]
    rcases lt_or_gt_of_ne marker with p | m
    · have caseP : sigma.endX ell s.val j < sigma.endY beta ell s.val k := by
        rw [ex, ey]
        linarith
      rw [if_pos p, if_pos (fromPlus caseP)]
    · have caseM : sigma.endY beta ell s.val k < sigma.endX ell s.val j := by
        rw [ex, ey]
        linarith
      rw [if_neg (not_lt_of_ge m.le), if_neg (not_lt_of_ge (fromMinus caseM).le)]
  change WordSystem.bdry P N ᵥ* W.mat = _
  rw [WordSystem.bdry_vecMul_adj W _ chain P N matching, leftFixed, rightFixed]

/-- In a wide seam-free joint interval some child has its left cut
from the plus sheet and its right cut from the minus sheet. This is
proved by locating literal cuts, without an adjacency-readability
assumption. -/
theorem cut_free_trap_has_mixed_owners {beta : ℝ} {ell : Fin n → ℝ}
    (expanding : 1 < beta) (lengths : sigma.LengthVec beta ell)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T)
    (noLeft : ∀ o ∈ T, o.2.2 ≠ 0)
    {s : Overlap n} (hs : s ∈ T) :
    ∃ o ∈ T, o.2.2 < 0 ∧ o.2.2 + ell o.2.1 < ell o.1 ∧
      ∃ v ∈ T, Adj ell o v := by
  classical
  let L := ∑ a : Fin n, ell a
  have ellBound (a : Fin n) : ell a ≤ L :=
    Finset.single_le_sum (fun b _ => (lengths.1 b).le) (Finset.mem_univ a)
  have Lpos : 0 < L := (lengths.1 s.1).trans_le (ellBound s.1)
  have hb := zero_lt_one.trans expanding
  have hO := trap.overlap s hs
  let p := max 0 s.2.2
  let q := min (ell s.1) (s.2.2 + ell s.2.1)
  have width : p < q := by
    dsimp [p,q]
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨lengths.1 _, by linarith [hO.2]⟩, ⟨hO.1, by linarith [lengths.1 s.2.1]⟩⟩
  obtain ⟨m, wide⟩ := pow_unbounded_of_one_lt (3 * L / (q - p)) expanding
  let X := sigma.iter m s.1
  let Y := sigma.iter m s.2.1
  let shift := beta ^ m * s.2.2
  let a := beta ^ m * p
  let b := beta ^ m * q
  have scale := pow_pos hb m
  have big : 3 * L < b - a := by
    have h := (div_lt_iff₀ (sub_pos.mpr width)).mp wide
    dsimp [b,a]
    linarith
  have jointLeft : 0 ≤ a ∧ shift ≤ a :=
    ⟨mul_nonneg scale.le (le_max_left _ _),
      mul_le_mul_of_nonneg_left (le_max_right _ _) scale.le⟩
  have jointRight : b ≤ len ell X ∧ b ≤ shift + len ell Y := by
    change b ≤ len ell (sigma.iter m s.1) ∧
      b ≤ shift + len ell (sigma.iter m s.2.1)
    rw [sigma.len_iter lengths, sigma.len_iter lengths]
    constructor
    · exact mul_le_mul_of_nonneg_left (min_le_left _ _) scale.le
    · dsimp only [b,shift,q]
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) scale.le
  have inBoth (i : Fin X.length) (j : Fin Y.length) {t : ℝ}
      (xStart : pos ell X i ≤ t) (xStop : t < pos ell X (i.val + 1))
      (yStart : shift + pos ell Y j ≤ t) (yStop : t < shift + pos ell Y (j.val + 1)) :
      (X[i], Y[j], shift + pos ell Y j - pos ell X i) ∈ T := by
    have xEnd := pos_succ ell X i.val i.isLt
    have yEnd := pos_succ ell Y j.val j.isLt
    change pos ell X (i.val + 1) = pos ell X i + ell X[i] at xEnd
    change pos ell Y (j.val + 1) = pos ell Y j + ell Y[j] at yEnd
    have legal : IsOverlap ell (X[i], Y[j], shift + pos ell Y j - pos ell X i) := by
      constructor <;> simp only <;> linarith
    exact (sigma.descendant lengths hb (↑T : Set (Overlap n)) trap.closed
      (fun _ => 0) 0 (by simp) s hs m i j i.isLt j.isLt legal).1
  obtain ⟨j, _, hj, lastY, nextY⟩ := exists_tile_of_mem ell lengths.1 Y
    (k₁ := 0) (k₂ := Y.length) (t := a + 2 * L - shift)
    (by rw [pos_zero]; linarith [jointLeft.2])
    (by rw [pos_length]; linarith [jointRight.2])
  let Ycut := shift + pos ell Y j
  have beginsFar : a + L < Ycut := by
    rw [pos_succ ell Y j hj] at nextY
    dsimp [Ycut]
    linarith [ellBound Y[j]]
  have endsNear : Ycut < b := by dsimp [Ycut]; linarith
  obtain ⟨i, _, hi, coverX, endX⟩ := exists_tile_of_mem ell lengths.1 X
    (k₁ := 0) (k₂ := X.length) (t := Ycut)
    (by rw [pos_zero]; linarith [jointLeft.1]) (by rw [pos_length]; linarith [jointRight.1])
  let ix : Fin X.length := ⟨i,hi⟩
  let jy : Fin Y.length := ⟨j,hj⟩
  let Xcut := pos ell X i
  have xpos : a < Xcut := by
    rw [pos_succ ell X i hi] at endX
    dsimp [Xcut]
    linarith [ellBound X[i]]
  have strictX : Xcut < Ycut := by
    have inT := inBoth ix jy coverX endX (le_refl Ycut)
      (by rw [pos_succ ell Y j hj]; dsimp [Ycut]; linarith [lengths.1 Y[j]])
    exact lt_of_le_of_ne coverX (fun equal => noLeft _ inT (by dsimp [Xcut,Ycut] at equal; linarith))
  obtain ⟨j', _, hj', coversX, beyondX⟩ := exists_tile_of_mem ell lengths.1 Y
    (k₁ := 0) (k₂ := Y.length) (t := Xcut - shift)
    (by rw [pos_zero]; linarith [jointLeft.2])
    (by rw [pos_length]; linarith [jointRight.2])
  let jy' : Fin Y.length := ⟨j',hj'⟩
  let d := shift + pos ell Y j' - Xcut
  let mixed : Overlap n := (X[ix],Y[jy'],d)
  have hMixed : mixed ∈ T :=
    inBoth ix jy' (le_refl Xcut) (strictX.trans endX) (by linarith) (by linarith)
  have dNeg : d < 0 := lt_of_le_of_ne (by dsimp [d]; linarith) (noLeft mixed hMixed)
  have beforeIndex : j' < j := by
    by_contra! ge
    have monotone := pos_mono ell lengths.1 Y ge
    dsimp [Ycut] at strictX
    linarith
  have endBefore := pos_mono ell lengths.1 Y (show j' + 1 ≤ j by omega)
  have yp := pos_succ ell Y j' hj'
  have xp := pos_succ ell X i hi
  have right : mixed.2.2 + ell mixed.2.1 < ell mixed.1 := by
    change shift + pos ell Y j' - pos ell X i + ell Y[j'] < ell X[i]
    dsimp [Ycut] at endX
    linarith
  have follows : j' + 1 < Y.length := by omega
  let jNext : Fin Y.length := ⟨j' + 1,follows⟩
  let cut := shift + pos ell Y (j' + 1)
  let neighbor : Overlap n := (X[ix], Y[jNext], cut - Xcut)
  have neighborMem : neighbor ∈ T :=
    inBoth ix jNext (by dsimp [cut,Xcut]; linarith) (by dsimp [cut,Ycut] at *; linarith)
      (le_refl cut)
      (by
        have positiveStep := pos_succ ell Y (j' + 1) follows
        dsimp [cut]
        linarith [lengths.1 Y[j' + 1]])
  refine ⟨mixed,hMixed,dNeg,right,neighbor,neighborMem,
    trap.overlap _ hMixed, Or.inr (Or.inl ⟨rfl,?_,right⟩)⟩
  change shift + pos ell Y (j' + 1) - pos ell X i =
    shift + pos ell Y j' - pos ell X i + ell Y[j']
  linarith

/-- A last indexed overlapping pair is determined by the right end
of the entire child patch. This does not merge occurrence indices. -/
private theorem terminal_indices_unique {beta : ℝ} {ell : Fin n → ℝ}
    (positive : ∀ a, 0 < ell a) {s : Overlap n} {j k j' k' : ℕ}
    (one : sigma.SInv beta ell s j k) (two : sigma.SInv beta ell s j' k')
    (doneOne : ¬ sigma.InRange s (sigma.nxt beta ell s j k))
    (doneTwo : ¬ sigma.InRange s (sigma.nxt beta ell s j' k')) :
    j = j' ∧ k = k' := by
  let X := sigma.img s.1
  let Y := sigma.img s.2.1
  let d := beta * s.2.2
  let R := min (len ell X) (d + len ell Y)
  have bounds (j k : ℕ) (inv : sigma.SInv beta ell s j k)
      (done : ¬ sigma.InRange s (sigma.nxt beta ell s j k)) :
      pos ell X j < R ∧ R ≤ pos ell X (j + 1) ∧
      d + pos ell Y k < R ∧ R ≤ d + pos ell Y (k + 1) := by
    obtain ⟨⟨hj,hk⟩, crossX,crossY⟩ := inv
    have terminal := sigma.rightP_terminal positive
      (show sigma.SInv beta ell s j k from ⟨⟨hj,hk⟩,crossX,crossY⟩) done
    change min (pos ell X (j + 1)) (d + pos ell Y (k + 1)) = R at terminal
    have xPos := pos_succ ell X j hj
    have yPos := pos_succ ell Y k hk
    rw [← terminal]
    exact ⟨lt_min_iff.mpr ⟨by linarith [positive X[j]],crossX⟩, min_le_left _ _,
      lt_min_iff.mpr ⟨crossY,by linarith [positive Y[k]]⟩, min_le_right _ _⟩
  obtain ⟨xl,xr,yl,yr⟩ := bounds j k one doneOne
  obtain ⟨xl',xr',yl',yr'⟩ := bounds j' k' two doneTwo
  constructor
  · rcases lt_trichotomy j j' with h | h | h
    · have comp := pos_mono ell positive X (Nat.succ_le_of_lt h)
      linarith
    · exact h
    · have comp := pos_mono ell positive X (Nat.succ_le_of_lt h)
      linarith
  · rcases lt_trichotomy k k' with h | h | h
    · have comp := pos_mono ell positive Y (Nat.succ_le_of_lt h)
      linarith
    · exact h
    · have comp := pos_mono ell positive Y (Nat.succ_le_of_lt h)
      linarith

/-- An original indexed child of a cell that has a right neighbor
also has a right neighbor in the closed class. This covers the last
child, where the neighbor lies in the next parent image. -/
theorem child_keeps_spatial_successor {beta : ℝ} {ell : Fin n → ℝ}
    (hb : 0 < beta) (lengths : sigma.LengthVec beta ell)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T)
    {s t : Overlap n} (source : s ∈ T) (next : ∃ u ∈ T, Adj ell s u)
    (child : sigma.IsChild beta ell s t) : ∃ u ∈ T, Adj ell t u := by
  obtain ⟨u,hu,adjacent⟩ := next
  obtain ⟨j,k,hj,hk,definition,legal⟩ := child
  have eq : t = sigma.pairChild beta ell s j k := by
    simpa [pairChild, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hk] using definition
  have inv : sigma.SInv beta ell s j k := by
    have hov : IsOverlap ell (sigma.pairChild beta ell s j k) := eq ▸ legal
    have a := hov.1
    have b := hov.2
    rw [pairChild_off, pairChild_fst hj] at a
    rw [pairChild_off, pairChild_snd hk] at b
    refine ⟨⟨hj,hk⟩,?_,?_⟩
    · rw [endY_eq hk]
      linarith
    · rw [endX_eq hj]
      linarith
  by_cases inside : sigma.InRange s (sigma.nxt beta ell s j k)
  · let nextJ := (sigma.nxt beta ell s j k).1
    let nextK := (sigma.nxt beta ell s j k).2
    have hj' : nextJ < (sigma.img s.1).length := inside.1
    have hk' : nextK < (sigma.img s.2.1).length := inside.2
    let v := sigma.pairChild beta ell s nextJ nextK
    have live : sigma.IsChild beta ell s v := by
      refine ⟨nextJ,nextK,hj',hk',?_,pairChild_isOverlap (sInv_nxt lengths.1 inv inside)⟩
      simp [v,pairChild,List.getElem?_eq_getElem hj',List.getElem?_eq_getElem hk']
    exact ⟨v,trap.closed s source v live,eq.symm ▸ adj_nxt lengths.1 inv inside⟩
  · obtain ⟨rightChild,leftNeighbor,last,first,adj⟩ := sigma.adj_step lengths hb adjacent
    obtain ⟨j',k',inv',done',last'⟩ := sigma.trapSub_last lengths hb adjacent.1
    obtain ⟨eJ,eK⟩ := sigma.terminal_indices_unique lengths.1 inv inv' inside done'
    have lastT : (sigma.trapSub beta ell s).getLast? = some t := by
      simpa only [eq,eJ,eK] using last'
    have atRight : t = rightChild := Option.some.inj (lastT.symm.trans last)
    have seen : leftNeighbor ∈ sigma.trapSub beta ell u := by
      generalize sigma.trapSub beta ell u = l at first ⊢
      cases l with
      | nil => simp at first
      | cons a rest =>
        have eq : a = leftNeighbor := by simpa using first
        subst a
        exact List.mem_cons_self ..
    have inT := trap.closed u hu leftNeighbor
      (sigma.trapSub_mem lengths hb (trap.overlap u hu) seen)
    exact ⟨leftNeighbor,inT,atRight.symm ▸ adj⟩

/-- In a recurrent class, left seam-freeness excludes common right
endpoints too. A spatial neighbor is carried through every indexed
continuation, including at the boundary of a parent. -/
theorem recurrent_no_left_seam_forces_no_right_seam {beta : ℝ} {ell : Fin n → ℝ}
    (expanding : 1 < beta) (lengths : sigma.LengthVec beta ell)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T) (nonempty : T.Nonempty)
    (connected : ∀ s ∈ T, ∀ t ∈ T, Relation.ReflTransGen (sigma.IsChild beta ell) s t)
    (noLeft : ∀ o ∈ T, o.2.2 ≠ 0) :
    ∀ o ∈ T, ell o.1 ≠ o.2.2 + ell o.2.1 := by
  obtain ⟨s,hs⟩ := nonempty
  obtain ⟨u,hu,_,_,neighbor⟩ :=
    sigma.cut_free_trap_has_mixed_owners expanding lengths trap noLeft hs
  have travels {o : Overlap n} (path : Relation.ReflTransGen (sigma.IsChild beta ell) u o) :
      o ∈ T ∧ ∃ v ∈ T, Adj ell o v := by
    induction path with
    | refl => exact ⟨hu,neighbor⟩
    | @tail c d _ actual ih =>
      exact ⟨trap.closed c ih.1 d actual,
        sigma.child_keeps_spatial_successor (zero_lt_one.trans expanding) lengths trap ih.1 ih.2 actual⟩
  intro o ho ties
  obtain ⟨v,hv,adj⟩ := (travels (connected u hu o ho)).2
  rcases adj.2 with first | second | common
  · linarith [first.2.2]
  · linarith [second.2.2]
  · exact noLeft v hv common.2

/-- In the cut-free case the eigenvalue-one boundary charge is
nonzero. The first- and last-cut signs are fixed without hypothesizing
a cyclotomic eigenvalue of the overlap transfer. -/
theorem cut_free_trap_boundary_has_eigenvalue_one {beta : ℝ} {ell : Fin n → ℝ}
    (expanding : 1 < beta) (lengths : sigma.LengthVec beta ell)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T) (nonempty : T.Nonempty)
    (noLeft : ∀ o ∈ T, o.2.2 ≠ 0)
    (noRight : ∀ o ∈ T, ell o.1 ≠ o.2.2 + ell o.2.1) :
    let W := sigma.trapWord lengths (zero_lt_one.trans expanding) T
      (fun o ho => ⟨trap.overlap o ho,trap.noncoin o ho⟩) trap.closed
    ∃ f : T → ℂ, f ≠ 0 ∧ f ᵥ* W.mat = f := by
  obtain ⟨o,ho⟩ := nonempty
  obtain ⟨m,hm,left,right,_⟩ := sigma.cut_free_trap_has_mixed_owners expanding lengths trap noLeft ho
  let P : T → ℂ := fun v => leftOwner v.val
  let N : T → ℂ := fun v => rightOwner ell v.val
  have signal : WordSystem.bdry P N ≠ 0 := by
    intro zero
    have coordinate := congrFun zero (⟨m,hm⟩ : T)
    norm_num [WordSystem.bdry, P, N, leftOwner, rightOwner, left, not_lt_of_ge right.le] at coordinate
  exact ⟨_,signal,sigma.cut_free_boundary_charge_fixed lengths (zero_lt_one.trans expanding)
    trap noLeft noRight⟩

/-- Every nonempty recurrent trap without a common left cut carries
a nonzero fixed signed boundary charge for the ordered overlap substitution. -/
theorem recurrent_cut_free_boundary_has_eigenvalue_one {beta : ℝ} {ell : Fin n → ℝ}
    (expanding : 1 < beta) (lengths : sigma.LengthVec beta ell)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T) (nonempty : T.Nonempty)
    (connected : ∀ s ∈ T, ∀ t ∈ T, Relation.ReflTransGen (sigma.IsChild beta ell) s t)
    (noLeft : ∀ o ∈ T, o.2.2 ≠ 0) :
    let W := sigma.trapWord lengths (zero_lt_one.trans expanding) T
      (fun o ho => ⟨trap.overlap o ho,trap.noncoin o ho⟩) trap.closed
    ∃ f : T → ℂ, f ≠ 0 ∧ f ᵥ* W.mat = f :=
  sigma.cut_free_trap_boundary_has_eigenvalue_one expanding lengths trap nonempty noLeft
    (sigma.recurrent_no_left_seam_forces_no_right_seam expanding lengths trap nonempty connected noLeft)

/-- The ordered integer transfer of a cut-free recurrent trap has
the linear characteristic factor X - 1. -/
theorem recurrent_cut_free_transfer_has_linear_factor {beta : ℝ} {ell : Fin n → ℝ}
    (expanding : 1 < beta) (lengths : sigma.LengthVec beta ell)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T) (nonempty : T.Nonempty)
    (connected : ∀ s ∈ T, ∀ t ∈ T, Relation.ReflTransGen (sigma.IsChild beta ell) s t)
    (noLeft : ∀ o ∈ T, o.2.2 ≠ 0) :
    Polynomial.X - 1 ∣ (sigma.trapMatZ lengths (zero_lt_one.trans expanding) T
      (fun o ho => ⟨trap.overlap o ho,trap.noncoin o ho⟩) trap.closed).charpoly := by
  classical
  have hb : 0 < beta := zero_lt_one.trans expanding
  let admissible := fun o ho => And.intro (trap.overlap o ho) (trap.noncoin o ho)
  let W := sigma.trapWord lengths hb T admissible trap.closed
  let C := sigma.trapMatZ lengths hb T admissible trap.closed
  obtain ⟨f,nonzero,fixed⟩ :=
    sigma.recurrent_cut_free_boundary_has_eigenvalue_one expanding lengths trap nonempty connected noLeft
  change f ᵥ* W.mat = f at fixed
  have detZero : (Matrix.scalar T (1 : ℂ) - W.mat).det = 0 := by
    refine Matrix.exists_vecMul_eq_zero_iff.mp ⟨f,nonzero,?_⟩
    rw [Matrix.vecMul_sub, fixed, map_one, Matrix.vecMul_one, sub_self]
  rw [← Matrix.eval_charpoly, sigma.trapWord_mat_eq, Matrix.charpoly_map,
    Polynomial.eval_map] at detZero
  have value : Polynomial.eval (1 : ℤ) C.charpoly = 0 := by
    have castZero : (↑(Polynomial.eval (1 : ℤ) C.charpoly) : ℂ) = 0 := by
      simpa [C] using detZero
    exact_mod_cast castZero
  rw [← Polynomial.C_1, Polynomial.dvd_iff_isRoot]
  exact value

open Polynomial in
private theorem pisot_charpoly_boundary_readouts {p : ℤ[X]} {beta : ℝ}
    (pisot : IsPisotPoly p beta) :
    (p.map (Int.castRingHom ℂ)).eval (beta : ℂ) = 0 ∧
      (p.map (Int.castRingHom ℂ)).eval 1 ≠ 0 := by
  have nonzero := (pisot.1.map (Int.castRingHom ℂ)).ne_zero
  refine ⟨(rootMultiplicity_pos nonzero).1 (by rw [pisot.2.2.1]; norm_num), ?_⟩
  intro root
  have different : (1 : ℂ) ≠ (beta : ℂ) := by
    intro eq
    exact (ne_of_lt pisot.2.1) (by simpa using congrArg Complex.re eq)
  have small := pisot.2.2.2 1 ((mem_roots nonzero).2 root) different
  simp at small

private theorem row_power_at_depth {S : Type*} [Fintype S] [DecidableEq S]
    (C : Matrix S S ℂ) (f : S → ℂ) (z : ℂ) (relation : f ᵥ* C = z • f) (r : ℕ) :
    f ᵥ* C ^ r = z ^ r • f := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ C, ← vecMul_vecMul, ih, smul_vecMul, relation, smul_smul, pow_succ z]

open Polynomial in
/-- The positive and negative coefficients of the original incidence
polynomial give two finite descendant packets of exactly equal total length
and distinct boundary charges. Every starting depth gives the same charge
difference. Each packet takes whole ordered child distributions at the
indicated depths with the indicated multiplicities. -/
theorem recurrent_cut_free_equal_mass_distinct_boundary
    {beta : ℝ} {ell : Fin n → ℝ} (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T) (nonempty : T.Nonempty)
    (connected : ∀ s ∈ T, ∀ t ∈ T, Relation.ReflTransGen (sigma.IsChild beta ell) s t)
    (noLeft : ∀ o ∈ T, o.2.2 ≠ 0)
    (source : ∃ o ∈ T, sigma.RealOverlap beta ell o) :
    let p := sigma.mat.charpoly
    let W := sigma.trapWord lengths (zero_lt_one.trans pisot.2.1) T
      (fun o ho => ⟨trap.overlap o ho,trap.noncoin o ho⟩) trap.closed
    let mass : T → ℂ := fun s => (ovLen ell s.val : ℂ)
    let charge : T → ℂ := fun s => rightOwner ell s.val - leftOwner s.val
    let packet (coefficient : ℕ → ℤ) (m : ℕ) (s : T) (readout : T → ℂ) :=
      ∑ i ∈ Finset.range (p.natDegree + 1),
        (coefficient i : ℂ) * (readout ᵥ* W.mat ^ (m + i)) s
    ∃ s : T, sigma.RealOverlap beta ell s.val ∧ ∀ m,
      packet (fun i => max (p.coeff i) 0) m s mass =
        packet (fun i => max (-p.coeff i) 0) m s mass ∧
      packet (fun i => max (p.coeff i) 0) m s charge -
        packet (fun i => max (-p.coeff i) 0) m s charge = -2 * (↑(p.eval (1 : ℤ)) : ℂ) ∧
      packet (fun i => max (p.coeff i) 0) m s charge ≠
        packet (fun i => max (-p.coeff i) 0) m s charge := by
  classical
  dsimp only
  let p := sigma.mat.charpoly
  let C := (sigma.trapWord lengths (zero_lt_one.trans pisot.2.1) T
    (fun o ho => ⟨trap.overlap o ho,trap.noncoin o ho⟩) trap.closed).mat
  let mass : T → ℂ := fun s => (ovLen ell s.val : ℂ)
  let charge : T → ℂ := fun s => rightOwner ell s.val - leftOwner s.val
  have massRule : mass ᵥ* C = (beta : ℂ) • mass :=
    sigma.trap_len_eigen lengths (zero_lt_one.trans pisot.2.1) T
      (fun o ho => ⟨trap.overlap o ho,trap.noncoin o ho⟩) trap.closed
  have noRight := sigma.recurrent_no_left_seam_forces_no_right_seam
    pisot.2.1 lengths trap nonempty connected noLeft
  have chargeRule : charge ᵥ* C = (1 : ℂ) • charge := by
    rw [one_smul]
    exact sigma.cut_free_boundary_charge_fixed lengths (zero_lt_one.trans pisot.2.1)
      trap noLeft noRight
  obtain ⟨o,ho⟩ := nonempty
  obtain ⟨s,hs,left,right,_⟩ := sigma.cut_free_trap_has_mixed_owners pisot.2.1 lengths trap noLeft ho
  let seed : T := ⟨s,hs⟩
  have nonzeroCharge : charge seed = -2 := by
    norm_num [charge,seed,rightOwner,leftOwner,left,not_lt_of_ge right.le]
  have castEvalOne : (p.map (Int.castRingHom ℂ)).eval 1 = (↑(p.eval (1 : ℤ)) : ℂ) :=
    eval_one_map _ _
  obtain ⟨root,inT,real⟩ := source
  have actual (o : Overlap n) (path : Relation.ReflTransGen (sigma.IsChild beta ell) root o) :
      sigma.RealOverlap beta ell o := by
    induction path with
    | refl => exact real
    | tail _ child ih =>
      exact PisotSpec.realOverlap_child_realized sigma beta (zero_lt_one.trans pisot.2.1)
        ell lengths ih child
  obtain ⟨atBeta,atOne⟩ := pisot_charpoly_boundary_readouts pisot
  have signed (f : T → ℂ) (z : ℂ) (update : f ᵥ* C = z • f) (m : ℕ) :
      (∑ i ∈ Finset.range (p.natDegree + 1),
        (↑(max (p.coeff i) 0) : ℂ) * (f ᵥ* C ^ (m+i)) seed) -
      (∑ i ∈ Finset.range (p.natDegree + 1),
        (↑(max (-p.coeff i) 0) : ℂ) * (f ᵥ* C ^ (m+i)) seed) =
      (p.map (Int.castRingHom ℂ)).eval z * (z ^ m * f seed) := by
    rw [← Finset.sum_sub_distrib, eval_eq_sum_range, pisot.1.natDegree_map,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← sub_mul, ← Int.cast_sub, row_power_at_depth C f z update]
    have coeff : max (p.coeff i) 0 - max (-p.coeff i) 0 = p.coeff i := by
      rcases le_total 0 (p.coeff i) with h | h
      · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    rw [coeff, coeff_map, pow_add]
    simp only [Pi.smul_apply, smul_eq_mul, Int.coe_castRingHom]
    ring
  refine ⟨seed,actual s (connected root inT s hs),fun m => ⟨?_,?_,?_⟩⟩
  · apply sub_eq_zero.mp
    rw [signed mass (beta : ℂ) massRule m, atBeta, zero_mul]
  · rw [signed charge 1 chargeRule m, nonzeroCharge, castEvalOne]
    ring
  · apply sub_ne_zero.mp
    rw [signed charge 1 chargeRule m, nonzeroCharge, one_pow, one_mul]
    exact mul_ne_zero atOne (by norm_num)

open Polynomial in
private theorem incidence_filter_mul {S A : Type*}
    [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (C : Matrix S S ℂ) (M : Matrix A A ℂ) (H : Matrix A S ℂ)
    (equation : M * H = H * C) :
    H * aeval C M.charpoly = 0 := by
  have transport :
      H * aeval C M.charpoly = aeval M M.charpoly * H := by
    rw [aeval_eq_sum_range C, aeval_eq_sum_range M, Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_smul, Matrix.smul_mul,
      Foundations.Substitutions.Dynamics.SubstitutionMagnus.intertwining_powers M H C equation i]
  rw [transport, Matrix.aeval_self_charpoly, Matrix.zero_mul]

open Polynomial in
/-- The original characteristic-polynomial combination of descendant
distributions kills every original-incidence readout simultaneously and
preserves a nonzero multiple of the signed boundary charge. -/
theorem recurrent_cut_free_boundary_survives_incidence_filter
    {beta : ℝ} {ell : Fin n → ℝ} (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T) (nonempty : T.Nonempty)
    (connected : ∀ s ∈ T, ∀ t ∈ T, Relation.ReflTransGen (sigma.IsChild beta ell) s t)
    (noLeft : ∀ o ∈ T, o.2.2 ≠ 0) :
    let M := sigma.mat.map (Int.castRingHom ℂ)
    let C := (sigma.trapWord lengths (zero_lt_one.trans pisot.2.1) T
      (fun o ho => ⟨trap.overlap o ho,trap.noncoin o ho⟩) trap.closed).mat
    let P := aeval C M.charpoly
    let charge : T → ℂ := fun s => rightOwner ell s.val - leftOwner s.val
    (∀ H : Matrix (Fin n) T ℂ, M * H = H * C → H * P = 0) ∧
      charge ᵥ* P = (M.charpoly.eval 1) • charge ∧ charge ᵥ* P ≠ 0 := by
  classical
  dsimp only
  let M := sigma.mat.map (Int.castRingHom ℂ)
  let C := (sigma.trapWord lengths (zero_lt_one.trans pisot.2.1) T
      (fun o ho => ⟨trap.overlap o ho,trap.noncoin o ho⟩) trap.closed).mat
  let charge : T → ℂ := fun s => rightOwner ell s.val - leftOwner s.val
  change (∀ H : Matrix (Fin n) T ℂ, M * H = H * C → H * aeval C M.charpoly = 0) ∧
    charge ᵥ* aeval C M.charpoly = M.charpoly.eval 1 • charge ∧
    charge ᵥ* aeval C M.charpoly ≠ 0
  have noRight := sigma.recurrent_no_left_seam_forces_no_right_seam
    pisot.2.1 lengths trap nonempty connected noLeft
  have fixed : charge ᵥ* C = (1 : ℂ) • charge := by
    rw [one_smul]
    exact sigma.cut_free_boundary_charge_fixed lengths (zero_lt_one.trans pisot.2.1)
      trap noLeft noRight
  have readout : charge ᵥ* aeval C M.charpoly = M.charpoly.eval 1 • charge := by
    rw [aeval_eq_sum_range C, Matrix.vecMul_sum, eval_eq_sum_range, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro r _
    rw [Matrix.vecMul_smul, row_power_at_depth C charge 1 fixed]
    simp
  have value : M.charpoly.eval 1 ≠ 0 := by
    rw [Matrix.charpoly_map]
    exact (pisot_charpoly_boundary_readouts pisot).2
  obtain ⟨o,ho⟩ := nonempty
  obtain ⟨s,hs,left,right,_⟩ := sigma.cut_free_trap_has_mixed_owners pisot.2.1 lengths trap noLeft ho
  have nonzero : charge ≠ 0 := by
    intro zero
    have coord := congrFun zero (⟨s,hs⟩ : T)
    norm_num [charge,rightOwner,leftOwner,left,not_lt_of_ge right.le] at coord
  exact ⟨fun H equation => incidence_filter_mul C M H equation,readout,
    readout.symm ▸ smul_ne_zero value nonzero⟩

/-- A cut-free recurrent trap for an invertible Pisot substitution
carries the original Pisot factor and a distinct X - 1 factor. -/
theorem recurrent_cut_free_transfer_has_perron_and_boundary_factors
    (irred : sigma.InvertiblePisot) {beta : ℝ} {ell : Fin n → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T) (nonempty : T.Nonempty)
    (connected : ∀ s ∈ T, ∀ t ∈ T, Relation.ReflTransGen (sigma.IsChild beta ell) s t)
    (noLeft : ∀ o ∈ T, o.2.2 ≠ 0) :
    sigma.mat.charpoly.map (Int.castRingHom ℚ) * (Polynomial.X - 1) ∣
      (sigma.trapMatZ lengths (zero_lt_one.trans pisot.2.1) T
        (fun o ho => ⟨trap.overlap o ho,trap.noncoin o ho⟩) trap.closed).charpoly.map
          (Int.castRingHom ℚ) := by
  open Polynomial in
  have noRoot : ¬ IsRoot (sigma.mat.charpoly.map (Int.castRingHom ℚ)) 1 := by
    intro h
    have evalQ : (↑(sigma.mat.charpoly.eval (1 : ℤ)) : ℚ) = 0 := by
      simpa [IsRoot, eval_map] using h
    have evalZ : sigma.mat.charpoly.eval 1 = 0 := by exact_mod_cast evalQ
    exact (pisot_charpoly_boundary_readouts pisot).2 (by simp [evalZ])
  obtain ⟨q,factored⟩ := sigma.trap_carries_perron_factor irred pisot lengths T
    (fun o ho => ⟨trap.overlap o ho,trap.noncoin o ho⟩) trap.closed nonempty
  have boundary := Polynomial.map_dvd (Int.castRingHom ℚ)
    (sigma.recurrent_cut_free_transfer_has_linear_factor pisot.2.1 lengths trap nonempty connected noLeft)
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one] at boundary
  rw [factored, ← Polynomial.C_1, Polynomial.dvd_iff_isRoot] at boundary
  have evalProduct := boundary
  simp only [Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero] at evalProduct
  obtain ⟨r,hr⟩ := (Polynomial.dvd_iff_isRoot).2 (evalProduct.resolve_left noRoot)
  exact ⟨r, by rw [factored, hr, Polynomial.C_1, mul_assoc]⟩

/-- A seam-free recurrent class forces a literal interior return to the
same minus letter while the plus sheet follows its initial letters.
The minus prefix lies in the image of the original integer operator
(M^p-I), with a strictly positive preimage in the tile's interior. -/
theorem recurrent_cut_free_periodic_interior_prefix
    (irred : sigma.InvertiblePisot) {beta : ℝ} {ell : Fin n → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T)
    (connected : ∀ s ∈ T, ∀ t ∈ T, Relation.ReflTransGen (sigma.IsChild beta ell) s t)
    (noLeft : ∀ o ∈ T, o.2.2 ≠ 0)
    (source : ∃ o ∈ T, sigma.RealOverlap beta ell o) :
    ∃ s ∈ T, sigma.RealOverlap beta ell s ∧
      ∃ (walk : List (Overlap n × (ℕ × ℕ))) (D : Fin n → ℤ),
        0 < walk.length ∧ sigma.IndexedOverlapWalk beta ell s walk s ∧
        (∀ e ∈ walk, e.2.1 = 0) ∧
        s.2.2 < 0 ∧ -s.2.2 < ell s.2.1 ∧
        (∑ a, ell a * (D a : ℝ)) = -s.2.2 ∧
        ((sigma.mat ^ walk.length) *ᵥ D - D) =
          ab (sigma.indexedPrefixWord false walk) ∧
        (∃ tail, sigma.iter walk.length s.2.1 =
          sigma.indexedPrefixWord false walk ++ s.2.1 :: tail) := by
  classical
  have hb := zero_lt_one.trans pisot.2.1
  obtain ⟨origin, inT, realization⟩ := source
  obtain ⟨neg, hneg, negative, _, _⟩ :=
    sigma.cut_free_trap_has_mixed_owners pisot.2.1 lengths trap noLeft inT
  let S := {o : T // o.val.2.2 < 0}
  let K (s : S) := sigma.startK beta ell s.val.val
  let step (s : S) := sigma.pairChild beta ell s.val.val 0 (K s)
  have zeroJ (s : S) : sigma.startJ beta ell s.val.val = 0 :=
    if_neg (not_le.mpr (mul_neg_of_pos_of_neg hb s.property))
  have indices (s : S) : sigma.SInv beta ell s.val.val 0 (K s) := by
    simpa only [zeroJ, K] using sigma.start_inv lengths hb (trap.overlap _ s.val.property)
  have child (s : S) : sigma.IsChild beta ell s.val.val (step s) := by
    obtain ⟨⟨hj,hk⟩,_,_⟩ := indices s
    refine ⟨0,K s,hj,hk,?_,pairChild_isOverlap (indices s)⟩
    simp [step,pairChild,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hk]
  have sign (s : S) : (step s).2.2 < 0 := by
    have inT' := trap.closed _ s.val.property _ (child s)
    have weak := sigma.firstChild_off_nonpos lengths hb
      (trap.overlap _ s.val.property) s.property.le
    rw [zeroJ] at weak
    exact lt_of_le_of_ne weak (noLeft _ inT')
  let next : S → S := fun s => ⟨⟨step s,trap.closed _ s.val.property _ (child s)⟩,sign s⟩
  have indexed (s : S) :
      sigma.IndexedOverlapWalk beta ell s.val.val [(s.val.val,0,K s)] (next s).val.val := by
    obtain ⟨⟨hj,hk⟩,_,_⟩ := indices s
    have equal : sigma.childAt beta ell s.val.val 0 (K s) = step s := by
      simp [childAt,step,pairChild,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hk]
    rw [show (next s).val.val = sigma.childAt beta ell s.val.val 0 (K s) from equal.symm]
    exact .cons hj hk (equal.symm ▸ pairChild_isOverlap (indices s)) (.nil _)
  have follows (s : S) (p : ℕ) : ∃ walk,
      sigma.IndexedOverlapWalk beta ell s.val.val walk ((next^[p]) s).val.val ∧
        walk.length = p ∧ ∀ e ∈ walk, e.2.1 = 0 := by
    induction p with
    | zero => exact ⟨[],.nil _,rfl,by simp⟩
    | succ p ih =>
      obtain ⟨walk,path,lenWalk,head⟩ := ih
      let q := (next^[p]) s
      refine ⟨walk ++ [(q.val.val,0,K q)], ?_, by simp [lenWalk], ?_⟩
      · rw [Function.iterate_succ_apply']
        exact path.append sigma (indexed q)
      · intro e he
        rcases List.mem_append.mp he with first | last
        · exact head e first
        · simp only [List.mem_singleton] at last
          exact (congrArg (fun e : Overlap n × (ℕ × ℕ) => e.2.1) last)
  have finiteS : (Set.univ : Set S).Finite := Set.finite_univ
  let root : S := ⟨⟨neg,hneg⟩,negative⟩
  obtain ⟨i,j,lt,repeatState⟩ := finiteS.exists_lt_map_eq_of_forall_mem
    (f := fun k : ℕ => (next^[k]) root) (fun _ => Set.mem_univ _)
  let state := (next^[i]) root
  have periodic : (next^[j-i]) state = state := by
    change (next^[j-i]) ((next^[i]) root) = (next^[i]) root
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel lt.le, ← repeatState]
  obtain ⟨walk,path,lenWalk,zeros⟩ := follows state (j-i)
  rw [periodic] at path
  let s := state.val.val
  have hs : s ∈ T := state.val.property
  have actualAt {t : Overlap n} (reach : Relation.ReflTransGen (sigma.IsChild beta ell) origin t) :
      sigma.RealOverlap beta ell t := by
    induction reach with
    | refl => exact realization
    | tail _ c ih => exact PisotSpec.realOverlap_child_realized sigma beta hb ell lengths ih c
  have actual := actualAt (connected origin inT s hs)
  obtain ⟨oldD,lift⟩ := sigma.realOverlap_offset actual
  let D := -oldD
  have hD : (∑ a, ell a * (D a : ℝ)) = -s.2.2 := by
    simp only [D, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, ← lift]
  have emptyPrefix (l : List (Overlap n × (ℕ × ℕ)))
      (zero : ∀ e ∈ l, e.2.1 = 0) : sigma.indexedPrefixWord true l = [] := by
    induction l with
    | nil => rfl
    | cons e rest ih =>
      have one := zero e (by simp)
      simp [indexedPrefixWord,sheetPrefix,one,ih (fun a ha => zero a (by simp [ha]))]
  have offset := path.offset_eq_prefixTranslations sigma
  change s.2.2 = beta ^ walk.length * s.2.2 +
    prefixTranslation beta (fun e => len ell (sigma.sheetPrefix false e)) walk -
    prefixTranslation beta (fun e => len ell (sigma.sheetPrefix true e)) walk at offset
  rw [← sigma.len_indexedPrefixWord lengths false walk, ← sigma.len_indexedPrefixWord lengths true walk,
    emptyPrefix walk zeros] at offset
  have prefixLen : len ell (sigma.indexedPrefixWord false walk) =
      (beta ^ walk.length - 1) * (-s.2.2) := by
    change s.2.2 = beta ^ walk.length * s.2.2 + len ell (sigma.indexedPrefixWord false walk) -
      len ell [] at offset
    simp only [len,List.map_nil,List.sum_nil,sub_zero] at offset ⊢
    linear_combination -offset
  have powers (m : ℕ) :
      (∑ a, ell a * (((sigma.mat ^ m) *ᵥ D) a : ℝ)) = beta ^ m * (-s.2.2) := by
    induction m with
    | zero => simpa using hD
    | succ m ih =>
      rw [pow_succ', ← mulVec_mulVec, length_mulVec lengths, ih, pow_succ']
      ring
  have arithmetic : (sigma.mat ^ walk.length) *ᵥ D - D =
        ab (sigma.indexedPrefixWord false walk) := by
    apply sub_eq_zero.mp
    apply sigma.lam_injective_of_invertiblePisot irred pisot lengths
    simp only [Pi.sub_apply,Int.cast_sub,mul_sub,Finset.sum_sub_distrib]
    rw [powers, hD, ← sum_map_eq_ab]
    change beta ^ walk.length * -s.2.2 - -s.2.2 - len ell (sigma.indexedPrefixWord false walk) = 0
    rw [prefixLen]
    ring
  exact ⟨s,hs,actual,walk,D,by omega,path,zeros,state.property,
    by linarith [(trap.overlap s hs).2],hD,arithmetic,path.iter_eq_indexedPrefixWord_append sigma false⟩

end PisotSpec.Subst
