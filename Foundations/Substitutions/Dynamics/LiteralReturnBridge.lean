import Foundations.Substitutions.Dynamics.RealizedSeams
import Foundations.Substitutions.Dynamics.NativeWordRealization
import Foundations.Substitutions.Dynamics.NonunitReturnSeparation

/-! A literal rotation provides the fourth corner of a source-return
comparison. The two intermediate cuts are located independently; the
outer alignment is a consequence of the whole-word match. -/

namespace PisotSpec.LiteralReturnBridge

open Subst Matrix

variable {n : ℕ}

private theorem literal_window_length (ell : Fin n → ℝ) (w : List (Fin n))
    (i j : ℕ) (before : i ≤ j) :
    len ell (sourceWindow w i (j-i)) = pos ell w j-pos ell w i := by
  have reads : w.take j = w.take i ++ (w.drop i).take (j-i) := by
    conv_lhs => rw [← Nat.add_sub_of_le before]
    exact List.take_add
  unfold sourceWindow pos len
  rw [reads,List.map_append,List.sum_append]
  ring

/-- With three cuts already recorded, a cyclic rotation of the
intervening word determines the fourth cut. No equality at that last
cut is assumed or used in finding the word match. -/
theorem literal_rotation_supplies_fourth_cut (ell : Fin n → ℝ)
    (w : List (Fin n)) (i j k : ℕ) (before : i ≤ j)
    (z t : ℝ) (firstLeg : pos ell w j-pos ell w i=z)
    (secondLeg : pos ell w k-pos ell w i=t)
    (u v : List (Fin n))
    (left : sourceWindow w i (j-i)=u++v)
    (right : sourceWindow w k (j-i)=v++u) :
    pos ell w (k+(j-i))-pos ell w i = z+t := by
  have first := literal_window_length ell w i j before
  have second := literal_window_length ell w k (k+(j-i)) (Nat.le_add_right _ _)
  rw [Nat.add_sub_cancel_left,right] at second
  rw [left] at first
  have same : len ell (v++u) = len ell (u++v) := by
    simp only [len,List.map_append,List.sum_append]
    ac_rfl
  linarith only [first,second,same,firstLeg,secondLeg]

/-- The intermediate targets may be strictly between cuts.
Equal signed bracket errors cancel before the literal rotation
supplies the last cut. -/
theorem bracketed_rotation_supplies_fourth_cut (ell : Fin n → ℝ)
    (w : List (Fin n)) (i j k : ℕ) (before : i ≤ j)
    (z t : ℝ)
    (matchedErrors : pos ell w i + z - pos ell w j =
      pos ell w k - (pos ell w i + t))
    (u v : List (Fin n))
    (left : sourceWindow w i (j-i)=u++v)
    (right : sourceWindow w k (j-i)=v++u) :
    pos ell w (k+(j-i))-pos ell w i = z+t := by
  have supplied := literal_rotation_supplies_fourth_cut ell w i j k before
    (pos ell w j-pos ell w i) (pos ell w k-pos ell w i) rfl rfl u v left right
  linarith only [supplied,matchedErrors]

/-- At reflected cuts the outer error is exactly the difference
in physical length of the two observed word fragments. This keeps
the rotation test distinct from the reflection test. -/
theorem reflected_cut_error (ell : Fin n → ℝ) (w : List (Fin n))
    (i j k : ℕ) (before : i ≤ j) (translation : ℝ)
    (reflected : pos ell w j+pos ell w k=2*pos ell w i+translation) :
    pos ell w (k+(j-i))-pos ell w i-translation =
      len ell (sourceWindow w k (j-i))-len ell (sourceWindow w i (j-i)) := by
  have first := literal_window_length ell w i j before
  have second := literal_window_length ell w k (k+(j-i)) (Nat.le_add_right _ _)
  rw [Nat.add_sub_cancel_left] at second
  linarith only [first,second,reflected]

/-- The split can be removed from the search. The two chosen cuts
are reflected about the midpoint of the proposed outer return.
Only their literal intervening-word rotation supplies the fourth cut. -/
theorem reflected_rotation_supplies_fourth_cut (ell : Fin n → ℝ)
    (w : List (Fin n)) (i j k : ℕ) (before : i ≤ j) (translation : ℝ)
    (reflected : pos ell w j + pos ell w k = 2*pos ell w i + translation)
    (u v : List (Fin n))
    (left : sourceWindow w i (j-i)=u++v)
    (right : sourceWindow w k (j-i)=v++u) :
    pos ell w (k+(j-i))-pos ell w i = translation := by
  have error := reflected_cut_error ell w i j k before translation reflected
  rw [left,right] at error
  have same : len ell (v++u)=len ell (u++v) := by
    simp only [len,List.map_append,List.sum_append]
    ac_rfl
  linarith only [error,same]

/-- Reflected interior cuts admit a split with both targets
strictly straddled. The same positive error is used on both sides. -/
theorem reflected_cuts_admit_strict_brackets {ell : Fin n → ℝ}
    (positive : ∀ a, 0 < ell a) (w : List (Fin n)) (i j k : ℕ)
    (first : i < j) (second : j < k) (inside : k < w.length) (translation : ℝ)
    (reflected : pos ell w j + pos ell w k = 2*pos ell w i + translation) :
    ∃ z t : ℝ, 0 < z ∧ 0 < t ∧ z+t = translation ∧
      pos ell w j < pos ell w i+z ∧ pos ell w i+z < pos ell w (j+1) ∧
      pos ell w (k-1) < pos ell w i+t ∧ pos ell w i+t < pos ell w k ∧
      pos ell w i+z-pos ell w j = pos ell w k-(pos ell w i+t) := by
  have leftGap : 0 < pos ell w (j+1)-pos ell w j := by
    rw [pos_succ ell w j (by omega)]
    have h := positive (w[j]'(by omega))
    linarith
  have rightGap : 0 < pos ell w k-pos ell w (k-1) := by
    apply sub_pos.mpr
    exact pos_strictMono ell positive w (by omega) inside.le
  have leftDistance : 0 < pos ell w j-pos ell w i :=
    sub_pos.mpr (pos_strictMono ell positive w first (by omega))
  have rightDistance : 0 < pos ell w k-pos ell w i :=
    sub_pos.mpr (pos_strictMono ell positive w (first.trans second) inside.le)
  let e := min (pos ell w (j+1)-pos ell w j)
    (min (pos ell w k-pos ell w (k-1)) (pos ell w k-pos ell w i)) / 2
  have ePos : 0 < e := by
    unfold e
    exact half_pos ((lt_min_iff).2 ⟨leftGap,(lt_min_iff).2 ⟨rightGap,rightDistance⟩⟩)
  have outL : e < pos ell w (j+1)-pos ell w j := by
    have h := min_le_left (pos ell w (j+1)-pos ell w j)
      (min (pos ell w k-pos ell w (k-1)) (pos ell w k-pos ell w i))
    dsimp only [e]
    linarith only [h,leftGap]
  have outR : e < pos ell w k-pos ell w (k-1) := by
    have h := (min_le_right (pos ell w (j+1)-pos ell w j) _).trans
      (min_le_left (pos ell w k-pos ell w (k-1)) (pos ell w k-pos ell w i))
    dsimp only [e]
    linarith only [h,rightGap]
  have short : e < pos ell w k-pos ell w i := by
    have h := (min_le_right (pos ell w (j+1)-pos ell w j) _).trans
      (min_le_right (pos ell w k-pos ell w (k-1)) (pos ell w k-pos ell w i))
    dsimp only [e]
    linarith only [h,rightDistance]
  exact ⟨pos ell w j-pos ell w i+e, pos ell w k-pos ell w i-e,
    by linarith only [leftDistance,ePos],by linarith only [short],
    by linarith only [reflected],by linarith only [ePos],by linarith only [outL],
    by linarith only [outR],by linarith only [ePos],by ring⟩

/-- When the two leg lengths split a specified actual return, the
rotation certificate places a seam in that same original supertile.
The input keeps the original return anchor independently of the
intermediate cuts. -/
theorem literal_rotation_licenses_real_seam
    (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ) (positive : ∀ a, 0 < ell a)
    (depth : ℕ) (root : Fin n) (i j k r s : ℕ)
    (before : i ≤ j) (hi : i < (sigma.iter depth root).length)
    (hl : k+(j-i) < (sigma.iter depth root).length)
    (hr : r < (sigma.iter depth root).length) (hs : s < (sigma.iter depth root).length)
    (same : (sigma.iter depth root)[r]=(sigma.iter depth root)[s])
    (z t : ℝ)
    (firstLeg : pos ell (sigma.iter depth root) j-pos ell (sigma.iter depth root) i=z)
    (secondLeg : pos ell (sigma.iter depth root) k-pos ell (sigma.iter depth root) i=t)
    (splitsReturn : z+t = pos ell (sigma.iter depth root) r-pos ell (sigma.iter depth root) s)
    (u v : List (Fin n))
    (left : sourceWindow (sigma.iter depth root) i (j-i)=u++v)
    (right : sourceWindow (sigma.iter depth root) k (j-i)=v++u) :
    sigma.RealOverlap beta ell
      ((sigma.iter depth root)[i],(sigma.iter depth root)[k+(j-i)],0) := by
  let w := sigma.iter depth root
  have fourth := literal_rotation_supplies_fourth_cut ell w i j k before z t
    firstLeg secondLeg u v left right
  refine ⟨depth,root,i,k+(j-i),r,s,hi,hl,hr,hs,same,rfl,rfl,?_,?_⟩
  · change 0=pos ell w (k+(j-i))-(pos ell w r-pos ell w s)-pos ell w i
    linarith only [fourth,splitsReturn]
  · exact ⟨positive _,neg_neg_of_pos (positive _)⟩

/-- A reflected rotation is a certificate on the literal source.
The shift comes from the specified same-label return, and no
independent return condition is imposed on the two middle legs. -/
theorem reflected_rotation_licenses_real_seam
    (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ) (positive : ∀ a, 0 < ell a)
    (depth : ℕ) (root : Fin n) (i j k r s : ℕ)
    (before : i ≤ j) (hi : i < (sigma.iter depth root).length)
    (hl : k+(j-i) < (sigma.iter depth root).length)
    (hr : r < (sigma.iter depth root).length) (hs : s < (sigma.iter depth root).length)
    (same : (sigma.iter depth root)[r]=(sigma.iter depth root)[s])
    (reflected : pos ell (sigma.iter depth root) j + pos ell (sigma.iter depth root) k =
      2*pos ell (sigma.iter depth root) i +
        (pos ell (sigma.iter depth root) r-pos ell (sigma.iter depth root) s))
    (u v : List (Fin n))
    (left : sourceWindow (sigma.iter depth root) i (j-i)=u++v)
    (right : sourceWindow (sigma.iter depth root) k (j-i)=v++u) :
    sigma.RealOverlap beta ell
      ((sigma.iter depth root)[i],(sigma.iter depth root)[k+(j-i)],0) := by
  exact literal_rotation_licenses_real_seam sigma beta ell positive depth root i j k r s
    before hi hl hr hs same _ _ rfl rfl (by linarith only [reflected]) u v left right

/-- An arbitrary interior cut of an actual return supplies the
two leg lengths. Only the original anchor occurrences must carry
the same label. The interior cut can be created by refinement. -/
theorem literal_anchor_split_rotation_licenses_real_seam
    (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ) (positive : ∀ a, 0 < ell a)
    (depth : ℕ) (root : Fin n) (i j k r h s : ℕ)
    (before : i ≤ j) (hi : i < (sigma.iter depth root).length)
    (hl : k+(j-i) < (sigma.iter depth root).length)
    (hr : r < (sigma.iter depth root).length) (lower : s<h) (upper : h<r)
    (same : (sigma.iter depth root)[r]=(sigma.iter depth root)[s]'(by omega))
    (firstLeg : pos ell (sigma.iter depth root) j-pos ell (sigma.iter depth root) i =
      pos ell (sigma.iter depth root) h-pos ell (sigma.iter depth root) s)
    (secondLeg : pos ell (sigma.iter depth root) k-pos ell (sigma.iter depth root) i =
      pos ell (sigma.iter depth root) r-pos ell (sigma.iter depth root) h)
    (u v : List (Fin n))
    (left : sourceWindow (sigma.iter depth root) i (j-i)=u++v)
    (right : sourceWindow (sigma.iter depth root) k (j-i)=v++u) :
    sigma.RealOverlap beta ell
      ((sigma.iter depth root)[i],(sigma.iter depth root)[k+(j-i)],0) := by
  exact literal_rotation_licenses_real_seam sigma beta ell positive depth root
    i j k r s before hi hl hr (by omega) same _ _ firstLeg secondLeg (by ring) u v left right

/-- Refining the two word fragments preserves the literal rotation
with its explicit cut, regardless of the expansion or determinant. -/
theorem rotation_carries_through_refinement
    (sigma : Subst n) (m : ℕ) (x y u v : List (Fin n))
    (left : x=u++v) (right : y=v++u) :
    x.flatMap (sigma.iter m) =
      u.flatMap (sigma.iter m) ++ v.flatMap (sigma.iter m) ∧
    y.flatMap (sigma.iter m) =
      v.flatMap (sigma.iter m) ++ u.flatMap (sigma.iter m) := by
  simp only [left,right,List.flatMap_append,and_self]

/-- Even a one-tile return acquires actual interior cuts after
refinement. The original two markers remain the two outer markers,
and the split comes from their literal expanded source interval. -/
theorem refined_literal_return_has_interior_split
    (sigma : Subst n) {beta : ℝ} (expands : 1 < beta) {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (w : List (Fin n)) (s r : Fin w.length)
    (before : s<r) (same : w[s]=w[r]) :
    ∃ m : ℕ, let W := w.flatMap (sigma.iter m)
      ∃ S H R : Fin W.length, S < H ∧ H < R ∧ W[S]=W[R] ∧
        W.take S = (w.take s).flatMap (sigma.iter m) ∧
        W.take R = (w.take r).flatMap (sigma.iter m) ∧
        pos ell W R-pos ell W S = beta^m*(pos ell w r-pos ell w s) := by
  classical
  let width := pos ell w r-pos ell w s
  let roof := ∑ a : Fin n, ell a
  have positive : 0 < width := sub_pos.mpr (pos_strictMono ell lengths.1 w before r.isLt.le)
  have hb := zero_lt_one.trans expands
  obtain ⟨m,large⟩ := pow_unbounded_of_one_lt (roof/width) expands
  have much : roof < beta^m*width := by
    have h := (div_lt_iff₀ positive).mp large
    simpa only [mul_comm] using h
  have imageNonempty (a : Fin n) : 0 < (sigma.iter m a).length := by
    apply List.length_pos_iff_ne_nil.mpr
    intro empty
    have h := sigma.len_iter lengths m a
    rw [empty] at h
    simp only [len,List.map_nil,List.sum_nil] at h
    exact (mul_pos (pow_pos hb m) (lengths.1 a)).ne' h.symm
  let si : Fin (sigma.iter m w[s]).length := ⟨0,imageNonempty _⟩
  let ri : Fin (sigma.iter m w[r]).length := ⟨0,imageNonempty _⟩
  obtain ⟨S,Sindex,Spref,Slabel,Spos⟩ :=
    native_occurrence_power_refinement sigma beta ell lengths m w s si
  obtain ⟨R,Rindex,Rpref,Rlabel,Rpos⟩ :=
    native_occurrence_power_refinement sigma beta ell lengths m w r ri
  have ordered : S < R := by
    change S.val < R.val
    rw [Sindex,Rindex]
    exact native_occurrence_refinement_order sigma m w s r before si ri
  let W := w.flatMap (sigma.iter m)
  have exactWidth : pos ell W R-pos ell W S = beta^m*width := by
    rw [Rpos,Spos]
    simp only [si,ri,pos_zero,add_zero,width]
    ring
  have separated : S.val+1<R.val := by
    by_contra! no
    have eq : R.val=S.val+1 := by have h : S.val < R.val := ordered; omega
    have step := pos_succ ell W S.val S.isLt
    rw [← eq] at step
    have facet : ell W[S.val] ≤ roof :=
      Finset.single_le_sum (fun b _ => (lengths.1 b).le) (Finset.mem_univ _)
    linarith only [step,exactWidth,facet,much]
  let H : Fin W.length := ⟨S.val+1,separated.trans R.isLt⟩
  refine ⟨m,S,H,R,by change S.val < S.val+1; omega,separated,?_,?_,?_,exactWidth⟩
  · rw [Slabel,Rlabel]
    let first (a : Fin n) := (sigma.iter m a)[0]'(imageNonempty a)
    simp only [ri,si,Fin.getElem_fin]
    change first w[s] = first w[r]
    rw [same]
  · simpa [si] using Spref
  · simpa [ri] using Rpref

/-- The reflected error in the original integer coordinates.
The return-anchor difference is subtracted once, independently
of the two intermediate cuts. -/
def reflectedResidual (w : List (Fin n)) (i j k r s : ℕ) : Fin n → ℤ :=
  ab (w.take j)+ab (w.take k)-ab (w.take i)-ab (w.take i)-(ab (w.take r)-ab (w.take s))

/-- Literal rotation identifies the outer cut residual with the
three-cut reflected residual in every original coordinate. -/
theorem literal_rotation_preserves_reflected_residual (w : List (Fin n))
    (i j k r s : ℕ) (before : i ≤ j) (u v : List (Fin n))
    (left : sourceWindow w i (j-i)=u++v)
    (right : sourceWindow w k (j-i)=v++u) :
    ab (w.take (k+(j-i)))-ab (w.take i)-(ab (w.take r)-ab (w.take s)) =
      reflectedResidual w i j k r s := by
  have concat (x y : List (Fin n)) : ab (x++y)=ab x+ab y := by
    funext a
    simp [ab]
  have decompose (a b : ℕ) (order : a ≤ b) :
      ab (w.take b)=ab (w.take a)+ab (sourceWindow w a (b-a)) := by
    have split : w.take b = w.take a ++ (w.drop a).take (b-a) := by
      conv_lhs => rw [← Nat.add_sub_of_le order]
      exact List.take_add
    rw [split,concat]
    rfl
  have first := decompose i j before
  have second := decompose k (k+(j-i)) (Nat.le_add_right _ _)
  rw [left,concat] at first
  rw [Nat.add_sub_cancel_left,right,concat] at second
  unfold reflectedResidual
  rw [first,second]
  abel

/-- One common finite-place modulus works on a finite envelope.
The seams it certifies still use a literal word rotation and the
same original source-return anchor. -/
theorem adelic_reflection_licenses_real_seam (sigma : Subst n)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (nonunit : 1 < |sigma.mat.det|) (beta : ℝ) (ell : Fin n → ℝ)
    (positive : ∀ a, 0 < ell a) (envelope : Finset (Fin n → ℤ)) :
    ∃ modulusDepth : ℕ,
      ∀ (depth : ℕ) (root : Fin n) (i j k r s : ℕ) (_before : i ≤ j),
        let w := sigma.iter depth root
        ∀ (hi : i<w.length) (hl : k+(j-i)<w.length)
          (hr : r<w.length) (hs : s<w.length),
        w[r]=w[s] →
        (∀ (u v : List (Fin n)), sourceWindow w i (j-i)=u++v →
          sourceWindow w k (j-i)=v++u →
          reflectedResidual w i j k r s ∈ envelope →
          (∃ D : Fin n → ℤ, (sigma.mat ^ modulusDepth) *ᵥ D =
            reflectedResidual w i j k r s) →
          sigma.RealOverlap beta ell (w[i],w[k+(j-i)],0)) := by
  obtain ⟨m,test⟩ := NonunitReturnSeparation.finite_envelope_alignment
    sigma.mat irreducible nonunit envelope
  refine ⟨m,?_⟩
  intro depth root i j k r s before
  dsimp only
  intro hi hl hr hs same u v left right belongs residue
  let w := sigma.iter depth root
  have zero := (test _ belongs).mp residue
  have outer := literal_rotation_preserves_reflected_residual w i j k r s before u v left right
  rw [zero] at outer
  have observed := congrArg (fun D : Fin n → ℤ => ∑ a, ell a * (D a : ℝ)) outer
  simp only [Pi.sub_apply,Int.cast_sub,mul_sub,Finset.sum_sub_distrib,Pi.zero_apply,
    Int.cast_zero,mul_zero,Finset.sum_const_zero,← pos_eq_ab] at observed
  refine ⟨depth,root,i,k+(j-i),r,s,hi,hl,hr,hs,same,rfl,rfl,?_,?_⟩
  · linarith only [observed]
  · exact ⟨positive _,neg_neg_of_pos (positive _)⟩

end PisotSpec.LiteralReturnBridge
