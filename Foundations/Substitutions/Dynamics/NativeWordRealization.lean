import Foundations.Substitutions.Dynamics.NativeExchangeCarrier
import Foundations.Substitutions.Dynamics.ContactCharacterization
import Foundations.Substitutions.Dynamics.TrapSegmentBalance
import Foundations.Substitutions.Dynamics.IndexedReturnWords

/-! Literal native source realization propagates along EVERY legal child.
All four occurrences remain in one actual original supertile; the two
same-label return occurrences use the same first child, scaling the GLOBAL
return by beta. No gamma-cover bridge or ambient translation is assumed. -/
namespace PisotSpec

open Foundations.Substitutions.Dynamics.ContactTheory
variable {n : ℕ}

theorem native_image_mass (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ)
    (lengths : sigma.LengthVec beta ell) (a : Fin n) :
    ((sigma.img a).map ell).sum=beta*ell a := by
  have word (w : List (Fin n)) : PairedOccurrenceEnumeration.wordLength ell w=(w.map ell).sum := by
    induction w with
    | nil => rfl
    | cons b w ih => simp [PairedOccurrenceEnumeration.wordLength,ih]
  rw [← word]
  exact native_geometry_lengths sigma beta ell lengths a

theorem native_substituted_mass (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ)
    (lengths : sigma.LengthVec beta ell) (w : List (Fin n)) :
    ((Foundations.WordSubstitution.substituteWord sigma.img w).map ell).sum=beta*(w.map ell).sum := by
  induction w with
  | nil => simp [Foundations.WordSubstitution.substituteWord]
  | cons a w ih =>
    change (((sigma.img a) ++ Foundations.WordSubstitution.substituteWord sigma.img w).map ell).sum=_
    rw [List.map_append,List.sum_append,native_image_mass sigma beta ell lengths,ih]
    simp [mul_add]

theorem native_image_nonempty (sigma : Subst n) (beta : ℝ) (positive_beta : 0<beta)
    (ell : Fin n → ℝ) (lengths : sigma.LengthVec beta ell) (a : Fin n) : sigma.img a≠[] := by
  intro empty
  have mass := native_image_mass sigma beta ell lengths a
  have positive := mul_pos positive_beta (lengths.1 a)
  simp only [empty,List.map_nil,List.sum_nil] at mass
  linarith

/-- The selected local occurrence is an actual occurrence in the next
whole word, retaining its literal prefix and its exact physical position. -/
theorem native_occurrence_refinement (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ)
    (lengths : sigma.LengthVec beta ell) (w : List (Fin n)) (i s : ℕ)
    (hi : i<w.length) (hs : s<(sigma.img w[i]).length) :
    ∃ k : ℕ, ∃ hk : k<(Foundations.WordSubstitution.substituteWord sigma.img w).length,
      (Foundations.WordSubstitution.substituteWord sigma.img w).take k=
        Foundations.WordSubstitution.substituteWord sigma.img (w.take i) ++ (sigma.img w[i]).take s ∧
      (Foundations.WordSubstitution.substituteWord sigma.img w)[k]=(sigma.img w[i])[s] ∧
      Subst.pos ell (Foundations.WordSubstitution.substituteWord sigma.img w) k=
        beta*Subst.pos ell w i+Subst.pos ell (sigma.img w[i]) s := by
  obtain ⟨k,hk,cutPrefix,label⟩ := subst_take_conv sigma.img w i s hi hs
  refine ⟨k,hk,cutPrefix,label,?_⟩
  unfold Subst.pos
  rw [cutPrefix,List.map_append,List.sum_append,native_substituted_mass sigma beta ell lengths]

/-- A local occurrence at any refinement depth has a fixed place
in the whole expanded source population. The output prefix retains
its full ancestry and the exact position is a consequence. -/
theorem native_occurrence_power_refinement (sigma : Subst n) (beta : ℝ)
    (ell : Fin n → ℝ) (lengths : sigma.LengthVec beta ell) (m : ℕ)
    (w : List (Fin n)) (i : Fin w.length) (j : Fin (sigma.iter m w[i]).length) :
    let W := w.flatMap (sigma.iter m)
    ∃ I : Fin W.length,
      I.val = ((w.take i).flatMap (sigma.iter m)).length+j.val ∧
      W.take I = (w.take i).flatMap (sigma.iter m) ++ (sigma.iter m w[i]).take j ∧
      W[I] = (sigma.iter m w[i])[j] ∧
      Subst.pos ell W I = beta^m*Subst.pos ell w i + Subst.pos ell (sigma.iter m w[i]) j := by
  dsimp only
  obtain ⟨I,hI,pref,label⟩ :=
    subst_take_conv (sigma.iter m) w i.val j.val i.isLt j.isLt
  change (w.flatMap (sigma.iter m)).take I =
    (w.take i).flatMap (sigma.iter m) ++ (sigma.iter m w[i.val]).take j at pref
  have index : I = ((w.take i).flatMap (sigma.iter m)).length+j.val := by
    have h := congrArg List.length pref
    have leftBound : I ≤ (w.flatMap (sigma.iter m)).length := hI.le
    have rightBound : j.val ≤ (sigma.iter m w[i.val]).length := by
      simpa only [Fin.getElem_fin] using j.isLt.le
    simpa only [List.length_take,min_eq_left leftBound,List.length_append,
      min_eq_left rightBound] using h
  refine ⟨⟨I,hI⟩,index,pref,label,?_⟩
  unfold Subst.pos
  rw [pref,List.map_append,List.sum_append]
  exact congrArg (fun q => q + _) (Subst.len_flatMap ell (sigma.iter m)
    (beta^m) (sigma.len_iter lengths m) (w.take i))

/-- Descendants from distinct source occurrences retain their
order regardless of the local occurrence chosen in either image. -/
theorem native_occurrence_refinement_order (sigma : Subst n) (m : ℕ)
    (w : List (Fin n)) (i j : Fin w.length) (before : i < j)
    (a : Fin (sigma.iter m w[i]).length) (b : Fin (sigma.iter m w[j]).length) :
    ((w.take i.val).flatMap (sigma.iter m)).length + a.val <
      ((w.take j.val).flatMap (sigma.iter m)).length + b.val := by
  have inside : i.val+1 ≤ j.val := Nat.succ_le_of_lt before
  obtain ⟨rest,eq⟩ := List.take_prefix_take_left (l := w) inside
  have longer : ((w.take (i.val+1)).flatMap (sigma.iter m)).length ≤
      ((w.take j.val).flatMap (sigma.iter m)).length := by
    rw [← eq,List.flatMap_append,List.length_append]
    exact Nat.le_add_right _ _
  rw [List.take_succ_eq_append_getElem i.isLt,List.flatMap_append,List.length_append,
    List.flatMap_singleton] at longer
  have localInside : a.val < (sigma.iter m w[i.val]).length := by
    simpa only [Fin.getElem_fin] using a.isLt
  omega

/-- One source anchor works for the entire indexed population at
each depth. Each child uses the same refined literal word and the
same refined return indices. No alignment assumption is made about
the child cuts. -/
theorem native_return_whole_population (sigma : Subst n) (beta : ℝ) (hb : 0 < beta)
    (ell : Fin n → ℝ) (lengths : sigma.LengthVec beta ell)
    {o : Subst.Overlap n} (actual : sigma.RealOverlap beta ell o) :
    ∃ d : ℕ, ∃ root : Fin n,
      let w := sigma.iter d root
      ∃ plusRoot minusRoot returnLeft returnRight : Fin w.length,
      ∀ m : ℕ,
      let W := sigma.iter (d+m) root
      ∃ r s : Fin W.length,
        r.val = ((w.take returnLeft).flatMap (sigma.iter m)).length ∧
        s.val = ((w.take returnRight).flatMap (sigma.iter m)).length ∧
        W.take r = (w.take returnLeft).flatMap (sigma.iter m) ∧
        W.take s = (w.take returnRight).flatMap (sigma.iter m) ∧ W.get r=W.get s ∧
      ∀ (a : Fin (sigma.iter m o.1).length) (b : Fin (sigma.iter m o.2.1).length),
        ∃ i j : Fin W.length,
          i.val = ((w.take plusRoot).flatMap (sigma.iter m)).length + a.val ∧
          j.val = ((w.take minusRoot).flatMap (sigma.iter m)).length + b.val ∧
          W.take i = (w.take plusRoot).flatMap (sigma.iter m) ++ (sigma.iter m o.1).take a ∧
          W.take j = (w.take minusRoot).flatMap (sigma.iter m) ++ (sigma.iter m o.2.1).take b ∧
          W.get i=(sigma.iter m o.1).get a ∧ W.get j=(sigma.iter m o.2.1).get b ∧
          Subst.pos ell W j - (Subst.pos ell W r-Subst.pos ell W s) - Subst.pos ell W i =
            beta^m*o.2.2+Subst.pos ell (sigma.iter m o.2.1) b-
              Subst.pos ell (sigma.iter m o.1) a := by
  obtain ⟨d,root,i,j,r,s,hi,hj,hr,hs,same,plus,minus,offset,_⟩ := actual
  refine ⟨d,root,⟨i,hi⟩,⟨j,hj⟩,⟨r,hr⟩,⟨s,hs⟩,?_⟩
  intro m
  dsimp only
  rw [sigma.iter_add]
  let w := sigma.iter d root
  let W := w.flatMap (sigma.iter m)
  have existsChild (a : Fin n) : 0 < (sigma.iter m a).length := by
    have h := sigma.len_iter lengths m a
    by_contra! empty
    have noLetters : sigma.iter m a = [] := List.length_eq_zero_iff.mp (by omega)
    rw [noLetters] at h
    have positive := mul_pos (pow_pos hb m) (lengths.1 a)
    simp only [Subst.len,List.map_nil,List.sum_nil] at h
    exact positive.ne' h.symm
  let ir : Fin w.length := ⟨r,hr⟩
  let is : Fin w.length := ⟨s,hs⟩
  let ip : Fin w.length := ⟨i,hi⟩
  let im : Fin w.length := ⟨j,hj⟩
  let r0 : Fin (sigma.iter m w[ir]).length := ⟨0,existsChild _⟩
  let s0 : Fin (sigma.iter m w[is]).length := ⟨0,existsChild _⟩
  obtain ⟨R,Rindex,Rpre,Rtype,Rpos⟩ :=
    native_occurrence_power_refinement sigma beta ell lengths m w ir r0
  obtain ⟨S,Sindex,Spre,Stype,Spos⟩ :=
    native_occurrence_power_refinement sigma beta ell lengths m w is s0
  have retainLabel : W.get R=W.get S := by
    change W[R]=W[S]
    rw [Rtype,Stype]
    let firstLetter (a : Fin n) := (sigma.iter m a)[0]'(existsChild a)
    simp only [r0,s0,Fin.getElem_fin]
    change firstLetter w[r] = firstLetter w[s]
    rw [show w[r]=w[s] from same]
  refine ⟨R,S,by simpa [r0,ir] using Rindex,by simpa [s0,is] using Sindex,
    by simpa [r0,ir] using Rpre,by simpa [s0,is] using Spre,retainLabel,?_⟩
  intro a b
  let a0 : Fin (sigma.iter m w[ip]).length := ⟨a.val,by simp [w,ip,Fin.getElem_fin,← plus]⟩
  let b0 : Fin (sigma.iter m w[im]).length := ⟨b.val,by simp [w,im,Fin.getElem_fin,← minus]⟩
  obtain ⟨I,Iindex,Ipre,Itype,Ipos⟩ :=
    native_occurrence_power_refinement sigma beta ell lengths m w ip a0
  obtain ⟨J,Jindex,Jpre,Jtype,Jpos⟩ :=
    native_occurrence_power_refinement sigma beta ell lengths m w im b0
  refine ⟨I,J,by simpa [a0,ip] using Iindex,by simpa [b0,im] using Jindex,
    by simpa [a0,ip,w,Fin.getElem_fin,← plus] using Ipre,
    by simpa [b0,im,w,Fin.getElem_fin,← minus] using Jpre,?_ ,?_ ,?_⟩
  · change W[I] = (sigma.iter m o.1)[a]
    rw [Itype]
    simp [a0,w,ip,← plus,Fin.getElem_fin]
  · change W[J] = (sigma.iter m o.2.1)[b]
    rw [Jtype]
    simp [b0,w,im,← minus,Fin.getElem_fin]
  · rw [Ipos,Jpos,Rpos,Spos]
    simp only [r0,s0,a0,b0,ir,is,ip,im,Subst.pos_zero,add_zero,Fin.getElem_fin,w,← plus,← minus]
    rw [offset]
    ring

/-- At the level of ordered words the same literal return anchor
inflates once, while the two explicitly retained occurrence prefixes
recut the result. This identity does not identify frames of distinct
occurrences carrying the same physical displacement. -/
theorem native_frame_from_refined_prefixes (sigma : Subst n) (m : ℕ)
    (w W : List (Fin n)) (i j r s I J R S : ℕ) (c e : List (Fin n))
    (plus : W.take I = (w.take i).flatMap (sigma.iter m) ++ c)
    (minus : W.take J = (w.take j).flatMap (sigma.iter m) ++ e)
    (returnLeft : W.take R = (w.take r).flatMap (sigma.iter m))
    (returnRight : W.take S = (w.take s).flatMap (sigma.iter m)) :
    Subst.orderedRelative (W.take I) (W.take J)
      (Subst.orderedWordElement (W.take S) * (Subst.orderedWordElement (W.take R))⁻¹) =
    Subst.orderedRelative c e (sigma.orderedInflate m
      (Subst.orderedRelative (w.take i) (w.take j)
        (Subst.orderedWordElement (w.take s) * (Subst.orderedWordElement (w.take r))⁻¹))) := by
  rw [plus,minus,returnLeft,returnRight]
  simp only [Subst.orderedRelative,Subst.orderedWordElement_append, ← Subst.orderedInflate_word,
    map_mul,map_inv]
  group

/-- Recut two marked occurrences in the same literal source word.
A shared local index yields the same prefix at both ends. The recut
segment is the actual substring between the two prescribed descendants. -/
theorem native_interval_recut (sigma : Subst n) (beta : ℝ)
    (ell : Fin n → ℝ) (lengths : sigma.LengthVec beta ell) (m : ℕ)
    (w : List (Fin n)) (i j : Fin w.length) (ordered : i ≤ j) (same : w.get i = w.get j)
    (a : Fin (sigma.iter m (w.get i)).length) :
    let W := w.flatMap (sigma.iter m)
    let localPrefix := (sigma.iter m (w.get i)).take a.val
    let block := (w.drop i.val).take (j.val-i.val)
    ∃ I J : Fin W.length,
      I.val = ((w.take i.val).flatMap (sigma.iter m)).length+a.val ∧
      J.val = ((w.take j.val).flatMap (sigma.iter m)).length+a.val ∧
      I ≤ J ∧
      W.take I.val = (w.take i.val).flatMap (sigma.iter m) ++ localPrefix ∧
      W.take J.val = (w.take j.val).flatMap (sigma.iter m) ++ localPrefix ∧
      localPrefix ++ (W.drop I.val).take (J.val-I.val) =
        block.flatMap (sigma.iter m) ++ localPrefix := by
  dsimp only
  let W := w.flatMap (sigma.iter m)
  let b : Fin (sigma.iter m w[j]).length :=
    ⟨a.val, by
      change a.val < (sigma.iter m (w.get j)).length
      rw [← same]
      exact a.isLt⟩
  let a' : Fin (sigma.iter m w[i]).length := a
  obtain ⟨I,Ipos,Ipre,_,_⟩ := native_occurrence_power_refinement sigma beta ell lengths m w i a'
  obtain ⟨J,Jpos,Jpre,_,_⟩ := native_occurrence_power_refinement sigma beta ell lengths m w j b
  change W.take I.val = (w.take i.val).flatMap (sigma.iter m) ++
    (sigma.iter m (w.get i)).take a.val at Ipre
  have Jprefix : W.take J.val = (w.take j.val).flatMap (sigma.iter m) ++
      (sigma.iter m (w.get i)).take a.val := by
    change W.take J.val = (w.take j.val).flatMap (sigma.iter m) ++
      (sigma.iter m (w.get j)).take a.val at Jpre
    rwa [← same] at Jpre
  have base : w.take j.val = w.take i.val ++ (w.drop i.val).take (j.val-i.val) := by
    conv_lhs => rw [← Nat.add_sub_of_le (show i.val ≤ j.val from ordered)]
    exact List.take_add
  have expanded : (w.take j.val).flatMap (sigma.iter m) =
    (w.take i.val).flatMap (sigma.iter m) ++
      ((w.drop i.val).take (j.val-i.val)).flatMap (sigma.iter m) := by
    rw [base,List.flatMap_append]
  have later : I ≤ J := by
    have h := congrArg List.length expanded
    simp only [List.length_append] at h
    change I.val ≤ J.val
    have i0 : a'.val = a.val := rfl
    have j0 : b.val = a.val := rfl
    omega
  have output : W.take J.val = W.take I.val ++ (W.drop I.val).take (J.val-I.val) := by
    conv_lhs => rw [← Nat.add_sub_of_le (show I.val ≤ J.val from later)]
    exact List.take_add
  refine ⟨I,J,Ipos,Jpos,later,Ipre,Jprefix,?_⟩
  rw [Ipre,Jprefix,expanded] at output
  apply List.append_cancel_left (as := (w.take i.val).flatMap (sigma.iter m))
  simpa only [List.append_assoc] using output.symm

/-- Closing a spatial return at the same stagger balances the two
intervening literal words. The positions need not be common cuts. -/
theorem native_same_stagger_balanced {ell : Fin n → ℝ}
    (faithful : ∀ D : Fin n → ℤ, (∑ a, ell a * (D a : ℝ)) = 0 → D = 0)
    (w : List (Fin n)) (i i' j j' : ℕ) (plusOrder : i ≤ i') (minusOrder : j ≤ j')
    (same : Subst.pos ell w j' - Subst.pos ell w i' =
      Subst.pos ell w j - Subst.pos ell w i) :
    Subst.ab ((w.drop i).take (i'-i)) = Subst.ab ((w.drop j).take (j'-j)) := by
  have read (a b : ℕ) (h : a ≤ b) :
      Subst.pos ell w b - Subst.pos ell w a =
        Subst.len ell ((w.drop a).take (b-a)) := by
    have takeEq : w.take b = w.take a ++ (w.drop a).take (b-a) := by
      conv_lhs => rw [← Nat.add_sub_of_le h]
      exact List.take_add
    unfold Subst.pos Subst.len
    rw [takeEq,List.map_append,List.sum_append,add_sub_cancel_left]
  have hp := read i i' plusOrder
  have hm := read j j' minusOrder
  apply sub_eq_zero.mp
  apply faithful
  simp only [Pi.sub_apply,Int.cast_sub,mul_sub,Finset.sum_sub_distrib,
    ← Subst.sum_map_eq_ab]
  change Subst.len ell ((w.drop i).take (i'-i)) - Subst.len ell ((w.drop j).take (j'-j)) = 0
  linarith

theorem realOverlap_child_realized (sigma : Subst n) (beta : ℝ) (positive_beta : 0<beta)
    (ell : Fin n → ℝ) (lengths : sigma.LengthVec beta ell)
    {o c : Subst.Overlap n} (realized : sigma.RealOverlap beta ell o)
    (child : sigma.IsChild beta ell o c) : sigma.RealOverlap beta ell c := by
  obtain ⟨depth,root,i,j,r₁,r₂,hi,hj,h₁,h₂,same,plus,minus,offset,parentOverlap⟩ := realized
  obtain ⟨s,t,hs,ht,rfl,overlap⟩ := child
  let w := sigma.iter depth root
  have hs' : s<(sigma.img w[i]).length := by simpa only [plus] using hs
  have ht' : t<(sigma.img w[j]).length := by simpa only [minus] using ht
  have first₁ : 0<(sigma.img w[r₁]).length := List.length_pos_iff_ne_nil.mpr
    (native_image_nonempty sigma beta positive_beta ell lengths _)
  have first₂ : 0<(sigma.img w[r₂]).length := List.length_pos_iff_ne_nil.mpr
    (native_image_nonempty sigma beta positive_beta ell lengths _)
  obtain ⟨i',hi',pi,li,xi⟩ := native_occurrence_refinement sigma beta ell lengths w i s hi hs'
  obtain ⟨j',hj',pj,lj,xj⟩ := native_occurrence_refinement sigma beta ell lengths w j t hj ht'
  obtain ⟨r₁',h₁',pr₁,lr₁,xr₁⟩ := native_occurrence_refinement sigma beta ell lengths w r₁ 0 h₁ first₁
  obtain ⟨r₂',h₂',pr₂,lr₂,xr₂⟩ := native_occurrence_refinement sigma beta ell lengths w r₂ 0 h₂ first₂
  have nextWord : sigma.iter (depth+1) root=Foundations.WordSubstitution.substituteWord sigma.img w := rfl
  have sameNext : (Foundations.WordSubstitution.substituteWord sigma.img w)[r₁']=
      (Foundations.WordSubstitution.substituteWord sigma.img w)[r₂'] := by
    rw [lr₁,lr₂]
    simp only [w,same]
  refine ⟨depth+1,root,i',j',r₁',r₂',hi',hj',h₁',h₂',sameNext,?_,?_,?_,overlap⟩
  · simpa only [plus,nextWord,w] using li.symm
  · simpa only [minus,nextWord,w] using lj.symm
  · change beta*o.2.2+Subst.pos ell (sigma.img o.2.1) t-Subst.pos ell (sigma.img o.1) s=
      Subst.pos ell (Foundations.WordSubstitution.substituteWord sigma.img w) j'-
        (Subst.pos ell (Foundations.WordSubstitution.substituteWord sigma.img w) r₁'-
          Subst.pos ell (Foundations.WordSubstitution.substituteWord sigma.img w) r₂')-
        Subst.pos ell (Foundations.WordSubstitution.substituteWord sigma.img w) i'
    rw [xi,xj,xr₁,xr₂,plus,minus,offset]
    simp only [Subst.pos,List.take_zero,List.map_nil,List.sum_nil,add_zero,w]
    ring

/-- The whole reachable native graph has actual four-occurrence source
witnesses, not just a realized root plus arithmetic-only descendants. -/
theorem nativeReach_realized (sigma : Subst n) (beta : ℝ) (positive_beta : 0<beta)
    (ell : Fin n → ℝ) (lengths : sigma.LengthVec beta ell)
    (seed : Subst.Overlap n) (realized : sigma.RealOverlap beta ell seed)
    {o : Subst.Overlap n} (reaches : NativeReach sigma beta ell seed o) :
    sigma.RealOverlap beta ell o := by
  induction reaches with
  | root => exact realized
  | child _ child ih => exact realOverlap_child_realized sigma beta positive_beta ell lengths ih child

theorem realOverlap_exchange (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ)
    (o : Subst.Overlap n) (realized : sigma.RealOverlap beta ell o) :
    sigma.RealOverlap beta ell (o.2.1,o.1,-o.2.2) := by
  obtain ⟨depth,root,i,j,r₁,r₂,hi,hj,h₁,h₂,same,plus,minus,offset,overlap⟩ := realized
  refine ⟨depth,root,j,i,r₂,r₁,hj,hi,h₂,h₁,same.symm,minus,plus,?_,?_⟩
  · change -o.2.2=Subst.pos ell (sigma.iter depth root) i-
      (Subst.pos ell (sigma.iter depth root) r₂-Subst.pos ell (sigma.iter depth root) r₁)-
      Subst.pos ell (sigma.iter depth root) j
    rw [offset]
    ring
  · change -o.2.2<ell o.2.1 ∧ -ell o.1 < -o.2.2
    change o.2.2<ell o.1 ∧ -ell o.2.1<o.2.2 at overlap
    constructor <;> linarith [overlap.1,overlap.2]

/-- The complete symmetric finite original-coordinate graph is now
source-realized at EVERY vertex, with a retained actual seed. This does
not infer cancellation of the odd incidence discrepancy. -/
theorem native_trap_fully_realized_graph (sigma : Subst n)
    (irreducible : Irreducible (sigma.mat.charpoly.map (Int.castRingHom ℚ)))
    (beta : ℝ) (positive_beta : 0<beta) (ell : Fin n → ℝ)
    (lengths : sigma.LengthVec beta ell)
    (T : Finset (Subst.Overlap n)) (seed : Subst.Overlap n) (root : seed∈T)
    (realized : sigma.RealOverlap beta ell seed)
    (legal : ∀ o∈T, Subst.IsOverlap ell o ∧ ¬Subst.coincident o)
    (closed : ∀ o∈T, ∀ c, sigma.IsChild beta ell o c → c∈T) :
    ∃ W : Set (OriginalOverlap n), ∃ finite : W.Finite,
      ∃ closedW : OriginalClosed sigma ell W,
        W.Nonempty ∧ (∃ v∈W, originalProjection ell v=seed) ∧
        (∀ v∈W, Subst.IsOverlap ell (originalProjection ell v) ∧
          ¬Subst.coincident (originalProjection ell v) ∧ sigma.RealOverlap beta ell (originalProjection ell v)) ∧
        (∀ v∈W, originalExchange v∈W) ∧ 2*n≤W.ncard ∧
        (letI : Fintype W := finite.fintype;
          sigma.mat.charpoly.map (Int.castRingHom ℚ) ∣
            (originalGraphMatrix sigma ell W closedW).charpoly.map (Int.castRingHom ℚ)) := by
  have faithful := Lam_injective_of_irreducible sigma irreducible beta ell lengths
  obtain ⟨V,finite,nonempty,lift,within,reaches,legalV,closedV⟩ :=
    native_trap_has_finite_original_lift sigma beta ell lengths faithful T seed root realized legal closed
  have realizedV (v : OriginalOverlap n) (hv : v∈V) :=
    nativeReach_realized sigma beta positive_beta ell lengths seed realized (reaches v hv)
  let W := exchangeClosure V
  have finiteW : W.Finite := finite.union (finite.image originalExchange)
  have nonemptyW : W.Nonempty := by
    obtain ⟨v,hv⟩ := nonempty
    exact ⟨v,Or.inl hv⟩
  have legalW : ∀ v∈W, Subst.IsOverlap ell (originalProjection ell v) ∧
      ¬Subst.coincident (originalProjection ell v) ∧ sigma.RealOverlap beta ell (originalProjection ell v) := by
    intro v hv
    rcases hv with hv | ⟨w,hw,rfl⟩
    · exact ⟨(legalV v hv).1,(legalV v hv).2,realizedV v hv⟩
    · refine ⟨(originalExchange_overlap ell w).mpr (legalV w hw).1,
        fun coin => (legalV w hw).2 ((originalExchange_coincident ell w).mp coin),?_⟩
      have exchanged := realOverlap_exchange sigma beta ell (originalProjection ell w) (realizedV w hw)
      have neg : Lam ell (-w.2.2) = -Lam ell w.2.2 := by simp [Lam]
      simpa only [originalProjection,originalExchange,neg] using exchanged
  have closedW := exchangeClosure_closed sigma ell V closedV
  have exclosedW : ∀ v∈W, originalExchange v∈W := fun _ hv => exchangeClosure_exchange V hv
  refine ⟨W,finiteW,closedW,nonemptyW,?_,legalW,exclosedW,?_,?_⟩
  · obtain ⟨v,hv,project⟩ := lift
    exact ⟨v,Or.inl hv,project⟩
  · exact exchange_closed_NC_state_bound W exclosedW sigma irreducible beta positive_beta.le ell lengths finiteW
      nonemptyW (fun v hv => (legalW v hv).1) (fun v hv => (legalW v hv).2.1) closedW
  · letI : Fintype W := finiteW.fintype
    exact original_graph_charpoly_divisibility sigma irreducible beta positive_beta.le ell lengths W nonemptyW
      (fun v hv => (legalW v hv).1) closedW

end PisotSpec
