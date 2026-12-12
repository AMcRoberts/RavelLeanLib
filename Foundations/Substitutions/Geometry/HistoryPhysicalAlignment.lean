import Foundations.Substitutions.Geometry.PhysicalHistoryFibres
import Foundations.Substitutions.ComponentActions.HistoryCofinality
import Foundations.WordSubstitution.FiniteWordOwner

/-! Physical equality from common cofinal ancestor words and their exact
origins. Histories may have different marked tiles. No phase-to-physical
identification, recognizability theorem or covering-degree-one input is used.
-/
namespace Foundations.Substitutions.Geometry.HistoryPhysicalAlignment

open Foundations.WordSubstitution
open Foundations.WordSubstitution.FiniteWordOwner
open Foundations.Substitutions.ComponentActions.NestedSourceHistory
open Foundations.Substitutions.ComponentActions.PointedHistory
open Foundations.Substitutions.Geometry.PhysicalWordRealization
open Foundations.Substitutions.Geometry.HistoryPhysicalRealization

variable {A : Type*} [Fintype A] [DecidableEq A] {σ : Substitution A}

theorem configuration_endpoint_block (length : A → ℝ) (C : Configuration σ length)
    (k : ℤ) (n : ℕ) :
    C.endpoint (k+(n:ℤ))=C.endpoint k+
      mass length ((List.range n).map fun j : ℕ => C.label (k+(j:ℤ))) := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [show k+((n+1:ℕ):ℤ)=(k+(n:ℤ))+1 by omega,C.length_eq,ih,List.range_succ]
    simp only [mass,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
    ring

theorem history_level_block (H : CofinalHistory σ) (n : ℕ) :
    (List.range (H.toHistory.level n).full.length).map
      (fun j : ℕ => H.label ((j:ℤ)-(H.toHistory.level n).pre.length))=(H.toHistory.level n).full := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp only [List.getElem_map,List.getElem_range]
    have lower : -((H.toHistory.level n).pre.length:ℤ)≤(j:ℤ)-(H.toHistory.level n).pre.length := by omega
    have index : (((H.toHistory.level n).pre.length:ℤ)+((j:ℤ)-(H.toHistory.level n).pre.length)).toNat=j := by omega
    apply H.agrees_with_every_level n _ _
    rw [centeredAt_full_index _ _ lower,index,List.getElem?_eq_getElem hj']

theorem history_level_prefix_block (H : CofinalHistory σ) (n j : ℕ)
    (inside : j≤(H.toHistory.level n).full.length) :
    (List.range j).map (fun k : ℕ => H.label ((k:ℤ)-(H.toHistory.level n).pre.length))=
      (H.toHistory.level n).full.take j := by
  have block := congrArg (List.take j) (history_level_block H n)
  simpa only [← List.map_take,List.take_range,min_eq_left inside] using block

theorem history_level_endpoint (H : CofinalHistory σ) (length : A → ℝ)
    (positive : ∀ a, 0<length a) (origin : ℝ) (n j : ℕ)
    (inside : j≤(H.toHistory.level n).full.length) :
    (realizeHistory H length positive origin).endpoint ((j:ℤ)-(H.toHistory.level n).pre.length)=
      origin-mass length (H.toHistory.level n).pre+prefixMass length (H.toHistory.level n).full j := by
  let C := realizeHistory H length positive origin
  let s := H.toHistory.level n
  have before : s.pre.length ≤ s.full.length := by simp [MarkedWord.full]
  have prefixBlock := history_level_prefix_block H n s.pre.length before
  have zero := configuration_endpoint_block length C (-(s.pre.length:ℤ)) s.pre.length
  have zeroIndex : -(s.pre.length:ℤ)+(s.pre.length:ℤ)=0 := by omega
  rw [zeroIndex] at zero
  have block0 : ((List.range s.pre.length).map fun k : ℕ => C.label (-(s.pre.length:ℤ)+(k:ℤ)))=s.pre := by
    simpa [C,realizeHistory,realizeWord,legalWordOfHistory,s,MarkedWord.full,sub_eq_add_neg,add_comm] using prefixBlock
  rw [block0] at zero
  have root : C.endpoint 0=origin := endpoint_zero _ _ _
  have left : C.endpoint (-(s.pre.length:ℤ))=origin-mass length s.pre := by linarith
  have endpoint := configuration_endpoint_block length C (-(s.pre.length:ℤ)) j
  have blockj : ((List.range j).map fun k : ℕ => C.label (-(s.pre.length:ℤ)+(k:ℤ)))=s.full.take j := by
    simpa [C,realizeHistory,realizeWord,legalWordOfHistory,s,sub_eq_add_neg,add_comm] using
      history_level_prefix_block H n j inside
  rw [left,blockj] at endpoint
  simpa only [sub_eq_add_neg,add_comm,prefixMass] using endpoint

noncomputable def wordTiles (length : A → ℝ) (origin : ℝ) (w : List A) : Set (ℝ × A) :=
  {tile | ∃ j : Fin w.length, tile=(origin+prefixMass length w j.val,w[j])}

theorem history_level_tile (H : CofinalHistory σ) (length : A → ℝ)
    (positive : ∀ a, 0<length a) (origin : ℝ) (n : ℕ) (j : Fin (H.toHistory.level n).full.length) :
    ((origin-mass length (H.toHistory.level n).pre)+prefixMass length (H.toHistory.level n).full j.val,
      (H.toHistory.level n).full[j]) ∈ tileSet (realizeHistory H length positive origin) := by
  refine ⟨(j.val:ℤ)-(H.toHistory.level n).pre.length,?_⟩
  apply Prod.ext
  · exact history_level_endpoint H length positive origin n j.val j.isLt.le
  · change H.label ((j.val:ℤ)-(H.toHistory.level n).pre.length)=_
    have block := history_level_block H n
    have label := congrArg (fun w => w[j.val]?) block
    simpa [List.getElem?_map,List.getElem?_range j.isLt,List.getElem?_eq_getElem j.isLt] using label

theorem history_tile_in_large_level (H : CofinalHistory σ) (length : A → ℝ)
    (positive : ∀ a, 0<length a) (origin : ℝ) (N : ℕ) (i : ℤ) :
    ∃ n≥N, ∃ j : Fin (H.toHistory.level n).full.length,
      ((realizeHistory H length positive origin).endpoint i,H.label i)=
        ((origin-mass length (H.toHistory.level n).pre)+prefixMass length (H.toHistory.level n).full j.val,
          (H.toHistory.level n).full[j]) := by
  let R := i.natAbs+1
  let n := max N (H.depthForRadius R)
  have pre : R≤(H.toHistory.level n).pre.length :=
    (H.fills R).1.trans (H.toHistory.pre_suffix _ _ (Nat.le_max_right _ _)).length_le
  have post : R≤(H.toHistory.level n).post.length :=
    (H.fills R).2.trans (H.toHistory.post_prefix _ _ (Nat.le_max_right _ _)).length_le
  have ilo : -(i.natAbs:ℤ) ≤ i := by
    simpa only [Int.natAbs_neg,neg_neg] using neg_le_neg (show -i ≤ ((-i).natAbs:ℤ) from Int.le_natAbs)
  have ihi : i≤(i.natAbs:ℤ) := Int.le_natAbs
  let j := (((H.toHistory.level n).pre.length:ℤ)+i).toNat
  have lower : 0≤((H.toHistory.level n).pre.length:ℤ)+i := by dsimp [R] at pre; omega
  have index : (j:ℤ)-(H.toHistory.level n).pre.length=i := by dsimp [j]; omega
  have inside : j<(H.toHistory.level n).full.length := by
    simp only [MarkedWord.full,List.length_append,List.length_cons]
    dsimp [j,R] at *
    omega
  refine ⟨n,Nat.le_max_left _ _,⟨j,inside⟩,?_⟩
  have same := history_level_tile H length positive origin n ⟨j,inside⟩
  obtain ⟨k,equal⟩ := same
  have endpoint := history_level_endpoint H length positive origin n j inside.le
  rw [index] at endpoint
  have k_eq : k=i := (realizeHistory H length positive origin).increasing.injective
    ((congrArg Prod.fst equal).trans endpoint.symm)
  simpa only [k_eq,realizeHistory,realizeWord,legalWordOfHistory] using equal

/-- Matching whole ancestor words with aligned physical origins identify
the unmarked tilings, even when their history marks are different. -/
theorem physical_translation_of_common_ancestors (H K : CofinalHistory σ) (length : A → ℝ)
    (positive : ∀ a, 0<length a) (originH originK time : ℝ) (N : ℕ)
    (words : ∀ n≥N, (H.toHistory.level n).full=(K.toHistory.level n).full)
    (origins : ∀ n≥N, originH-mass length (H.toHistory.level n).pre=
      originK-mass length (K.toHistory.level n).pre+time) :
    realizeHistoryPhysical H length positive originH=
      physicalTranslate time (realizeHistoryPhysical K length positive originK) := by
  change (Quotient.mk _ (realizeHistory H length positive originH) : PhysicalTiling σ length)=
    Quotient.mk _ (PhysicalWordRealization.translate time (realizeHistory K length positive originK))
  apply Quotient.sound
  apply Set.Subset.antisymm
  · rintro tile ⟨i,rfl⟩
    change ((realizeHistory H length positive originH).endpoint i,H.label i)∈_
    obtain ⟨n,hn,j,same⟩ := history_tile_in_large_level H length positive originH N i
    rw [same]
    have full := words n hn
    let j' : Fin (K.toHistory.level n).full.length := ⟨j.val,by simpa [← full] using j.isLt⟩
    have present := history_level_tile K length positive originK n j'
    obtain ⟨k,coordinates⟩ := present
    refine ⟨k,?_⟩
    have shifted := congrArg (fun t : ℝ × A => (t.1+time,t.2)) coordinates
    simpa [PhysicalWordRealization.translate,full,origins n hn,j',add_assoc,add_comm,add_left_comm] using shifted
  · rintro tile ⟨i,rfl⟩
    obtain ⟨n,hn,j,same⟩ := history_tile_in_large_level K length positive originK N i
    have full := words n hn
    let j' : Fin (H.toHistory.level n).full.length := ⟨j.val,by simpa [full] using j.isLt⟩
    have present := history_level_tile H length positive originH n j'
    obtain ⟨k,coordinates⟩ := present
    refine ⟨k,?_⟩
    have shifted := congrArg (fun t : ℝ × A => (t.1+time,t.2)) same
    apply coordinates.trans
    simpa [PhysicalWordRealization.translate,full,origins n hn,j',add_assoc,add_comm,add_left_comm,
      realizeHistory,realizeWord,legalWordOfHistory] using shifted.symm

end Foundations.Substitutions.Geometry.HistoryPhysicalAlignment
