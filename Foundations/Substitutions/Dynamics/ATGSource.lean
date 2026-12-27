import Foundations.Substitutions.Dynamics.ATGCriticalCarrier
import Foundations.Substitutions.Model.ATGPacketGap

/-! Lift a full-survival vertex to the two indexed letters over its actual
overlap. Every choice of integral placement with that offset works. -/
namespace PisotSpec.ATGConclusions
open Subst ResetBranching CriticalCarrier SingularTiling ExposedPairExclusion
open Foundations.Substitutions.Model Foundations.Substitutions.Model.PisotMassGap
open Foundations.Substitutions.Geometry.PhysicalWordRealization PairedOccurrenceEnumeration
open Classical
variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}

/-- The complement of the escaping sector is closed under every original
indexed child. A path out through even one child would admit the parent. -/
theorem trap_of_full_node (len : σ.LengthVec β ℓ) (ex : 1 < β)
    (fin : {o : Overlap n | σ.RealOverlap β ℓ o}.Finite) :
    let _ := nodeFintype fin
    let _ := Classical.decEq (Node σ β ℓ)
    let C := packet ex.le fin len
    ∀ i : C.NC, (∀ m, C.ncKernel.survival () m i = 1) →
      ∃ T, σ.IsTrapSet β ℓ T ∧ i.val.val ∈ T ∧ ∀ u ∈ T, σ.RealOverlap β ℓ u := by
  let _ := nodeFintype fin
  let _ := Classical.decEq (Node σ β ℓ)
  let C := packet ex.le fin len
  intro _ _ _ i survive
  let U := Finset.univ.filter (fun j : C.NC => j ∉ C.escaping)
  let T := U.image (fun j => j.val.val)
  have real (o) (ho : o ∈ T) : σ.RealOverlap β ℓ o := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ho
    exact j.val.property
  refine ⟨T,?_,Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(C.outside_iff_full i).mpr survive⟩,rfl⟩,real⟩
  refine ⟨fun o h => real_overlap (real o h),?_,?_⟩
  · intro o ho coin
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ho
    exact Bool.false_ne_true (j.property.symm.trans ((coincidence_iff ex.le fin len j.val).mpr coin))
  · intro o ho c edge
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ho
    have no : ¬ C.ReachesCoincidence j :=
      fun path => (Finset.mem_filter.mp hj).2 ((C.mem_escaping j).mpr path)
    obtain ⟨e,he,eq⟩ := mem_of_child edge
    let k : Node σ β ℓ := ⟨c,realOverlap_child_realized σ β (zero_lt_one.trans ex) ℓ len
      j.val.property edge⟩
    have target : C.target j.val e.1 = k :=
      C.state_injective ((C.child_normalises j.val e he).symm.trans eq)
    have hk : C.coincidence k = false := by
      rw [Bool.eq_false_iff]
      exact fun h => no (.exit j e he (by rw [target,h]))
    let b : C.NC := ⟨k,hk⟩
    refine Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    exact fun h => no (.step j b e he target ((C.mem_escaping b).mp h))

theorem family_at_placement (len : σ.LengthVec β ℓ) (hb : 0 < β)
    {T : Finset (Overlap n)} (tr : σ.IsTrapSet β ℓ T)
    (P Q : Tile n) (ho : (P.1,Q.1,lft ℓ Q - lft ℓ P) ∈ T) :
    P ≠ Q ∧ Family σ β ℓ (fun a b => a = b)
      (max (lft ℓ P) (lft ℓ Q)) (min (rgt ℓ P) (rgt ℓ Q)) {P,Q} := by
  let o : Overlap n := (P.1,Q.1,lft ℓ Q - lft ℓ P)
  have nc := tr.noncoin o ho
  have diff : P ≠ Q := by
    rintro rfl
    exact nc ⟨rfl,sub_self _⟩
  have apart {m : ℕ} {U V : Tile n} (a : Below σ m P U) (b : Below σ m Q V) :
      U ≠ V := by
    obtain ⟨j,hj,rfl⟩ := a
    obtain ⟨k,hk,rfl⟩ := b
    intro same
    have val := congrArg (lft ℓ) same
    rw [lft_index len,lft_index len] at val
    have off : β^m * o.2.2 + Subst.pos ℓ (σ.iter m Q.1) k - Subst.pos ℓ (σ.iter m P.1) j = 0 := by
      simp only [o,mul_sub]
      linarith only [val]
    have ov : IsOverlap ℓ ((σ.iter m P.1)[j],(σ.iter m Q.1)[k],
        β^m * o.2.2 + Subst.pos ℓ (σ.iter m Q.1) k - Subst.pos ℓ (σ.iter m P.1) j) := by
      rw [off]
      exact ⟨len.1 _,neg_lt_zero.mpr (len.1 _)⟩
    have child := (σ.descendant len hb (↑T) tr.closed (fun _ => 0) 0
      (by simp) o ho m j k hj hk ov).1
    exact tr.noncoin _ child ⟨congrArg Prod.fst same,off⟩
  refine ⟨diff,?_,?_,?_⟩
  · have lo : lft ℓ Q - lft ℓ P < ℓ P.1 := (tr.overlap o ho).1
    have hi : -ℓ Q.1 < lft ℓ Q - lft ℓ P := (tr.overlap o ho).2
    change max (lft ℓ P) (lft ℓ Q) < min (lft ℓ P + ℓ P.1) (lft ℓ Q + ℓ Q.1)
    exact max_lt (lt_min (by linarith [len.1 P.1]) (by linarith))
      (lt_min (by linarith) (by linarith [len.1 Q.1]))
  · intro A hA
    simp only [Finset.mem_insert,Finset.mem_singleton] at hA
    rcases hA with rfl|rfl
    · exact ⟨le_max_left _ _,min_le_left _ _⟩
    · exact ⟨le_max_right _ _,min_le_right _ _⟩
  · intro A hA B hB ne m U V u v _ _ same labels
    have eq : U = V := Prod.ext labels same
    simp only [Finset.mem_insert,Finset.mem_singleton] at hA hB
    rcases hA with h|h <;> rcases hB with k|k
    · exact ne (h.trans k.symm)
    · rw [h] at u; rw [k] at v; exact apart u v eq
    · rw [h] at u; rw [k] at v; exact apart v u eq.symm
    · exact ne (h.trans k.symm)

open OrderedResidueSupport

/-- Read both sheets at the exact occurrence indices of the chosen vertex.
The windows and ranks use the displacement of that same realization. -/
theorem source_sheets (len : σ.LengthVec β ℓ) (ex : 1 < β)
    (fin : {o : Overlap n | σ.RealOverlap β ℓ o}.Finite) :
    let _ := nodeFintype fin
    let _ := Classical.decEq (Node σ β ℓ)
    let C := packet ex.le fin len
    ∀ i : C.NC, (∀ m, C.ncKernel.survival () m i = 1) →
      TiledReturn σ β ℓ ∧
      ∃ (d : ℕ) (a : Fin n) (u v r s : Fin (σ.iter d a).length),
        let W := σ.iter d a
        let P : Tile n := (W.get u,cut W u)
        let Q : Tile n := (W.get v,cut W v + (cut W s - cut W r))
        let S : Finset (Tile n) := {P,Q}
        let lo := max (lft ℓ P) (lft ℓ Q)
        let hi := min (rgt ℓ P) (rgt ℓ Q)
        W.get r = W.get s ∧ (P.1,Q.1,lft ℓ Q - lft ℓ P) = i.val.val ∧
        Family σ β ℓ (fun x y => x = y) lo hi S ∧ S.card = 2 ∧
        (∀ m t, β^m*lo ≤ t → t < β^m*hi →
          (cfg σ ℓ S m t).card = 2 ∧
          ((columnMatrix σ ℓ S m t).map (Int.castRingHom ℚ)).rank = 2 ∧
          ∀ A ∈ S, ∀ h : ℕ, tileAt σ ℓ h (β^h*t) (tileAt σ ℓ m t A) =
            tileAt σ ℓ (m+h) (β^h*t) A) ∧
        ∀ A ∈ S, ∃ (m J p : ℕ) (b : ℝ) (Y : Configuration σ.img ℓ),
          β^m * lo < b ∧ b < β^m * hi ∧ 0 < p ∧
          ∀ N (z : ℤ), z.natAbs ≤ N → ∃ B, Below σ (m+J+p*N) A B ∧
            B.1 = Y.label z ∧ lft ℓ B = β^(J+p*N) * b + Y.endpoint z := by
  intro _ _ _ i full
  obtain ⟨T,tr,inside,_⟩ := trap_of_full_node len ex fin i full
  refine ⟨tiled_return_of_trap len ex tr _ inside i.val.property,?_⟩
  obtain ⟨d,a,u,v,r,s,hu,hv,hr,hs,matchLabels,x,y,off,_⟩ := id i.val.property
  refine ⟨d,a,⟨u,hu⟩,⟨v,hv⟩,⟨r,hr⟩,⟨s,hs⟩,?_⟩
  intro W P Q S lo hi
  have read : (P.1,Q.1,lft ℓ Q - lft ℓ P) = i.val.val := by
    refine Prod.ext x.symm (Prod.ext y.symm ?_)
    simp only [P,Q,lft,length_add,length_sub,← pos_cut,W]
    rw [off]
    ring
  obtain ⟨diff,F⟩ := family_at_placement len (zero_lt_one.trans ex) tr P Q (by rw [read]; exact inside)
  have card : S.card = 2 := Finset.card_pair diff
  refine ⟨matchLabels,read,F,card,?_,fun _ mem => sheet_tiling len ex F mem⟩
  intro m t l h
  refine ⟨(cfg_card len ex (fun _ => rfl) F l h).trans card,?_,column_comp len ex F l h⟩
  exact (column_rank len ex F l h (d := 0) (by simp) (columnMatrix σ ℓ {P,Q} m t) (by simp)).trans card

end PisotSpec.ATGConclusions
