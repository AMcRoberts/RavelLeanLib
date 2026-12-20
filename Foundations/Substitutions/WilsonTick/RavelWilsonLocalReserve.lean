import Foundations.Substitutions.WilsonTick.RavelMovingSlowSpan

/-! # Choosing all ordered edit positions outside a finite contact support -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Topology FramedPlacements
noncomputable section
variable {g : GaugeGroup} {L : ℕ+} {m M n k : ℕ} {s β : ℝ}


namespace FramedPlacements
variable (P : FramedPlacements g L m M)

theorem free_slots (S : Finset ℕ) {q : ℕ} (fit : q + S.card ≤ 2^(M-m)) :
    ∃ slot : Fin q → P.I, StrictMono (fun j => (P.x (slot j) 0).val) ∧
      ∀ j, (P.x (slot j) 0).val ∉ S := by
  classical
  let f := fun i => (P.x i 0).val
  have inj : Function.Injective f := fun i j e => P.inj (ZMod.val_injective _ e)
  let A := Finset.univ.image f
  let B := A \ S
  have size : A.card = 2^(M-m) := by
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,P.count]
  have enough : q ≤ B.card := by
    have h : A.card ≤ B.card + S.card := by
      refine (Finset.card_le_card (show A ⊆ B ∪ S from ?_)).trans (Finset.card_union_le _ _)
      intro i hi
      by_cases e : i ∈ S
      · exact Finset.mem_union_right _ e
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,e⟩)
    omega
  let y := fun i : Fin q => B.orderEmbOfFin rfl (Fin.castLE enough i)
  have mem (i : Fin q) : y i ∈ B := Finset.orderEmbOfFin_mem _ _ _
  have ex (i : Fin q) : ∃ j, f j = y i := by
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp (mem i)).1
    exact ⟨j,e⟩
  choose slot h using ex
  refine ⟨slot,?_,?_⟩
  · change StrictMono (fun i => f (slot i))
    simp_rw [h]
    exact fun i j lt => (B.orderEmbOfFin rfl).strictMono lt
  intro j
  change f (slot j) ∉ S
  rw [h]
  exact (Finset.mem_sdiff.mp (mem j)).2

theorem free_groups (S : Finset ℕ) (fit : k*n+1+S.card ≤ 2^(M-m)) :
    ∃ G : Groups P n k, ∀ j i, (P.x (G.slot j i) 0).val ∉ S := by
  obtain ⟨f,h,free⟩ := P.free_slots S fit
  let a (j : Fin k) (i : Fin n) : Fin (k*n+1) := ⟨j.val*n+i.val+1,by
    have b := Nat.mul_le_mul_right n j.isLt
    rw [Nat.succ_mul] at b
    omega⟩
  refine ⟨⟨fun j i => f (a j i),?_,?_,?_⟩,fun j i => free (a j i)⟩
  · intro j i r e
    have eq : a j i = a j r := h.injective (congrArg (fun z => (P.x z 0).val) e)
    have z : j.val*n+i.val+1 = j.val*n+r.val+1 := congrArg Fin.val eq
    omega
  · intro j l lt i r
    apply h
    have z := Nat.mul_le_mul_right n (show j.val+1 ≤ l.val from lt)
    rw [Nat.succ_mul] at z
    change j.val*n+i.val+1 < l.val*n+r.val+1
    omega
  · intro j i
    exact lt_of_le_of_lt (Nat.zero_le _) (h (show (0 : Fin (k*n+1)) < a j i from Nat.zero_lt_succ _))

end FramedPlacements

end
end Foundations.Substitutions.WilsonTick
