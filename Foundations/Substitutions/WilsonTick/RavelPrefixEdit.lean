import Foundations.Substitutions.WilsonTick.RavelDyadicExcitation

/-! # Realizing the identical oriented coarse edit at every fine position -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
noncomputable section
variable {g : GaugeGroup} {L : ℕ+} {m M : ℕ}

def firstPart (x : Site (dyadicLen L m)) (b : Bool)
    (U : Configuration g (dyadicLen L (m+1))) : g.image :=
  if b then U (axisLink (childAxis x false)) else 1

theorem childEdit (len : 1 < (dyadicLen L m).val) (x : Site (dyadicLen L m)) (b : Bool)
    (U : Configuration g (dyadicLen L (m+1))) (v : g.image) :
    let A := firstPart x b U
    dyadicStepDown L m (editLink (axisLink (childAxis x b)) (A⁻¹*v*A) U) =
      editLink (axisLink x) v (dyadicStepDown L m U) := by
  intro A
  let I := blockIndex L m
  let e := axisLink x
  let u := A⁻¹*v*A
  have hj : Function.Injective I := blockIndex_injective len
  have pair (V : Configuration g (dyadicLen L (m+1))) (f) :
      dyadicStepDown L m V f = V (I (.inl f)) * V (I (.inr f)) := rfl
  have idx : axisLink (childAxis x b) = I (if b then .inr e else .inl e) := by
    cases b <;> simp [axisLink,childAxis,I,blockIndex,e]
  funext f
  rw [idx,pair]
  change _ = editLink e v _ f
  by_cases he : f = e
  · subst f
    rw [editLink,editLink,Function.update_self,pair]
    have eq : axisLink (childAxis x false) = I (.inl e) := by
      simp [I,blockIndex,e,axisLink,childAxis]
    cases b
    · have ne : I (.inr e) ≠ I (.inl e) := fun q => by cases hj q
      simp [ne,A,firstPart,mul_assoc]
    · have ne : I (.inl e) ≠ I (.inr e) := fun q => by cases hj q
      simp [ne,A,firstPart,eq,mul_assoc]
  · have left : I (.inl f) ≠ I (if b then .inr e else .inl e) := by
      intro z
      have w := hj z
      split at w <;> simp [he] at w
    have right : I (.inr f) ≠ I (if b then .inr e else .inl e) := by
      intro z
      have w := hj z
      split at w <;> simp [he] at w
    simp only [editLink,Function.update_of_ne he,Function.update_of_ne left,Function.update_of_ne right,pair]

structure FramedPlacements (g : GaugeGroup) (L : ℕ+) (m M : ℕ) where
  I : Type
  [finite : Fintype I]
  count : Fintype.card I = 2^(M-m)
  x : I → Site (dyadicLen L M)
  inj : Function.Injective (fun i => x i 0)
  frame : I → Configuration g (dyadicLen L M) → g.image
  cont : ∀ i, Continuous (frame i)
  fixed : ∀ i j, (x i 0).val ≤ (x j 0).val → ∀ v U,
    frame i (editLink (axisLink (x j)) v U) = frame i U
  edit : ∀ i (v : g.image) (U : Configuration g (dyadicLen L M)),
    let a := frame i U
    dyadicDown L m M (editLink (axisLink (x i)) (a⁻¹*v*a) U) =
      editLink (0,0) v (dyadicDown L m M U)

attribute [instance] FramedPlacements.finite

theorem framed_placements (g : GaugeGroup) (L : ℕ+) (m : ℕ)
    (len : ∀ k, 1 < (dyadicLen L k).val) (M : ℕ) (fit : m ≤ M) :
    Nonempty (FramedPlacements g L m M) := by
  induction M,fit using Nat.le_induction with
  | base =>
    constructor
    refine ⟨Unit,by simp,fun _ => 0,fun _ _ _ => Subsingleton.elim _ _,fun _ _ => 1,
      fun _ => continuous_const,fun _ _ _ _ _ => rfl,?_⟩
    intro i v U
    simp [dyadicDown_self,axisLink]
  | succ M le ih =>
    obtain ⟨P⟩ := ih
    constructor
    let D := dyadicStepDown (g := g) L M
    let a (i : P.I × Bool) (U : Configuration g (dyadicLen L (M+1))) :=
      P.frame i.1 (D U) * firstPart (P.x i.1) i.2 U
    refine ⟨P.I × Bool,?_,fun i => childAxis (P.x i.1) i.2,?_,a,?_,?_,?_⟩
    · rw [Fintype.card_prod,P.count,Fintype.card_bool,show M+1-m=M-m+1 by omega,pow_succ]
    · rintro ⟨i,b⟩ ⟨j,c⟩ eq
      have h := congrArg ZMod.val eq
      change (childAxis (P.x i) b 0).val = (childAxis (P.x j) c 0).val at h
      rw [childAxis_val,childAxis_val] at h
      have pair : (P.x i 0).val = (P.x j 0).val ∧ b = c := by
        cases b <;> cases c <;> simp at h ⊢ <;> omega
      exact Prod.ext (P.inj (ZMod.val_injective _ pair.1)) pair.2
    · rintro ⟨i,b⟩
      refine ((P.cont i).comp (dyadicStepDown_continuous _ _)).mul ?_
      cases b
      · exact continuous_const
      · exact continuous_apply _
    · rintro ⟨i,b⟩ ⟨j,c⟩ hij v U
      change (childAxis (P.x i) b 0).val ≤ (childAxis (P.x j) c 0).val at hij
      rw [childAxis_val,childAxis_val] at hij
      have prev : (P.x i 0).val ≤ (P.x j 0).val := by
        cases b <;> cases c <;> simp at hij <;> omega
      obtain ⟨u,_,eu⟩ := one_block_edit (len M) (P.x j) c v U
      simp only [a,D,eu,P.fixed i j prev]
      cases b
      · rfl
      · have ne : axisLink (childAxis (P.x i) false) ≠ axisLink (childAxis (P.x j) c) := by
          intro eq
          have w := congrArg (fun z : Site (dyadicLen L (M+1)) × Axis => (z.1 0).val) eq
          simp only [axisLink,childAxis_val,Bool.toNat_false,Bool.toNat_true] at w hij
          omega
        simp [firstPart,editLink,ne]
    · rintro ⟨i,b⟩ v U
      have step : dyadicDown (g := g) L m (M+1) =
          dyadicDown L m M ∘ D := by
        rw [dyadicDown,dif_neg (by omega : m ≠ M+1)]
      let X := P.frame i (D U)
      let Y := firstPart (P.x i) b U
      have e : D (editLink (axisLink (childAxis (P.x i) b)) ((X*Y)⁻¹*v*(X*Y)) U) =
          editLink (axisLink (P.x i)) (X⁻¹*v*X) (D U) := by
        rw [show (X*Y)⁻¹*v*(X*Y) = Y⁻¹*(X⁻¹*v*X)*Y by group]
        exact childEdit (len M) (P.x i) b U (X⁻¹*v*X)
      rw [step]
      exact (congrArg (dyadicDown L m M) e).trans (P.edit i v _)

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.framed_placements
