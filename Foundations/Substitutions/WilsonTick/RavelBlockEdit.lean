import Foundations.Substitutions.WilsonTick.RavelSeamReconstruction
import Foundations.Substitutions.WilsonTick.RavelBlockHaar

/-! # Independent placements of a single coarse link edit -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
noncomputable section

variable {g : GaugeGroup} {l : ℕ+}

def axisLink (x : Site l) : Site l × Axis := (x,0)

/-- The two parallel links in one plaquette have the same axial coordinate. -/
theorem incident_axis (x : Site l) (p : Site l × Directions)
    (h : p ∈ incidentFaces (axisLink x)) : x 0 = p.1 0 := by
  have a := (Finset.mem_filter.mp h).2
  have ne : p.2.val.2 ≠ 0 := (by decide : ∀ d : Directions, d.val.2 ≠ 0) p.2
  simp only [axisLink,tracePlaquetteLinks,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at a
  rcases a with ⟨e,_⟩|⟨_,e⟩|⟨e,_⟩|⟨_,e⟩
  · rw [e]
  · exact (ne e.symm).elim
  · rw [e,Pi.add_apply,Pi.single_eq_of_ne ne.symm,add_zero]
  · exact (ne e.symm).elim

theorem axis_separated {x y : Site l} (h : x 0 ≠ y 0) :
    Disjoint (incidentFaces (axisLink x)) (incidentFaces (axisLink y)) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  exact h ((incident_axis x p hp).trans (incident_axis y p hq).symm)

variable {L : ℕ+} {m : ℕ}

def childAxis (x : Site (dyadicLen L m)) (b : Bool) : Site (dyadicLen L (m+1)) :=
  dyadicLiftSite L m x + if b then Pi.single 0 1 else 0

theorem childAxis_val (x : Site (dyadicLen L m)) (b : Bool) :
    (childAxis x b 0).val = 2 * (x 0).val + b.toNat := by
  have a := dyadicLen_succ L m
  have h := ZMod.val_lt (x 0)
  have t : ((dyadicLiftSite L m x) 0).val = 2 * (x 0).val := by
    rw [dyadicLiftSite,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  cases b
  · simp [childAxis,t]
  · simp only [childAxis,if_true,Pi.add_apply,Pi.single_eq_same,ZMod.val_add,t,
      ZMod.val_one_eq_one_mod,Bool.toNat_true]
    rw [Nat.mod_eq_of_lt (by omega : 1 < (dyadicLen L (m+1)).val),Nat.mod_eq_of_lt (by omega)]

/-- One fine edit produces exactly one coarse edit. The second child
uses the first factor as the conjugating frame. -/
theorem one_block_edit (len : 1 < (dyadicLen L m).val) (x : Site (dyadicLen L m))
    (b : Bool) (u : g.image) (U : Configuration g (dyadicLen L (m+1))) :
    ∃ v : g.image, (gaugeCore g).price v = (gaugeCore g).price u ∧
      dyadicStepDown L m (editLink (axisLink (childAxis x b)) u U) =
        editLink (axisLink x) v (dyadicStepDown L m U) := by
  let I := blockIndex L m
  let e := axisLink x
  let a := U (I (.inl e))
  let v := if b then a*u*a⁻¹ else u
  have hj : Function.Injective I := blockIndex_injective len
  have pair (V : Configuration g (dyadicLen L (m+1))) (f) :
      dyadicStepDown L m V f = V (I (.inl f)) * V (I (.inr f)) := rfl
  have idx : axisLink (childAxis x b) = I (if b then .inr e else .inl e) := by
    cases b <;> simp [axisLink,childAxis,I,blockIndex,e]
  refine ⟨v,?_,?_⟩
  · unfold v
    split
    · exact (gaugeCore g).price_conj _ _
    · rfl
  funext f
  rw [idx,pair]
  change _ = editLink e v _ f
  by_cases he : f = e
  · subst f
    rw [editLink,editLink,Function.update_self,pair]
    cases b
    · have ne : I (.inr e) ≠ I (.inl e) := fun q => by cases hj q
      simp [ne,v,mul_assoc]
    · have ne : I (.inl e) ≠ I (.inr e) := fun q => by cases hj q
      simp [ne,v,a,mul_assoc]
  · have left : I (.inl f) ≠ I (if b then .inr e else .inl e) := by
      intro z
      have w := hj z
      split at w <;> simp [he] at w
    have right : I (.inr f) ≠ I (if b then .inr e else .inl e) := by
      intro z
      have w := hj z
      split at w <;> simp [he] at w
    simp only [editLink,Function.update_of_ne he,Function.update_of_ne left,Function.update_of_ne right,pair]

structure EditPlacements (g : GaugeGroup) (L : ℕ+) (m M : ℕ) where
  I : Type
  [finite : Fintype I]
  count : Fintype.card I = 2^(M-m)
  x : I → Site (dyadicLen L M)
  inj : Function.Injective (fun i => x i 0)
  edit : ∀ i (u : g.image) (U : Configuration g (dyadicLen L M)),
    ∃ v : g.image, (gaugeCore g).price v = (gaugeCore g).price u ∧
      dyadicDown L m M (editLink (axisLink (x i)) u U) =
        editLink (0,0) v (dyadicDown L m M U)

attribute [instance] EditPlacements.finite

theorem all_placements (g : GaugeGroup) (L : ℕ+) (m : ℕ)
    (len : ∀ k, 1 < (dyadicLen L k).val) (M : ℕ) (fit : m ≤ M) :
    Nonempty (EditPlacements g L m M) := by
  induction M,fit using Nat.le_induction with
  | base =>
    constructor
    refine ⟨Unit,by simp,fun _ => 0,fun _ _ _ => Subsingleton.elim _ _,?_⟩
    intro i u U
    exact ⟨u,rfl,by rw [dyadicDown_self]; rfl⟩
  | succ M le ih =>
    obtain ⟨P⟩ := ih
    constructor
    refine ⟨P.I × Bool,?_,fun i => childAxis (P.x i.1) i.2,?_,?_⟩
    · rw [Fintype.card_prod,P.count,Fintype.card_bool,show M+1-m=M-m+1 by omega,pow_succ]
    · rintro ⟨i,b⟩ ⟨j,c⟩ eq
      have h := congrArg ZMod.val eq
      change (childAxis (P.x i) b 0).val = (childAxis (P.x j) c 0).val at h
      rw [childAxis_val,childAxis_val] at h
      have pair : 2 * (P.x i 0).val + b.toNat = 2 * (P.x j 0).val + c.toNat := h
      have eqx : (P.x i 0).val = (P.x j 0).val ∧ b = c := by
        cases b <;> cases c <;> simp at pair ⊢ <;> omega
      exact Prod.ext (P.inj (ZMod.val_injective _ eqx.1)) eqx.2
    · rintro ⟨i,b⟩ u U
      obtain ⟨v,hv,e⟩ := one_block_edit (len M) (P.x i) b u U
      obtain ⟨w,hw,f⟩ := P.edit i v (dyadicStepDown L M U)
      refine ⟨w,hw.trans hv,?_⟩
      have step : dyadicDown (g := g) L m (M+1) =
          dyadicDown L m M ∘ dyadicStepDown L M := by
        rw [dyadicDown,dif_neg (by omega : m ≠ M+1)]
      rw [step,Function.comp_apply,Function.comp_apply]
      exact (congrArg (dyadicDown L m M) e).trans f

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.all_placements
