import research.LocalWilsonSurvival

/-! Effective spin action on a consumed row. The refined level fixes
each recorded summand, so its own Hecke multiplicity must be used. -/
namespace Foundations.Logic.Survival.ExactWilson.Local
open Foundations.NumberTheory.AbelianSurfaces.Scalar Betti MultiPrime
open MultiPrime.Support SpinHistory
open Foundations.Substitutions.Evolution LorentzChart HistorySupport
open Foundations.Substitutions.WilsonTick CloverNative CloverNative.Assembly Waiting Horizon
open PisotSpec.AdelicSadic AlgebraicGeometry CategoryTheory
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] MultiPrime.primeFact MultiPrime.finiteCosets MultiPrime.finer
variable {A : Surface.Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {bad : Finset (Surface.Place ℚ)} (D : ℕ → Datum A bad)
    {F : Family 4} (O : Observer F) (s : F.ι) (k : ℕ) (y : Event 3)
open Filter SheetSelection

section Action

theorem identity_sheet {K : Subgroup GroupAt} (u : GroupAt) (f : sections K)
    (g : Global ℚ) :
    let a : Sheets K u := QuotientGroup.mk (1 : K)
    adelic K f (g*(1,(Quotient.out a).val*u)) = adelic K f (g*(1,u)) := by
  intro a
  let k : K := Quotient.out a
  have eq : (QuotientGroup.mk (1 : K) : Sheets K u) = QuotientGroup.mk k :=
    (Quotient.out_eq' a).symm
  rw [QuotientGroup.eq,inv_one,one_mul,mem_overlap] at eq
  have hit := (adelic_laws K f).2.1 (g*(1,u)) _ eq
  rw [mul_assoc,show ((1 : Arch ℚ),u)*(1,u⁻¹*k.val*u) = (1,k.val*u) from
    Prod.ext (one_mul _) (by change u * (u⁻¹*k.val*u) = k.val*u; rw [← mul_assoc u,mul_inv_cancel_left])] at hit
  exact hit

theorem actual_action {L : Subgroup GroupAt} (u : GroupAt) [Fintype (Sheets L u)]
    (f g : sections L) (shift : ∀ a, adelic L g a = adelic L f (a*(1,u))) :
    sectionHecke L u f = (Fintype.card (Sheets L u) : ℂ) • g := by
  have full : Function.Bijective (fun j : Sheets L u =>
      (QuotientGroup.mk (Quotient.out j) : Sheets L u)) := by
    rw [show (fun j : Sheets L u =>
      (QuotientGroup.mk (Quotient.out j) : Sheets L u)) = id from
      funext fun _ => Quotient.out_eq' _]
    exact Function.bijective_id
  apply adelic_injective
  rw [section_translation L u _ full,map_smul]
  funext a
  rw [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have term (j : Sheets L u) :
      adelic L f (a*(1,(Quotient.out j).val*u)) = adelic L g a := by
    have h := (adelic_laws L g).2.1 a _ (Quotient.out j).property
    rw [shift (a*(1,(Quotient.out j).val)),mul_assoc] at h
    simpa only [Prod.mk_mul_mk,one_mul] using h
  calc
    _ = ∑ _j : Sheets L u, adelic L g a := Finset.sum_congr rfl fun j _ => term j
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end Action

variable (ν : History.Law) (i : ℕ) (births : Finset ℕ) (n : ℕ)

def ActivePair (x : Slots ν i births) (j l : ℕ) : Prop :=
  let m := j+1+l
  let L := level (shiftSeq D ν i births n) ((n+m))
  let B := sectionsAt D O s k y ν i births n m
  let T := analyticHecke L (D j).op
  let count : ℂ := Fintype.card (Sheets L (D j).op)
  ∃ a b : IndexAt D O s k y ν i births n m,
    a.val.1 = x ∧ b.val.1 = x ∧
    (∀ g, adelic L (B b).val g = adelic L (B a).val (g*(1,(D j).op))) ∧
    adelic L (B a).val ≠ 0 ∧ adelic L (B b).val ≠ 0 ∧
    (∀ g, adelic L (B a).val g ≠ 0 → adelic L (B b).val g = 0) ∧
    T (B a) = count • B b ∧ T (B a) ≠ 0 ∧
    T (B a) ∈ space B ∧ T (B a) ∉ Submodule.span ℂ {B a}

theorem companion_action (x : Slots ν i births) (j l : ℕ)
    (h : Occupied D O s k y ν i births n x j l) :
    ActivePair D O s k y ν i births n x j l := by
  let t := towerSeq D ν i births
  let j₀ : Fibre D t n j := QuotientGroup.mk (1 : level t n)
  obtain ⟨a,b,ha,hb,na,nb,old,translate,dis,ind⟩ := h j₀
  unfold ActivePair
  intro m L B T count
  have shift (g : Global ℚ) :
      adelic L (B b).val g = adelic L (B a).val (g*(1,(D j).op)) := by
    rw [translate,old,old]
    exact identity_sheet (D j).op (population D ν i births n x).val g
  have act : T (B a) = count • B b :=
    Subtype.ext (actual_action (D j).op (B a).val (B b).val shift)
  have pos : count ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have out : T (B a) ∉ Submodule.span ℂ {B a} := by
    rw [act]
    intro mem
    have also := (Submodule.span ℂ {B a}).smul_mem count⁻¹ mem
    rw [inv_smul_smul₀ pos] at also
    exact ind also
  refine ⟨a,b,ha,hb,shift,na,nb,dis,act,?_,?_,out⟩
  · exact fun e => out (e.symm ▸ Submodule.zero_mem _)
  rw [act]
  exact (space B).smul_mem _ (Submodule.subset_span (Set.mem_range_self b))

#print axioms companion_action
end
end Foundations.Logic.Survival.ExactWilson.Local
