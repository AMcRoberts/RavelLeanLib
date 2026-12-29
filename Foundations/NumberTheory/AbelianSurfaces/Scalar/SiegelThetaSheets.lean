import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelThetaSection

/-! Realize every summand of finitely many actual Hecke operators on one
common compact open refinement, with one fixed underlying theta section. -/
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
open NumberField Places
noncomputable section

def thetaBase : analyticSections principalFour := thetaSection le_rfl

def translationLevel {ι : Type} (a : ι → FinitePart ℚ) : Subgroup (FinitePart ℚ) :=
  principalFour ⊓ ⨅ i, principalFour.comap (MulAut.conj (a i)⁻¹).toMonoidHom

theorem translationLevel_iff {ι : Type} (a : ι → FinitePart ℚ) (k : FinitePart ℚ) :
    k ∈ translationLevel a ↔ k ∈ principalFour ∧ ∀ i, (a i)⁻¹ * k * a i ∈ principalFour := by
  rw [translationLevel,Subgroup.mem_inf,Subgroup.mem_iInf]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  change ((a i)⁻¹ * k * ((a i)⁻¹)⁻¹ ∈ principalFour) ↔ _
  rw [inv_inv]

theorem translationLevel_open {ι : Type} [Finite ι] (a : ι → FinitePart ℚ) :
    IsOpen (translationLevel a : Set (FinitePart ℚ)) := by
  have eq : (translationLevel a : Set (FinitePart ℚ)) =
      (principalFour : Set (FinitePart ℚ)) ∩
      ⋂ i, (fun k => (a i)⁻¹ * k * a i) ⁻¹' (principalFour : Set (FinitePart ℚ)) := by
    ext k
    simp only [Set.mem_inter_iff,Set.mem_iInter,Set.mem_preimage,SetLike.mem_coe,
      translationLevel_iff]
  rw [eq]
  exact four_open.inter (isOpen_iInter_of_finite fun i => four_open.preimage (by fun_prop))

def thetaTranslate {ι : Type} (a : ι → FinitePart ℚ) (i : ι) :
    analyticSections (translationLevel a) := by
  let f := thetaBase.val
  refine ⟨⟨fun x b => f.val x (b*a i),?_,?_,?_⟩,?_⟩
  · intro γ u b
    dsimp only
    rw [mul_assoc (finiteMap ℚ γ)]
    exact f.property.1 γ u (b*a i)
  · intro x b k hk
    have h := f.property.2.1 x (b*a i) _ (((translationLevel_iff a k).mp hk).2 i)
    simpa only [mul_assoc,mul_inv_cancel_left] using h
  · intro x y D m eq weight b
    exact f.property.2.2 x y D m eq weight (b*a i)
  · intro b
    exact thetaBase.property (b*a i)

theorem thetaTranslate_eval {ι : Type} (a : ι → FinitePart ℚ) (i : ι) :
    adelic (translationLevel a) (thetaTranslate a i).val =
      rightRegular (Global ℚ) (1,a i) (adelic principalFour thetaBase.val) := by
  funext g
  change thetaBase.val.val (point g.1) (g.2 * a i) =
    thetaBase.val.val (point (g.1 * 1)) (g.2 * a i)
  rw [mul_one]

theorem thetaTranslate_nonzero {ι : Type} (a : ι → FinitePart ℚ) (i : ι) :
    adelic (translationLevel a) (thetaTranslate a i).val ≠ 0 := by
  intro vanish
  have val := congrFun ((thetaTranslate_eval a i).symm.trans vanish)
    ((1 : Arch ℚ),(a i)⁻¹)
  change adelic principalFour thetaBase.val (1 * 1, (a i)⁻¹ * a i) = 0 at val
  rw [one_mul,inv_mul_cancel,thetaBase,
    thetaSection_one] at val
  exact siegelTheta4_I_ne_zero val

local instance finiteSheets (u : FinitePart ℚ) :
    Fintype (Sheets principalFour u) := @Fintype.ofFinite _ (four_sheets u)

def sheetShift {ι : Type} (t : ι → FinitePart ℚ) (p : Σ i, Sheets principalFour (t i)) :=
  (Quotient.out p.2).val * t p.1

/-- Refine once for the whole family. The original Hecke sum is recovered
as an equality of functions at all adelic arguments. -/
theorem simultaneous_theta_sheets {ι : Type} [Finite ι] (t : ι → FinitePart ℚ) :
    ∃ L : Subgroup (FinitePart ℚ), L ≤ principalFour ∧
      IsOpen (L : Set (FinitePart ℚ)) ∧ IsCompact (L : Set (FinitePart ℚ)) ∧
      ∃ B : (∀ i, Sheets principalFour (t i) → analyticSections L),
        (∀ i j, adelic L (B i j).val ≠ 0 ∧ ∃ J, realizes L (B i j).val J) ∧
        (∀ i j, adelic L (B i j).val =
          rightRegular (Global ℚ) (1,sheetShift t ⟨i,j⟩) (adelic principalFour thetaBase.val)) ∧
        ∀ i, adelic principalFour (sectionHecke principalFour (t i) thetaBase.val) =
          ∑ j, adelic L (B i j).val := by
  let a := sheetShift t
  let L := translationLevel a
  have le : L ≤ principalFour := inf_le_left
  have op := translationLevel_open a
  have compact := open_sub_integralLevel_compact ℚ
    (le.trans (congruenceLevel_le_integral ℚ fourSupport fourDepth)) op
  refine ⟨L,le,op,compact,fun i j => thetaTranslate a ⟨i,j⟩,?_,
    fun i j => thetaTranslate_eval a ⟨i,j⟩,?_⟩
  · intro i j
    have nz := thetaTranslate_nonzero a ⟨i,j⟩
    refine ⟨nz,section_constituent L _ ?_⟩
    intro e
    exact nz (by rw [e,map_zero])
  intro i
  have full : Function.Bijective (fun j : Sheets principalFour (t i) =>
      (QuotientGroup.mk (Quotient.out j) : Sheets principalFour (t i))) := by
    rw [show (fun j : Sheets principalFour (t i) =>
      (QuotientGroup.mk (Quotient.out j) : Sheets principalFour (t i))) = id from
        funext fun _ => Quotient.out_eq' _]
    exact Function.bijective_id
  rw [section_translation principalFour (t i) _ full]
  exact Finset.sum_congr rfl fun j _ => (thetaTranslate_eval a ⟨i,j⟩).symm

#print axioms thetaTranslate_eval
#print axioms thetaTranslate_nonzero
#print axioms simultaneous_theta_sheets

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
