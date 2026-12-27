import Foundations.NumberTheory.AbelianSurfaces.ATG.WordAction
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Scalar.Cusp Matrix NumberField
open Classical
noncomputable section

open IsDedekindDomain HeightOneSpectrum
open scoped NumberField.AdeleRing RestrictedProduct

variable {p : ℕ} {bad : Finset (Surface.Place ℚ)}
    (K : Subgroup FiniteG) [∀ g, Fintype (Sheets K g)]
    (compact : IsCompact (K : Set FiniteG)) (integral : K ≤ integralLevel)
    (c : Label p bad → ℂ) (L : (Stamp p bad →₀ ℂ) →ₗ[ℂ] ℂ)

def weight (w : List (Label p bad)) := scale ℚ (w.map (heckeElement ℚ p bad)).prod
def coefficient (w : List (Label p bad)) := (w.map c).prod / weight w
def jointValue (b : FiniteG) := scale ℚ b * readStamp K L b

omit [∀ g, Fintype (Sheets K g)] in
theorem joint_rational : CentralLaw (jointValue K L) := by
  intro g r sc b
  rw [jointValue,jointValue,readStamp,readStamp,
    stamp_scalar K _ (scalar_finite_central g r sc) (scales_rat g r sc),
    ← mul_assoc,← scale_central g r sc]

include compact in
omit [∀ g, Fintype (Sheets K g)] in
theorem joint_level (b k : FiniteG) (hk : k ∈ K) :
    jointValue K L (b*k) = jointValue K L b := by
  rw [jointValue,map_mul,scale_level K compact _ hk,mul_one,readStamp,stamp_right K _ _ hk]
  rfl

include compact in
omit [∀ g, Fintype (Sheets K g)] in
theorem history_weight (w : List (Label p bad)) (i : Paths K w) :
    scale ℚ (endAt K w i) = weight w := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    change scale ℚ (i.1.out.val * heckeElement ℚ p bad j * endAt K w i.2) = _
    rw [map_mul,map_mul,scale_level K compact _ i.1.out.property,one_mul,ih,
      weight,weight,List.map_cons,List.prod_cons,map_mul]

include compact in
theorem joint_center (central : CentralData K c) :
    FiniteProfile K (fun v => heckeElement ℚ p bad (v,0)) (fun v => c (v,0))
      (jointValue K L) := by
  refine ⟨joint_rational K L,joint_level K compact L,fun v b => ?_⟩
  let t := fun v : Good p bad => heckeElement ℚ p bad (v,0)
  have hit (j : Fin (sheetCount K t v)) :
      jointValue K L (b * move K t v j) = scale ℚ (t v) * jointValue K L b := by
    let k := sheetRep K t v j
    change jointValue K L (b*(k.val*t v)) = _
    rw [← mul_assoc,Subgroup.mem_center_iff.mp (central_commutes p bad v),
      jointValue,map_mul,readStamp,stamp_scalar K _ (central_commutes p bad v) (scales_center v),
      mul_assoc]
    exact congrArg (scale ℚ (t v) * ·) (joint_level K compact L b k.val k.property)
  change (∑ j, jointValue K L (b * move K t v j)) = c (v,0) * jointValue K L b
  simp only [hit,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
  rw [central v]
  rfl

include compact in
theorem joint_read (w : List (Label p bad)) (f : sections K) (z : FrameOrbit ℚ)
    (same : f.val z = jointValue K L)
    (pass : L (mixedRow K w) = coefficient c w) :
    (actWord K w f).val z 1 = (w.map c).prod := by
  rw [act_expansion,same]
  simp only [one_mul,jointValue,history_weight K compact,← Finset.mul_sum,
    ← read_mixed K L w,pass,coefficient]
  exact mul_div_cancel₀ _ (scale_ne _)

def Fits (o : Ordering p bad) : Prop :=
  ∀ s, L (mixedRow K (o.word s)) = coefficient c (o.word s)

theorem fits_one (o : Ordering p bad) (pass : Fits K c L o) :
    jointValue K L 1 = 1 := by
  obtain ⟨s,hs⟩ := order_row o [] (by simp [Ordinary])
  have e := pass s
  rw [List.perm_nil.mp hs,read_mixed] at e
  change (∑ _ : Unit, readStamp K L 1) = 1 / scale ℚ 1 at e
  simpa only [jointValue,map_one,Fintype.sum_unique,div_one,one_mul] using e

theorem fits_distinct (o : Ordering p bad) (pass : Fits K c L o) (w : List (Label p bad))
    (hw : Ordinary w) (nd : DistinctPlaces w) :
    L (mixedRow K w) = coefficient c w := by
  obtain ⟨s,hs⟩ := order_row o w hw
  have e := pass s
  rw [separated_order K nd hs,coefficient,(hs.map c).prod_eq,weight,product_order hs] at e
  exact e

theorem fits_power (o : Ordering p bad) (pass : Fits K c L o)
    (m : ℕ) (i : Label p bad) (ne : i.2 ≠ 0) :
    L (mixedRow K (List.replicate m i)) = coefficient c (List.replicate m i) := by
  have hw : Ordinary (List.replicate m i) := by
    intro j hj
    rw [(List.mem_replicate.mp hj).2]
    exact ne
  obtain ⟨s,hs⟩ := order_row o _ hw
  have eq : o.word s = List.replicate m i := by
    have len : (o.word s).length = m := hs.length_eq.trans (List.length_replicate ..)
    rw [← len]
    exact List.eq_replicate_length.mpr fun _ h => (List.mem_replicate.mp (hs.mem_iff.mp h)).2
  rw [← eq]
  exact pass s

def MarkedLaws (o : Ordering p bad) (z : FrameOrbit ℚ) (f : sections K) : Prop :=
  f.val z 1 = 1 ∧ adelic K f ≠ 0 ∧ (∃ J, realizes K f J) ∧
  (∀ v, sectionHecke K (heckeElement ℚ p bad (v,0)) f = c (v,0) • f) ∧
  (∀ i m, ((sectionHecke K (heckeElement ℚ p bad i) ^ m) f).val z 1 = c i ^ m) ∧
  (∀ w, DistinctPlaces w → (actWord K w f).val z 1 = (w.map c).prod) ∧
  (∀ w : List (Label p bad), (∃ s, noncentral w = o.word s) →
      (actWord K w f).val z 1 = (w.map c).prod)

theorem laws_readings (o : Ordering p bad) (z : FrameOrbit ℚ)
    (f : sections K) (ok : MarkedLaws K c o z f) : value K bad f z 1 = c := by
  funext i
  rw [value,← hecke_unfold,ok.2.2.2.2.1,pow_one,ok.1,div_one]

include compact integral in
theorem marked_laws (central : CentralData K c) (o : Ordering p bad)
    {x y : ℝ} (indep : IndependentPair x y) :
    ∃ f : sections K, MarkedLaws K c o (point (origin x y)) f := by
  obtain ⟨A,pass⟩ := assign_rows K compact integral o (coefficient c)
  obtain ⟨f,eq,cent⟩ := marked_extension K _ _ indep (joint_center K compact c A central)
  let z := point (origin x y)
  have one : f.val z 1 = 1 := (congrFun eq 1).trans (fits_one K c A o pass)
  have live : adelic K f ≠ 0 := by
    intro zero
    have e : f.val z 1 = 0 := congrFun zero (origin x y,1)
    exact one_ne_zero (one.symm.trans e)
  refine ⟨f,one,live,section_constituent K f (fun e => live (by rw [e,map_zero])),cent,?_,?_,?_⟩
  · intro i m
    obtain ⟨v,j⟩ := i
    by_cases e : j = 0
    · subst j
      induction m with
      | zero => rw [pow_zero,pow_zero]; exact one
      | succ m ih =>
        rw [pow_succ,Module.End.mul_apply,cent,map_smul,pow_succ']
        exact congrArg (c (v,0) * ·) ih
    · have h := joint_read K compact c A _ f z eq (fits_power K c A o pass m (v,j) e)
      simpa only [act_power,List.map_replicate,List.prod_replicate] using h
  · intro w nd
    exact restore K c f cent w z (joint_read K compact c A _ f z eq
      (fits_distinct K c A o pass _ (filtered_ordinary w) (filtered_distinct w nd)))
  · rintro w ⟨s,hs⟩
    apply restore K c f cent w z
    rw [hs]
    exact joint_read K compact c A _ f z eq (pass s)
end
end Foundations.NumberTheory.AbelianSurfaces.ATG

