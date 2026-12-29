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

/-- The right sheet modulo the central character. Its scale is carried separately. -/
abbrev Address (H : Subgroup FiniteG) := FiniteG ⧸ (H ⊔ Subgroup.center FiniteG)
def addressOf (b : FiniteG) : Address K := QuotientGroup.mk b

variable (r : Address K → ℂ)

omit [∀ g, Fintype (Sheets K g)] in
theorem address_level (b k : FiniteG) (hk : k ∈ K) :
    addressOf K (b*k) = addressOf K b := by
  symm
  apply QuotientGroup.eq.mpr
  rw [inv_mul_cancel_left]
  exact (le_sup_left : K ≤ K ⊔ Subgroup.center FiniteG) hk

omit [∀ g, Fintype (Sheets K g)] in
theorem address_center (g : FiniteG) (hg : g ∈ Subgroup.center FiniteG) (b : FiniteG) :
    addressOf K (g*b) = addressOf K b := by
  rw [← Subgroup.mem_center_iff.mp hg]
  symm
  apply QuotientGroup.eq.mpr
  rw [inv_mul_cancel_left]
  exact (le_sup_right : Subgroup.center FiniteG ≤ K ⊔ Subgroup.center FiniteG) hg

def sampleSheet (b : FiniteG) := scale ℚ b * r (addressOf K b)

include compact in
omit [∀ g, Fintype (Sheets K g)] in
theorem sample_fixed (b k : FiniteG) (hk : k ∈ K) :
    sampleSheet K r (b*k) = sampleSheet K r b := by
  rw [sampleSheet,map_mul,scale_level K compact _ hk,mul_one,address_level K b k hk]
  rfl

/-- Keep every difference between sheets. Only the mean of the supplied
readings is replaced by the prescribed arithmetic mean. -/
def sheetValueAt (hc : IsCompact (K : Set FiniteG)) (b : FiniteG) :=
  jointValue K L b + (sampleSheet K r b - average K (sampleSheet K r) (sample_fixed K hc r) b)

include compact in
theorem sheet_fixed (b k : FiniteG) (hk : k ∈ K) :
    sheetValueAt K L r compact (b*k) = sheetValueAt K L r compact b := by
  rw [sheetValueAt,joint_level K compact L _ _ hk,average_right K _ _ _ _ hk,
    sample_fixed K compact r _ _ hk]
  rfl

include compact in
theorem sheet_central (g : FiniteG) (hg : g ∈ Subgroup.center FiniteG)
    (sc : ∀ w, Scales w g) (b : FiniteG) :
    sheetValueAt K L r compact (g*b) = scale ℚ g * sheetValueAt K L r compact b := by
  have law (x) : sampleSheet K r (g*x) = scale ℚ g * sampleSheet K r x := by
    rw [sampleSheet,map_mul,address_center K g hg,mul_assoc]
    rfl
  have av := average_scalar K (sampleSheet K r) (sample_fixed K compact r) g hg
    (scale ℚ g)⁻¹ (fun a => by rw [law,inv_mul_cancel_left₀ (scale_ne _)]) b
  replace av := congrArg (scale ℚ g * ·) av
  rw [mul_inv_cancel_left₀ (scale_ne _)] at av
  rw [sheetValueAt,sheetValueAt,law,← av,jointValue,map_mul,readStamp,stamp_scalar K g hg sc,
    mul_assoc,mul_add,mul_sub]
  rfl

include compact in
theorem sheet_totals {I : Type} [Fintype I] (g : I → FiniteG) (tr : Transport K g) :
    ∑ i, sheetValueAt K L r compact (g i) = ∑ i, jointValue K L (g i) := by
  simp only [sheetValueAt,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    average_preserves K _ _ g tr,sub_self,add_zero]

include compact in
theorem sheet_mean (b : FiniteG) :
    average K (sheetValueAt K L r compact) (sheet_fixed K compact L r) b = jointValue K L b := by
  apply mul_left_cancel₀ (sheet_nonzero K b)
  rw [← sheet_average,sheet_totals K compact L r _ (step_transport K b),
    sheet_average K _ (joint_level K compact L),average_bi]
  intro a k hk
  have eq := stamp_fixed (p := p) (bad := bad) K ⟨k,hk⟩ 1 a
  rw [Subgroup.coe_one,mul_one] at eq
  change stamp K p bad (k*a) = stamp K p bad a at eq
  rw [jointValue,map_mul,scale_level K compact _ hk,one_mul,readStamp,eq]
  rfl

include compact in
theorem sheet_contrast (b : FiniteG) (k : K) :
    sheetValueAt K L r compact (k.val*b) - sheetValueAt K L r compact b =
      scale ℚ b * (r (addressOf K (k.val*b)) - r (addressOf K b)) := by
  have eq := stamp_fixed (p := p) (bad := bad) K k 1 b
  rw [Subgroup.coe_one,mul_one] at eq
  rw [sheetValueAt,sheetValueAt,average_left K _ _ b _ k.property]
  simp only [jointValue,sampleSheet,readStamp,map_mul,scale_level K compact _ k.property,
    one_mul,eq,mul_sub]
  abel

include compact in
theorem sheet_profile (central : CentralData K c) :
    FiniteProfile K (fun v => heckeElement ℚ p bad (v,0)) (fun v => c (v,0))
      (sheetValueAt K L r compact) := by
  refine ⟨?_,sheet_fixed K compact L r,?_⟩
  · intro g a eq b
    rw [sheet_central K compact L r _ (scalar_finite_central g a eq) (scales_rat g a eq),
      ← mul_assoc]
    have s := scale_central g a eq 1
    rw [mul_one,map_one] at s
    rw [← s,one_mul]
  intro v b
  let t := fun v : Good p bad => heckeElement ℚ p bad (v,0)
  have hit (j : Fin (sheetCount K t v)) :
      sheetValueAt K L r compact (b * move K t v j) =
        scale ℚ (t v) * sheetValueAt K L r compact b := by
    let k := sheetRep K t v j
    change sheetValueAt K L r compact (b*(k.val*t v)) = _
    rw [← mul_assoc,Subgroup.mem_center_iff.mp (central_commutes p bad v),
      sheet_central K compact L r _ (central_commutes p bad v) (scales_center v),
      sheet_fixed K compact L r b _ k.property]
  change (∑ j, sheetValueAt K L r compact (b * move K t v j)) = c (v,0) * _
  simp only [hit,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
  rw [central v]
  rfl

include compact in
theorem section_of_table (r : Address K → ℂ) (central : CentralData K c) (o : Ordering p bad)
    {x y : ℝ} (indep : IndependentPair x y) (pass : Fits K c L o) :
    ∃ (f : sections K),
      f.val = extend x y (sheetValueAt K L r compact) ∧
      f.val (point (origin x y)) = sheetValueAt K L r compact ∧
      MarkedLaws K c o (point (origin x y)) f := by
  have profile := sheet_profile K compact c L r central
  let f := extendSection K indep profile.1 profile.2.1
  have eq : f.val (point (origin x y)) = sheetValueAt K L r compact :=
    funext (at_origin indep profile.1)
  have cent := extend_hecke K _ _ indep profile
  let z := point (origin x y)
  have read (w : List (Label p bad)) (passRow : L (mixedRow K w) = coefficient c w) :
      (actWord K w f).val z 1 = (w.map c).prod := by
    rw [act_expansion,eq]
    simp only [one_mul]
    rw [sheet_totals K compact L r _ (history_transport K (w.map (heckeElement ℚ p bad)))]
    simp only [jointValue,history_weight K compact,← Finset.mul_sum,
      ← read_mixed K L w,passRow,coefficient]
    exact mul_div_cancel₀ _ (scale_ne _)
  have one : f.val z 1 = 1 := by
    rw [eq,sheetValueAt,average_one,sub_self,add_zero,fits_one K c L o pass]
  have live : adelic K f ≠ 0 := by
    intro zero
    have e : f.val z 1 = 0 := congrFun zero (origin x y,1)
    exact one_ne_zero (one.symm.trans e)
  refine ⟨f,rfl,eq,one,live,section_constituent K f (fun e => live (by rw [e,map_zero])),cent,?_,?_,?_⟩
  · intro i m
    obtain ⟨v,j⟩ := i
    by_cases e : j = 0
    · subst j
      induction m with
      | zero => rw [pow_zero,pow_zero]; exact one
      | succ m ih =>
        rw [pow_succ,Module.End.mul_apply,cent,map_smul,pow_succ']
        exact congrArg (c (v,0) * ·) ih
    · have h := read _ (fits_power K c L o pass m (v,j) e)
      simpa only [act_power,List.map_replicate,List.prod_replicate] using h
  · intro w nd
    exact restore K c f cent w z (read _
      (fits_distinct K c L o pass _ (filtered_ordinary w) (filtered_distinct w nd)))
  · rintro w ⟨s,hs⟩
    apply restore K c f cent w z
    rw [hs]
    exact read _ (pass s)

include compact in
theorem mean_section_of_table (central : CentralData K c) (o : Ordering p bad)
    {x y : ℝ} (indep : IndependentPair x y) (pass : Fits K c L o) :
    ∃ (f : sections K),
      f.val = extend x y (jointValue K L) ∧
      f.val (point (origin x y)) = jointValue K L ∧
      MarkedLaws K c o (point (origin x y)) f := by
  have eq : sheetValueAt K L 0 compact = jointValue K L := by
    funext b
    rw [sheetValueAt,average_bi]
    · simp only [sub_self,add_zero]
    intro x k hk
    simp [sampleSheet]
  simpa only [eq] using section_of_table K compact c L 0 central o indep pass

include compact integral in
/-- The mixed readings and the global section share one finite profile.
Retain that profile in the output to track translations at every frame. -/
theorem marked_table (central : CentralData K c) (o : Ordering p bad)
    {x y : ℝ} (indep : IndependentPair x y) :
    ∃ (f : sections K) (A : (Stamp p bad →₀ ℂ) →ₗ[ℂ] ℂ),
      Fits K c A o ∧ f.val = extend x y (jointValue K A) ∧
      f.val (point (origin x y)) = jointValue K A ∧
      MarkedLaws K c o (point (origin x y)) f := by
  obtain ⟨A,pass⟩ := assign_rows K compact integral o (coefficient c)
  obtain ⟨f,ext,mark,laws⟩ := mean_section_of_table K compact c A central o indep pass
  exact ⟨f,A,pass,ext,mark,laws⟩

include compact integral in
theorem marked_laws (central : CentralData K c) (o : Ordering p bad)
    {x y : ℝ} (indep : IndependentPair x y) :
    ∃ f : sections K, MarkedLaws K c o (point (origin x y)) f := by
  obtain ⟨f,_,_,_,_,laws⟩ := marked_table K compact integral c central o indep
  exact ⟨f,laws⟩

#print axioms sheet_contrast
#print axioms sheet_mean
#print axioms section_of_table
#print axioms marked_table
#print axioms marked_laws
end
end Foundations.NumberTheory.AbelianSurfaces.ATG

