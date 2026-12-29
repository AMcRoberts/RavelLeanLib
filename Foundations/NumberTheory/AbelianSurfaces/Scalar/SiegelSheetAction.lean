import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelSheetStability

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti.ThetaTest
open Matrix NumberField Places ArithmeticDiagram SpinSheets
open scoped Classical
noncomputable section

private theorem slide_factor {G H : Type} [Group G] [Group H] (g : G × H) (k t y : H) :
    g*(1,k*t)*(1,y) = g*(1,t*y)*(1,(t*y)⁻¹ * k * (t*y)) := by
  apply Prod.ext
  · rfl
  change g.2 * (k*t) * y = g.2 * (t*y) * ((t*y)⁻¹ * k * (t*y))
  rw [mul_assoc g.2, mul_assoc k, mul_assoc g.2 (t*y),← mul_assoc (t*y),mul_inv_cancel_left]

private theorem undo {G H : Type} [Group G] [Group H] (g : G × H) (t y : H) (c : t*y = y*t) :
    g*(1,y)⁻¹*(1,t*y) = g*(1,t) := by
  rw [c,show ((1:G),y*t) = ((1:G),y)*(1,t) from Prod.ext (one_mul _).symm rfl,
    ← mul_assoc,inv_mul_cancel_right]

set_option maxHeartbeats 40000 in
private theorem finite_sum {E : Type} [Field E] [NumberField E]
    {L K : Subgroup (FinitePart E)} (t y : FinitePart E) [Fintype (Sheets L t)]
    (f : sections L) (F : sections K)
    (shift : ∀ g : Global E, adelic L f g = adelic K F (g*(1,y)))
    (carry : ∀ k : L, (t*y)⁻¹ * k.val * (t*y) ∈ K)
    (g : Global E) :
    adelic L (sectionHecke L t f) g =
      (Fintype.card (Sheets L t) : ℂ) * adelic K F (g*(1,t*y)) := by
  let a : Sheets L t → L := fun j => Quotient.out j
  have full : Function.Bijective (fun j => (QuotientGroup.mk (a j) : Sheets L t)) := by
    rw [show (fun j => (QuotientGroup.mk (a j) : Sheets L t)) = id from
      funext fun _ => Quotient.out_eq' _]
    exact Function.bijective_id
  rw [section_translation L t a full,Finset.sum_apply]
  have each (k : L) : adelic L f (g*(1,k.val*t)) = adelic K F (g*(1,t*y)) := by
    rw [shift]
    have eq := slide_factor g k.val t y
    rw [eq]
    exact (adelic_laws K F).2.1 _ _ (carry k)
  calc
    _ = ∑ _j : Sheets L t, adelic K F (g*(1,t*y)) :=
      Finset.sum_congr rfl fun j _ => each (a j)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

variable {p : ℕ} {bad : Finset (Surface.Place ℚ)} (v : Surface.Away ℚ p bad)

abbrev commonLevel (d : ℕ) := translationLevel (moves (tower v d))
def oppositeSheet (hp : 2 < prime v) (d : ℕ) : Sheets principalFour (tower v d) :=
  QuotientGroup.mk (swapAll v hp)

def testSection (hp : 2 < prime v) (d : ℕ) : analyticSections (commonLevel v d) :=
  thetaTranslate (moves (tower v d)) (oppositeSheet v hp d)

theorem test_read (hp : 2 < prime v) (d : ℕ) (g : Global ℚ) :
    adelic (commonLevel v d) (testSection v hp d).val g =
      adelic principalFour thetaBase.val (g*(1,opposite v d)) := by
  let w := swapAll v hp
  let j := oppositeSheet v hp d
  obtain ⟨k,eq⟩ := sheet_factor (tower v d) w
  have shift : adelic (commonLevel v d) (testSection v hp d).val g =
      adelic principalFour thetaBase.val (g*(1,moves (tower v d) j)) :=
    congrFun (thetaTranslate_eval (moves (tower v d)) j) g
  have agree : moves (tower v d) j * k.val = opposite v d * w.val :=
    eq.symm.trans (exchanged v hp d)
  have globalEq : g*(1,moves (tower v d) j)*(1,k.val) = g*(1,opposite v d)*(1,w.val) := by
    rw [mul_assoc g,mul_assoc g]
    exact congrArg (g * ·) (Prod.ext rfl agree)
  have fixed := (adelic_laws principalFour thetaBase.val).2.1
  exact shift.trans ((fixed _ _ k.property).symm.trans
    ((congrArg (adelic principalFour thetaBase.val) globalEq).trans (fixed _ _ w.property)))

theorem hecke_test_read (hp : 2 < prime v) (d : ℕ) (hd : 0 < depth v.val d)
    (m : Bool) [Fintype (Sheets (commonLevel v d) (symbol v m))] (g : Global ℚ) :
    adelic (commonLevel v d)
        (sectionHecke (commonLevel v d) (symbol v m) (testSection v hp d).val) g =
      (Fintype.card (Sheets (commonLevel v d) (symbol v m)) : ℂ) *
        adelic principalFour thetaBase.val (g*(1,symbol v m * opposite v d)) :=
  finite_sum (symbol v m) (opposite v d) _ _ (test_read v hp d)
    (fun k => stable v hp d hd m k.property) g

def sheetProbes (d : ℕ) (m : Bool) (i : Fin 3) : Global ℚ :=
  probes v m i * (1,opposite v d)⁻¹

theorem refined_three_point (hp : 2 < prime v) (d : ℕ) (hd : 0 < depth v.val d)
    {L : Subgroup (FinitePart ℚ)} (le : L ≤ commonLevel v d) (f : sections L)
    (eq : adelic L f = adelic (commonLevel v d) (testSection v hp d).val)
    (m : Bool) [Fintype (Sheets L (symbol v m))] (c : ℂ) :
    ∃ i : Fin 3, adelic L (sectionHecke L (symbol v m) f) (sheetProbes v d m i) ≠
      c * adelic L f (sheetProbes v d m i) := by
  have read (g : Global ℚ) : adelic L f g =
      adelic principalFour thetaBase.val (g*(1,opposite v d)) :=
    (congrFun eq g).trans (test_read v hp d g)
  let n : ℂ := Fintype.card (Sheets L (symbol v m))
  have nz : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  obtain ⟨i,h⟩ := probe_failure v hp m (c/n)
  refine ⟨i,?_⟩
  intro eig
  apply h
  have sum := finite_sum (symbol v m) (opposite v d) f thetaBase.val read
    (fun k => stable v hp d hd m (le k.property)) (sheetProbes v d m i)
  have hit := sum.symm.trans eig
  rw [read,sheetProbes,undo _ _ _ (opp_comm v d m),inv_mul_cancel_right] at hit
  rw [div_mul_eq_mul_div,eq_div_iff nz,mul_comm _ n]
  exact hit

theorem three_point (hp : 2 < prime v) (d : ℕ) (hd : 0 < depth v.val d) (m : Bool)
    [Fintype (Sheets (commonLevel v d) (symbol v m))] (c : ℂ) :
    let f := (testSection v hp d).val
    let L := commonLevel v d
    ∃ i : Fin 3, adelic L (sectionHecke L (symbol v m) f) (sheetProbes v d m i) ≠
      c * adelic L f (sheetProbes v d m i) := by
  exact refined_three_point v hp d hd le_rfl _ rfl m c

theorem no_scalar (hp : 2 < prime v) (d : ℕ) (hd : 0 < depth v.val d)
    (m : Bool) [Fintype (Sheets (commonLevel v d) (symbol v m))] (c : ℂ) :
    sectionHecke (commonLevel v d) (symbol v m) (testSection v hp d).val ≠
      c • (testSection v hp d).val := by
  obtain ⟨i,fail⟩ := three_point v hp d hd m c
  intro eigen
  apply fail
  rw [eigen,map_smul]
  rfl

#print axioms refined_three_point
#print axioms three_point
#print axioms test_read
#print axioms hecke_test_read
#print axioms no_scalar
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti.ThetaTest
