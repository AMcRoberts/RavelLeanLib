import Foundations.NumberTheory.AbelianSurfaces.ATG.Cell
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Scalar.Cusp Matrix NumberField
open Classical
noncomputable section

variable {I : Type} (K : Subgroup (FinitePart ℚ)) [∀ x, Fintype (Sheets K x)]
    (t : I → FinitePart ℚ) (c : I → ℂ)

def totals (h : FinitePart ℚ → ℂ) (right : ∀ b k, k ∈ K → h (b*k) = h b)
    (D : Cell K) : ℂ :=
  sumAt K D.out h right 1

theorem read_totals (h : FinitePart ℚ → ℂ) (right : ∀ b k, k ∈ K → h (b*k) = h b) :
    sheetValue K (totals K h right) = average K h right := by
  funext x
  rw [sheetValue,totals,average,← sum_recenter K x]

/-- At every cut the ordinary product is filled from all other layers
with their exact history multiplicities. The same table is used throughout. -/
def TileValues (A : Cell K → ℂ) : Prop :=
  A (DoubleCoset.mk K K 1) = 1 ∧ CentralLaw (sheetValue K A) ∧
    ∀ i x, A (DoubleCoset.mk K K (x * t i)) =
      fill K A x (t i) (c i * A (DoubleCoset.mk K K x))

theorem tile_values_iff (A : Cell K → ℂ) :
    TileValues K t c A ↔
      sheetValue K A 1 = 1 ∧ FiniteProfile K t c (sheetValue K A) := by
  rw [TileValues,value_one,FiniteProfile]
  have change (i : I) (x : FinitePart ℚ) :
      (A (DoubleCoset.mk K K (x*t i)) =
        fill K A x (t i) (c i * A (DoubleCoset.mk K K x))) ↔
      (∑ j, sheetValue K A (x * move K t i j)) = c i * sheetValue K A x := by
    rw [← fill_exact,cell_equation,step_eq_move K t]
  exact ⟨fun h => ⟨h.1,h.2.1,value_right K A,fun i x => (change i x).mp (h.2.2 i x)⟩,
    fun h => ⟨h.1,h.2.1,fun i x => (change i x).mpr (h.2.2.2 i x)⟩⟩

theorem normalize_profile {h : FinitePart ℚ → ℂ} (P : FiniteProfile K t c h)
    (b : FinitePart ℚ) (live : h b ≠ 0) :
    ∃ f : FinitePart ℚ → ℂ, f 1 = 1 ∧ FiniteProfile K t c f := by
  have s := shift_profile K t c P b
  refine ⟨fun u => h (b*u) / h b, by simp only [mul_one,div_self live],?_,?_,?_⟩
  · intro g r eq x
    dsimp only
    exact (congrArg (· / h b) (s.1 g r eq x)).trans (mul_div_assoc _ _ _)
  · intro x k hk
    dsimp only
    exact congrArg (· / h b) (s.2.1 x k hk)
  · intro i x
    rw [← Finset.sum_div,s.2.2 i x,mul_div_assoc]

theorem tiles_iff :
    (∃ A, TileValues K t c A) ↔
      ∃ f : sections K, adelic K f ≠ 0 ∧
        (∀ i, sectionHecke K (t i) f = c i • f) ∧ ∃ J, realizes K f J := by
  rw [← profile_iff]
  constructor
  · rintro ⟨A,ha⟩
    obtain ⟨one,P⟩ := (tile_values_iff K t c A).mp ha
    exact ⟨_,fun z => one_ne_zero (one.symm.trans (congrFun z 1)),P⟩
  · rintro ⟨h,nz,P⟩
    obtain ⟨b,hb⟩ := Function.ne_iff.mp nz
    obtain ⟨f,one,R⟩ := normalize_profile K t c P b hb
    refine ⟨totals K f R.2.1,(tile_values_iff K t c _).mpr ?_⟩
    rw [read_totals,average_one,one]
    exact ⟨rfl,average_profile K t c f R⟩

theorem tile_word (A : Cell K → ℂ) (ha : TileValues K t c A) (w : List I) (b : FinitePart ℚ) :
    (∑ u, sheetValue K A (b * endpoint K (w.map t) u)) =
      (w.map c).prod * sheetValue K A b := by
  have P := ((tile_values_iff K t c A).mp ha).2
  induction w generalizing b with
  | nil =>
    change (∑ _ : Unit, sheetValue K A (b*1)) = 1 * sheetValue K A b
    simp
  | cons i w ih =>
    change (∑ u : Sheets K (t i) × History K (w.map t),
      sheetValue K A (b * (stepAt K (t i) u.1 * endpoint K (w.map t) u.2))) =
        (c i * (w.map c).prod) * sheetValue K A b
    rw [Fintype.sum_prod_type]
    simp only [← mul_assoc,ih,← Finset.mul_sum]
    rw [step_eq_move K t,P.2.2]
    ring

theorem total_word (A : Cell K → ℂ) (ha : TileValues K t c A) (w : List I) :
    ∑ D ∈ touched K (endpoint K (w.map t)),
      (Fintype.card (Copies K (endpoint K (w.map t)) D.out) : ℂ) * A D =
        (w.map c).prod := by
  have e := sum_tiles K _ (history_transport K (w.map t)) (sheetValue K A) (value_right K A) 1
  rw [tile_word K t c A ha w 1,value_one,ha.1,mul_one] at e
  simpa only [total_recovered,DoubleCoset.out_eq'] using e.symm

theorem tile_generator (A : Cell K → ℂ) (ha : TileValues K t c A) (i : I) :
    A (DoubleCoset.mk K K (t i)) = c i := by
  obtain ⟨one,P⟩ := (tile_values_iff K t c A).mp ha
  rw [← total_recovered K A (t i),← step_sum,step_eq_move K t,P.2.2,one,mul_one]
end
end Foundations.NumberTheory.AbelianSurfaces.ATG

