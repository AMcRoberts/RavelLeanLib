import Foundations.NumberTheory.AbelianSurfaces.ATG.Averaging
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Scalar.Cusp Matrix NumberField
open Classical
noncomputable section

variable {B I : Type} [Group B] (K : Subgroup B) [∀ x : B, Fintype (Sheets K x)]

/-- Multiplication of two sheet systems, including every intermediate occurrence. -/
def pairEndpoint (x y : B) (p : Sheets K x × Sheets K y) : B :=
  stepAt K x p.1 * stepAt K y p.2

/-- Integer coefficients before any specialization of the surface data. -/
def multiplicity (x y : B) (D : Cell K) :=
  Fintype.card (Copies K (pairEndpoint K x y) D.out)

def combine (A : Cell K → ℂ) (x y : B) : ℂ :=
  ∑ D ∈ touched K (pairEndpoint K x y), (multiplicity K x y D : ℂ) * A D

theorem combine_eq (x y : B) (f : B → ℂ) (right : ∀ b k, k ∈ K → f (b*k) = f b) :
    combine K (fun D => sumAt K D.out f right 1) x y =
      ∑ s, ∑ j, f (stepAt K x s * stepAt K y j) := by
  have eq := sum_tiles K (pairEndpoint K x y)
    (transport_product K (step_transport K x) (step_transport K y)) f right 1
  rw [Fintype.sum_prod_type] at eq
  simpa only [combine,multiplicity,pairEndpoint,one_mul] using eq.symm

/-- The product class participates with positive integral multiplicity,
even when it cannot be isolated as a single history. -/
theorem product_present (x y : B) :
    DoubleCoset.mk K K (x*y) ∈ touched K (pairEndpoint K x y) ∧
      0 < multiplicity K x y (DoubleCoset.mk K K (x*y)) := by
  let D := DoubleCoset.mk K K (x*y)
  let g := pairEndpoint K x y
  have tr : Transport K g := transport_product K (step_transport K x) (step_transport K y)
  let i := (feed K [x,y] 1).1
  let l := (feed K [x,y] 1).2
  have e := feed_product K [x,y] 1
  let j : Sheets K x × Sheets K y := (i.1,i.2.1)
  have p : x*y = g j * l.val := by
    change (1 : K).val * (x * (y * 1)) =
      (stepAt K x i.1 * (stepAt K y i.2.1 * 1)) * l.val at e
    simp only [Subgroup.coe_one,one_mul,mul_one] at e
    exact e
  have m : DoubleCoset.mk K K (g j) = D := by
    rw [DoubleCoset.eq]
    exact ⟨1,K.one_mem,_,l.property,by rw [one_mul,p]⟩
  refine ⟨Finset.mem_image.mpr ⟨j,Finset.mem_univ _,m⟩,?_⟩
  obtain ⟨E,_⟩ := tile_layer K g D.out tr
  let z : Layer K g D.out := ⟨j,(DoubleCoset.out_eq' K K D).trans m.symm⟩
  exact Fintype.card_pos_iff.mpr ⟨(E.symm z).2⟩

def remainder (A : Cell K → ℂ) (x y : B) :=
  ∑ D ∈ (touched K (pairEndpoint K x y)).erase (DoubleCoset.mk K K (x*y)),
    (multiplicity K x y D : ℂ) * A D

theorem split_product (A : Cell K → ℂ) (x y : B) :
    combine K A x y = (multiplicity K x y (DoubleCoset.mk K K (x*y)) : ℂ) *
      A (DoubleCoset.mk K K (x*y)) + remainder K A x y :=
  (Finset.add_sum_erase _ _ (product_present K x y).1).symm

def fill (A : Cell K → ℂ) (x y : B) (v : ℂ) :=
  (v - remainder K A x y) / (multiplicity K x y (DoubleCoset.mk K K (x*y)) : ℂ)

theorem fill_exact (A : Cell K → ℂ) (x y : B) (v : ℂ) :
    combine K A x y = v ↔ A (DoubleCoset.mk K K (x*y)) = fill K A x y v := by
  have nz : (multiplicity K x y (DoubleCoset.mk K K (x*y)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (product_present K x y).2.ne'
  rw [split_product,fill,eq_div_iff nz,eq_sub_iff_add_eq,mul_comm (A _)]

theorem fill_update (A : Cell K → ℂ) (x y : B) (v a : ℂ) :
    combine K (Function.update A (DoubleCoset.mk K K (x*y)) a) x y = v ↔
      a = fill K A x y v := by
  rw [fill_exact,Function.update_self]
  have rem : remainder K (Function.update A (DoubleCoset.mk K K (x*y)) a) x y =
      remainder K A x y := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [fill,rem,fill]

theorem unique_fill (A : Cell K → ℂ) (x y : B) (v : ℂ) :
    ∃! a : ℂ, combine K (Function.update A (DoubleCoset.mk K K (x*y)) a) x y = v :=
  ⟨_,(fill_update K A x y v _).mpr rfl,fun a => (fill_update K A x y v a).mp⟩

def sheetValue (A : Cell K → ℂ) (x : B) : ℂ :=
  A (DoubleCoset.mk K K x) / Fintype.card (Sheets K x)

theorem value_same (A : Cell K → ℂ) {x y : B} (e : DoubleCoset.mk K K x = DoubleCoset.mk K K y) :
    sheetValue K A x = sheetValue K A y := by
  rw [sheetValue,sheetValue,card_recenter K x,card_recenter K y,e]

theorem value_right (A : Cell K → ℂ) (x k : B) (hk : k ∈ K) :
    sheetValue K A (x*k) = sheetValue K A x :=
  value_same K A (by simpa using shift_cell K x 1 ⟨k,hk⟩)

theorem value_left (A : Cell K → ℂ) (x k : B) (hk : k ∈ K) :
    sheetValue K A (k*x) = sheetValue K A x :=
  value_same K A (by simpa using shift_cell K x ⟨k,hk⟩ 1)

theorem total_recovered (A : Cell K → ℂ) (x : B) :
    sumAt K x (sheetValue K A) (value_right K A) 1 = A (DoubleCoset.mk K K x) := by
  rw [← step_sum]
  have e (s : Sheets K x) :
      sheetValue K A (1 * stepAt K x s) = sheetValue K A x := by
    rw [one_mul]
    exact value_same K A (step_cell K x s)
  simp only [e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [sheetValue,mul_div_cancel₀ _ (sheet_nonzero K x)]

theorem value_one (A : Cell K → ℂ) :
    sheetValue K A 1 = A (DoubleCoset.mk K K 1) := by
  have := central_singleton K (1:B) (Subgroup.one_mem _)
  let _ : Unique (Sheets K (1:B)) :=
    { default := QuotientGroup.mk (1 : K)
      uniq := fun _ => Subsingleton.elim _ _ }
  rw [sheetValue,Fintype.card_unique,Nat.cast_one,div_one]

theorem cell_equation (A : Cell K → ℂ) (x y : B) (c : ℂ) :
    combine K A x y = c * A (DoubleCoset.mk K K x) ↔
      ∑ s, sheetValue K A (x * stepAt K y s) = c * sheetValue K A x := by
  have eq := combine_eq K x y (sheetValue K A) (value_right K A)
  have same (s : Sheets K x) (j : Sheets K y) :
      sheetValue K A (stepAt K x s * stepAt K y j) =
        sheetValue K A (x * stepAt K y j) := by
    rw [stepAt,mul_assoc,value_left K A _ _ s.out.property]
  simp only [total_recovered,DoubleCoset.out_eq',same,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at eq
  rw [eq]
  have cc : c * A (DoubleCoset.mk K K x) =
      (Fintype.card (Sheets K x) : ℂ) * (c * sheetValue K A x) := by
    rw [sheetValue,mul_left_comm _ c,mul_div_cancel₀ _ (sheet_nonzero K x)]
  rw [cc]
  exact ⟨mul_left_cancel₀ (sheet_nonzero K x),congrArg (_ * ·)⟩
end
end Foundations.NumberTheory.AbelianSurfaces.ATG

