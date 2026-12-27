import Foundations.NumberTheory.AbelianSurfaces.ATG.Layer
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Scalar.Cusp Matrix NumberField
open Classical
noncomputable section

variable {B I : Type} [Group B] (K : Subgroup B)

def stepAt (x : B) (s : Sheets K x) : B := s.out.val * x

theorem step_transport (x : B) : Transport K (stepAt K x) :=
  transport_reps K x (fun s : Sheets K x => s.out)
    (by simp only [Quotient.out_eq']; exact ⟨fun _ _ h => h,fun i => ⟨i,rfl⟩⟩)

theorem step_sum (x : B) [Fintype (Sheets K x)]
    (f : B → ℂ) (right : ∀ b k, k ∈ K → f (b*k) = f b) (b : B) :
    ∑ s, f (b * stepAt K x s) = sumAt K x f right b := by
  apply Finset.sum_congr rfl
  intro s _
  rw [stepAt,← mul_assoc]
  exact congrArg (summand K x f right b) (Quotient.out_eq' s)

/-- The word can mix the three operators, primes and order of cuts. -/
def History : List B → Type
  | [] => Unit
  | x :: w => Sheets K x × History w

def endpoint : (w : List B) → History K w → B
  | [], _ => 1
  | x :: w, h => stepAt K x h.1 * endpoint w h.2

theorem history_transport (w : List B) : Transport K (endpoint K w) := by
  induction w with
  | nil => exact fun k => ⟨Equiv.refl _,fun _ => ⟨k,by simp [endpoint]⟩⟩
  | cons x w ih => exact transport_product K (step_transport K x) ih

theorem history_tiles (w : List B) (x : B) :
    ∃ E : (Sheets K x × Copies K (endpoint K w) x) ≃ Layer K (endpoint K w) x,
      ∀ s c, (QuotientGroup.mk (endpoint K w (E (s,c)).val) : B ⧸ K) = column K x s :=
  tile_layer K _ _ (history_transport K w)


/-- Pass the exact residual element through a cut. -/
def residue (x : B) (k : K) : K :=
  ⟨(stepAt K x (QuotientGroup.mk k))⁻¹ * (k.val*x),
    QuotientGroup.eq.mp (column_eq K x k)⟩

def feed : (w : List B) → K → History K w × K
  | [], k => ((),k)
  | x :: w, k =>
    let z := feed w (residue K x k)
    ((QuotientGroup.mk k,z.1),z.2)

def split : (w u : List B) → History K (w ++ u) → History K w × History K u
  | [], _, i => ((),i)
  | _x :: w, u, i =>
    let z := split w u i.2
    ((i.1,z.1),z.2)

theorem feed_cut (w u : List B) (k : K) :
    split K w u (feed K (w ++ u) k).1 =
      ((feed K w k).1,(feed K u (feed K w k).2).1) ∧
    (feed K (w ++ u) k).2 = (feed K u (feed K w k).2).2 := by
  induction w generalizing k with
  | nil => exact ⟨rfl,rfl⟩
  | cons x w ih =>
    obtain ⟨a,b⟩ := ih (residue K x k)
    exact ⟨congrArg (fun z : History K w × History K u =>
      (((QuotientGroup.mk k : Sheets K x),z.1),z.2)) a,b⟩

theorem feed_product (w : List B) (k : K) :
    k.val * w.prod = endpoint K w (feed K w k).1 * (feed K w k).2.val := by
  induction w generalizing k with
  | nil => simp [endpoint,feed]
  | cons x w ih =>
    have e : k.val*x = stepAt K x (QuotientGroup.mk k) * (residue K x k).val :=
      (mul_inv_cancel_left _ _).symm
    rw [List.prod_cons,← mul_assoc,e,mul_assoc,ih]
    exact (mul_assoc _ _ _).symm

def productRepresentative (w : List B) (s : Sheets K w.prod) : History K w :=
  (feed K w s.out).1

theorem product_column (w : List B) (s : Sheets K w.prod) :
    (QuotientGroup.mk (endpoint K w (productRepresentative K w s)) : B ⧸ K) =
      column K w.prod s := by
  rw [column,feed_product,QuotientGroup.mk_mul_of_mem _ (feed K w s.out).2.property]
  rfl

theorem product_injective (w : List B) : Function.Injective (productRepresentative K w) := by
  intro s t eq
  apply column_injective K w.prod
  rw [← product_column,← product_column,eq]

variable [∀ x : B, Fintype (Sheets K x)]

instance historyFintype : ∀ w : List B, Fintype (History K w)
  | [] => inferInstanceAs (Fintype Unit)
  | x :: w => @instFintypeProd (Sheets K x) (History K w) _ (historyFintype w)

theorem product_copy (w : List B) :
    ∃ r : Sheets K w.prod ↪ History K w,
      (∀ s, (QuotientGroup.mk (endpoint K w (r s)) : B ⧸ K) = column K w.prod s) ∧
      ∀ (f : B → ℂ) (right : ∀ b k, k ∈ K → f (b*k) = f b) (b : B),
        ∑ s, f (b * endpoint K w (r s)) = sumAt K w.prod f right b := by
  refine ⟨⟨_,product_injective K w⟩,product_column K w,?_⟩
  intro f right b
  rw [← step_sum]
  apply Finset.sum_congr rfl
  intro s _
  have eq := QuotientGroup.eq.mp (product_column K w s)
  have r := right (b * endpoint K w (productRepresentative K w s)) _ eq
  rw [mul_assoc,mul_inv_cancel_left] at r
  exact r.symm

abbrev Cell := DoubleCoset.Quotient (K : Set B) K

def touched [Fintype I] (g : I → B) : Finset (Cell K) :=
  Finset.univ.image fun i => DoubleCoset.mk K K (g i)

/-- Full decomposition with the multiplicity of each double coset. -/
theorem sum_tiles [Fintype I] (g : I → B) (h : Transport K g)
    (f : B → ℂ) (right : ∀ b k, k ∈ K → f (b*k) = f b) (b : B) :
    ∑ i, f (b * g i) = ∑ D ∈ touched K g,
      (Fintype.card (Copies K g D.out) : ℂ) * sumAt K D.out f right b := by
  let q (i : I) := DoubleCoset.mk K K (g i)
  have cover : ∀ i ∈ (Finset.univ : Finset I), q i ∈ touched K g :=
    fun i hi => Finset.mem_image.mpr ⟨i,hi,rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to cover (fun i => f (b*g i))]
  apply Finset.sum_congr rfl
  intro D _
  rw [← layer_sum K g D.out h f right b]
  apply Finset.sum_subtype
  intro i
  simp [q,DoubleCoset.out_eq',eq_comm]

omit [∀ x : B, Fintype (Sheets K x)] in
/-- Reading a double coset on the left or right by a level element
leaves its class unchanged. -/
theorem shift_cell (x : B) (l r : K) :
    DoubleCoset.mk K K (l.val * x * r.val) = DoubleCoset.mk K K x :=
  ((DoubleCoset.eq K K _ _).mpr ⟨_,l.property,_,r.property,rfl⟩).symm

omit [∀ x : B, Fintype (Sheets K x)] in
theorem step_cell (x : B) (s : Sheets K x) :
    DoubleCoset.mk K K (stepAt K x s) = DoubleCoset.mk K K x := by
  simpa only [Subgroup.coe_one,mul_one,stepAt] using shift_cell K x s.out 1

theorem step_touched (x : B) :
    touched K (stepAt K x) = {DoubleCoset.mk K K x} := by
  ext D
  simp [touched,step_cell,eq_comm]

theorem copies_one (x y : B) (same : DoubleCoset.mk K K x = DoubleCoset.mk K K y) :
    Fintype.card (Copies K (stepAt K x) y) = 1 := by
  obtain ⟨s,hs⟩ := (column_iff K x y).mpr same
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨s,hs⟩,?_⟩
  intro c
  exact Subtype.ext (column_injective K x (c.property.trans hs.symm))

theorem sum_recenter (x : B) (f : B → ℂ) (right : ∀ b k, k ∈ K → f (b*k) = f b) (b : B) :
    sumAt K x f right b = sumAt K (DoubleCoset.mk K K x).out f right b := by
  rw [← step_sum, sum_tiles K _ (step_transport K x),step_touched,Finset.sum_singleton,
    copies_one K x _ (DoubleCoset.out_eq' K K _).symm,Nat.cast_one,one_mul]
end
end Foundations.NumberTheory.AbelianSurfaces.ATG

