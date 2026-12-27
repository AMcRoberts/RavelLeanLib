import Foundations.NumberTheory.AbelianSurfaces.ATG.NormAssembly
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Scalar.Cusp Matrix NumberField
open Classical
noncomputable section

variable {B I J : Type} [Group B] (K : Subgroup B)

/-- The columns of the double coset K x K are the distinct translates k x K. -/
def column (x : B) (s : Sheets K x) : B ⧸ K :=
  QuotientGroup.mk (s.out.val * x)

theorem column_eq (x : B) (k : K) :
    column K x (QuotientGroup.mk k) = QuotientGroup.mk (k.val * x) := by
  have e := Quotient.out_eq' (QuotientGroup.mk k : Sheets K x)
  rw [QuotientGroup.eq,mem_overlap] at e
  rw [column,QuotientGroup.eq]
  simpa only [Subgroup.coe_mul,Subgroup.coe_inv,_root_.mul_inv_rev,mul_assoc] using e

theorem column_injective (x : B) : Function.Injective (column K x) := by
  intro s t
  induction s using QuotientGroup.induction_on with
  | _ a =>
    induction t using QuotientGroup.induction_on with
    | _ b =>
      rw [column_eq,column_eq,QuotientGroup.eq,QuotientGroup.eq,mem_overlap]
      simp only [Subgroup.coe_mul,Subgroup.coe_inv,_root_.mul_inv_rev,mul_assoc,imp_self]

theorem column_iff (x y : B) :
    (∃ s : Sheets K x, column K x s = QuotientGroup.mk y) ↔
      DoubleCoset.mk K K x = DoubleCoset.mk K K y := by
  rw [DoubleCoset.eq]
  constructor
  · rintro ⟨s,hs⟩
    rw [column,QuotientGroup.eq] at hs
    exact ⟨s.out.val,s.out.property,_,hs,(mul_inv_cancel_left _ _).symm⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    refine ⟨QuotientGroup.mk (⟨a,ha⟩ : K),?_⟩
    rw [column_eq,QuotientGroup.eq,inv_mul_cancel_left]
    exact hb

/-- The residual level element is passed to the next child. -/
def Transport (g : I → B) : Prop :=
  ∀ k : K, ∃ e : Equiv.Perm I, ∀ i, ∃ l : K, k.val * g i = g (e i) * l.val

theorem transport_reps (x : B) (r : I → K)
    (full : Function.Bijective (fun i => (QuotientGroup.mk (r i) : Sheets K x))) :
    Transport K (fun i => (r i).val * x) := by
  let d : I ≃ Sheets K x := Equiv.ofBijective _ full
  intro k
  let e := d.trans ((MulAction.toPerm k).trans d.symm)
  refine ⟨e,fun i => ?_⟩
  have eq : (QuotientGroup.mk (r (e i)) : Sheets K x) = QuotientGroup.mk (k * r i) := by
    change d (d.symm ((MulAction.toPerm k) (d i))) = _
    rw [Equiv.apply_symm_apply]
    rfl
  have eq' := congrArg (column K x) eq
  rw [column_eq,column_eq,QuotientGroup.eq,Subgroup.coe_mul,mul_assoc k.val] at eq'
  exact ⟨⟨_,eq'⟩,(mul_inv_cancel_left _ _).symm⟩

theorem transport_product {g : I → B} {h : J → B}
    (u : Transport K g) (v : Transport K h) :
    Transport K (fun p : I × J => g p.1 * h p.2) := by
  intro k
  obtain ⟨e,he⟩ := u k
  choose l hl using he
  choose f hf using fun i => v (l i)
  let d : Equiv.Perm (I × J) :=
    { toFun := fun p => (e p.1,f p.1 p.2)
      invFun := fun p => (e.symm p.1,(f (e.symm p.1)).symm p.2)
      left_inv := by rintro ⟨i,j⟩; simp
      right_inv := by rintro ⟨i,j⟩; simp }
  refine ⟨d,?_⟩
  rintro ⟨i,j⟩
  obtain ⟨a,ha⟩ := hf i j
  refine ⟨a,?_⟩
  change k.val * (g i * h j) = (g (e i) * h (f i j)) * a.val
  rw [← mul_assoc,hl,mul_assoc,ha,mul_assoc]


variable (g : I → B) (x : B)

abbrev Copies := { i // (QuotientGroup.mk (g i) : B ⧸ K) = QuotientGroup.mk x }
abbrev Layer := { i // DoubleCoset.mk K K x = DoubleCoset.mk K K (g i) }

theorem column_transport (h : Transport K g) (s : Sheets K x) :
    ∃ e : Equiv.Perm I, ∀ i, (QuotientGroup.mk (g (e i)) : B ⧸ K) = column K x s ↔
        (QuotientGroup.mk (g i) : B ⧸ K) = QuotientGroup.mk x := by
  obtain ⟨e,he⟩ := h s.out
  refine ⟨e,fun i => ?_⟩
  obtain ⟨l,hl⟩ := he i
  have eq : (QuotientGroup.mk (g (e i)) : B ⧸ K) = QuotientGroup.mk (s.out.val * g i) := by
    rw [QuotientGroup.eq,hl,inv_mul_cancel_left]
    exact l.property
  rw [eq,column,QuotientGroup.eq,QuotientGroup.eq,_root_.mul_inv_rev,mul_assoc,inv_mul_cancel_left]


/-- Selection is inside the actual history set. Each fixed copy contributes
one history above every column and the copies exhaust the layer disjointly. -/
theorem tile_layer (h : Transport K g) :
    ∃ E : (Sheets K x × Copies K g x) ≃ Layer K g x,
      ∀ s c, (QuotientGroup.mk (g (E (s,c)).val) : B ⧸ K) = column K x s := by
  choose e he using column_transport K g x h
  let f : Sheets K x × Copies K g x → Layer K g x := fun p =>
    ⟨e p.1 p.2.val,(column_iff K _ _).mp ⟨p.1,((he _ _).mpr p.2.property).symm⟩⟩
  have image (s : Sheets K x) (c : Copies K g x) :
      (QuotientGroup.mk (g (f (s,c)).val) : B ⧸ K) = column K x s :=
    (he s c.val).mpr c.property
  have inj : Function.Injective f := by
    rintro ⟨s,c⟩ ⟨t,d⟩ eq
    have same : s = t := by
      apply column_injective K x
      rw [← image s c,eq,image]
    subst t
    have e' : e s c.val = e s d.val := congrArg Subtype.val eq
    rw [show c = d from Subtype.ext ((e s).injective e')]
  have onto : Function.Surjective f := by
    rintro ⟨i,hi⟩
    obtain ⟨s,hs⟩ := (column_iff K _ _).mpr hi
    have atCopy := (he s ((e s).symm i)).mp (by rw [Equiv.apply_symm_apply,hs])
    exact ⟨(s,⟨_,atCopy⟩),Subtype.ext ((e s).apply_symm_apply i)⟩
  exact ⟨Equiv.ofBijective f ⟨inj,onto⟩,image⟩


theorem layer_card [Fintype I] [Fintype (Sheets K x)] (h : Transport K g) :
    Fintype.card (Layer K g x) =
      Fintype.card (Sheets K x) * Fintype.card (Copies K g x) := by
  obtain ⟨E,_⟩ := tile_layer K g x h
  rw [← Fintype.card_congr E,Fintype.card_prod]

/-- Reading a layer after division into copies still gives the full
coefficient. In particular a repeated endpoint is never discarded. -/
theorem layer_sum [Fintype I] [Fintype (Sheets K x)] (h : Transport K g)
    (f : B → ℂ) (right : ∀ b k, k ∈ K → f (b*k) = f b) (b : B) :
    ∑ i : Layer K g x, f (b * g i.val) =
      (Fintype.card (Copies K g x) : ℂ) * sumAt K x f right b := by
  obtain ⟨E,hit⟩ := tile_layer K g x h
  rw [← Equiv.sum_comp E (fun i : Layer K g x => f (b*g i.val)),Fintype.sum_prod_type]
  have eq (s : Sheets K x) (c : Copies K g x) :
      f (b * g (E (s,c)).val) = summand K x f right b s := by
    have e := hit s c
    rw [column,QuotientGroup.eq] at e
    have r := right (b * g (E (s,c)).val) _ e
    rw [mul_assoc,mul_inv_cancel_left] at r
    rw [← r,← mul_assoc]
    exact congrArg (summand K x f right b) (Quotient.out_eq' s)
  simp only [eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,sumAt,Finset.mul_sum]

/-- If the endpoint occurs, one standalone copy gives precisely the
original single Hecke sum for that double coset. -/
theorem standalone [Fintype (Sheets K x)] (h : Transport K g)
    (i : I) (reaches : DoubleCoset.mk K K x = DoubleCoset.mk K K (g i)) :
    ∃ r : Sheets K x ↪ I, (∀ s, (QuotientGroup.mk (g (r s)) : B ⧸ K) = column K x s) ∧
      ∀ (f : B → ℂ) (right : ∀ b k, k ∈ K → f (b*k) = f b) (b : B),
        ∑ s, f (b * g (r s)) = sumAt K x f right b := by
  obtain ⟨E,hit⟩ := tile_layer K g x h
  let c := (E.symm ⟨i,reaches⟩).2
  let r : Sheets K x ↪ I := ⟨fun s => (E (s,c)).val,by
    intro s t eq
    exact congrArg Prod.fst (E.injective (Subtype.ext eq))⟩
  refine ⟨r,fun s => hit s c,?_⟩
  intro f right b
  apply Finset.sum_congr rfl
  intro s _
  have e := hit s c
  rw [column,QuotientGroup.eq] at e
  have read := right (b * g (E (s,c)).val) _ e
  rw [mul_assoc,mul_inv_cancel_left] at read
  refine read.symm.trans ?_
  rw [← mul_assoc]
  exact congrArg (summand K x f right b) (Quotient.out_eq' s)

end
end Foundations.NumberTheory.AbelianSurfaces.ATG

