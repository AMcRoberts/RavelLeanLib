import Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrimeEigen

/-! Finite carriers of jointly realized integral eigenvalues. The same
nonzero section must realize every coordinate at a stage. Restriction
keeps the full eigenvalues and reduces only the arithmetic tests. -/
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime.Carrier
open Betti SheetSelection CategoryTheory AlgebraicGeometry
open Foundations.Logic.Survival (Thread)
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] primeFact finiteCosets finer

private theorem finite_values {J V : Type} [Finite J] [AddCommGroup V] [Module ℂ V]
    (B : J → V) (T : Module.End ℂ V) :
    Set.Finite {z : ℂ | ∃ f ∈ space B, f ≠ 0 ∧ T f = z • f} := by
  let U := space B
  let _ : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ (Set.finite_range B)
  let P := U.subtype.leftInverse
  let H : Module.End ℂ U := P.comp (T.comp U.subtype)
  apply H.finite_hasEigenvalue.subset
  rintro z ⟨f,hf,nz,h⟩
  let x : U := ⟨f,hf⟩
  have val : H x = z • x := by
    change P (T f) = _
    rw [h,map_smul]
    exact congrArg (z • ·) (LinearMap.leftInverse_apply_of_inj U.ker_subtype x)
  exact Module.End.hasEigenvalue_of_hasEigenvector (x := x)
    ⟨Module.End.mem_eigenspace_iff.mpr val,fun e => nz (congrArg Subtype.val e)⟩

variable {A : Surface.Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {bad : Finset (Surface.Place ℚ)} (t : ℕ → GroupAt) (n : ℕ)
    {I : Type} [Fintype I] (B : I → Lift t n)

abbrev Span := space B
abbrev ScalarAt (a : Datum A bad) := ℤ_[a.p.val]
def eigen (a : Datum A bad) (f : Lift t n) (z : ScalarAt a) : Prop :=
  analyticHecke (level t n) a.op f = Surface.complexRead a.p.val z • f

def Label (a : Datum A bad) :=
  {z : ScalarAt a // ∃ f ∈ Span t n B, f ≠ 0 ∧ eigen t n a f z}

instance labels (a : Datum A bad) : Finite (Label t n B a) := by
  have inj : Function.Injective (Surface.complexRead a.p.val) :=
    (Surface.coefficientEmbedding a.p.val).injective.comp
      (IsFractionRing.injective ℤ_[a.p.val] ℚ_[a.p.val])
  let S := {z : ℂ | ∃ f ∈ Span t n B, f ≠ 0 ∧ analyticHecke (level t n) a.op f = z • f}
  let _ : Finite S := (finite_values B (analyticHecke (level t n) a.op)).to_subtype
  let incl : Label t n B a → S := fun z => ⟨Surface.complexRead a.p.val z.val,z.property⟩
  exact Finite.of_injective incl fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))

variable (D : ℕ → Datum A bad)

abbrev Values (m : ℕ) := ∀ i : Fin m, Label t n B (D i.val)

def Level (m : ℕ) := {z : Values t n B D m //
  (∃ f ∈ Span t n B, f ≠ 0 ∧ ∀ i : Fin m, eigen t n (D i.val) f (z i).val) ∧
  ∀ i : Fin m, PadicInt.toZModPow m (z i).val = PadicInt.toZModPow m (D i.val).value}

instance finite (m : ℕ) : Finite (Level t n B D m) := by
  unfold Level Values
  infer_instance

def down (m : ℕ) (z : Level t n B D (m+1)) : Level t n B D m := by
  refine ⟨fun i => z.val i.castSucc,?_,?_⟩
  · obtain ⟨f,hf,nz,h⟩ := z.property.1
    exact ⟨f,hf,nz,fun i => h i.castSucc⟩
  intro i
  have h := z.property.2 i.castSucc
  rw [← PadicInt.cast_toZModPow m (m+1) (Nat.le_succ m) (z.val i.castSucc).val,
    h,PadicInt.cast_toZModPow m (m+1) (Nat.le_succ m)]
  rfl

omit [Fintype I] in
theorem finite_readings (m : ℕ) (z : Level t n B D m) :
    ∃ f ∈ Span t n B, f ≠ 0 ∧ ∀ i : Fin m,
      eigen t n (D i.val) f (z.val i).val ∧
      ∃ r : (D i.val).Reading m, r.val = PadicInt.toZModPow m (z.val i).val := by
  obtain ⟨f,hf,nz,h⟩ := z.property.1
  exact ⟨f,hf,nz,fun i => ⟨h i,(D i.val).canonical m,(z.property.2 i).symm⟩⟩

omit [Fintype I] in
theorem constant (b : Thread (down t n B D)) (m : ℕ) (i : Fin m) (j : ℕ) :
    ((b.val (m+j)).val ⟨i.val, i.isLt.trans_le (Nat.le_add_right m j)⟩).val =
      ((b.val m).val i).val := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let k : Fin (m+j) := ⟨i.val,i.isLt.trans_le (Nat.le_add_right m j)⟩
    have h := congrArg (fun z : Level t n B D (m+j) => (z.val k).val) (b.property (m+j))
    exact h.trans ih

omit [Fintype I] in
theorem exact_value (b : Thread (down t n B D)) (m : ℕ) (i : Fin m) :
    ((b.val m).val i).val = (D i.val).value := by
  apply PadicInt.ext_of_toZModPow.mp
  intro j
  have le := Nat.le_add_left j m
  have h := (b.val (m+j)).property.2 ⟨i.val,i.isLt.trans_le (Nat.le_add_right m j)⟩
  rw [constant] at h
  rw [← PadicInt.cast_toZModPow j (m+j) le ((b.val m).val i).val,h,
    PadicInt.cast_toZModPow j (m+j) le]

instance unique : Subsingleton (Thread (down t n B D)) := by
  constructor
  intro a b
  apply Subtype.ext
  funext m
  apply Subtype.ext
  funext i
  exact Subtype.ext ((exact_value t n B D a m i).trans (exact_value t n B D b m i).symm)

#print axioms labels
#print axioms finite
#print axioms down
#print axioms finite_readings
#print axioms constant
#print axioms exact_value
#print axioms unique
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime.Carrier
