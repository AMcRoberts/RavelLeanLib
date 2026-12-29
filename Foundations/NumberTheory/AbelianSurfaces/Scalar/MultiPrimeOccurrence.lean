import Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrimeSurvival

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime.Carrier
open Betti SheetSelection CategoryTheory AlgebraicGeometry
open Foundations.Logic.Survival (Thread finite_compatibilist_survival)
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] primeFact finiteCosets finer

variable {A : Surface.Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {bad : Finset (Surface.Place ℚ)} (t : ℕ → GroupAt) (n : ℕ)
    {I : Type} [Fintype I] (B : I → Lift t n) (D : ℕ → Datum A bad)

def pack (f : Lift t n) (hf : f ∈ Span t n B) (nz : f ≠ 0) (hit : joint D t n f) (m : ℕ) :
    Level t n B D m :=
  ⟨fun i => ⟨(D i.val).value,f,hf,nz,Subtype.ext (hit i.val)⟩,
    ⟨f,hf,nz,fun i => Subtype.ext (hit i.val)⟩,fun _ => rfl⟩

theorem identify (a : Datum A bad) (f : Lift t n) (nz : f ≠ 0) {z w : ScalarAt a}
    (hz : eigen t n a f z) (hw : eigen t n a f w) : z = w := by
  unfold eigen at hz hw
  have eq : (Surface.complexRead a.p.val z - Surface.complexRead a.p.val w) • f = 0 :=
    (_root_.sub_smul (Surface.complexRead a.p.val z) (Surface.complexRead a.p.val w) f).trans (sub_eq_zero.mpr (hz.symm.trans hw))
  have same := sub_eq_zero.mp ((smul_eq_zero.mp eq).resolve_right nz)
  exact IsFractionRing.injective ℤ_[a.p.val] ℚ_[a.p.val]
    ((Surface.coefficientEmbedding a.p.val).injective same)

def Realized : Prop :=
  ∃ f ∈ Span t n B, adelic (level t n) f.val ≠ 0 ∧
    (∃ J, realizes (level t n) f.val J) ∧ joint D t n f

/-- Only labels of actual nonzero joint eigenvectors are carried. The
whole thread is realized by a single section from the original span. -/
theorem survival :
    (∃! b : Thread (down t n B D), ∃ f ∈ Span t n B, adelic (level t n) f.val ≠ 0 ∧
      (∃ J, realizes (level t n) f.val J) ∧ joint D t n f ∧
      ∀ m (i : Fin m), eigen t n (D i.val) f (((b.val m).val i).val)) ∨
    ∃ m, IsEmpty (Level t n B D m) := by
  by_cases all : ∀ m, Nonempty (Level t n B D m)
  · let _ : ∀ m, Nonempty (Level t n B D m) := all
    obtain ⟨⟨b,hb⟩,_,_,_,_⟩ := finite_compatibilist_survival.{0,0} (down t n B D)
    let a : Thread (down t n B D) := ⟨b,hb⟩
    obtain ⟨N,hN⟩ := kernel_cut t n B D
    obtain ⟨f,hf,nz,eq⟩ := (a.val N).property.1
    have full : joint D t n f := by
      apply (hN f hf).mp
      intro i
      rw [← exact_value t n B D a N i]
      exact eq i
    have live : f.val ≠ 0 := fun h => nz (Subtype.ext h)
    left
    refine ⟨a,⟨f,hf,fun h => live (adelic_injective _ (h.trans (map_zero _).symm)),
      section_constituent _ _ live,full,?_⟩,fun _ _ => Subsingleton.elim _ _⟩
    intro m i
    rw [exact_value]
    exact Subtype.ext (full i.val)
  obtain ⟨m,hm⟩ := not_forall.mp all
  exact Or.inr ⟨m,⟨fun z => hm ⟨z⟩⟩⟩

theorem stabilization :
    ∃ N, ∀ m ≥ N, (Nonempty (Level t n B D m) ↔ Realized t n B D) ∧
      ∀ z : Level t n B D m, ∃! b : Thread (down t n B D), b.val m = z := by
  obtain ⟨N,hN⟩ := decisive_cut t n B D
  refine ⟨N,?_⟩
  intro m hm
  have live (z : Level t n B D m) : ∃ f ∈ Span t n B, f ≠ 0 ∧ joint D t n f ∧
      ∀ i : Fin m, eigen t n (D i.val) f (z.val i).val := by
    obtain ⟨f,hf,nz,eq⟩ := z.property.1
    exact ⟨f,hf,nz,hN m hm z f hf eq,eq⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨z⟩
    obtain ⟨f,hf,nz,full,_⟩ := live z
    have ne : f.val ≠ 0 := fun h => nz (Subtype.ext h)
    exact ⟨f,hf,fun h => ne (adelic_injective _ (h.trans (map_zero _).symm)),
      section_constituent _ _ ne,full⟩
  · rintro ⟨f,hf,nz,_,full⟩
    have ne : f ≠ 0 := by
      intro h
      apply nz
      rw [h,Submodule.coe_zero,map_zero]
    exact ⟨pack t n B D f hf ne full m⟩
  intro z
  obtain ⟨f,hf,nz,full,eq⟩ := live z
  let _ : ∀ k, Nonempty (Level t n B D k) := fun k => ⟨pack t n B D f hf nz full k⟩
  obtain ⟨⟨b,hb⟩,_,_,_,_⟩ := finite_compatibilist_survival.{0,0} (down t n B D)
  let a : Thread (down t n B D) := ⟨b,hb⟩
  refine ⟨a,?_,fun _ _ => Subsingleton.elim _ _⟩
  apply Subtype.ext
  funext i
  exact Subtype.ext ((exact_value t n B D a m i).trans
    (identify t n (D i.val) f nz (Subtype.ext (full i.val)) (eq i)))

#print axioms pack
#print axioms identify
#print axioms survival
#print axioms stabilization
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime.Carrier
