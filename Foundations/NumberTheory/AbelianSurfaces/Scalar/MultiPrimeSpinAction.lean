import Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrimeSign

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime.Support
open Betti NumberField Places ArithmeticDiagram SheetSelection
open scoped Classical
noncomputable section
attribute [local instance] finer

variable {p : ℕ} {bad : Finset (Surface.Place ℚ)} (v : Surface.Away ℚ p bad)

def ChangesClass : Prop :=
  2 < ThetaTest.prime v ∧ ¬ (4 : ℤ) ∣ (Surface.placesNorm ℚ p bad v : ℤ) - 1

variable (t : ℕ → GroupAt) (n : ℕ) {I : Type} (x : I → Paths t n)
    (u : Component)

theorem span_support (word : ∀ i, component (move t n (x i)) = u)
    (f : Lift t n) (hf : f ∈ space (translated t n ∘ x)) (g : Global ℚ)
    (live : adelic (level t n) f.val g ≠ 0) : supported u g := by
  by_contra absent
  apply live
  let eval : Lift t n →ₗ[ℂ] ℂ :=
    (LinearMap.proj g).comp ((adelic (level t n)).comp (analyticSections (level t n)).subtype)
  have sub : space (translated t n ∘ x) ≤ LinearMap.ker eval := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    by_contra ne
    apply absent
    rw [← word i]
    exact translate_support (move t n) (x i) g ne
  exact sub hf

/-- At a place changing the component every summand is zero on the
support of the input. This uses the entire double coset at the actual
refined level. -/
theorem spin_disjoint (flip : ChangesClass v)
    (word : ∀ i, component (move t n (x i)) = u)
    (f : Lift t n) (hf : f ∈ space (translated t n ∘ x)) (g : Global ℚ)
    (live : adelic (level t n) f.val g ≠ 0) :
    adelic (level t n) (sectionHecke (level t n) (ThetaTest.symbol v false) f.val) g = 0 := by
  let L := level t n
  let s := ThetaTest.symbol v false
  have full : Function.Bijective (fun j : Sheets L s =>
      (QuotientGroup.mk (Quotient.out j) : Sheets L s)) := by
    rw [show (fun j : Sheets L s => (QuotientGroup.mk (Quotient.out j) : Sheets L s)) = id from
      funext fun _ => Quotient.out_eq' _]
    exact Function.bijective_id
  have before := span_support t n x u word f hf g live
  rw [section_translation L s _ full,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  let k : L := Quotient.out j
  change adelic L f.val (g*(1,k.val*s)) = 0
  by_contra ne
  have after := span_support t n x u word f hf _ ne
  obtain ⟨q,pos,e⟩ := same_arch before after
  have sub : L ≤ principalFour := inf_le_left
  rw [map_mul,level_one _ (sub k.property),_root_.one_mul (component s)] at e
  exact flip.2 (residue_one v flip.1 q pos e)

theorem scalar_zero (flip : ChangesClass v)
    (word : ∀ i, component (move t n (x i)) = u)
    (f : Lift t n) (hf : f ∈ space (translated t n ∘ x)) (nz : f ≠ 0)
    (c : ℂ) (eig : sectionHecke (level t n) (ThetaTest.symbol v false) f.val = c • f.val) :
    c = 0 := by
  have live : adelic (level t n) f.val ≠ 0 := fun h =>
    nz (Subtype.ext (adelic_injective _ (h.trans (map_zero _).symm)))
  obtain ⟨g,hg⟩ := Function.ne_iff.mp live
  have e := spin_disjoint v t n x u flip word f hf g hg
  rw [eig,map_smul,Pi.smul_apply,smul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_right hg

#print axioms span_support
#print axioms spin_disjoint
#print axioms scalar_zero
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime.Support
