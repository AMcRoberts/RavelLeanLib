/- Ravel Project, various models
The orbit kernel in the fixed original fourfold and its integer-row obstruction. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.MatchedForwardCover
import Foundations.NumberTheory.AbelianSurfaces.Scalar.GeometricEnd
import Foundations.NumberTheory.AbelianSurfaces.Scalar.StableCarrier

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory Matrix Betti
open scoped CategoryTheory.MonObj CategoryTheory.MonoidalCategory BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)

local notation "H" => principalFrame A d.basis
local notation "K" => orbitKernel A d.basis H
local notation "P" => totalObject A

/-- The geometric point of the fixed fourfold, before applying any orbit quotient. -/
def originEvaluate (x : Quad A) : totalSpace A :=
  (orderedPoint A x).left (IsLocalRing.closedPoint Closure)

omit [IsProper A.hom] [GeometricallyIntegral A.hom] in
private theorem orderedPoint_add (x y : Quad A) :
    orderedPoint A (x+y) = orderedPoint A x * orderedPoint A y :=
  congrArg Additive.toMul ((framePoints A).map_add x y)

private theorem orderedPoint_zero : orderedPoint A (0 : Quad A) = 1 :=
  congrArg Additive.toMul ((framePoints A).map_zero)

def originTranslate (x : Quad A) : (P) ⟶ (P) :=
  𝟙 (P) * (toUnit (P) ≫ orderedPoint A x)

omit [IsProper A.hom] [GeometricallyIntegral A.hom] in
private theorem orderedPoint_translate (x y : Quad A) :
    orderedPoint A x ≫ originTranslate A y = orderedPoint A (x+y) := by
  unfold originTranslate
  rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc _ (toUnit (P)),
    comp_toUnit]
  have e : toUnit closedOrigin = 𝟙 closedOrigin := toUnit_unique _ _
  rw [e,Category.id_comp, ← orderedPoint_add]

omit [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem originTranslate_evaluate (x y : Quad A) :
    (originTranslate A y).left (originEvaluate A x) = originEvaluate A (x+y) :=
  congrArg (fun f : closedOrigin ⟶ (P) => f.left (IsLocalRing.closedPoint Closure))
    (orderedPoint_translate A x y)

omit [IsProper A.hom] [GeometricallyIntegral A.hom] in
private theorem originTranslate_add (x y : Quad A) :
    originTranslate A x ≫ originTranslate A y = originTranslate A (x+y) := by
  change originTranslate A x ≫ (𝟙 (P) * (toUnit (P) ≫ orderedPoint A y)) = _
  rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc _ (toUnit (P)), comp_toUnit]
  simp only [originTranslate, orderedPoint_add, MonObj.comp_mul, mul_assoc]

private theorem originTranslate_zero : originTranslate A (0 : Quad A) = 𝟙 (P) := by
  unfold originTranslate
  rw [orderedPoint_zero, MonObj.comp_one, mul_one]

def originTranslationIso (v : Quad A) : (P) ≅ (P) where
  hom := originTranslate A v
  inv := originTranslate A (-v)
  hom_inv_id := by rw [originTranslate_add, add_neg_cancel, originTranslate_zero]
  inv_hom_id := by rw [originTranslate_add, neg_add_cancel, originTranslate_zero]

private theorem orderedPoint_neg (x : Quad A) :
    orderedPoint A (-x) = (orderedPoint A x)⁻¹ :=
  congrArg Additive.toMul ((framePoints A).map_neg x)

def originInverse : (P) ⟶ (P) := (𝟙 (P))⁻¹

theorem originInverse_evaluate (x : Quad A) :
    (originInverse A).left (originEvaluate A x) = originEvaluate A (-x) := by
  exact congrArg (fun f : closedOrigin ⟶ (P) => f.left (IsLocalRing.closedPoint Closure))
    (show orderedPoint A x ≫ originInverse A = orderedPoint A (-x) by
      rw [originInverse, GrpObj.comp_inv, Category.comp_id, orderedPoint_neg])

/-- The Zariski closure in the original fourfold, with its fixed coordinates. -/
def orbitKernelClosure : Set (totalSpace A) :=
  closure (originEvaluate A '' (eventualKernel A d : Set (Quad A)))

theorem originEvaluate_mem_orbitKernelClosure {n : ℕ} {u : Quad A} (hu : u ∈ (K) n) :
    originEvaluate A u ∈ orbitKernelClosure A d :=
  subset_closure ⟨u,⟨n,hu⟩,rfl⟩

/-- The geometric points of the closure are a subgroup. The proof
applies continuity to one translation at a time. -/
def orbitClosureGeometricPoints : AddSubgroup (Quad A) := by
  let S := originEvaluate A '' (eventualKernel A d : Set (Quad A))
  let Z := orbitKernelClosure A d
  have closed : IsClosed Z := isClosed_closure
  have inv : ∀ y ∈ Z, (originInverse A).left y ∈ Z := by
    apply closure_minimal _ (closed.preimage (originInverse A).left.continuous)
    rintro _ ⟨v,hv,rfl⟩
    exact subset_closure ⟨-v,(eventualKernel A d).neg_mem hv,(originInverse_evaluate A v).symm⟩
  have shift (u : Quad A) (hu : u ∈ eventualKernel A d) :
      ∀ y ∈ Z, (originTranslate A u).left y ∈ Z := by
    apply closure_minimal _ (closed.preimage (originTranslate A u).left.continuous)
    rintro _ ⟨v,hv,rfl⟩
    exact subset_closure ⟨v+u,(eventualKernel A d).add_mem hv hu,(originTranslate_evaluate A v u).symm⟩
  refine
    { carrier := {x | originEvaluate A x ∈ Z}
      zero_mem' := originEvaluate_mem_orbitKernelClosure A d ((K) 0).zero_mem
      neg_mem' := fun {x} hx => by
        change originEvaluate A (-x) ∈ Z
        rw [← originInverse_evaluate]
        exact inv _ hx
      add_mem' := ?_ }
  intro u v hu hv
  have moved : ∀ y ∈ Z, (originTranslate A u).left y ∈ Z := by
    apply closure_minimal _ (closed.preimage (originTranslate A u).left.continuous)
    rintro _ ⟨w,hw,rfl⟩
    have e := shift w hw (originEvaluate A u) hu
    rwa [originTranslate_evaluate, add_comm u w, ← originTranslate_evaluate] at e
  change originEvaluate A (u+v) ∈ Z
  rw [add_comm u v, ← originTranslate_evaluate]
  exact moved (originEvaluate A v) hv

theorem orbitKernelClosure_translate (v : Quad A) :
    closure (originEvaluate A '' {x : Quad A | ∃ u ∈ eventualKernel A d, x = u+v}) =
      (originTranslate A v).left '' orbitKernelClosure A d := by
  let f := (originTranslate A v).left
  let S := originEvaluate A '' (eventualKernel A d : Set (Quad A))
  have iso : IsIso f := (Over.forget _).map_isIso (originTranslationIso A v).hom
  have image : originEvaluate A '' {x : Quad A | ∃ u ∈ eventualKernel A d, x = u+v} =
      f '' S := by
    ext z
    constructor
    · rintro ⟨x,⟨u,hu,rfl⟩,rfl⟩
      exact ⟨originEvaluate A u,⟨u,hu,rfl⟩,originTranslate_evaluate A u v⟩
    · rintro ⟨x,⟨u,hu,rfl⟩,rfl⟩
      exact ⟨u+v,⟨u,hu,rfl⟩,(originTranslate_evaluate A u v).symm⟩
  rw [image]
  apply Set.Subset.antisymm
  · apply closure_minimal (Set.image_mono subset_closure)
    exact f.isClosedMap _ isClosed_closure
  · exact image_closure_subset_closure_image f.continuous

/-- Multiplication by the auxiliary prime maps the closed support onto
itself. The density argument uses the actual divisible kernel tower. -/
theorem orbitKernelClosure_prime_image :
    ((𝟙 (P))^p).left '' orbitKernelClosure A d = orbitKernelClosure A d := by
  let f : (P) ⟶ (P) := (𝟙 (P))^p
  let S := originEvaluate A '' (eventualKernel A d : Set (Quad A))
  have hf (x : Quad A) : f.left (originEvaluate A x) = originEvaluate A (p • x) := by
    have ev : orderedPoint A x ≫ f = orderedPoint A (p • x) := by
      change orderedPoint A x ≫ (𝟙 (P))^p = _
      rw [MonObj.comp_pow, Category.comp_id]
      exact congrArg Additive.toMul (map_nsmul (framePoints A).toAddMonoidHom p x).symm
    exact congrArg (fun g : closedOrigin ⟶ (P) => g.left (IsLocalRing.closedPoint Closure)) ev
  have hi : f.left '' S = S := by
    ext z
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨p • x,(eventualKernel A d).nsmul_mem hx p,(hf x).symm⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨y,hy,h⟩ := stable_division A d x hx
      exact ⟨originEvaluate A y,⟨y,hy,rfl⟩,(hf y).trans (congrArg (originEvaluate A) h)⟩
  have cp : IsProper (f.left ≫ totalBase A) := f.w.symm ▸ total_proper A
  have : IsProper f.left := IsProper.of_comp f.left (totalBase A)
  change f.left '' closure S = closure S
  apply Set.Subset.antisymm
  · exact (image_closure_subset_closure_image f.left.continuous).trans (by rw [hi])
  · apply closure_minimal _ (f.left.isClosedMap _ isClosed_closure)
    exact hi.symm.subset.trans (Set.image_mono subset_closure)

/-- A fixed integer row has zero coefficients if it vanishes on the
ordered frames at all depths. This uses separation of all p-power residues. -/
theorem row_zero_on_eventual_kernel (z : Index → ℤ)
    (h : ∀ x ∈ eventualKernel A d, ∑ i, z i • x i = 0) : z = 0 := by
  funext i
  have e : ((z i : ℤ) : ℤ_[p]) = 0 := PadicInt.ext_of_toZModPow.mp (fun n => by
    rw [map_zero]
    exact row_zero A d.basis n z (h _ ⟨n,orbit_base A d.basis H n⟩) i)
  exact Int.cast_injective (α := ℤ_[p]) (e.trans Int.cast_zero.symm)

theorem row_zero_on_orbit_closure (z : Index → ℤ)
    (h : ∀ x ∈ orbitClosureGeometricPoints A d, ∑ i, z i • x i = 0) : z = 0 := by
  apply row_zero_on_eventual_kernel A d z
  rintro x ⟨n,hx⟩
  exact h x (originEvaluate_mem_orbitKernelClosure A d hx)

/-- A fixed integer row cannot factor, on geometric points, through
every growing quotient unless the row vanishes. -/
theorem fixed_row_factoring_tower (z : Index → ℤ)
    (f : ∀ n, orbitQuotient A d.basis H n → Points A)
    (hf : ∀ n x, f n (projectOrbit A d.basis H n x) = ∑ i, z i • x i) : z = 0 := by
  apply row_zero_on_eventual_kernel A d z
  rintro x ⟨n,hx⟩
  have hz : f n 0 = 0 := by
    have e := hf n (0 : Quad A)
    simpa only [map_zero, Pi.zero_apply, smul_zero, Finset.sum_const_zero] using e
  exact (hf n x).symm.trans (((congrArg (f n) ((project_zero A d.basis H n x).mpr hx))).trans hz)

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
