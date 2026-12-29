import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceAtlas

/-! Simultaneous descent with the restriction maps retained. -/
namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj TensorProduct Classical
noncomputable section

variable {B : Type} [CommRing B] [Algebra ℚ B]

private theorem coefficients (s : Set B) {b : B} (h : b ∈ Algebra.adjoin ℚ s) :
    ∃ t : Finset ℚ, ∀ R : Subalgebra ℤ ℚ, (↑t : Set ℚ) ⊆ R → b ∈ Algebra.adjoin R s := by
  induction h using Algebra.adjoin_induction with
  | mem x hx => exact ⟨∅,fun _ _ => Algebra.subset_adjoin hx⟩
  | algebraMap x =>
    refine ⟨{x},fun R hR => ?_⟩
    exact (Algebra.adjoin R s).algebraMap_mem ⟨x,hR (Finset.mem_singleton_self _)⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    exact ⟨u ∪ v,fun R hR => add_mem
      (hu R (fun _ h => hR (Finset.mem_union_left v h)))
      (hv R (fun _ h => hR (Finset.mem_union_right u h)))⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    exact ⟨u ∪ v,fun R hR => mul_mem
      (hu R (fun _ h => hR (Finset.mem_union_left v h)))
      (hv R (fun _ h => hR (Finset.mem_union_right u h)))⟩

def Spreads (R : Subalgebra ℤ ℚ) (s : Finset B) : Prop :=
  let U := Algebra.adjoin R (s : Set B)
  Algebra.Smooth R U ∧ ∃ e : ℚ ⊗[R] U ≃ₐ[ℚ] B, ∀ x : U, e (1 ⊗ₜ[R] x) = x.val

private theorem generators [Algebra.Smooth ℚ B] :
    ∃ (s : Finset B) (r : Finset ℚ), Algebra.adjoin ℚ (s : Set B) = ⊤ ∧
      ∀ R : Subalgebra ℤ ℚ, (↑r : Set ℚ) ⊆ R →
        Spreads R s := by
  obtain ⟨S,T,ringT,algT,⟨r,hr⟩,smooth,⟨e⟩⟩ :=
    Algebra.Smooth.exists_subalgebra_fg ℤ ℚ B
  obtain ⟨u,hu⟩ := (inferInstance : Algebra.FiniteType S T).out
  let f : T → B := fun x => e.symm (1 ⊗ₜ[S] x)
  refine ⟨u.image f,r,?_,?_⟩
  · rw [Finset.coe_image]
    have gen := Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := ℚ) _ hu
    change Algebra.adjoin ℚ ((e.symm.toAlgHom ∘ fun x : T => (1 : ℚ) ⊗ₜ[S] x) '' ↑u) = ⊤
    rw [Set.image_comp,Algebra.adjoin_image,gen,Algebra.map_top]
    exact top_unique (fun b _ => e.symm.surjective b)
  intro R hR
  have le : S ≤ R := by rw [← hr]; exact Algebra.adjoin_le hR
  let : Algebra S R := (Subalgebra.inclusion le).toRingHom.toAlgebra
  have : IsScalarTower S R ℚ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let c := Algebra.TensorProduct.cancelBaseChange S R ℚ ℚ T
  let j : R ⊗[S] T →ₐ[R] B :=
    ((c.trans e.symm).toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight
  have inj : Function.Injective j :=
    (c.trans e.symm).injective.comp
      (Algebra.TensorProduct.includeRight_injective (show Function.Injective (algebraMap R ℚ)
        from Subtype.val_injective))
  have gen := Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := R) _ hu
  have eq : Algebra.adjoin R (↑(u.image f) : Set B) = j.range := by
    have point : f = j ∘ (fun x : T => (1 : R) ⊗ₜ[S] x) := by
      funext x
      change e.symm (1 ⊗ₜ[S] x) = e.symm (c (1 ⊗ₜ[R] ((1 : R) ⊗ₜ[S] x)))
      rw [Algebra.TensorProduct.cancelBaseChange_tmul,one_smul]
    rw [Finset.coe_image,point,Set.image_comp,Algebra.adjoin_image,gen,Algebra.map_top]
  unfold Spreads
  rw [eq]
  let k := AlgEquiv.ofInjective j inj
  let baseChange : ℚ ⊗[R] j.range ≃ₐ[ℚ] ℚ ⊗[R] (R ⊗[S] T) :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) k.symm
  refine ⟨Algebra.Smooth.of_equiv k,baseChange.trans (c.trans e.symm),?_⟩
  intro x
  obtain ⟨y,rfl⟩ := k.surjective x
  change (c.trans e.symm) (baseChange (1 ⊗ₜ[R] k y)) = j y
  have tensor : baseChange (1 ⊗ₜ[R] k y) = (1 : ℚ) ⊗ₜ[R] y := by
    change (1 : ℚ) ⊗ₜ[R] k.symm (k y) = _
    rw [k.symm_apply_apply]
  rw [tensor]
  rfl

private theorem finite_union {I : Type*} [Fintype I] (s : I → Finset ℚ) :
    ∃ t : Finset ℚ, ∀ i, s i ⊆ t :=
  ⟨Finset.univ.biUnion s,fun i _ h => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩⟩

/-- The arrows are the original maps, restricted to the descended rings.
All relations between their composites therefore persist. -/
theorem descend_diagram {I J : Type*} [Fintype I] [Fintype J] (D : I → Type)
    [∀ i, CommRing (D i)] [∀ i, Algebra ℚ (D i)] [∀ i, Algebra.Smooth ℚ (D i)]
    (src dst : J → I) (f : ∀ j, D (src j) →ₐ[ℚ] D (dst j)) :
    ∃ (d : ℕ) (s : ∀ i, Finset (D i)), 0 < d ∧
      (∀ i, Spreads (awayRing d) (s i)) ∧
      ∀ j, Set.MapsTo (f j) (Algebra.adjoin (awayRing d) (s (src j) : Set (D (src j))))
        (Algebra.adjoin (awayRing d) (s (dst j) : Set (D (dst j)))) := by
  choose s r gen smooth using fun i => generators (B := D i)
  have each (j : J) (a : ↥(s (src j))) :
      ∃ t : Finset ℚ, ∀ R : Subalgebra ℤ ℚ, (↑t : Set ℚ) ⊆ R →
        f j a.val ∈ Algebra.adjoin R (s (dst j) : Set (D (dst j))) := by
    apply coefficients
    rw [gen]
    exact Algebra.mem_top
  choose c hc using each
  obtain ⟨u,hu⟩ := finite_union r
  obtain ⟨v,hv⟩ := finite_union (fun z : Σ j, ↥(s (src j)) => c z.1 z.2)
  obtain ⟨d,pos,mem⟩ := clear (u ∪ v)
  refine ⟨d,s,pos,fun i => smooth i _ (fun a ha => mem a
    (Finset.mem_union_left _ (hu i ha))),?_⟩
  intro j
  let R := awayRing d
  let g := (f j).restrictScalars R
  let T := Algebra.adjoin R (s (dst j) : Set (D (dst j)))
  suffices le : Algebra.adjoin R (s (src j) : Set (D (src j))) ≤ T.comap g from
    fun _ h => le h
  apply Algebra.adjoin_le
  intro x hx
  exact hc j ⟨x,hx⟩ R (fun a ha => mem a
    (Finset.mem_union_right _ (hv ⟨j,⟨x,hx⟩⟩ ha)))

#print axioms descend_diagram
#print axioms generators
end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts
