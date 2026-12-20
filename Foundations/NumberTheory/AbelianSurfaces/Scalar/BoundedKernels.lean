/- Ravel Project, various models
Milestone 1 of the isogeny-estimate route: bounded kernels give finitely many targets.

An isogeny out of the source `A⁴` with kernel `G` is a finite flat surjective group
morphism `φ`. It is invariant under translation by `G`, and any two test points with
the same image are identified by every `G`-invariant map. Two such isogenies with the
same kernel have targets that are isomorphic as group schemes (`kernel_iso`). The proof
is descent along each map in turn. A presentation of an orbit quotient transports along
such an isomorphism (`presents_transport`). The subgroups of the finite `p^N`-torsion
form a finite set, so a pigeonhole gives the finiteness hypothesis of
`compare_of_isogeny_finiteness` (`bounded_kernels`). -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IsogenySequence
import Foundations.NumberTheory.AbelianSurfaces.Scalar.DescendedOperations
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticComparison
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CommonReturn
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti MonoidalCategory CartesianMonoidalCategory
open IntermediateField
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] absoluteGalois
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom]
local notation "P" => totalObject A

/-- A map out of the source is invariant under translation by `G` on every test object. -/
def Invariant (G : AddSubgroup (Quad A)) {Z : ClosedVariety} (ψ : P ⟶ Z) : Prop :=
  ∀ g ∈ G, ∀ {T : ClosedVariety} (x : T ⟶ P),
    (sourceCoords A T).symm (sourceCoords A T x + restrictFour A (testBase T) g) ≫ ψ = x ≫ ψ

/-- Two test points are `G`-equivalent when every `G`-invariant map identifies them. -/
def Shifted (G : AddSubgroup (Quad A)) {T : ClosedVariety} (x y : T ⟶ P) : Prop :=
  ∀ (Z : ClosedVariety) (ψ : P ⟶ Z), Invariant A G ψ → x ≫ ψ = y ≫ ψ

/-- An isogeny out of `A⁴` with kernel `G`. -/
structure Isogeny (G : AddSubgroup (Quad A)) {Y : ClosedVariety} [GrpObj Y] (φ : P ⟶ Y) :
    Prop where
  hom : IsMonHom φ
  flat : Flat φ.left
  finite : IsFinite φ.left
  onto : Surjective φ.left
  inv : Invariant A G φ
  fibres : ∀ {T : ClosedVariety} (x y : T ⟶ P), x ≫ φ = y ≫ φ → Shifted A G x y

/-- **Same kernel, same target.** Two isogenies with the same kernel have isomorphic
targets, by a group isomorphism compatible with both maps. -/
theorem kernel_iso (G : AddSubgroup (Quad A)) {Y Z : ClosedVariety} [GrpObj Y] [GrpObj Z]
    {φ : P ⟶ Y} {ψ : P ⟶ Z} (hφ : Isogeny A G φ) (hψ : Isogeny A G ψ) :
    ∃ e : Y ≅ Z, IsMonHom e.hom ∧ φ ≫ e.hom = ψ := by
  haveI := hφ.flat; haveI := hφ.finite; haveI := hφ.onto
  haveI := hψ.flat; haveI := hψ.finite; haveI := hψ.onto
  haveI := hφ.hom; haveI := hψ.hom
  haveI : EffectiveEpi φ.left := inferInstance
  haveI : EffectiveEpi ψ.left := inferInstance
  haveI : Epi φ := Over.epi_of_epi_left _
  haveI : Epi ψ := Over.epi_of_epi_left _
  obtain ⟨b, hb⟩ := descend_over φ ψ (fun x y e => hφ.fibres x y e Z ψ hψ.inv)
  obtain ⟨c, hc⟩ := descend_over ψ φ (fun x y e => hψ.fibres x y e Y φ hφ.inv)
  have bc : b ≫ c = 𝟙 Y :=
    (cancel_epi φ).mp (by rw [← Category.assoc, hb, hc, Category.comp_id])
  have cb : c ≫ b = 𝟙 Z :=
    (cancel_epi ψ).mp (by rw [← Category.assoc, hc, hb, Category.comp_id])
  refine ⟨⟨b, c, bc, cb⟩, ?_, hb⟩
  change IsMonHom b
  apply group_map_test
  obtain ⟨f1, f2, f3⟩ := tensor_cover φ φ hφ.flat hφ.flat hφ.finite hφ.finite hφ.onto hφ.onto
  haveI : EffectiveEpi (φ ⊗ₘ φ).left := inferInstance
  haveI : Epi (φ ⊗ₘ φ) := Over.epi_of_epi_left _
  apply (cancel_epi (φ ⊗ₘ φ)).mp
  calc (φ ⊗ₘ φ) ≫ μ[Y] ≫ b = (μ[P] ≫ φ) ≫ b := by
        rw [IsMonHom.mul_hom φ, Category.assoc]
    _ = μ[P] ≫ ψ := by rw [Category.assoc, hb]
    _ = (ψ ⊗ₘ ψ) ≫ μ[Z] := IsMonHom.mul_hom ψ
    _ = (φ ⊗ₘ φ) ≫ (b ⊗ₘ b) ≫ μ[Z] := by
        rw [← Category.assoc, tensorHom_comp_tensorHom, hb]

/-- A presentation of an orbit quotient transports along a group isomorphism. -/
theorem presents_transport (b : Module.Basis Index ℤ_[p] (Integral A p)) (H : Subgroup Galois)
    (n : ℕ) {Y Z : ClosedVariety} [GrpObj Y] [IsCommMonObj Y] [GrpObj Z] [IsCommMonObj Z]
    (h : presentsOrbit A b H n Y) (e : Y ≅ Z) [IsMonHom e.hom] :
    presentsOrbit A b H n Z := by
  obtain ⟨f, incoming, outgoing⟩ := h
  refine ⟨f.trans (pointTransport e), fun j => ?_, fun i => ?_⟩
  · obtain ⟨u, hu, eu⟩ := incoming j
    refine ⟨u ≫ e.hom.left, by rw [Category.assoc, Over.w, hu], fun x => ?_⟩
    rw [← Category.assoc, eu]
    rfl
  · obtain ⟨v, hv, ev⟩ := outgoing i
    refine ⟨e.inv.left ≫ v, by rw [Category.assoc, hv]; exact Over.w e.inv, fun y => ?_⟩
    rw [← Category.assoc]
    exact ev (Additive.ofMul (y.toMul ≫ e.inv))

/-- The subgroups of the `p^N`-torsion of `A⁴` form a finite type. -/
theorem torsion_subgroups_finite (d : FirstLevel A p) (N : ℕ) :
    Finite {K : AddSubgroup (Quad A) // K ≤ torsionQuad (p := p) A N} := by
  haveI : Finite (torsionQuad (p := p) A N) := (quad_finite A d N).to_subtype
  refine Finite.of_injective
    (fun K : {K : AddSubgroup (Quad A) // K ≤ torsionQuad (p := p) A N} =>
      ({x | x.val ∈ K.val} : Set (torsionQuad (p := p) A N))) ?_
  intro K L e
  replace e : ({x | x.val ∈ K.val} : Set (torsionQuad (p := p) A N)) =
      {x | x.val ∈ L.val} := e
  apply Subtype.ext
  ext x
  constructor
  · intro hx
    have : (⟨x, K.2 hx⟩ : torsionQuad (p := p) A N) ∈
        ({x | x.val ∈ K.val} : Set (torsionQuad (p := p) A N)) := hx
    rw [e] at this
    exact this
  · intro hx
    have : (⟨x, L.2 hx⟩ : torsionQuad (p := p) A N) ∈
        ({x | x.val ∈ L.val} : Set (torsionQuad (p := p) A N)) := hx
    rw [← e] at this
    exact this

/-- **Bounded kernels give the comparison.** Suppose that over every number field each orbit
quotient is presented by the target of an isogeny out of `A⁴` whose kernel lies in the
`p^N`-torsion, for one fixed `N`. Then `allComparisons` holds. The bound `N` is the
output of an isogeny estimate. -/
theorem bounded_kernels (d : FirstLevel A p) (sc : scalarEndomorphisms A) (N : ℕ)
    (isog : ∀ L : IntermediateField ℚ Closure, NumberField L → ∀ n : ℕ,
      ∃ (Y : ClosedVariety) (_ : GrpObj Y) (_ : IsCommMonObj Y) (φ : P ⟶ Y)
        (G : AddSubgroup (Quad A)), G ≤ torsionQuad (p := p) A N ∧ Isogeny A G φ ∧
          presentsOrbit A d.basis L.fixingSubgroup n Y) :
    allComparisons A d.basis := by
  classical
  apply compare_of_isogeny_finiteness A d.basis sc
  intro L nf
  choose Y grp comm φ G le iso pres using isog L nf
  let I := {K : AddSubgroup (Quad A) // K ≤ torsionQuad (p := p) A N}
  haveI : Finite I := torsion_subgroups_finite A d N
  let pick (i : I) : ℕ := if h : ∃ n, G n = i.val then h.choose else 0
  refine ⟨I, inferInstance, fun i => Y (pick i), fun i => grp _, fun i => comm _,
    fun n => ⟨⟨G n, le n⟩, ?_⟩⟩
  have h : ∃ m, G m = G n := ⟨n, rfl⟩
  have hp : pick ⟨G n, le n⟩ = h.choose := dif_pos h
  have same : G h.choose = G n := h.choose_spec
  have iso' : Isogeny A (G n) (φ h.choose) := by
    have := iso h.choose
    rw [same] at this
    exact this
  obtain ⟨e, he, -⟩ := kernel_iso A (G n) (iso n) iso'
  show presentsOrbit A d.basis L.fixingSubgroup n (Y (pick ⟨G n, le n⟩))
  rw [hp]
  exact presents_transport A d.basis _ n (pres n) e

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
