/- Ravel Project, various models
Pass from quotient targets over the algebraic closure to the scalar
calculation. Only the arrows on individual factors are needed. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ReturnSpan
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti Matrix TraceComparison
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
abbrev ClosedBase := Spec (CommRingCat.of Closure)
abbrev ClosedVariety := Over ClosedBase
abbrev closedOrigin : ClosedVariety := Over.mk (𝟙 ClosedBase)
abbrev closedPointsOf (Y : ClosedVariety) := Additive (closedOrigin ⟶ Y)

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (b : Module.Basis Index ℤ_[p] (Integral A p))
  (H : Subgroup Galois)

/-- A point quotient realized by maps of schemes: the forward map
on each factor and the coordinates of the canonical reverse map. -/
def presentsOrbit (n : ℕ) (Y : ClosedVariety) [GrpObj Y] [IsCommMonObj Y] : Prop :=
  ∃ e : orbitQuotient A b H n ≃+ closedPointsOf Y,
    (∀ j : Index, ∃ u : baseExt A ⟶ Y.left, u ≫ Y.hom = projection A ∧
      ∀ x : Points A, liftPoint A x ≫ u =
        (e (projectOrbit A b H n (Pi.single j x))).toMul.left) ∧
    (∀ i : Index, ∃ v : Y.left ⟶ baseExt A, v ≫ projection A = Y.hom ∧
      ∀ y : closedPointsOf Y, y.toMul.left ≫ v =
        liftPoint A (reverseOrbit A b H n (e.symm y) i))

theorem same_target {n m : ℕ} (Y : ClosedVariety) [GrpObj Y] [IsCommMonObj Y]
    (hn : presentsOrbit A b H n Y) (hm : presentsOrbit A b H m Y) :
    geometricReturn A b H n m := by
  obtain ⟨e,incoming,_⟩ := hn
  obtain ⟨d,_,outgoing⟩ := hm
  refine ⟨e.trans d.symm,fun i j => ?_⟩
  obtain ⟨u,hu,eu⟩ := incoming j
  obtain ⟨v,hv,ev⟩ := outgoing i
  refine ⟨u ≫ v,by rw [Category.assoc,hv,hu],fun x => ?_⟩
  rw [← Category.assoc,eu,ev]
  rfl

theorem finite_targets {I : Type*} [Finite I] (Y : I → ClosedVariety)
    [∀ i, GrpObj (Y i)] [∀ i, IsCommMonObj (Y i)] (sc : scalarGeometry A)
    (covers : ∀ n, ∃ i, presentsOrbit A b H n (Y i)) :
    ∃ a : Fin 16 → H, (gram (fun i => matrixAction b (action A) (a i))).det ≠ 0 := by
  classical
  by_contra bad
  obtain ⟨s,_,sep⟩ := separated_depths A b H sc bad
  choose k hk using covers
  obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun l => k (s l))
  have collide (i j : ℕ) (lt : i < j) (e : k (s i) = k (s j)) : False := by
    have h : presentsOrbit A b H (s i) (Y (k (s j))) := by rw [← e]; exact hk _
    exact sep i j lt (same_target A b H _ (hk _) h)
  rcases lt_or_gt_of_ne ne with l|l
  · exact collide i j l e
  · exact collide j i l e.symm
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
