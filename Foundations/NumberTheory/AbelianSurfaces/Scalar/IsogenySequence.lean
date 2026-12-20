/- Ravel Project, various models
The fixed number field and pairwise separation of every geometric
realization of the quotient sequence. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.GeometricEnd
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti Matrix TraceComparison IntermediateField
open scoped CategoryTheory.MonObj
noncomputable section
attribute [local instance] absoluteGalois
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (b : Module.Basis Index ℤ_[p] (Integral A p))
  (H : Subgroup Galois)

def pointTransport {Y Z : ClosedVariety} [GrpObj Y] [GrpObj Z]
    (e : Y ≅ Z) [IsMonHom e.hom] : closedPointsOf Y ≃+ closedPointsOf Z where
  toFun x := Additive.ofMul (x.toMul ≫ e.hom)
  invFun x := Additive.ofMul (x.toMul ≫ e.inv)
  left_inv x := congrArg Additive.ofMul (by simp; rfl)
  right_inv x := congrArg Additive.ofMul (by simp; rfl)
  map_add' x y := congrArg Additive.ofMul (MonObj.mul_comp x.toMul y.toMul e.hom)

theorem isomorphic_return {n m : ℕ} {Y Z : ClosedVariety}
    [GrpObj Y] [IsCommMonObj Y] [GrpObj Z] [IsCommMonObj Z]
    (hn : presentsOrbit A b H n Y) (hm : presentsOrbit A b H m Z)
    (e : Y ≅ Z) [IsMonHom e.hom] : geometricReturn A b H n m := by
  obtain ⟨f,incoming,_⟩ := hn
  obtain ⟨d,_,outgoing⟩ := hm
  refine ⟨(f.trans (pointTransport e)).trans d.symm,fun i j => ?_⟩
  obtain ⟨u,hu,eu⟩ := incoming j
  obtain ⟨v,hv,ev⟩ := outgoing i
  refine ⟨u ≫ e.hom.left ≫ v,by rw [Category.assoc,Category.assoc,hv,Over.w,hu],fun x => ?_⟩
  rw [← Category.assoc,eu,← Category.assoc]
  exact ev (pointTransport e (f (projectOrbit A b H n (Pi.single j x))))

theorem arithmetic_sequence (sc : scalarEndomorphisms A) (bad : ¬ allComparisons A b) :
    ∃ L : IntermediateField ℚ Closure, NumberField L ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧
        (∀ i, Set.Finite (orbitKernel A b L.fixingSubgroup (s i) : Set (Quad A))) ∧
        (∀ i (g : L.fixingSubgroup) x, x ∈ orbitKernel A b L.fixingSubgroup (s i) →
          diagonalAction A g.val x ∈ orbitKernel A b L.fixingSubgroup (s i)) ∧
        ∀ i j, i < j → ∀ (Y Z : ClosedVariety) [GrpObj Y] [IsCommMonObj Y]
          [GrpObj Z] [IsCommMonObj Z],
          presentsOrbit A b L.fixingSubgroup (s j) Y →
          presentsOrbit A b L.fixingSubgroup (s i) Z →
          ∀ e : Y ≅ Z, ¬ IsMonHom e.hom := by
  obtain ⟨K,op,s,mono,sep⟩ := failure_depths A b (scalar_on_points A sc) bad
  have fin := (field_degree op).1
  have nf : NumberField (fixedField K) := NumberField.of_module_finite ℚ _
  have e : (fixedField K).fixingSubgroup = K :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨K,Subgroup.isClosed_of_isOpen _ op⟩
  refine ⟨fixedField K,nf,s,mono,fun _ => kernel_finite A b _ _,
    fun _ => orbit_stable A b _ _,?_⟩
  rw [e]
  intro i j lt Y Z _ _ _ _ hn hm iso good
  exact sep i j lt (isomorphic_return A b K hn hm iso)

/-- A finite catalogue may depend on the field. No uniform bound on the
number of classes or on the first repetition depth is needed. -/
theorem compare_of_isogeny_finiteness (sc : scalarEndomorphisms A)
    (finite : ∀ L : IntermediateField ℚ Closure, NumberField L →
      ∃ (I : Type) (_ : Finite I) (Y : I → ClosedVariety)
        (_grp : ∀ i, GrpObj (Y i)) (_comm : ∀ i, IsCommMonObj (Y i)),
          ∀ n, ∃ i, presentsOrbit A b L.fixingSubgroup n (Y i)) :
    allComparisons A b := by
  classical
  by_contra bad
  obtain ⟨L,nf,s,mono,_,_,sep⟩ := arithmetic_sequence A b sc bad
  obtain ⟨I,fin,Y,grp,comm,cover⟩ := finite L nf
  choose k hk using cover
  obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun l => k (s l))
  have collide (i j : ℕ) (lt : i < j) (e : k (s i) = k (s j)) : False := by
    have h : presentsOrbit A b L.fixingSubgroup (s i) (Y (k (s j))) := by
      rw [← e]; exact hk _
    exact sep i j lt _ _ (hk _) h (Iso.refl _) (by change IsMonHom (𝟙 (Y (k (s j)))); infer_instance)
  rcases lt_or_gt_of_ne ne with l|l
  · exact collide i j l e
  · exact collide j i l e.symm
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
