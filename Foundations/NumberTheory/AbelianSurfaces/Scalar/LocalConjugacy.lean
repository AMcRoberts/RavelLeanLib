/- Ravel Project, various models
Arbitrary local test rings see conjugate embeddings of the geometric
field. The argument uses separability, including for nonreduced tests. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.EffectiveField
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory IntermediateField Polynomial
noncomputable section
variable {R : Type} [CommRing R] [IsLocalRing R]

omit [IsLocalRing R] in
private theorem units_product (s : Multiset R) (u : ∀ x ∈ s, IsUnit x) :
    IsUnit s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.prod_cons]
    exact (u x (by simp)).mul (ih (fun y hy => u y (Multiset.mem_cons_of_mem hy)))

theorem unique_local_factor (a : Closure →+* R) (x : R) (s : Multiset Closure)
    (nd : s.Nodup) (eq : (s.map (fun t => x - a t)).prod = 0) :
    ∃ t, x = a t := by
  induction s using Multiset.induction_on with
  | empty => simp at eq
  | cons t s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons] at eq
    obtain ⟨ne,nodup⟩ := Multiset.nodup_cons.mp nd
    by_cases h : IsUnit (x-a t)
    · exact ih nodup (h.mul_right_inj.mp (eq.trans (mul_zero _).symm))
    have u : IsUnit (s.map (fun y => x - a y)).prod := by
      apply units_product
      intro v hv
      obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hv
      have ny : y ≠ t := by rintro rfl; contradiction
      have z := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ny)).map a
      rw [map_sub,show a y - a t = (x-a t) + -(x-a y) by ring] at z
      exact (IsUnit.neg_iff _).mp ((IsLocalRing.isUnit_or_isUnit_of_isUnit_add z).resolve_left h)
    exact ⟨t,sub_eq_zero.mp (u.mul_left_inj.mp (eq.trans (zero_mul _).symm))⟩

theorem local_image (a b : Closure →+* R) (x : Closure) : ∃ t, b x = a t := by
  let P := minpoly ℚ x
  let i := algebraMap ℚ Closure
  have alg : Algebra.IsAlgebraic ℚ Closure := AlgebraicClosure.isAlgebraic ℚ
  have mon : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
  have sep : (P.map i).Separable := (minpoly.irreducible (Algebra.IsIntegral.isIntegral x)).separable.map
  have split : (P.map i).Splits := IsAlgClosed.splits _
  have h : eval₂RingHom a (b x) (P.map i) = 0 := by
    change eval₂ a (b x) (P.map i) = 0
    rw [eval₂_map,show a.comp i = b.comp i from Subsingleton.elim _ _,
      ← eval₂_map,eval₂_at_apply]
    have e : eval x (P.map i) = 0 := by rw [Polynomial.eval_map]; exact minpoly.aeval ℚ x
    rw [e,map_zero]
  apply unique_local_factor a _ _ (Polynomial.nodup_roots sep)
  rw [split.eq_prod_roots_of_monic (mon.map i),map_multiset_prod,Multiset.map_map] at h
  have ex : eval₂RingHom a (b x) X = b x := by change eval₂ a (b x) X = _; simp
  have ec (z : Closure) : eval₂RingHom a (b x) (C z) = a z := by change eval₂ a (b x) (C z) = _; simp
  simpa only [Function.comp_def,map_sub,ex,ec] using h

theorem local_conjugate (L : IntermediateField ℚ Closure) (a b : Closure →+* R)
    (h : ∀ x : L, a x.val = b x.val) :
    ∃ g : L.fixingSubgroup, ∀ x, b x = a (g.val x) := by
  choose f e using local_image a b
  let t : Closure →ₐ[ℚ] Closure := {
    toFun := f
    map_one' := a.injective (by rw [← e,map_one,map_one])
    map_zero' := a.injective (by rw [← e,map_zero,map_zero])
    map_add' := fun x y => a.injective (by rw [← e,map_add,map_add,← e,← e])
    map_mul' := fun x y => a.injective (by rw [← e,map_mul,map_mul,← e,← e])
    commutes' := fun x => a.injective (by
      rw [← e]
      exact DFunLike.congr_fun (Subsingleton.elim (b.comp (algebraMap ℚ Closure))
        (a.comp (algebraMap ℚ Closure))) x) }
  have : Algebra.IsAlgebraic ℚ Closure := AlgebraicClosure.isAlgebraic ℚ
  let g : Galois := AlgEquiv.ofBijective t (Algebra.IsAlgebraic.algHom_bijective t)
  refine ⟨⟨g,(mem_fixingSubgroup_iff _ _).mpr ?_⟩,e⟩
  intro x hx
  exact a.injective ((e x).symm.trans (h ⟨x,hx⟩).symm)

theorem spec_local_conjugate (L : IntermediateField ℚ Closure)
    (a b : Spec (CommRingCat.of R) ⟶ ClosedBase)
    (h : a ≫ fieldExtension L = b ≫ fieldExtension L) :
    ∃ g : L.fixingSubgroup, b = a ≫ baseMotion g.val := by
  obtain ⟨α,rfl⟩ := Spec.map_surjective a
  obtain ⟨β,rfl⟩ := Spec.map_surjective b
  rw [fieldExtension,← Spec.map_comp,← Spec.map_comp] at h
  obtain ⟨g,e⟩ := local_conjugate L α.hom β.hom (fun x =>
    congrArg (fun u => u.hom x) (Spec.map_injective h))
  refine ⟨g,?_⟩
  change Spec.map β = Spec.map α ≫ Spec.map (CommRingCat.ofHom g.val.toRingEquiv.toRingHom)
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext e))
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
