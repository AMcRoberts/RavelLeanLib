import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceGluing

/-! Transfer of overlap maps to integral charts. -/
namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj TensorProduct Classical nonZeroDivisors
noncomputable section

theorem away_localization (d : ℕ) (hd : 0 < d) :
    IsLocalization.Away (d : ℤ) (awayRing d) := by
  have nz : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have inv : (d : ℚ)⁻¹ ∈ awayRing d := Algebra.subset_adjoin (Set.mem_singleton _)
  apply IsLocalization.Away.mk
  · refine isUnit_iff_exists_inv.mpr ⟨⟨_,inv⟩,Subtype.ext ?_⟩
    change algebraMap ℤ ℚ (↑d) * (d : ℚ)⁻¹ = 1
    rw [map_natCast,mul_inv_cancel₀ nz]
  · rintro ⟨x,hx⟩
    have e : ∃ (n : ℕ) (a : ℤ), x * (d : ℚ)^n = ↑a := by
      induction hx using Algebra.adjoin_induction with
      | mem x h =>
        obtain rfl : x = (d : ℚ)⁻¹ := h
        exact ⟨1,1,by rw [pow_one,inv_mul_cancel₀ nz,Int.cast_one]⟩
      | algebraMap a => exact ⟨0,a,by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨n,a,ha⟩ := hx
        obtain ⟨m,b,hb⟩ := hy
        refine ⟨n+m,a*d^m+b*d^n,?_⟩
        push_cast
        rw [← ha,← hb,pow_add]
        ring
      | mul x y _ _ hx hy =>
        obtain ⟨n,a,ha⟩ := hx
        obtain ⟨m,b,hb⟩ := hy
        refine ⟨n+m,a*b,?_⟩
        rw [Int.cast_mul,← ha,← hb,pow_add]
        ring
    obtain ⟨n,a,ha⟩ := e
    refine ⟨n,a,Subtype.ext ?_⟩
    change x * (algebraMap ℤ ℚ (↑d))^n = algebraMap ℤ ℚ a
    simpa using ha
  intro a b h
  have eq : algebraMap ℤ ℚ a = algebraMap ℤ ℚ b := congrArg Subtype.val h
  exact ⟨0,by rw [Int.cast_injective (α := ℚ) eq]⟩

private theorem localization_of_spread {R : Subalgebra ℤ ℚ} {B : Type}
    [CommRing B] [Algebra ℚ B] {s : Finset B} (h : Spreads R s) :
    let T := Algebra.adjoin R (s : Set B)
    IsLocalization (Algebra.algebraMapSubmonoid T (nonZeroDivisors ℤ)) B := by
  intro T
  obtain ⟨_,e,inc⟩ := h
  rw [isLocalization_iff]
  refine ⟨?_,?_,fun {x y} eq => ⟨1,by rw [show x = y from Subtype.ext eq]⟩⟩
  · rintro ⟨_,a,ha,rfl⟩
    have u : IsUnit (a : ℚ) := isUnit_iff_ne_zero.mpr
      (Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp ha))
    change IsUnit (algebraMap ℤ B a)
    rw [IsScalarTower.algebraMap_apply ℤ ℚ B]
    exact u.map _
  intro b
  have den (w : ℚ ⊗[R] T) : ∃ n : ℕ, 0 < n ∧ e w * n ∈ T := by
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨1,Nat.one_pos,by simp⟩
    | tmul r x =>
      refine ⟨r.den,r.den_pos,?_⟩
      have eq : r ⊗ₜ[R] x = r • ((1 : ℚ) ⊗ₜ[R] x) := by
        rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      rw [eq,map_smul,inc,Algebra.smul_def,mul_comm _ (r.den : B),← mul_assoc,
        ← map_natCast (algebraMap ℚ B),← map_mul,mul_comm (r.den : ℚ),Rat.mul_den_eq_num,
        map_intCast]
      exact T.mul_mem (T.intCast_mem _) x.property
    | add x y hx hy =>
      obtain ⟨n,hn,hx⟩ := hx
      obtain ⟨m,hm,hy⟩ := hy
      refine ⟨n*m,Nat.mul_pos hn hm,?_⟩
      rw [map_add,Nat.cast_mul,add_mul,← mul_assoc,mul_comm (n : B),← mul_assoc]
      exact T.add_mem (T.mul_mem hx (T.natCast_mem _)) (T.mul_mem hy (T.natCast_mem _))
  obtain ⟨n,hn,mem⟩ := den (e.symm b)
  rw [e.apply_symm_apply] at mem
  have hn' : (n : ℤ) ∈ nonZeroDivisors ℤ :=
    mem_nonZeroDivisors_iff_ne_zero.mpr (Int.natCast_ne_zero.mpr hn.ne')
  refine ⟨(⟨_,mem⟩,⟨algebraMap ℤ T n,⟨_,hn',rfl⟩⟩),?_⟩
  change b * algebraMap ℤ B (↑n) = b * n
  rw [map_natCast]

namespace Atlas
variable {A : Over (base ℚ)} (a : Atlas A)
abbrev X (i : a.I) := base (a.coord i)
abbrev π (i : a.I) : a.X i ⟶ Z :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ (a.coord i)))
abbrev lift (i : a.I) : base (a.B i) ⟶ a.X i :=
  Spec.map (CommRingCat.ofHom (algebraMap (a.coord i) (a.B i)))
abbrev arrow {i j : a.I} (h : a.U j ≤ a.U i) : a.X j ⟶ a.X i :=
  Spec.map (CommRingCat.ofHom (a.transition h).toRingHom)

instance coordLocal (i : a.I) :
    IsLocalization (Algebra.algebraMapSubmonoid (a.coord i) (nonZeroDivisors ℤ)) (a.B i) :=
  localization_of_spread (a.descends i)

instance lift_pre (i : a.I) : IsPreimmersion (a.lift i) :=
  IsPreimmersion.of_isLocalization (Algebra.algebraMapSubmonoid (a.coord i) (nonZeroDivisors ℤ))

instance lift_flat (i : a.I) : Flat (a.lift i) :=
  Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat (a.B i)
    (Algebra.algebraMapSubmonoid (a.coord i) (nonZeroDivisors ℤ))))

instance finite_base (i : a.I) : LocallyOfFiniteType (a.π i) := by
  have fg : Algebra.FiniteType ℤ (awayRing a.d) :=
    (awayRing a.d).fg_iff_finiteType.mp ⟨{(a.d : ℚ)⁻¹},by rw [Finset.coe_singleton]; rfl⟩
  have ft : Algebra.FiniteType (awayRing a.d) (a.coord i) :=
    (a.coord i).fg_iff_finiteType.mp (Subalgebra.fg_adjoin_finset _)
  exact HasRingHomProperty.Spec_iff.mpr
    (RingHom.finiteType_algebraMap.mpr (Algebra.FiniteType.trans fg ft))

theorem triangle {i j : a.I} (h : a.U j ≤ a.U i) :
    a.arrow h ≫ a.π i = a.π j := by
  unfold arrow π
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (Subsingleton.elim _ _))

instance arrowFiniteType {i j : a.I} (h : a.U j ≤ a.U i) :
    LocallyOfFiniteType (a.arrow h) := by
  have : LocallyOfFiniteType (a.arrow h ≫ a.π i) := by rw [a.triangle]; infer_instance
  exact locallyOfFiniteType_of_comp _ (a.π i)

theorem square {i j : a.I} (h : a.U j ≤ a.U i) :
    a.lift j ≫ a.arrow h =
      (a.chart j).hom ≫ A.left.homOfLE h ≫ (a.chart i).inv ≫ a.lift i := by
  rw [← Category.assoc (A.left.homOfLE h),← Category.assoc,← restrictRing_spec]
  unfold arrow lift
  rw [← Spec.map_comp,← Spec.map_comp]
  rfl

theorem range_lift (i : a.I) (x : a.X i) (hx : (a.π i x : PrimeSpectrum ℤ).asIdeal = ⊥) :
    x ∈ Set.range (a.lift i) := by
  let T := a.coord i
  change x ∈ Set.range (PrimeSpectrum.comap (algebraMap T (a.B i)))
  rw [PrimeSpectrum.localization_comap_range (a.B i)
    (Algebra.algebraMapSubmonoid T (nonZeroDivisors ℤ))]
  apply Set.disjoint_left.mpr
  rintro _ ⟨r,hr,rfl⟩ h
  have mem : r ∈ (a.π i x : PrimeSpectrum ℤ).asIdeal := h
  rw [hx] at mem
  exact (mem_nonZeroDivisors_iff_ne_zero.mp hr) mem

end Atlas

#print axioms Atlas.range_lift
#print axioms Atlas.square
#print axioms away_localization
#print axioms localization_of_spread
end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts
