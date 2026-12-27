/- Ravel Project, various models
Maps between the single-surface quotients associated to one saturated
Tate subspace. Clearing an actual map and testing a transverse torsion
direction recovers an integer on the original surface. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.GeometricKernelClearing
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FiniteTateGraphs
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory Betti
open scoped CategoryTheory.MonObj CategoryTheory.Obj

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} [Fact p.Prime]
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
local notation "T" => Integral A p
local notation "O" => ℤ_[p]

/-- A saturated proper subspace has both a primitive direction of its
own and a primitive transverse direction in the ordered Tate lattice. -/
theorem invariantFactor_primitive_directions (d : FirstLevel A p)
    (U : Submodule O (T)) [Module.IsTorsionFree O ((T) ⧸ U)]
    (hne : U ≠ ⊥) (hproper : U ≠ ⊤) :
    ∃ (v : T) (ell : T →ₗ[O] O) (u : T) (l : T →ₗ[O] O),
      ell v = 1 ∧ (∀ x ∈ U, ell x = 0) ∧ u ∈ U ∧ l u = 1 := by
  classical
  let : Module.Free O (T) := Module.Free.of_basis d.basis
  let : Module.Finite O (T) := Module.Finite.of_basis d.basis
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hne
  have : Nontrivial ((T) ⧸ U) := Submodule.Quotient.nontrivial_iff.mpr hproper
  have zero (x : T) : U.mkQ x = 0 ↔ x ∈ U := by
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
  obtain ⟨s,hs⟩ := U.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr U.mkQ_surjective)
  let proj : T →ₗ[O] U := (LinearMap.id - s.comp U.mkQ).codRestrict U (fun x => by
    have e := LinearMap.congr_fun hs (U.mkQ x)
    apply (zero _).mp
    change U.mkQ (x - s (U.mkQ x)) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr e.symm)
  let b := Module.Free.chooseBasis O U
  let c := Module.Free.chooseBasis O ((T) ⧸ U)
  obtain ⟨i⟩ := b.index_nonempty
  obtain ⟨j⟩ := c.index_nonempty
  refine ⟨s (c j),(c.coord j).comp U.mkQ,b i,(b.coord i).comp proj, ?_, ?_, (b i).property, ?_⟩
  · change c.coord j (U.mkQ (s (c j))) = 1
    rw [show U.mkQ (s (c j)) = c j from LinearMap.congr_fun hs _, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same]
  · intro x hx
    change c.coord j (U.mkQ x) = 0
    rw [(zero x).mpr hx,map_zero]
  · have e : proj (b i) = b i := by
      apply Subtype.ext
      change (b i : T) - s (U.mkQ (b i)) = b i
      rw [(zero (b i)).mpr (b i).property,
        map_zero,sub_zero]
    change b.coord i (proj (b i)) = 1
    rw [e, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]

/-- The actual height-`n` torsion points of an integral Tate subspace. -/
def invariantFactorKernel (U : Submodule O (T)) (n : ℕ) : AddSubgroup (Points A) :=
  U.toAddSubgroup.map ((torsionPoints A (p^n)).subtype.comp (tateLevel n))

theorem invariantFactorKernel_killed (U : Submodule O (T)) (n : ℕ) {x : Points A}
    (h : x ∈ invariantFactorKernel A U n) : p^n • x = 0 := by
  obtain ⟨u, _, rfl⟩ := h
  exact Tate.torsion u n

theorem invariantFactorKernel_mono (U : Submodule O (T)) {m n : ℕ} (h : m ≤ n) :
    invariantFactorKernel A U m ≤ invariantFactorKernel A U n := by
  intro x hx
  obtain ⟨u, hu, rfl⟩ := hx
  have hu' : u ∈ U := hu
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨((p : O)^s) • u,U.smul_mem _ hu',?_⟩
  change (((p : O)^s) • u : T).val (m+s) = u.val m
  rw [← Nat.cast_pow, Tate.eval_nat]
  exact Tate.drop u s m

/-- Clearing a rational projection onto a subspace gives a single
bound on both endpoint kernels of the paired tower. It bounds the
intersection and the cokernel of the sum, at every height. -/
theorem invariantFactor_paired_kernel_bounds (d : FirstLevel A p)
    (U W : Submodule O (T)) (E : T →ₗ[O] T) (c n : ℕ)
    (imageU : ∀ x, E x ∈ U) (imageW : ∀ x, (p : O)^c • x - E x ∈ W)
    (onU : ∀ x ∈ U, E x = (p : O)^c • x) (onW : ∀ x ∈ W, E x = 0) :
    (∀ x ∈ invariantFactorKernel A U n ⊓ invariantFactorKernel A W n, p^c • x = 0) ∧
    (∀ x : Points A, p^n • x = 0 →
      p^c • x ∈ invariantFactorKernel A U n ⊔ invariantFactorKernel A W n) := by
  constructor
  · intro x hx
    obtain ⟨u,hu,eu⟩ := hx.1
    obtain ⟨w,hw,ew⟩ := hx.2
    change u.val n = x at eu
    change w.val n = x at ew
    have e : tateLevel n u = tateLevel n w := Subtype.ext (eu.trans ew.symm)
    have h := congrArg (tateGraphOperator A d E n) e
    rw [tateGraphOperator_read,tateGraphOperator_read,onU u hu,onW w hw] at h
    have h' := congrArg Subtype.val h
    change (((p : O)^c) • u : T).val n = (0 : T).val n at h'
    rwa [← Nat.cast_pow,Tate.eval_nat,eu] at h'
  · intro x hx
    obtain ⟨u,hu⟩ := lift_depth A d n x hx
    apply AddSubgroup.mem_sup.mpr
    refine ⟨(E u).val n,⟨E u,imageU u,rfl⟩,
      ((p : O)^c • u - E u : T).val n,⟨_,imageW u,rfl⟩,?_⟩
    change (E u).val n + (((p : O)^c • u : T).val n - (E u).val n) = p^c • x
    calc
      _ = (((p : O)^c) • u : T).val n := by abel
      _ = p^c • x := by rw [← Nat.cast_pow,Tate.eval_nat,hu]

private theorem integer_torsion_test (u : T) (l : T →ₗ[O] O) (hl : l u = 1)
    (n : ℕ) (a : ℤ) (ha : a • u.val n = 0) : (p : ℤ)^n ∣ a := by
  obtain ⟨v,hv⟩ := (Tate.kernel ((a : O) • u) n).mp (by rwa [eval_integer])
  have h := congrArg l hv
  simp only [map_smul, hl, smul_eq_mul, mul_one] at h
  have zero : PadicInt.toZModPow n (a : O) = 0 := by
    rw [← h, map_mul]
    have hp : PadicInt.toZModPow n ((p : O)^n) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]
      exact Ideal.subset_span rfl
    rw [hp, zero_mul]
  simpa only [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_pow] using zero

theorem invariantFactorKernel_scalar_iff (U : Submodule O (T)) (u : T) (hu : u ∈ U)
    (l : T →ₗ[O] O) (hl : l u = 1) (m n : ℕ) (a : ℤ) :
    (∀ x ∈ invariantFactorKernel A U m, a • x ∈ invariantFactorKernel A U n) ↔
      (p : ℤ)^(m-n) ∣ a := by
  constructor
  · intro H
    by_cases h : n ≤ m
    · have hm : u.val m ∈ invariantFactorKernel A U m := ⟨u,hu,rfl⟩
      have e := invariantFactorKernel_killed A U n (H (u.val m) hm)
      rw [← Nat.cast_smul_eq_nsmul ℤ, smul_smul, Int.natCast_pow] at e
      have div := integer_torsion_test A u l hl m _ e
      have ep : (p : ℤ)^n ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
      rw [← Nat.add_sub_of_le h, pow_add] at div
      simpa only [Nat.add_sub_cancel_left] using (mul_dvd_mul_iff_left ep).mp div
    · simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h)]
  · rintro ⟨c,rfl⟩ x hx
    obtain ⟨v,hv,rfl⟩ := hx
    have hv' : v ∈ U := hv
    by_cases h : n ≤ m
    · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
      refine ⟨(c : O) • v,U.smul_mem _ hv',?_⟩
      change (((c : O) • v : T).val n) = ((p : ℤ)^((n+s)-n)*c) • v.val (n+s)
      rw [Nat.add_sub_cancel_left, eval_integer, mul_comm, mul_smul, ← Int.natCast_pow,
        Nat.cast_smul_eq_nsmul, Tate.drop]
    · have hn : m ≤ n := Nat.le_of_not_ge h
      rw [Nat.sub_eq_zero_of_le hn, pow_zero, one_mul]
      exact invariantFactorKernel_mono A U hn ((invariantFactorKernel A U m).zsmul_mem ⟨v,hv,rfl⟩ c)

/-- The base-changed single surface as a group over the closed field. -/
abbrev invariantFactorSource : ClosedVariety := (Over.pullback geometricPoint.hom).obj A

private def invariantFactorDiagonal :
    closedOrigin ⟶ (Over.pullback geometricPoint.hom).obj geometricPoint :=
  Over.homMk (pullback.lift (𝟙 _) (𝟙 _) rfl) (pullback.lift_snd _ _ _)

def invariantFactorLift (x : Points A) : closedOrigin ⟶ invariantFactorSource A :=
  invariantFactorDiagonal ≫ (Over.pullback geometricPoint.hom).map x.toMul

omit [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem invariantFactorLift_left (x : Points A) :
    (invariantFactorLift A x).left = liftPoint A x := by
  apply pullback.hom_ext
  · rw [lift_fst]
    have h : ((Over.pullback geometricPoint.hom).map x.toMul).left ≫ forgetBase A =
        pullback.fst geometricPoint.hom geometricPoint.hom ≫ x.toMul.left :=
      pullback.lift_fst _ _ _
    rw [invariantFactorLift, Over.comp_left, Category.assoc, h, ← Category.assoc]
    exact (congrArg (· ≫ x.toMul.left) (pullback.lift_fst _ _ _)).trans (Category.id_comp _)
  · change (invariantFactorLift A x).left ≫ projection A = liftPoint A x ≫ projection A
    rw [lift_snd]
    exact (invariantFactorLift A x).w

local instance : GrpObj (invariantFactorSource A) :=
  CategoryTheory.Functor.grpObjObj (F := Over.pullback geometricPoint.hom)

def invariantFactorPoint {B : ClosedVariety} [GrpObj B]
    (q : invariantFactorSource A ⟶ B) [IsMonHom q] : Points A →+ closedPointsOf B where
  toFun x := Additive.ofMul (invariantFactorLift A x ≫ q)
  map_zero' := by
    change invariantFactorLift A 0 ≫ q = 1
    unfold invariantFactorLift
    rw [show (0 : Points A).toMul = 1 from rfl, Functor.map_one, MonObj.comp_one, MonObj.one_comp]
  map_add' x y := by
    change invariantFactorLift A (x+y) ≫ q =
      (invariantFactorLift A x ≫ q) * (invariantFactorLift A y ≫ q)
    rw [← MonObj.mul_comp]
    unfold invariantFactorLift
    rw [show (x+y).toMul = x.toMul*y.toMul from rfl, Functor.map_mul, MonObj.comp_mul]

def invariantFactorRead {B C : ClosedVariety} [GrpObj B] [GrpObj C]
    (f : B ⟶ C) [IsMonHom f] : closedPointsOf B →+ closedPointsOf C where
  toFun x := Additive.ofMul (x.toMul ≫ f)
  map_zero' := congrArg Additive.ofMul (MonObj.one_comp f)
  map_add' x y := congrArg Additive.ofMul (MonObj.mul_comp x.toMul y.toMul f)

/-- The actual diagonal into the two quotient factors loses only
torsion of the fixed clearing precision. -/
theorem invariantFactor_paired_diagonal_bound (d : FirstLevel A p)
    (U W : Submodule O (T)) (E : T →ₗ[O] T) (c n : ℕ)
    (imageU : ∀ x, E x ∈ U) (imageW : ∀ x, (p : O)^c • x - E x ∈ W)
    (onU : ∀ x ∈ U, E x = (p : O)^c • x) (onW : ∀ x ∈ W, E x = 0)
    {B C : ClosedVariety} [GrpObj B] [GrpObj C]
    (q : invariantFactorSource A ⟶ B) (q' : invariantFactorSource A ⟶ C)
    [IsMonHom q] [IsMonHom q']
    (hq : (invariantFactorPoint A q).ker = invariantFactorKernel A U n)
    (hq' : (invariantFactorPoint A q').ker = invariantFactorKernel A W n)
    (x : Points A) (hx : invariantFactorLift A x ≫ lift q q' = 1) : p^c • x = 0 := by
  apply (invariantFactor_paired_kernel_bounds A d U W E c n imageU imageW onU onW).1 x
  have a := congrArg (· ≫ fst B C) hx
  have b := congrArg (· ≫ snd B C) hx
  rw [Category.assoc,CartesianMonoidalCategory.lift_fst,MonObj.one_comp] at a
  rw [Category.assoc,CartesianMonoidalCategory.lift_snd,MonObj.one_comp] at b
  refine ⟨?_,?_⟩
  · change x ∈ invariantFactorKernel A U n
    rw [← hq, AddMonoidHom.mem_ker]
    exact congrArg Additive.ofMul a
  · change x ∈ invariantFactorKernel A W n
    rw [← hq', AddMonoidHom.mem_ker]
    exact congrArg Additive.ofMul b

/-- Multiplication on the quotient by the sum of the two depth kernels.
This is the point map on the cokernel of the diagonal, in difference
coordinates on the original product. -/
def invariantFactor_paired_cokernel_read (U W : Submodule O (T)) (n : ℕ) :
    (Points A ⧸ (invariantFactorKernel A U n ⊔ invariantFactorKernel A W n)) →+ Points A :=
  QuotientAddGroup.lift _ (p^n • AddMonoidHom.id (Points A)) (by
    intro x hx
    obtain ⟨u,hu,v,hv,rfl⟩ := AddSubgroup.mem_sup.mp hx
    change p^n • (u+v) = 0
    rw [smul_add, invariantFactorKernel_killed A U n hu, invariantFactorKernel_killed A W n hv,
      add_zero])

theorem invariantFactor_paired_cokernel_bound (d : FirstLevel A p)
    (U W : Submodule O (T)) (E : T →ₗ[O] T) (c n : ℕ)
    (imageU : ∀ x, E x ∈ U) (imageW : ∀ x, (p : O)^c • x - E x ∈ W)
    (onU : ∀ x ∈ U, E x = (p : O)^c • x) (onW : ∀ x ∈ W, E x = 0)
    (y : Points A ⧸ (invariantFactorKernel A U n ⊔ invariantFactorKernel A W n))
    (hy : invariantFactor_paired_cokernel_read A U W n y = 0) : p^c • y = 0 := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  change p^n • x = 0 at hy
  rw [← map_nsmul]
  exact (QuotientAddGroup.eq_zero_iff _).mpr
    ((invariantFactor_paired_kernel_bounds A d U W E c n imageU imageW onU onW).2 x hy)

/-- Clear a genuine map into the (n)-th quotient and recover its scalar
coefficient on the original surface. A transverse direction over every
(p)-power removes the clearing denominator. -/
theorem invariantFactor_map_integer {B C : ClosedVariety} [GrpObj B] [GrpObj C]
    (q : invariantFactorSource A ⟶ B) (q' : invariantFactorSource A ⟶ C)
    (f : B ⟶ C) (r : C ⟶ invariantFactorSource A)
    [IsMonHom q] [IsMonHom q'] [IsMonHom f] [IsMonHom r]
    (sc : scalarEndomorphisms A) (d : FirstLevel A p)
    (U : Submodule O (T)) (n : ℕ)
    (hq' : (invariantFactorPoint A q').ker = invariantFactorKernel A U n)
    (hr : r ≫ q' = (𝟙 C)^(p^n))
    (v : T) (ell : T →ₗ[O] O) (hv : ell v = 1)
    (hU : ∀ u ∈ U, ell u = 0) :
    ∃ a : ℤ, ∀ x : Points A,
      invariantFactorRead f (invariantFactorPoint A q x) = invariantFactorPoint A q' (a • x) := by
  let basePoint := invariantFactorPoint A (𝟙 (invariantFactorSource A))
  have coord : ∀ x, (basePoint x).toMul.left = liftPoint A x := by
    intro x
    change (invariantFactorLift A x ≫ 𝟙 _).left = _
    rw [Category.comp_id]
    exact invariantFactorLift_left A x
  have bij : Function.Bijective basePoint := by
    constructor
    · intro x y e
      apply lift_inj A
      rw [← coord x, ← coord y, e]
    · intro y
      refine ⟨descendPoint A y.toMul.left y.toMul.w, ?_⟩
      apply Additive.toMul.injective
      apply Over.OverMorphism.ext
      rw [coord, lift_descend]
  let pointEquiv := AddEquiv.ofBijective basePoint bij
  let g := q ≫ f ≫ r
  let F := pointEquiv.symm.toAddMonoidHom.comp (invariantFactorPoint A g)
  have eval (x : Points A) : liftPoint A x ≫ g.left = liftPoint A (F x) := by
    rw [← coord (F x)]
    rw [← invariantFactorLift_left A x, ← Over.comp_left]
    change (invariantFactorLift A x ≫ g).left = _
    exact congrArg (fun y : closedPointsOf (invariantFactorSource A) => y.toMul.left)
      (pointEquiv.apply_symm_apply _).symm
  obtain ⟨z,hz⟩ := scalar_on_points A sc F ⟨g.left,g.w,eval⟩
  have eq (x : Points A) : p^n • invariantFactorRead f (invariantFactorPoint A q x) =
      invariantFactorPoint A q' (z • x) := by
    apply Additive.toMul.injective
    rw [← hz]
    have h := pointEquiv.apply_symm_apply (invariantFactorPoint A g x)
    change invariantFactorLift A (F x) ≫ 𝟙 _ = invariantFactorLift A x ≫ g at h
    change (invariantFactorLift A x ≫ q ≫ f)^(p^n) = invariantFactorLift A (F x) ≫ q'
    rw [Category.comp_id] at h
    rw [h]
    simp only [g, Category.assoc, hr, MonObj.comp_pow, Category.comp_id]
  have test : z • v.val n ∈ invariantFactorKernel A U n := by
    rw [← hq', AddMonoidHom.mem_ker, ← eq, ← map_nsmul, ← map_nsmul, Tate.torsion,
      map_zero, map_zero]
  obtain ⟨u,hu,h⟩ := test
  change u.val n = z • v.val n at h
  have ker : (((z : O) • v - u : T).val n) = 0 := by
    rw [show (((z : O) • v - u : T).val n) = (((z : O) • v : T).val n) - u.val n from rfl,
      eval_integer, h, sub_self]
  obtain ⟨b,hb⟩ := (Tate.kernel _ _).mp ker
  have div := congrArg ell hb
  simp only [map_sub, map_smul, hv, hU u hu, sub_zero, smul_eq_mul, mul_one] at div
  have zp : PadicInt.toZModPow n (z : O) = 0 := by
    rw [← div, map_mul]
    have hp : PadicInt.toZModPow n ((p : O)^n) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]
      exact Ideal.subset_span rfl
    rw [hp, zero_mul]
  obtain ⟨a,ha⟩ : (p : ℤ)^n ∣ z := by
    simpa only [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_pow] using zp
  have onto (j : ℕ) (x : Points A) : ∃ y : Points A, p^j • y = x := by
    induction j generalizing x with
    | zero => exact ⟨x, by simp⟩
    | succ j ih =>
      obtain ⟨y,hy⟩ := ih (d.divide x)
      exact ⟨y, by rw [pow_succ', mul_smul, hy, d.right]⟩
  refine ⟨a,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := onto n x
  rw [map_nsmul, map_nsmul, eq, ha, mul_comm, mul_smul, ← Int.natCast_pow,
    Nat.cast_smul_eq_nsmul]

/-- The same calculation applies in both directions. Forward maps have an
integral coefficient, and a map across a backward gap has that entire
power of (p) in its coefficient. -/
theorem invariantFactor_map_coefficient {B C : ClosedVariety} [GrpObj B] [GrpObj C]
    (q : invariantFactorSource A ⟶ B) (q' : invariantFactorSource A ⟶ C)
    (f : B ⟶ C) (r : C ⟶ invariantFactorSource A)
    [IsMonHom q] [IsMonHom q'] [IsMonHom f] [IsMonHom r]
    (sc : scalarEndomorphisms A) (d : FirstLevel A p)
    (U : Submodule O (T)) [Module.IsTorsionFree O ((T) ⧸ U)] (m n : ℕ)
    (hq : (invariantFactorPoint A q).ker = invariantFactorKernel A U m)
    (hq' : (invariantFactorPoint A q').ker = invariantFactorKernel A U n)
    (hr : r ≫ q' = (𝟙 C)^(p^n))
    (hne : U ≠ ⊥) (hproper : U ≠ ⊤) :
    ∃ a : ℤ, (p : ℤ)^(m-n) ∣ a ∧ ∀ x : Points A,
      invariantFactorRead f (invariantFactorPoint A q x) = invariantFactorPoint A q' (a • x) := by
  obtain ⟨v,ell,u,l,hv,hU,hu,hl⟩ := invariantFactor_primitive_directions A d U hne hproper
  obtain ⟨a,ha⟩ := invariantFactor_map_integer A q q' f r sc d U n hq' hr v ell hv hU
  refine ⟨a,(invariantFactorKernel_scalar_iff A U u hu l hl m n a).mp ?_,ha⟩
  intro x hx
  have zero : invariantFactorPoint A q x = 0 := by
    rw [← hq] at hx
    exact AddMonoidHom.mem_ker.mp hx
  rw [← hq', AddMonoidHom.mem_ker, ← ha, zero, map_zero]

private theorem descendFactorHom {X Y Z : ClosedVariety} [GrpObj X] [GrpObj Y] [GrpObj Z]
    (q : X ⟶ Y) [IsMonHom q] [Flat q.left] [IsFinite q.left] [Surjective q.left]
    [IsReduced (pullback q.left q.left)] [LocallyOfFiniteType X.hom] [IsSeparated Z.hom]
    [LocallyOfFiniteType Z.hom]
    (g : X ⟶ Z) [IsMonHom g]
    (agree : ∀ x y : closedOrigin ⟶ X, x ≫ q = y ≫ q → x ≫ g = y ≫ g) :
    ∃ f : Y ⟶ Z, IsMonHom f ∧ q ≫ f = g := by
  let P := pullback q.left q.left
  let a : P ⟶ X.left := pullback.fst _ _
  let b : P ⟶ X.left := pullback.snd _ _
  have base : a ≫ X.hom = b ≫ X.hom := by
    rw [← q.w, ← Category.assoc, ← Category.assoc, pullback.condition]
  let S : ClosedVariety := Over.mk (a ≫ X.hom)
  let a' : S ⟶ X := Over.homMk a rfl
  let b' : S ⟶ X := Over.homMk b base.symm
  have : IsReduced S.left := inferInstanceAs (IsReduced P)
  have : LocallyOfFiniteType S.hom := by
    change LocallyOfFiniteType (a ≫ X.hom)
    have : IsFinite a := inferInstanceAs (IsFinite (pullback.fst q.left q.left))
    infer_instance
  have same : a' ≫ g = b' ≫ g := by
    apply Over.OverMorphism.ext
    have eqBase : (a' ≫ g).left ≫ Z.hom = S.hom := (a' ≫ g).w
    have : LocallyOfFiniteType ((a' ≫ g).left ≫ Z.hom) := by rw [eqBase]; infer_instance
    apply ext_of_apply_eq Z.hom Set.univ isOpen_univ.isLocallyClosed dense_univ
    · intro z _ hz
      let s := pointOfClosedPoint S.hom z hz
      let v : closedOrigin ⟶ S := Over.homMk s (pointOfClosedPoint_comp _ _ _)
      have ev : (v ≫ a') ≫ q = (v ≫ b') ≫ q := by
        apply Over.OverMorphism.ext
        change (s ≫ a) ≫ q.left = (s ≫ b) ≫ q.left
        rw [Category.assoc, Category.assoc, pullback.condition]
      have h := agree _ _ ev
      rw [Category.assoc,Category.assoc] at h
      have es : s (IsLocalRing.closedPoint Closure) = z := pointOfClosedPoint_apply S.hom z hz _
      have e := congrArg (fun j : closedOrigin ⟶ Z => j.left (IsLocalRing.closedPoint Closure)) h
      change g.left (a (s (IsLocalRing.closedPoint Closure))) =
        g.left (b (s (IsLocalRing.closedPoint Closure))) at e
      change g.left (a z) = g.left (b z)
      exact (congrArg (fun t => g.left (a t)) es).symm.trans
        (e.trans (congrArg (fun t => g.left (b t)) es))
    · rw [eqBase, (b' ≫ g).w]
  obtain ⟨f,hf⟩ := descend_over q g (fun {W} x y e => by
    let z : W ⟶ S := Over.homMk (pullback.lift x.left y.left (congrArg (fun t => t.left) e))
      (by change _ ≫ a ≫ X.hom = _; rw [pullback.lift_fst_assoc]; exact x.w)
    have ea : z ≫ a' = x := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
    have eb : z ≫ b' = y := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
    rw [← ea, ← eb, Category.assoc, Category.assoc, same])
  refine ⟨f,group_map_test f ?_,hf⟩
  obtain ⟨flat,fin,onto⟩ := tensor_cover q q inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance
  have : EffectiveEpi (q ⊗ₘ q).left := inferInstance
  have : Epi (q ⊗ₘ q) := Over.epi_of_epi_left _
  apply (cancel_epi (q ⊗ₘ q)).mp
  calc
    (q ⊗ₘ q) ≫ μ[Y] ≫ f = μ[X] ≫ g := by
      rw [← Category.assoc, ← IsMonHom.mul_hom q, Category.assoc, hf]
    _ = (g ⊗ₘ g) ≫ μ[Z] := IsMonHom.mul_hom g
    _ = (q ⊗ₘ q) ≫ (f ⊗ₘ f) ≫ μ[Z] := by
      rw [← Category.assoc, tensorHom_comp_tensorHom, hf]

private theorem factorZPowHom {X : ClosedVariety} [GrpObj X] [IsCommMonObj X] (a : ℤ) :
    IsMonHom ((𝟙 X)^a) := by
  apply group_map_test
  rw [GrpObj.comp_zpow, Category.comp_id]
  have prod : fst X X * snd X X = μ[X] := by
    rw [CategoryTheory.Hom.mul_def, lift_fst_snd, Category.id_comp]
  calc
    (μ[X])^a = (fst X X * snd X X)^a := congrArg (·^a) prod.symm
    _ = (fst X X ≫ (𝟙 X)^a) * (snd X X ≫ (𝟙 X)^a) := by
      rw [mul_zpow, GrpObj.comp_zpow, GrpObj.comp_zpow, Category.comp_id, Category.comp_id]
    _ = _ := by
      rw [CategoryTheory.Hom.mul_def, ← lift_map, lift_fst_snd, Category.id_comp]

local instance [IsCommMonObj A] : IsCommMonObj (invariantFactorSource A) :=
  CategoryTheory.Functor.isCommMonObj_obj (F := Over.pullback geometricPoint.hom)

omit [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom] in
private theorem invariantFactorPoint_surjective :
    Function.Surjective (invariantFactorLift A) := by
  intro y
  refine ⟨descendPoint A y.left y.w, ?_⟩
  apply Over.OverMorphism.ext
  rw [invariantFactorLift_left, lift_descend]

private theorem invariantFactorLift_zsmul (a : ℤ) (x : Points A) :
    invariantFactorLift A (a • x) = invariantFactorLift A x ^ a := by
  unfold invariantFactorLift
  rw [show (a • x).toMul = x.toMul ^ a from rfl]
  let F : Variety ⥤ ClosedVariety := Over.pullback geometricPoint.hom
  let f : (geometricPoint ⟶ A) →* (F.obj geometricPoint ⟶ F.obj A) :=
    { toFun := F.map
      map_one' := Functor.map_one F
      map_mul' := Functor.map_mul F }
  have e := map_zpow f x.toMul a
  rw [show (Over.pullback geometricPoint.hom).map (x.toMul ^ a) =
    ((Over.pullback geometricPoint.hom).map x.toMul)^a from e, GrpObj.comp_zpow]

/-- Descend an integral scalar on the actual source precisely when it
carries the source point kernel into the target point kernel. -/
theorem invariantFactor_descend_integer [IsCommMonObj A]
    {B C : ClosedVariety} [GrpObj B] [GrpObj C]
    (q : invariantFactorSource A ⟶ B) (q' : invariantFactorSource A ⟶ C)
    [IsMonHom q] [IsMonHom q'] [Flat q.left] [IsFinite q.left] [Surjective q.left]
    [IsReduced (pullback q.left q.left)] [IsSeparated C.hom] [LocallyOfFiniteType C.hom]
    (a : ℤ) (incl : ∀ x, invariantFactorPoint A q x = 0 →
      invariantFactorPoint A q' (a • x) = 0) :
    ∃ f : B ⟶ C, IsMonHom f ∧ q ≫ f = ((𝟙 (invariantFactorSource A))^a) ≫ q' := by
  have := factorZPowHom (X := invariantFactorSource A) a
  have : LocallyOfFiniteType (invariantFactorSource A).hom := by
    change LocallyOfFiniteType (projection A)
    have : IsProper (projection A) := by unfold projection; infer_instance
    infer_instance
  apply descendFactorHom q _
  intro x y same
  obtain ⟨x,rfl⟩ := invariantFactorPoint_surjective A x
  obtain ⟨y,rfl⟩ := invariantFactorPoint_surjective A y
  have e : invariantFactorPoint A q x = invariantFactorPoint A q y :=
    congrArg Additive.ofMul same
  have k := incl (x-y) (by rw [map_sub,e,sub_self])
  rw [smul_sub,map_sub,sub_eq_zero] at k
  rw [← Category.assoc, ← Category.assoc, GrpObj.comp_zpow, GrpObj.comp_zpow,
    Category.comp_id, Category.comp_id, ← invariantFactorLift_zsmul, ← invariantFactorLift_zsmul]
  exact congrArg Additive.toMul k

/-- Clear the actual quotient by its torsion exponent. The reverse map
is obtained by effective descent of multiplication on the source. -/
theorem invariantFactor_reverse [IsCommMonObj A] {C : ClosedVariety} [GrpObj C]
    (q : invariantFactorSource A ⟶ C)
    [IsMonHom q] [Flat q.left] [IsFinite q.left] [Surjective q.left]
    [IsReduced (pullback q.left q.left)]
    (U : Submodule O (T)) (n : ℕ)
    (hq : (invariantFactorPoint A q).ker = invariantFactorKernel A U n) :
    ∃ r : C ⟶ invariantFactorSource A, IsMonHom r ∧ r ≫ q = (𝟙 C)^(p^n) := by
  have : IsProper (invariantFactorSource A).hom := by
    change IsProper (projection A)
    unfold projection
    infer_instance
  have hkill (x : Points A) (hx : invariantFactorPoint A q x = 0) :
      invariantFactorPoint A (𝟙 (invariantFactorSource A)) (((p : ℤ)^n) • x) = 0 := by
    have h : x ∈ invariantFactorKernel A U n := by
      rw [← hq,AddMonoidHom.mem_ker]
      exact hx
    rw [← Int.natCast_pow,Nat.cast_smul_eq_nsmul,invariantFactorKernel_killed A U n h,map_zero]
  obtain ⟨r,hr,eq⟩ := invariantFactor_descend_integer A q (𝟙 _) ((p : ℤ)^n) hkill
  have : EffectiveEpi q.left := inferInstance
  have : Epi q := Over.epi_of_epi_left _
  refine ⟨r,hr,(cancel_epi q).mp ?_⟩
  rw [← Category.assoc,eq,Category.comp_id,← Int.natCast_pow,zpow_natCast,
    MonObj.pow_comp,Category.id_comp,MonObj.comp_pow,Category.comp_id]

/-- A geometric map between the two actual quotients is multiplication
by an integer in the indicated ideal after precomposition by the
source quotient map. -/
theorem invariantFactor_quotient_map [IsCommMonObj A]
    {B C : ClosedVariety} [GrpObj B] [GrpObj C]
    (q : invariantFactorSource A ⟶ B) (q' : invariantFactorSource A ⟶ C) (f : B ⟶ C)
    [IsMonHom q] [IsMonHom q'] [IsMonHom f]
    [Flat q'.left] [IsFinite q'.left] [Surjective q'.left]
    [IsReduced (pullback q'.left q'.left)] [IsSeparated C.hom] [LocallyOfFiniteType C.hom]
    (sc : scalarEndomorphisms A) (d : FirstLevel A p)
    (U : Submodule O (T)) [Module.IsTorsionFree O ((T) ⧸ U)] (m n : ℕ)
    (hq : (invariantFactorPoint A q).ker = invariantFactorKernel A U m)
    (hq' : (invariantFactorPoint A q').ker = invariantFactorKernel A U n)
    (hne : U ≠ ⊥) (hproper : U ≠ ⊤) :
    ∃ a : ℤ, (p : ℤ)^(m-n) ∣ a ∧
      q ≫ f = ((𝟙 (invariantFactorSource A))^a) ≫ q' := by
  obtain ⟨r,hr,eq⟩ := invariantFactor_reverse A q' U n hq'
  let := hr
  obtain ⟨a,ha,read⟩ := invariantFactor_map_coefficient A q q' f r sc d U m n hq hq'
    eq hne hproper
  refine ⟨a,ha,?_⟩
  let g : invariantFactorSource A ⟶ C := ((𝟙 (invariantFactorSource A))^a) ≫ q'
  have proper : IsProper (projection A) := by unfold projection; infer_instance
  have geom : GeometricallyIntegral (projection A) := by unfold projection; infer_instance
  have : IsIntegral (baseExt A) := GeometricallyIntegral.isIntegral_of_subsingleton (projection A)
  have : IsReduced (invariantFactorSource A).left := inferInstanceAs (IsReduced (baseExt A))
  have ft : LocallyOfFiniteType ((q ≫ f).left ≫ C.hom) := by
    rw [(q ≫ f).w]
    exact inferInstanceAs (LocallyOfFiniteType (projection A))
  change q ≫ f = g
  apply Over.OverMorphism.ext
  apply ext_of_apply_eq C.hom Set.univ isOpen_univ.isLocallyClosed dense_univ
  · intro z _ hz
    let s := pointOfClosedPoint (projection A) z hz
    let x := descendPoint A s (pointOfClosedPoint_comp _ _ _)
    have h := congrArg Additive.toMul (read x)
    change (invariantFactorLift A x ≫ q) ≫ f = invariantFactorLift A (a • x) ≫ q' at h
    have ePow : invariantFactorLift A x ≫ ((𝟙 (invariantFactorSource A))^a) =
        invariantFactorLift A (a • x) := by
      rw [GrpObj.comp_zpow, Category.comp_id, invariantFactorLift_zsmul]
    rw [Category.assoc, ← ePow, Category.assoc] at h
    have e := congrArg (fun y : closedOrigin ⟶ C => y.left (IsLocalRing.closedPoint Closure)) h
    have hs : (invariantFactorLift A x).left = s :=
      (invariantFactorLift_left A x).trans (lift_descend A s _)
    have hz' : s (IsLocalRing.closedPoint Closure) = z := pointOfClosedPoint_apply _ z hz _
    have ht : (invariantFactorLift A x).left (IsLocalRing.closedPoint Closure) = z :=
      (congrArg (fun u : ClosedBase ⟶ baseExt A => u (IsLocalRing.closedPoint Closure)) hs).trans hz'
    simpa only [Over.comp_left, Scheme.Hom.comp_apply, ht,g] using e
  · rw [(q ≫ f).w,g.w]

/-- Conversely every coefficient in the same ideal descends to a
geometric map. In particular the forward and backward generators are
the quotient transition and the cleared multiplication transition. -/
theorem invariantFactor_realize_coefficient [IsCommMonObj A]
    {B C : ClosedVariety} [GrpObj B] [GrpObj C]
    (q : invariantFactorSource A ⟶ B) (q' : invariantFactorSource A ⟶ C)
    [IsMonHom q] [IsMonHom q'] [Flat q.left] [IsFinite q.left] [Surjective q.left]
    [IsReduced (pullback q.left q.left)] [IsSeparated C.hom] [LocallyOfFiniteType C.hom]
    (U : Submodule O (T)) (m n : ℕ)
    (hq : (invariantFactorPoint A q).ker = invariantFactorKernel A U m)
    (hq' : (invariantFactorPoint A q').ker = invariantFactorKernel A U n)
    (u : T) (hu : u ∈ U) (l : T →ₗ[O] O) (hl : l u = 1)
    (a : ℤ) (ha : (p : ℤ)^(m-n) ∣ a) :
    ∃ f : B ⟶ C, IsMonHom f ∧ q ≫ f = ((𝟙 (invariantFactorSource A))^a) ≫ q' := by
  apply invariantFactor_descend_integer A q q' a
  intro x hx
  have h : x ∈ invariantFactorKernel A U m := by
    rw [← hq,AddMonoidHom.mem_ker]
    exact hx
  rw [← AddMonoidHom.mem_ker, hq']
  exact (invariantFactorKernel_scalar_iff A U u hu l hl m n a).mpr ha x h

section DistinctFactors

variable [IsCommMonObj A] (d : FirstLevel A p)
variable (Y : ℕ → ClosedVariety) [∀ n, GrpObj (Y n)]
variable (q : ∀ n, invariantFactorSource A ⟶ Y n)
variable [∀ n, IsMonHom (q n)]
variable (U : Submodule ℤ_[p] (Integral A p))
  [Module.IsTorsionFree ℤ_[p] (Integral A p ⧸ U)]
variable (hq : ∀ n, (invariantFactorPoint A (q n)).ker = invariantFactorKernel A U n)

include d hq
omit [Module.IsTorsionFree ℤ_[p] (Integral A p ⧸ U)] in
private theorem invariantFactor_scalar_faithful (m : ℕ) (a b : ℤ)
    (eq : ((𝟙 (invariantFactorSource A))^a) ≫ q m =
      ((𝟙 (invariantFactorSource A))^b) ≫ q m) : a = b := by
  let i : Index := .inl 0
  let v := d.basis i
  let l := d.basis.coord i
  have vl : l v = 1 := by simp [l,v,Module.Basis.coord_apply]
  have kill (x : Points A) : p^m • ((a-b) • x) = 0 := by
    apply invariantFactorKernel_killed A U m
    rw [← hq, AddMonoidHom.mem_ker]
    have h := congrArg (fun f => invariantFactorLift A x ≫ f) eq
    simp only [← Category.assoc, GrpObj.comp_zpow, Category.comp_id,
      ← invariantFactorLift_zsmul] at h
    rw [sub_smul, map_sub, sub_eq_zero]
    exact congrArg Additive.ofMul h
  have zero (k : ℕ) : (p : ℤ)^k ∣ (p : ℤ)^m * (a-b) := by
    apply integer_torsion_test A v l vl
    rw [mul_smul, ← Int.natCast_pow, Nat.cast_smul_eq_nsmul]
    exact kill _
  have e : (((p : ℤ)^m * (a-b) : ℤ) : O) = 0 := by
    apply PadicInt.ext_of_toZModPow.mp
    intro k
    rw [map_zero,map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_pow]
    exact zero k
  have h := Int.cast_eq_zero.mp e
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
    (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)))

variable [∀ n, Flat (q n).left] [∀ n, IsFinite (q n).left] [∀ n, Surjective (q n).left]
  [∀ n, IsReduced (pullback (q n).left (q n).left)]
  [∀ n, IsSeparated (Y n).hom] [∀ n, LocallyOfFiniteType (Y n).hom]

/-- A round trip which equals an integer power map pays the entire
depth gap in the coefficient of that power map. -/
theorem invariantFactor_round_trip_divisibility (sc : scalarEndomorphisms A)
    (hne : U ≠ ⊥) (hproper : U ≠ ⊤) {m n : ℕ}
    (f : Y m ⟶ Y n) (g : Y n ⟶ Y m) [IsMonHom f] [IsMonHom g]
    (c : ℤ) (eq : f ≫ g = (𝟙 (Y m))^c) :
    (p : ℤ)^(max m n - min m n) ∣ c := by
  obtain ⟨a,ha,ea⟩ := invariantFactor_quotient_map A (q m) (q n) f sc d U m n
    (hq m) (hq n) hne hproper
  obtain ⟨b,hb,eb⟩ := invariantFactor_quotient_map A (q n) (q m) g sc d U n m
    (hq n) (hq m) hne hproper
  have comp : ((𝟙 (invariantFactorSource A))^(a*b)) ≫ q m =
      ((𝟙 (invariantFactorSource A))^c) ≫ q m := by
    calc
      _ = ((𝟙 (invariantFactorSource A))^a) ≫ (((𝟙 (invariantFactorSource A))^b) ≫ q m) := by
        rw [← Category.assoc, GrpObj.comp_zpow, Category.comp_id, ← zpow_mul]
      _ = q m ≫ f ≫ g := by rw [← eb, ← Category.assoc, ← ea, Category.assoc]
      _ = _ := by rw [eq,GrpObj.comp_zpow,Category.comp_id,GrpObj.zpow_comp,Category.id_comp]
  have hc := invariantFactor_scalar_faithful A d Y q U hq m (a*b) c comp
  rw [← hc]
  rcases le_total m n with h | h
  · rw [max_eq_right h,min_eq_left h]
    exact hb.trans (dvd_mul_left b a)
  · rw [max_eq_left h,min_eq_right h]
    exact ha.trans (dvd_mul_right a b)

/-- The presented factors at different depths are geometrically
nonisomorphic as groups. -/
theorem invariantFactor_iso_depth (sc : scalarEndomorphisms A)
    (hne : U ≠ ⊥) (hproper : U ≠ ⊤) {m n : ℕ}
    (e : Y m ≅ Y n) [IsMonHom e.hom] : m = n := by
  have h := invariantFactor_round_trip_divisibility A d Y q U hq sc hne hproper
    e.hom e.inv 1 (by rw [e.hom_inv_id,zpow_one])
  by_contra ne
  have pos : 1 ≤ max m n - min m n := by omega
  have div : (p : ℤ) ∣ 1 := by
    exact (show (p : ℤ) ∣ (p : ℤ)^(max m n - min m n) from by
      simpa only [pow_one] using pow_dvd_pow (p : ℤ) pos).trans h
  exact (show Prime (p : ℤ) from Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).not_isUnit
    (isUnit_of_dvd_one div)

/-- The first `N+1` factors require at least `N+1` geometric classes. -/
theorem invariantFactor_class_count (sc : scalarEndomorphisms A)
    (hne : U ≠ ⊥) (hproper : U ≠ ⊤) (N : ℕ) {I : Type*} [Fintype I]
    (cls : Fin (N+1) → I)
    (sep : ∀ i j, cls i = cls j → ∃ e : Y i.val ≅ Y j.val, IsMonHom e.hom) :
    N+1 ≤ Fintype.card I := by
  have injective : Function.Injective cls := by
    intro i j eq
    obtain ⟨e,he⟩ := sep i j eq
    let := he
    exact Fin.ext (invariantFactor_iso_depth A d Y q U hq sc hne hproper e)
  simpa using Fintype.card_le_of_injective cls injective

end DistinctFactors

section ActualCut

attribute [local instance] absoluteGalois projection_proper

private def factorCutAxisCoord (i j : Index) : invariantFactorSource A ⟶ patch A ⊤ :=
  if j = i then
    intoTop A (𝟙 (baseExt A)) (Category.id_comp (projection A))
  else intoTop A (projection A ≫ liftPoint A 0)
    (by change (projection A ≫ liftPoint A 0) ≫ projection A = projection A
        rw [Category.assoc, lift_snd, Category.comp_id])

private def factorCutAxis (i : Index) : invariantFactorSource A ⟶ totalObject A :=
  fourLift (Y := fun _ => patch A ⊤) (factorCutAxisCoord A i)

private theorem factorCutAxis_coord (i j : Index) :
    (factorCutAxis A i).left ≫ totalCoord A j =
      if j = i then 𝟙 _ else projection A ≫ liftPoint A 0 := by
  rw [totalCoord, ← Category.assoc, ← Over.comp_left]
  have eq := four_lift_proj (Y := fun _ => patch A ⊤) (factorCutAxisCoord A i) j
  have ea := congrArg (fun f : invariantFactorSource A ⟶ patch A ⊤ =>
    f.left ≫ (⊤ : (baseExt A).Opens).ι) eq
  refine ea.trans ?_
  by_cases h : j = i
  · rw [factorCutAxisCoord,if_pos h,if_pos h]
    change (𝟙 _ ≫ (baseExt A).topIso.inv) ≫ (⊤ : (baseExt A).Opens).ι = _
    rw [Category.assoc,Scheme.toIso_inv_ι,Category.comp_id]
  · rw [factorCutAxisCoord,if_neg h,if_neg h]
    change ((projection A ≫ liftPoint A 0) ≫ (baseExt A).topIso.inv) ≫
      (⊤ : (baseExt A).Opens).ι = _
    rw [Category.assoc,Scheme.toIso_inv_ι,Category.comp_id]

private theorem factorCutAxis_eval (i : Index) (x : Points A) :
    invariantFactorLift A x ≫ factorCutAxis A i = orderedPoint A (Pi.single i x) := by
  apply ordered_ext
  intro j
  rw [Over.comp_left, Category.assoc, factorCutAxis_coord, ordered_eval, invariantFactorLift_left]
  by_cases h : j = i
  · subst j
    rw [if_pos rfl, Pi.single_eq_same]
    exact Category.comp_id (liftPoint A x)
  · rw [if_neg h, Pi.single_eq_of_ne h, ← Category.assoc, lift_snd]
    exact Category.id_comp (liftPoint A 0)

variable (d : FirstLevel A p) (m k : ℕ) (i : Index)
local notation "H" => principalFrame A d.basis
local notation "Y" => closedOrbit A d (H) m

/-- The geometric surface map defining the height-`k` cut at absolute
depth `m`. The multiplication coordinate restricts its kernel to
height `k`. -/
def invariantFactor_cut_map : invariantFactorSource A ⟶ (Y) ⊗ invariantFactorSource A :=
  lift (factorCutAxis A i ≫ forwardOver A d (H) m)
    (Over.homMk (affineMap A (p^k) 0) (affine_over A (p^k) 0))

theorem invariantFactor_cut_map_finite :
    IsFinite (invariantFactor_cut_map A d m k i).left := by
  let π := snd (Y) (invariantFactorSource A)
  have pY : IsProper (Y).hom := orbit_proper A d (H) m
  have : IsProper π.left := by
    change IsProper (pullback.snd (Y).hom (invariantFactorSource A).hom)
    infer_instance
  have h : (invariantFactor_cut_map A d m k i).left ≫ π.left = affineMap A (p^k) 0 := by
    rw [← Over.comp_left]
    exact congrArg (fun f : invariantFactorSource A ⟶ invariantFactorSource A => f.left)
      (CartesianMonoidalCategory.lift_snd _ _)
  have : IsFinite ((invariantFactor_cut_map A d m k i).left ≫ π.left) :=
    h ▸ multiplication_finite A d k
  exact IsFinite.of_comp _ π.left

/-- The finite arrow to the actual closed image of the surface cut. -/
def invariantFactor_cut_image : ClosedVariety :=
  Over.mk ((invariantFactor_cut_map A d m k i).left.imageι ≫ ((Y) ⊗ invariantFactorSource A).hom)

def invariantFactor_cut_projection : invariantFactorSource A ⟶ invariantFactor_cut_image A d m k i :=
  Over.homMk ((invariantFactor_cut_map A d m k i).left.toImage) (by
    let f := invariantFactor_cut_map A d m k i
    change f.left.toImage ≫ f.left.imageι ≫ _ = _
    rw [← Category.assoc, Scheme.Hom.toImage_imageι]
    exact (invariantFactor_cut_map A d m k i).w)

theorem invariantFactor_cut_projection_finite :
    IsFinite (invariantFactor_cut_projection A d m k i).left := by
  let f := (invariantFactor_cut_map A d m k i).left
  have : IsFinite f := invariantFactor_cut_map_finite A d m k i
  have : IsFinite (f.toImage ≫ f.imageι) := by rw [Scheme.Hom.toImage_imageι]; infer_instance
  exact IsFinite.of_comp f.toImage f.imageι

theorem invariantFactor_cut_projection_surjective :
    Surjective (invariantFactor_cut_projection A d m k i).left := by
  let f := (invariantFactor_cut_map A d m k i).left
  have : IsFinite f := invariantFactor_cut_map_finite A d m k i
  have : IsFinite f.toImage := invariantFactor_cut_projection_finite A d m k i
  change Surjective f.toImage
  exact surjective_of_isDominant_of_isClosed_range _ f.toImage.isClosedMap.isClosed_range

/-- The origin fibre on the image is precisely one coordinate of the
actual absorbed height-`k` kernel. -/
theorem invariantFactor_cut_projection_zero (x : Points A) :
    invariantFactorLift A x ≫ invariantFactor_cut_projection A d m k i =
      invariantFactorLift A 0 ≫ invariantFactor_cut_projection A d m k i ↔
      Pi.single i x ∈ orbitKernel A d.basis (H) m ∧ p^k • x = 0 := by
  let f := invariantFactor_cut_map A d m k i
  have fac : (invariantFactor_cut_projection A d m k i).left ≫ f.left.imageι = f.left :=
    f.left.toImage_imageι
  have eqImage (u v : closedOrigin ⟶ invariantFactorSource A) :
      u ≫ invariantFactor_cut_projection A d m k i =
        v ≫ invariantFactor_cut_projection A d m k i ↔ u ≫ f = v ≫ f := by
    constructor
    · intro h
      apply Over.OverMorphism.ext
      have a := congrArg (fun t => t.left ≫ f.left.imageι) h
      simpa only [Over.comp_left, Category.assoc, fac] using a
    · intro h
      apply Over.OverMorphism.ext
      apply (cancel_mono f.left.imageι).mp
      simpa only [Over.comp_left, Category.assoc, fac] using congrArg (fun t => t.left) h
  rw [eqImage]
  have fstEq (y : Points A) :
      invariantFactorLift A y ≫ f ≫ fst _ _ =
        (pointProjection A d (H) m (Pi.single i y)).toMul := by
    rw [show f ≫ fst _ _ = factorCutAxis A i ≫ forwardOver A d (H) m from
      CartesianMonoidalCategory.lift_fst _ _, ← Category.assoc, factorCutAxis_eval,point_projection_map]
    rfl
  have sndEq (y : Points A) :
      (invariantFactorLift A y ≫ f ≫ snd _ _).left = liftPoint A (p^k • y) := by
    rw [show f ≫ snd _ _ =
      Over.homMk (affineMap A (p^k) 0) (affine_over A (p^k) 0) from
      CartesianMonoidalCategory.lift_snd _ _, Over.comp_left, invariantFactorLift_left]
    change liftPoint A y ≫ affineMap A (p^k) 0 = _
    rw [affine_eval, add_zero]
  constructor
  · intro h
    have a := congrArg (· ≫ fst (Y) (invariantFactorSource A)) h
    have b := congrArg (fun t => (t ≫ snd (Y) (invariantFactorSource A)).left) h
    rw [Category.assoc,Category.assoc,fstEq,fstEq,Pi.single_zero,map_zero] at a
    rw [Category.assoc,Category.assoc,sndEq,sndEq,nsmul_zero] at b
    refine ⟨?_,lift_inj A b⟩
    rw [← exact_kernel A d (H) m,AddMonoidHom.mem_ker]
    exact congrArg Additive.ofMul a
  · rintro ⟨ha,hb⟩
    apply CartesianMonoidalCategory.hom_ext <;> rw [Category.assoc,Category.assoc]
    · rw [fstEq,fstEq,Pi.single_zero,map_zero]
      rw [← exact_kernel A d (H) m,AddMonoidHom.mem_ker] at ha
      exact congrArg Additive.toMul ha
    · apply Over.OverMorphism.ext
      rw [sndEq,sndEq,hb,nsmul_zero]

end ActualCut

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
