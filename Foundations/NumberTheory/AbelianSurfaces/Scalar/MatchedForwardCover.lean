/- Ravel Project, various models
A geometric forward correspondence for the stabilized torsion part of a matched cut. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.MatchLeftover
import Foundations.NumberTheory.AbelianSurfaces.Scalar.DivisibleSplitting

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

open AlgebraicGeometry CategoryTheory CategoryTheory.CartesianMonoidalCategory Matrix Betti
open scoped CategoryTheory.MonObj CategoryTheory.MonoidalCategory BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)

local notation "H" => principalFrame A d.basis
local notation "Q" => projectOrbit A d.basis H
local notation "K" => orbitKernel A d.basis H
local notation "Y" => principalOrbit A d
local notation "C" => fullCut A d
local notation "T" => torsionQuad (p := p) A
local notation "q" => forwardOver A d H

/-- The kernel inclusion realizes the forward step by effective descent on
the actual geometric quotient. -/
theorem exists_matchedForward (m j : ℕ) : ∃ f : (Y) m ⟶ (Y) (m+j), (q) m ≫ f = (q) (m+j) := by
  apply descend_over
  intro S x y same
  apply test_shift A d H m x y same
  intro U z g hz
  let g' : (K) (m+j) := ⟨g.val,kernel_mono A d.basis H (Nat.le_add_right m j) g.property⟩
  have eq : (z ≫ y) ≫ shiftOver A d H m g = (z ≫ y) ≫ shiftOver A d H (m+j) g' := by
    apply (sourceCoords A U).injective
    rw [read_shift, read_shift]
  rw [← Category.assoc, ← Category.assoc, hz, eq, shift_cancel]

private def matchedForwardData (m j : ℕ) : {f : (Y) m ⟶ (Y) (m+j) // (q) m ≫ f = (q) (m+j)} :=
  Classical.indefiniteDescription _ (exists_matchedForward A d m j)

@[irreducible] def matchedForward (m j : ℕ) : (Y) m ⟶ (Y) (m+j) :=
  (matchedForwardData A d m j).val

set_option maxHeartbeats 500000 in
theorem matchedForward_factor (m j : ℕ) :
    (q) m ≫ matchedForward A d m j = (q) (m+j) := by
  unfold matchedForward
  exact (matchedForwardData A d m j).property

set_option maxHeartbeats 500000 in
private theorem matchedForward_test (m j : ℕ) {U : ClosedVariety} (x : U ⟶ totalObject A) :
    (x ≫ (q) m) ≫ matchedForward A d m j = x ≫ (q) (m+j) := by
  rw [Category.assoc, matchedForward_factor]

set_option maxHeartbeats 500000 in
instance matchedForward_hom (m j : ℕ) : IsMonHom (matchedForward A d m j) := by
  apply group_map_test
  apply binary_ext A d H m
  intro S x y
  rw [← Category.assoc, ← Category.assoc _ (_ ⊗ₘ _), lift_map]
  change ((x ≫ (q) m) * (y ≫ (q) m)) ≫ matchedForward A d m j =
    ((x ≫ (q) m) ≫ matchedForward A d m j) * ((y ≫ (q) m) ≫ matchedForward A d m j)
  rw [← MonObj.mul_comp, matchedForward_test, matchedForward_test, matchedForward_test,
    MonObj.mul_comp]

set_option maxHeartbeats 500000 in
private theorem forward_factor_read {m n : ℕ} (f : (Y) m ⟶ (Y) n) [IsMonHom f]
    (factor : (q) m ≫ f = (q) n) (v : Quad A) :
    quotientReading A d f ((Q) m v) = (Q) n v := by
  let es := geometricGroupEquiv A d H m
  let et := geometricGroupEquiv A d H n
  apply et.injective
  have eval : et (quotientReading A d f ((Q) m v)) =
      Additive.ofMul ((es ((Q) m v)).toMul ≫ f) :=
    et.apply_symm_apply _
  rw [eval]
  change Additive.ofMul ((quotientPoint A d H m ((Q) m v)).toMul ≫ f) =
    quotientPoint A d H n ((Q) n v)
  rw [quotient_point_eval, quotient_point_eval]
  apply congrArg Additive.ofMul
  change (orderedPoint A v ≫ (q) m) ≫ f = orderedPoint A v ≫ (q) n
  rw [Category.assoc, factor]

set_option maxHeartbeats 500000 in
theorem matchedForward_read (m j : ℕ) :
    quotientReading A d (matchedForward A d m j) = ptStepK A d m j := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective ((K) m) x
  exact forward_factor_read A d _ (matchedForward_factor A d m j) v

/-- Finiteness follows from the original finite quotient and its
surjectivity onto the source of the new arrow. -/
theorem matchedForward_finite (m j : ℕ) : IsFinite (matchedForward A d m j).left := by
  let f := (matchedForward A d m j).left
  have facBase : f ≫ ((Y) (m+j)).hom = ((Y) m).hom := (matchedForward A d m j).w
  have : IsProper (f ≫ ((Y) (m+j)).hom) := facBase.symm ▸ orbit_proper A d H m
  have : IsSeparated ((Y) (m+j)).hom := group_separated ((Y) (m+j))
  have : IsProper f := IsProper.of_comp f ((Y) (m+j)).hom
  apply (IsFinite.iff_isProper_and_locallyQuasiFinite f).mpr
  refine ⟨inferInstance, LocallyQuasiFinite.of_finite_preimage_singleton f ?_⟩
  intro y
  have eq : globalForward A d H m ≫ f = globalForward A d H (m+j) :=
    congrArg (fun t => t.left) (matchedForward_factor A d m j)
  have : IsFinite (globalForward A d H (m+j)) := global_finite A d H (m+j)
  have fin := (globalForward A d H (m+j)).finite_preimage_singleton y
  apply (fin.image (globalForward A d H m)).subset
  intro z hz
  obtain ⟨x,hx⟩ := global_onto A d H m z
  refine ⟨x,?_ ,hx⟩
  change globalForward A d H (m+j) x = y
  rw [← eq, Scheme.Hom.comp_apply, hx]
  exact hz

variable {M : ℕ} (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M)

-- The finite correspondence gives a positive matching on the actual torsion input.
theorem matchedForward_torsion (m j k : ℕ) (le : M+k ≤ m) (v : T k)
    (x : (C) (m+j) k) (same : x.val = (Q) (m+j) v.val) :
    quotientReading A d (matchedForward A d m j) (matchCut A d hm m j k le x).val = x.val := by
  rw [matchedForward_read,
    match_formula A d hm m j k le x (u := 0) (eventualKernel A d).zero_mem v.property
      (by rw [zero_add]; exact same.symm),
    smul_zero, zero_add, ptStepK_mk]
  exact same.symm

include hm in
/-- At fixed precision the correspondence picks a unique target among the
torsion images. This uses stabilization here, before choosing any gap. -/
theorem matchedForward_torsion_unique (m j k : ℕ) (le : M+k ≤ m) (v w : T k)
    (same : quotientReading A d (matchedForward A d m j) ((Q) m v.val) =
      quotientReading A d (matchedForward A d m j) ((Q) m w.val)) :
    (Q) m v.val = (Q) m w.val := by
  rw [matchedForward_read, ptStepK_mk, ptStepK_mk] at same
  have inK : v.val-w.val ∈ (K) (m+j) := (project_zero A d.basis H _ _).mp
    (by rw [map_sub, same, sub_self])
  have kill : p^k • (v.val-w.val) = 0 := by
    rw [smul_sub, show p^k • v.val = 0 from v.property,
      show p^k • w.val = 0 from w.property, sub_self]
  have enter := enter_all A d M hm k _ kill ⟨_,inK⟩
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact (project_zero A d.basis H _ _).mpr (kernel_mono A d.basis H le enter)

/-- The forward correspondence meets the matched graph exactly on the
torsion-image part of the source cut, even when the full frame is present. -/
theorem matchedForward_matches_iff_torsion (m j k : ℕ) (le : M+k ≤ m) (hj : 0 < j)
    (x : (C) (m+j) k) :
    quotientReading A d (matchedForward A d m j) (matchCut A d hm m j k le x).val = x.val ↔
      x.val ∈ (T k).map ((Q) (m+j)) := by
  constructor
  · intro same
    obtain ⟨u,hu,v,hv,ex⟩ := (full_cut_rep A d _ _ _).mp x.property
    rw [matchedForward_read, match_formula A d hm m j k le x ⟨_,hu⟩ hv ex,
      ptStepK_mk, ← ex, map_add, map_add, map_nsmul, add_right_cancel_iff] at same
    have hx : p^k • x.val = 0 := x.property
    rw [← ex, ← map_nsmul, smul_add, hv, add_zero, map_nsmul] at hx
    let y := (Q) (m+j) u
    have hkill : (p : ℤ)^k • y = 0 := by
      rw [← Int.natCast_pow, natCast_zsmul]
      exact hx
    have eq := rescale_inverse (p := p) j k hj y hkill
    rw [← Int.natCast_pow, natCast_zsmul, show p^j • y = y from same, sub_self, zsmul_zero] at eq
    refine ⟨v,hv,?_⟩
    rw [← ex, map_add, ← show y = (Q) (m+j) u from rfl, ← eq, zero_add]
  · rintro ⟨v,hv,e⟩
    exact matchedForward_torsion A d hm m j k le ⟨v,hv⟩ x e.symm


/-- Frame coordinates disappear at the common depth obtained by fixing the
precision k first. The two legs of this correspondence are actual maps. -/
def matchedCommonForward (m j k : ℕ) : (Y) m ⟶ (Y) (m+j+k) :=
  matchedForward A d m j ≫ matchedForward A d (m+j) k

instance matchedCommonForward_hom (m j k : ℕ) :
    IsMonHom (matchedCommonForward A d m j k) := by
  unfold matchedCommonForward
  infer_instance

theorem matchedCommonForward_factor (m j k : ℕ) :
    (q) m ≫ matchedCommonForward A d m j k = (q) (m+j+k) := by
  unfold matchedCommonForward
  rw [← Category.assoc, matchedForward_factor, matchedForward_factor]

theorem matchedCommonForward_read (m j k : ℕ) (v : Quad A) :
    quotientReading A d (matchedCommonForward A d m j k) ((Q) m v) = (Q) (m+j+k) v :=
  forward_factor_read A d _ (matchedCommonForward_factor A d m j k) v

/-- The common-depth correspondence covers the full matched graph after
adding the canonical return and the prescribed rescaled torsion lift. -/
theorem matched_common_depth_lift (m j k : ℕ) (le : M+k ≤ m) (x : (C) (m+j) k) :
    ∃ t : (T k).map ((Q) m),
      quotientReading A d (matchedCommonForward A d m j k) t.val =
        quotientReading A d (matchedForward A d (m+j) k) x.val ∧
      (matchCut A d hm m j k le x).val =
        backRead A d m j x.val + (t.val - p^j • t.val) := by
  obtain ⟨u,hu,v,hv,ex⟩ := (full_cut_rep A d _ _ _).mp x.property
  refine ⟨⟨(Q) m v, v,hv,rfl⟩,?_,?_⟩
  · rw [matchedCommonForward_read, ← ex, matchedForward_read, ptStepK_mk, map_add,
      (project_zero A d.basis H _ _).mpr hu, zero_add]
  · rw [match_formula A d hm m j k le x ⟨_,hu⟩ hv ex, ← ex, back_read, smul_add,
      map_add, map_add]
    simp only [map_nsmul]
    abel

private def matchedForwardKernelMap (m j : ℕ) : (K) (m+j) →+ (ptStepK A d m j).ker :=
  (((Q) m).comp ((K) (m+j)).subtype).codRestrict _
    (fun x => (project_zero A d.basis H _ _).mpr x.property)

private theorem matchedForwardKernelMap_onto (m j : ℕ) :
    Function.Surjective (matchedForwardKernelMap A d m j) := by
  rintro ⟨x,hx⟩
  obtain ⟨v,e⟩ := QuotientAddGroup.mk'_surjective ((K) m) x
  have e' : (Q) m v = x := e
  have hz : (Q) (m+j) v = 0 := by
    change ptStepK A d m j x = 0 at hx
    rw [← e', ptStepK_mk] at hx
    exact hx
  exact ⟨⟨v,(project_zero A d.basis H _ _).mp hz⟩,Subtype.ext e'⟩

/-- Over a stable window the geometric forward correspondence has a
fixed branch count for a fixed gap, from the actual orbit kernels. -/
theorem matchedForward_branch_count :
    ∃ M₀ r : ℕ, (r = 0 ↔ uniformFrames A d.basis) ∧
      ∀ n ≥ M₀, ∀ j, Nat.card (quotientReading A d (matchedForward A d (n+1) j)).ker =
        p^((16-r)*j) := by
  obtain ⟨M₀,r,iff,_,vol⟩ := tower_volume A d
  refine ⟨M₀,r,iff,fun n hn j => ?_⟩
  let f := matchedForwardKernelMap A d (n+1) j
  have hker : f.ker = ((K) (n+1)).addSubgroupOf ((K) (n+1+j)) := by
    ext x
    exact ⟨fun h => (project_zero A d.basis H _ _).mp (congrArg Subtype.val h),
      fun h => Subtype.ext ((project_zero A d.basis H _ _).mpr h)⟩
  have a := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker
  have hk : Nat.card f.ker = Nat.card ((K) (n+1)) := by
    rw [hker]
    exact Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe
      (kernel_mono A d.basis H (Nat.le_add_right (n+1) j))).toEquiv
  have e := Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f
      (matchedForwardKernelMap_onto A d (n+1) j)).toEquiv
  rw [e, hk, vol n hn j, mul_comm] at a
  have : Finite ((K) (n+1)) := kernel_finite A d.basis H _
  rw [matchedForward_read]
  exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos a).symm

/-- Summing an entire fibre and subtracting the sum at the origin scales
the target point by the branch count. This is the loss in the norm construction. -/
theorem matchedForward_branch_sum (m j : ℕ)
    [Fintype (quotientReading A d (matchedForward A d m j)).ker]
    (y : orbitQuotient A d.basis H m) :
    let B := (quotientReading A d (matchedForward A d m j)).ker
    (∑ z : B, (y + z.val)) - (∑ z : B, z.val) = Nat.card B • y := by
  dsimp only
  rw [Finset.sum_add_distrib, add_sub_cancel_right, Finset.sum_const, Finset.card_univ,
    Nat.card_eq_fintype_card]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
