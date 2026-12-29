import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceUnconditionalModularity

/-! Continuity of the specific unramified profile, with the finite
and infinite factors distinguished. The shear test uses the same mark
and the same finite level as the section construction. -/
namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts
open Scalar Scalar.Betti Scalar.Places Scalar.Cusp ATG LocalHecke
open Filter Topology NumberField Matrix
open scoped Classical NumberField.AdeleRing
noncomputable section
variable {A : Surface.Variety} (M : Model A) (bad : Finset Place)

theorem profile_locally_constant : IsLocallyConstant (globalProfile M bad) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have c : Continuous (fun y : FiniteG => x⁻¹*y) := continuous_const.mul continuous_id
  have near : ∀ᶠ y in 𝓝 x, x⁻¹*y ∈ Places.integralLevel ℚ :=
    ((integralLevel_isOpen ℚ).preimage c).mem_nhds (by
      change x⁻¹*x ∈ Places.integralLevel ℚ
      rw [inv_mul_cancel]
      exact Subgroup.one_mem _)
  exact near.mono fun y h => by
    simpa only [mul_inv_cancel_left] using globalProfile_right_K M bad x h

theorem profile_range_countable : (Set.range (globalProfile M bad)).Countable := by
  have := finite_countable ℚ
  have := group_countable 𝔸ᶠ[ℚ]
  have := QuotientGroup.discreteTopology (integralLevel_isOpen ℚ)
  have : Countable (FiniteG ⧸ Places.integralLevel ℚ) := countable_of_Lindelof_of_discrete
  let F (u : FiniteG ⧸ Places.integralLevel ℚ) := globalProfile M bad u.out
  apply (Set.countable_range F).mono
  rintro _ ⟨b,rfl⟩
  let u : FiniteG ⧸ Places.integralLevel ℚ := QuotientGroup.mk b
  have mem : u.out⁻¹*b ∈ Places.integralLevel ℚ := QuotientGroup.eq.mp (Quotient.out_eq' u)
  refine ⟨u,?_⟩
  simpa only [F,mul_inv_cancel_left] using (globalProfile_right_K M bad u.out mem).symm

theorem profile_ne_zero (b : FiniteG) : globalProfile M bad b ≠ 0 := by
  unfold globalProfile
  apply finprod_ne_zero
  intro w
  let u := placeParams M bad w
  change phi w u.1 u.2.1 u.2.2 (projAt w b) ≠ 0
  unfold phi borelChar
  exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ u.1.ne_zero)
    (zpow_ne_zero _ u.2.1.ne_zero)) (zpow_ne_zero _ u.2.2.ne_zero)

private theorem upper_phi (w : LocalHecke.Prime) (a b c : ℂˣ)
    (r : LocalField w) (d : GSp (LocalField w)) :
    phi w a b c (upper r 0 * d) = phi w a b c d := by
  have mem : upper r 0 ∈ localB w := by
    change upperMatrix r 0 (.inl 1) (.inl 0) = 0 ∧
      (∀ i j, upperMatrix r 0 (.inr i) (.inl j) = 0) ∧
      upperMatrix r 0 (.inr 0) (.inr 1) = 0
    simp [upperMatrix]
  rw [phi_localB_mul w a b c ⟨_,mem⟩ d]
  have eq : borelChar w a b c ⟨_,mem⟩ = 1 := by
    change (a:ℂ) ^ ord w (upperMatrix r 0 (.inl 0) (.inl 0)) *
      (b:ℂ) ^ ord w (upperMatrix r 0 (.inl 1) (.inl 1)) * (c:ℂ) ^ ord w 1 = 1
    simp [upperMatrix,ord_one]
  rw [eq,one_mul]

theorem profile_shear (r : ℚ) (b : FiniteG) :
    globalProfile M bad ((finiteMap ℚ (upper r 0))⁻¹*b) = globalProfile M bad b := by
  have inv : (upper r 0)⁻¹ = upper (-r) 0 := by
    apply Subtype.ext
    refine Prod.ext (Units.ext ?_) (Units.ext ?_)
    · change upperMatrix (-r) (-0) = upperMatrix (-r) 0
      rw [neg_zero]
    rfl
  rw [← map_inv,inv,finiteMap,upper_change,map_zero]
  unfold globalProfile
  apply finprod_congr
  intro w
  let x := algebraMap ℚ 𝔸ᶠ[ℚ] (-r)
  have eq : projAt w (upper x 0) = upper (evAt w x) 0 := by
    rw [← map_zero (evAt w),← upper_change]
    apply Subtype.ext
    exact Prod.ext (Units.ext rfl) (Units.ext rfl)
  rw [map_mul,show projAt w (upper (algebraMap ℚ 𝔸ᶠ[ℚ] (-r)) 0) = _ from eq]
  exact upper_phi w _ _ _ _ _

/-- This conclusion concerns the specified profile at the marked frame.
It does not quantify over other realizations of the same eigenvalues. -/
theorem profile_frame (x y : ℝ) (f : sections (Places.integralLevel ℚ))
    (mark : f.val (point (origin x y)) = globalProfile M bad) :
    ¬ Continuous (fun a : Arch ℚ => f.val (point a) 1) := by
  obtain ⟨a,nz,mem⟩ := integral_shear _ (integralLevel_isOpen ℚ)
  apply weight_requires_shear _ f x y a nz mem
  · rw [mark,globalProfile_one]
  intro b
  rw [mark,profile_shear]

set_option maxHeartbeats 800000 in
private theorem fail_on_slice (K : Subgroup FiniteG) (f : sections K)
    (fail : ¬ Continuous (fun g : Arch ℚ => f.val (point g) 1)) :
    f ∉ analyticSections K ∧ ¬ Continuous (adelic K f) := by
  refine ⟨fun h => fail (Discrete.analytic_cont K ⟨f,h⟩ 1),?_⟩
  intro cont
  apply fail
  let incl : Arch ℚ → Global ℚ := fun a => (a,1)
  have hc : Continuous incl := continuous_id.prodMk continuous_const
  change Continuous (adelic K f ∘ incl)
  exact cont.comp hc

set_option maxHeartbeats 900000 in
theorem profile_extension (x y : ℝ) (xy : IndependentPair x y) :
    let f := extendSection (Places.integralLevel ℚ) xy (globalProfile_centralLaw M bad)
      (fun b _ hk => globalProfile_right_K M bad b hk)
    f ∉ analyticSections (Places.integralLevel ℚ) ∧
    ¬ Continuous (adelic (Places.integralLevel ℚ) f) := by
  intro f
  have mark : f.val (point (origin x y)) = globalProfile M bad :=
    funext (at_origin xy (globalProfile_centralLaw M bad))
  exact fail_on_slice _ f (profile_frame M bad x y f mark)

#print axioms profile_locally_constant
#print axioms profile_range_countable
#print axioms profile_ne_zero
#print axioms profile_frame
#print axioms profile_extension
end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts
