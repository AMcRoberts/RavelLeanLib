import Foundations.Substitutions.WilsonTick.FieldContinuumReferenceAction

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open scoped symmDiff

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

/-- `RecurrentLoops.copy_tel` for any two windows of the actual Wilson
history. When the two windows differ by two end bands that no
plaquette meets together, the relative action is the sum of the two
end actions, evaluated after the second window's exchange. -/
theorem held_framed_windows_action_difference_of_ends {β : ℝ} (β0 : 0 ≤ β)
    (H E B L R : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (eH : Disjoint E H) (bH : Disjoint B H) (lH : Disjoint L H) (rH : Disjoint R H)
    (ep : ∀ e : Tile a n, (0,e) ∉ E) (bp : ∀ e : Tile a n, (0,e) ∉ B)
    (lp : ∀ e : Tile a n, (0,e) ∉ L) (rp : ∀ e : Tile a n, (0,e) ∉ R)
    (ends : E ∆ B = L ∆ R)
    (apart : ∀ x ∈ L, ∀ y ∈ R, x.1.val+1 < y.1.val ∨ y.1.val+1 < x.1.val)
    (z : PairedHistory N a n) :
    let A := heldFramedMaskAction β H U
    let w := exchangeHeldFramedLinks H U B z
    A E z - A B z = A L w + A R w := by
  intro A w
  let D := E ∆ B
  have dH : Disjoint D H :=
    (Finset.disjoint_union_left.mpr ⟨eH,bH⟩).mono_left Finset.symmDiff_subset_union
  have dP (e : Tile a n) : (0,e) ∉ D := fun h =>
    (Finset.mem_symmDiff.mp h).elim (fun h => ep e h.1) (fun h => bp e h.1)
  have cancel := held_framed_mask_action_symmDiff β0 H D B U dH bH dP bp z
  rw [show D ∆ B = E by simp [D]] at cancel
  have cap := held_framed_mask_action_symmDiff β0 H L R U lH rH lp rp w
  have same := held_framed_mask_action_fixed_by_separated_end β H L R U rH rp apart w
  change A (L ∆ R) w = A L (exchangeHeldFramedLinks H U R w) + A R w at cap
  change A L (exchangeHeldFramedLinks H U R w) = A L w at same
  rw [same] at cap
  change A E z = A D w + A B z at cancel
  rw [show D = L ∆ R from ends,cap] at cancel
  exact sub_eq_iff_eq_add.mpr cancel

/-- Index windows of one route: `(i₀,i₁]` and `(j₀,j₁]` differ exactly by
the two end segments `(i₀,j₀]` and `(i₁,j₁]`, as in `RecurrentLoops.seg_tel`. -/
theorem route_index_windows_symmDiff {i₀ j₀ i₁ j₁ : ℕ}
    (h₀ : i₀ ≤ j₀) (h₁ : j₀ ≤ i₁) (h₂ : i₁ ≤ j₁) :
    Finset.Ioc i₀ i₁ ∆ Finset.Ioc j₀ j₁ = Finset.Ioc i₀ j₀ ∆ Finset.Ioc i₁ j₁ := by
  ext k
  simp only [Finset.mem_symmDiff,Finset.mem_Ioc]
  omega

/-- The same end decomposition for the actual addresses of the route,
read through any injective address map. -/
theorem route_address_windows_symmDiff {ι : Type*} [DecidableEq ι] (f : ℕ → ι)
    (inj : Function.Injective f) {i₀ j₀ i₁ j₁ : ℕ}
    (h₀ : i₀ ≤ j₀) (h₁ : j₀ ≤ i₁) (h₂ : i₁ ≤ j₁) :
    (Finset.Ioc i₀ i₁).image f ∆ (Finset.Ioc j₀ j₁).image f =
      (Finset.Ioc i₀ j₀).image f ∆ (Finset.Ioc i₁ j₁).image f := by
  rw [← Finset.image_symmDiff _ _ inj,← Finset.image_symmDiff _ _ inj,
    route_index_windows_symmDiff h₀ h₁ h₂]

end

end Foundations.Substitutions.WilsonTick
