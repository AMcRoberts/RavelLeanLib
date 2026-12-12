import Mathlib

/-! Canonical finite-sheet displacement energy. A nonidentity permutation
moves at least two sheets, so normalized squared basis displacement has a
positive gap. This is not the fractional survival mass of an overlap graph.
-/
namespace Foundations.Substitutions.ComponentActions.FinitePhaseEnergy

variable {X : Type*} [Fintype X] [DecidableEq X]

def moved (π : Equiv.Perm X) : Finset X := Finset.univ.filter (fun x => π x≠x)

noncomputable def energy (π : Equiv.Perm X) : ℝ :=
  2*(moved π).card/(Fintype.card X:ℝ)

theorem two_le_moved (π : Equiv.Perm X) (nontrivial : π≠1) : 2≤(moved π).card := by
  have exists_moved : ∃ x, π x≠x := by
    by_contra none
    push_neg at none
    apply nontrivial
    exact Equiv.ext none
  obtain ⟨x,different⟩ := exists_moved
  have next : π (π x)≠π x := fun equal => different (π.injective equal)
  have subset : ({x,π x}:Finset X)⊆moved π := by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · simp [moved,different]
    · simp [moved,next]
  have count := Finset.card_le_card subset
  simpa only [Finset.card_pair (Ne.symm different)] using count

theorem energy_gap (π : Equiv.Perm X) (nontrivial : π≠1) :
    4/(Fintype.card X:ℝ)≤energy π := by
  unfold energy
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have bound : (2:ℝ)≤((moved π).card:ℝ) := by exact_mod_cast two_le_moved π nontrivial
  linarith

@[simp] theorem energy_one : energy (1 : Equiv.Perm X)=0 := by simp [energy,moved]

theorem basis_displacement_sq (π : Equiv.Perm X) (x : X) :
    ‖EuclideanSpace.single (π x) (1:ℂ)-EuclideanSpace.single x (1:ℂ)‖^2=
      if π x=x then (0:ℝ) else 2 := by
  by_cases same : π x=x
  · simp [same]
  · simp [norm_sub_sq (𝕜 := ℂ),EuclideanSpace.inner_single_left,PiLp.norm_single,
      PiLp.single_apply,same,Ne.symm same]
    norm_num

/-- This energy is the normalized squared displacement of an
orthonormal sheet basis, not an analogy with a Hilbert-space quantity. -/
theorem energy_eq_basis_displacement (π : Equiv.Perm X) :
    energy π=(∑ x, ‖EuclideanSpace.single (π x) (1:ℂ)-EuclideanSpace.single x (1:ℂ)‖^2)/
      (Fintype.card X:ℝ) := by
  simp_rw [basis_displacement_sq]
  have sum : (∑ x, if π x=x then (0:ℝ) else 2)=∑ x∈moved π, (2:ℝ) := by
    rw [moved,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases same : π x=x <;> simp [same]
  rw [sum]
  simp only [energy,Finset.sum_const,nsmul_eq_mul]
  ring

theorem energy_zero_iff (π : Equiv.Perm X) : energy π=0 ↔ π=1 := by
  constructor
  · intro zero
    by_contra nontrivial
    have count : 2≤Fintype.card X := (two_le_moved π nontrivial).trans
      ((Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp))
    have positive : (0:ℝ)<Fintype.card X := by exact_mod_cast (show 0<Fintype.card X by omega)
    have bound := energy_gap π nontrivial
    rw [zero] at bound
    exact (not_le_of_gt (div_pos (by norm_num) positive)) bound
  · rintro rfl
    exact energy_one

/-- Relabelling the sheet basis conjugates the return permutation and
does not change its energy. This is an exact finite gauge invariance. -/
theorem energy_conjugation (π g : Equiv.Perm X) :
    energy (g.symm.trans (π.trans g))=energy π := by
  have support : moved (g.symm.trans (π.trans g))=(moved π).image g := by
    ext x
    constructor
    · intro hx
      simp only [moved,Finset.mem_filter,Finset.mem_univ,true_and] at hx
      have different : g (π (g.symm x))≠x := hx
      apply Finset.mem_image.mpr
      refine ⟨g.symm x,?_,g.apply_symm_apply x⟩
      simp only [moved,Finset.mem_filter,Finset.mem_univ,true_and]
      intro same
      exact different (by rw [same,g.apply_symm_apply])
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      have different : π y≠y := by simpa [moved] using hy
      simp only [moved,Finset.mem_filter,Finset.mem_univ,true_and]
      change g (π (g.symm (g y)))≠g y
      rw [g.symm_apply_apply]
      exact g.injective.ne different
  unfold energy
  rw [support,Finset.card_image_of_injective _ g.injective]

/-- A derived discrete gap turns convergence of this particular energy
into exact finite-time identity. No decay of geometric NC mass is assumed
to be decay of this energy. -/
theorem eventually_identity_of_energy_tendsto_zero [Nonempty X]
    (π : ℕ → Equiv.Perm X)
    (decay : Filter.Tendsto (fun n => energy (π n)) Filter.atTop (nhds 0)) :
    ∀ᶠ n in Filter.atTop, π n=1 := by
  have card : (0:ℝ)<Fintype.card X := by exact_mod_cast Fintype.card_pos
  have gap : (0:ℝ)<4/(Fintype.card X:ℝ) := div_pos (by norm_num) card
  filter_upwards [decay.eventually (gt_mem_nhds gap)] with n small
  by_contra nontrivial
  exact (not_le_of_gt small) (energy_gap (π n) nontrivial)

end Foundations.Substitutions.ComponentActions.FinitePhaseEnergy
