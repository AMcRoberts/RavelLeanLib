/- Ravel Project, various models
Two discrete occurrence criteria. The first uses a finite joint
eigenspace, the second uses a complete family of spherical sums and
has no dimension hypothesis. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.DiscreteOccurrence
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Discrete
open scoped InnerProductSpace
noncomputable section
variable {G H T : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (π : G →* Module.End ℂ H)

def joint (J : T → Type) [∀ t, Fintype (J t)] (g : ∀ t, J t → G)
    (c : T → ℂ) : Submodule ℂ H where
  carrier := {x | ∀ t, ∑ i, π (g t i) x = c t • x}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy t
    simp only [map_add,Finset.sum_add_distrib,hx t,hy t,smul_add]
  smul_mem' := by
    intro a x hx t
    simp only [map_smul,← Finset.smul_sum,hx t,smul_comm a]

variable [CompleteSpace H]

theorem joint_occurs (unitary : ∀ g x y, ⟪π g x,π g y⟫_ℂ = ⟪x,y⟫_ℂ)
    (cont : ∀ g, Continuous (π g)) (J : T → Type) [∀ t, Fintype (J t)]
    (g : ∀ t, J t → G) (c : T → ℂ) [FiniteDimensional ℂ (joint π J g c)]
    (x : H) (hx : ∀ t, ∑ i, π (g t i) x = c t • x) (nz : x ≠ 0) :
    ∃ v ∈ joint π J g c, v ≠ 0 ∧ cyclic π v ≤ cyclic π x ∧ irreducible π (cyclic π v) := by
  apply occurs π unitary cont (joint π J g c) _ x hx nz
  intro V _ stableV y hy t
  have e := congrArg V.starProjection (hy t)
  rw [map_sum,map_smul] at e
  simpa only [projection_commutes π unitary V stableV] using e

omit [CompleteSpace H] in
/-- The unaveraged translation formula forces each K-fixed vector
orthogonal to x to be orthogonal to its whole cyclic subspace. -/
theorem perpendicular (unitary : ∀ g x y, ⟪π g x,π g y⟫_ℂ = ⟪x,y⟫_ℂ)
    (K : Subgroup G) (x : H)
    (J : G → Type) [∀ g, Fintype (J g)] [∀ g, Nonempty (J g)]
    (rep : ∀ g, J g → K) (c : G → ℂ)
    (eig : ∀ g, ∑ i, π ((rep g i).val*g) x = c g • x)
    (y : H) (fix : ∀ k ∈ K, π k y = y) (orth : ⟪y,x⟫_ℂ = 0)
    (g : G) : ⟪y,π g x⟫_ℂ = 0 := by
  have e (i : J g) : ⟪y,π ((rep g i).val*g) x⟫_ℂ = ⟪y,π g x⟫_ℂ := by
    have h := unitary (rep g i).val y (π g x)
    rw [fix _ (rep g i).property] at h
    rw [map_mul,Module.End.mul_apply,h]
  have h := congrArg (fun z => ⟪y,z⟫_ℂ) (eig g)
  simp only [inner_sum,e,Finset.sum_const,Finset.card_univ,inner_smul_right,
    orth,mul_zero] at h
  rw [← Nat.cast_smul_eq_nsmul ℂ,smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast Fintype.card_ne_zero (α := J g))

/-- A unitary cyclic spherical eigenvector already lies in a closed
irreducible summand when the double coset equations run over G. -/
theorem spherical_occurs (unitary : ∀ g x y, ⟪π g x,π g y⟫_ℂ = ⟪x,y⟫_ℂ)
    (cont : ∀ g, Continuous (π g)) (K : Subgroup G)
    (x : H) (nz : x ≠ 0) (fix : ∀ k ∈ K, π k x = x)
    (J : G → Type) [∀ g, Fintype (J g)] [∀ g, Nonempty (J g)]
    (rep : ∀ g, J g → K) (c : G → ℂ)
    (eig : ∀ g, ∑ i, π ((rep g i).val*g) x = c g • x) :
    irreducible π (cyclic π x) := by
  have gen := generator π x
  refine ⟨fun h => nz (by rwa [h,Submodule.mem_bot] at gen),
    Submodule.isClosed_topologicalClosure _,cyclic_stable π cont x,?_⟩
  intro V sub closed inv
  by_cases hx : x ∈ V
  · exact Or.inr (le_antisymm sub (cyclic_le π x V closed inv hx))
  let : CompleteSpace V := closed.completeSpace_coe
  let y := V.starProjection x
  have mem : y ∈ V := V.starProjection_apply_mem x
  have fixed (k) (hk : k ∈ K) : π k y = y := by
    unfold y
    rw [← projection_commutes π unitary V inv,fix k hk]
  let r := ⟪x,y⟫_ℂ / ⟪x,x⟫_ℂ
  let z := y - r • x
  have zm : z ∈ cyclic π x := (cyclic π x).sub_mem (sub mem) ((cyclic π x).smul_mem r gen)
  have zf (k) (hk : k ∈ K) : π k z = z := by
    rw [show z = y - r • x from rfl,map_sub,map_smul,fixed k hk,fix k hk]
  have zo : ⟪z,x⟫_ℂ = 0 := by
    apply inner_eq_zero_symm.mp
    rw [show z = y - r • x from rfl,inner_sub_right,inner_smul_right]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (inner_self_ne_zero.mpr nz)).symm
  have le : cyclic π x ≤ (Submodule.span ℂ {z})ᗮ := by
    apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_orthogonal _)
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (perpendicular π unitary K x J rep c eig z zf zo g)
  have yz : y = r • x := sub_eq_zero.mp (inner_self_eq_zero.mp
    (le zm z (Submodule.mem_span_singleton_self z)))
  have rz : r = 0 := by
    by_contra rn
    exact hx (by simpa [yz,inv_smul_smul₀ rn] using V.smul_mem r⁻¹ mem)
  have ox : x ∈ Vᗮ := by
    have h : x - y ∈ Vᗮ := V.sub_starProjection_mem_orthogonal x
    simpa [yz,rz] using h
  have orth := cyclic_le π x Vᗮ V.isClosed_orthogonal (perp_stable π unitary V inv) ox
  left
  exact bot_unique fun v hv => inner_self_eq_zero.mp (orth (sub hv) v hv)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Discrete
