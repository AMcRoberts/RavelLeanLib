/- Ravel Project, various models
Discrete occurrence by a minimal joint eigenspace in a closed invariant
subspace. The ambient space may have continuous spectrum. -/
import Mathlib

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Discrete
open Module
open scoped InnerProductSpace
noncomputable section
variable {G H : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (π : G →* Module.End ℂ H)

def stable (V : Submodule ℂ H) := ∀ g, ∀ x ∈ V, π g x ∈ V

theorem perp_stable (unitary : ∀ g x y, ⟪π g x,π g y⟫_ℂ = ⟪x,y⟫_ℂ)
    (V : Submodule ℂ H) (inv : stable π V) : stable π Vᗮ := by
  intro g x hx y hy
  have e := unitary g (π g⁻¹ y) x
  rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply] at e
  exact e.trans (hx _ (inv g⁻¹ y hy))

theorem projection_commutes (unitary : ∀ g x y, ⟪π g x,π g y⟫_ℂ = ⟪x,y⟫_ℂ)
    (V : Submodule ℂ H) [V.HasOrthogonalProjection] (inv : stable π V)
    (g : G) (x : H) : V.starProjection (π g x) = π g (V.starProjection x) := by
  apply V.eq_starProjection_of_mem_orthogonal (inv _ _ (V.starProjection_apply_mem x))
  rw [← map_sub]
  exact perp_stable π unitary V inv _ _ (V.sub_starProjection_mem_orthogonal x)

def cyclic (x : H) : Submodule ℂ H :=
  (Submodule.span ℂ (Set.range (fun g => π g x))).topologicalClosure

theorem generator (x : H) : x ∈ cyclic π x :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1,by simp⟩)

theorem cyclic_le (x : H) (V : Submodule ℂ H) (closed : IsClosed (V : Set H))
    (inv : stable π V) (hx : x ∈ V) : cyclic π x ≤ V := by
  apply Submodule.topologicalClosure_minimal _ _ closed
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  exact inv g x hx

theorem cyclic_stable (cont : ∀ g, Continuous (π g)) (x : H) : stable π (cyclic π x) := by
  intro g
  change cyclic π x ≤ (cyclic π x).comap (π g)
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.mpr
    rintro _ ⟨h,rfl⟩
    change π g (π h x) ∈ cyclic π x
    rw [← Module.End.mul_apply,← map_mul]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g*h,rfl⟩)
  · exact (Submodule.isClosed_topologicalClosure _).preimage (cont g)

def irreducible (V : Submodule ℂ H) : Prop :=
  V ≠ ⊥ ∧ IsClosed (V : Set H) ∧ stable π V ∧
    ∀ W : Submodule ℂ H, W ≤ V → IsClosed (W : Set H) → stable π W → W = ⊥ ∨ W = V

variable [CompleteSpace H]

/-- This is a closed subrepresentation, with the original joint
eigenconditions retained by the new cyclic vector. -/
theorem occurs (unitary : ∀ g x y, ⟪π g x,π g y⟫_ℂ = ⟪x,y⟫_ℂ)
    (cont : ∀ g, Continuous (π g)) (D : Submodule ℂ H) [FiniteDimensional ℂ D]
    (project : ∀ V : Submodule ℂ H, ∀ [V.HasOrthogonalProjection],
       stable π V → ∀ x ∈ D, V.starProjection x ∈ D)
    (x : H) (hx : x ∈ D) (nz : x ≠ 0) :
    ∃ v ∈ D, v ≠ 0 ∧ cyclic π v ≤ cyclic π x ∧ irreducible π (cyclic π v) := by
  classical
  let good (n : ℕ) := ∃ U : Submodule ℂ H,
    U ≤ cyclic π x ∧ IsClosed (U : Set H) ∧ stable π U ∧
    (∃ y ∈ U ⊓ D, y ≠ (0:H)) ∧ finrank ℂ (U ⊓ D : Submodule ℂ H) = n
  have ex : ∃ n, good n := ⟨_,cyclic π x,le_rfl,Submodule.isClosed_topologicalClosure _,
    cyclic_stable π cont x,⟨x,⟨generator π x,hx⟩,nz⟩,rfl⟩
  obtain ⟨U,ux,uc,ui,⟨v,hv,nv⟩,dim⟩ := Nat.find_spec ex
  have vu := cyclic_le π v U uc ui hv.1
  have stableV := cyclic_stable π cont v
  refine ⟨v,hv.2,nv,vu.trans ux,?_,Submodule.isClosed_topologicalClosure _,stableV,?_⟩
  · intro e
    have m := generator π v
    rw [e,Submodule.mem_bot] at m
    exact nv m
  intro W wv wc wi
  by_cases eq : W = cyclic π v
  · exact Or.inr eq
  have outside : v ∉ W := fun h => eq (le_antisymm wv (cyclic_le π v W wc wi h))
  have wu := wv.trans vu
  have cut : W ⊓ D < U ⊓ D := lt_of_le_not_ge (inf_le_inf_right _ wu)
    (fun h => outside ((show W ⊓ D ≤ W from inf_le_left) (h hv)))
  let : CompleteSpace W := wc.completeSpace_coe
  have pv : W.starProjection v = 0 := by
    by_contra bad
    have small : good (finrank ℂ (W ⊓ D : Submodule ℂ H)) :=
      ⟨W,wu.trans ux,wc,wi,⟨_,⟨W.starProjection_apply_mem v,project W wi v hv.2⟩,bad⟩,rfl⟩
    have lt := Submodule.finrank_lt_finrank_of_lt cut
    rw [dim] at lt
    exact Nat.find_min ex lt small
  have perp := W.sub_starProjection_mem_orthogonal v
  rw [pv,sub_zero] at perp
  have orth := cyclic_le π v Wᗮ W.isClosed_orthogonal (perp_stable π unitary W wi) perp
  left
  apply bot_unique
  intro u hu
  exact inner_self_eq_zero.mp (orth (wv hu) u hu)

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Discrete
