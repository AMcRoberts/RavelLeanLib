/- Ravel Project, various models
The full generalized primary, prop:native-taylor-augmentation.
The smallest Frobenius power covering the dimension suffices. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TaylorAugmentation

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Taylor
open Module
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]

def joint (z : Slot → Kˣ) (T : Bool → Module.End K M) (w : Weyl) :=
  ⨅ i, (T i).genEigenspace (value z w i) ⊤

def depth (d : ℕ) := Nat.clog 3 d

theorem depth_spec (d k : ℕ) : depth d ≤ k ↔ d ≤ 3^k :=
  Nat.clog_le_iff_le_pow (by decide)

variable [FiniteDimensional K M]
theorem joint_bound (z : Slot → Kˣ) (T : Bool → Module.End K M) (w : Weyl)
    (x : M) (hx : x ∈ joint z T w) (i : Bool) :
    ∃ m ≤ 3^(depth (finrank K M)), ((T i - value z w i • 1)^m : Module.End K M) x = 0 := by
  refine ⟨finrank K M,(depth_spec _ _).mp le_rfl,?_⟩
  have h := (Module.End.genEigenspace_le_genEigenspace_finrank (T i) (value z w i) ⊤)
    ((show joint z T w ≤ (T i).genEigenspace (value z w i) ⊤ from iInf_le _ i) hx)
  rw [Module.End.genEigenspace_nat] at h
  exact h

variable [CharP K 3] [DecidableEq K]
theorem select_joint (z : Slot → Kˣ) (hz : Function.Injective z)
    (T : Bool → Module.End K M) (w : Weyl) (x : M) (hx : x ∈ joint z T w) :
    projection z T (depth (finrank K M)) others x = if w = 1 then x else 0 :=
  project_chamber z hz T _ w x (joint_bound z T w x hx)

theorem projection_primary (z : Slot → Kˣ) (hz : Function.Injective z)
    (T : Bool → Module.End K M) (support : (⨆ w, joint z T w) = ⊤) :
    let P := projection z T (depth (finrank K M)) others
    LinearMap.range P = joint z T 1 ∧ P * P = P := by
  intro P
  have fixed (x) (hx : x ∈ joint z T 1) : P x = x :=
    (select_joint z hz T 1 x hx).trans (if_pos rfl)
  have lands : ⊤ ≤ (joint z T 1).comap P := by
    rw [← support]
    apply iSup_le
    intro w x hx
    change P x ∈ joint z T 1
    by_cases e : w = 1
    · subst w; rwa [fixed x hx]
    · rw [show P x = 0 from (select_joint z hz T w x hx).trans (if_neg e)]
      exact Submodule.zero_mem _
  constructor
  · exact le_antisymm (by rintro _ ⟨x,rfl⟩; exact lands (Submodule.mem_top (x := x)))
      (fun x hx => ⟨x,fixed x hx⟩)
  · apply LinearMap.ext
    intro x
    exact fixed (P x) (lands Submodule.mem_top)

/-- Construct the chamber data from support on the selected central
orbit and Weyl transport of the two joint generalized eigenspaces. -/
noncomputable def fromPrimary (ρ : Weyl →* Module.End K M)
    (z : Slot → Kˣ) (hz : Function.Injective z) (T : Bool → Module.End K M)
    (support : (⨆ w, joint z T w) = ⊤)
    (moveSpace : ∀ w, (joint z T 1).map (ρ w) = joint z T w) : OrbitData K M where
  action := ρ
  C := joint z T 1
  roots := z
  simple := hz
  T := T
  k := depth (finrank K M)
  block := by
    apply top_unique
    rw [← support]
    apply iSup_le
    intro w
    rw [← moveSpace w]
    rintro _ ⟨x,hx,rfl⟩
    exact Submodule.subset_span ⟨w,x,hx,rfl⟩
  jet w x hx := joint_bound z T w _ (by rw [← moveSpace w]; exact ⟨x,hx,rfl⟩)

end Foundations.NumberTheory.AbelianSurfaces.Scalar.Taylor
