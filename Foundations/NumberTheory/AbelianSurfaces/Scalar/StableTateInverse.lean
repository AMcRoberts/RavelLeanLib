/- Ravel Project, various models
The integral defect of the inverse forward arrow on the two actual
Tate directions. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TateModuleSplitting

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti
open scoped CategoryTheory.MonObj

noncomputable section

section Split
variable {R L L' S : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup L'] [Module R L'] [AddCommGroup S] [Module R S]

private theorem split_tate_inverse (e : ℕ) (F : L →ₗ[R] L') (B : L' →ₗ[R] L)
    (P : L →ₗ[R] S) (P' : L' →ₗ[R] S) (s : S →ₗ[R] L)
    (ps : ∀ x, P (s x) = x) (pf : ∀ x, P' (F x) = P x)
    (pb : ∀ x, P (B x) = e • P' x) (fb : ∀ x, F (B x) = e • x)
    (b : P'.ker → P.ker) (b_val : ∀ x, (b x).val = B x.val)
    (bij : Function.Bijective b) :
    (∀ y, y ∈ F.range ↔ ∃ z : P'.ker, y - F (s (P' y)) = e • z.val) ∧
    Function.Bijective (fun y => B y + (s (P' y) - e • s (P' y))) := by
  constructor
  · intro y
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨z,hz⟩ := bij.surjective
        ⟨x-s (P x), LinearMap.mem_ker.mpr (by rw [map_sub,ps,sub_self])⟩
      have eq : B z.val = x-s (P x) := (b_val z).symm.trans (congrArg Subtype.val hz)
      refine ⟨z,?_⟩
      rw [pf, ← map_sub, ← eq, fb]
    · rintro ⟨z,hz⟩
      refine ⟨B z.val + s (P' y),?_⟩
      rw [map_add,fb,← hz,sub_add_cancel]
  · let C (y : L') := B y + (s (P' y) - e • s (P' y))
    have proj (y : L') : P (C y) = P' y := by
      dsimp only [C]
      rw [map_add,map_sub,map_nsmul,pb,ps]
      abel
    change Function.Bijective C
    constructor
    · intro x y h
      have ep : P' x = P' y := by rw [← proj x,← proj y,h]
      have eb : B x = B y := by
        change B x + (s (P' x) - e • s (P' x)) = B y + (s (P' y) - e • s (P' y)) at h
        rw [ep] at h
        exact add_right_cancel h
      let u : P'.ker := ⟨x-y, LinearMap.mem_ker.mpr (by rw [map_sub,ep,sub_self])⟩
      have hu : b u = b 0 := by
        apply Subtype.ext
        rw [b_val,b_val]
        change B (x-y) = B 0
        rw [map_sub,eb,sub_self,map_zero]
      exact sub_eq_zero.mp (congrArg Subtype.val (bij.injective hu))
    · intro y
      let v := F (s (P y))
      have hp : P' v = P y := (pf _).trans (ps _)
      obtain ⟨z,hz⟩ := bij.surjective
        ⟨y-C v,LinearMap.mem_ker.mpr (by rw [map_sub,proj,hp,sub_self])⟩
      have bz : B z.val = y-C v := (b_val z).symm.trans (congrArg Subtype.val hz)
      have pz : P' z.val = 0 := LinearMap.mem_ker.mp z.property
      refine ⟨z.val+v,?_⟩
      dsimp only [C] at bz ⊢
      rw [map_add,map_add,pz,zero_add,bz]
      abel
end Split

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)

local notation "O" => ℤ_[p]
local notation "H" => principalFrame A d.basis
local notation "K" => orbitKernel A d.basis H
local notation "Q" => projectOrbit A d.basis H
local notation "Y" => orbitQuotient A d.basis H

/-- At a stabilized step the inverse forward arrow has a single
integrality condition on the kernel lattice. Replacing the stable
block of the canonical backward map by the identity yields an
integral bijection of Tate modules. -/
theorem stable_tate_one_step_inverse :
    ∃ N : ℕ, ∀ m ≥ N,
    ∃ s : StableTate A d →ₗ[O] Tate.ModuleAt p ((Y) m),
      let F := tateMap (ptStep A d m)
      let B := tateMap (ptBack A d m)
      let Sproj := tateStableProj A d (m+1)
      (∀ x, tateStableProj A d m (s x) = x) ∧
      (∀ y, y ∈ F.range ↔
        ∃ z : tateKernelSubmodule A d (m+1), y - F (s (Sproj y)) = p • z.val) ∧
      Function.Bijective (fun y => B y + (s (Sproj y) - p • s (Sproj y))) := by
  obtain ⟨M,_,_,_,back⟩ := tateBack_ker_bijective A d
  refine ⟨M+1,fun m hm => ?_⟩
  obtain ⟨s,hs,_⟩ := tate_exact_splits A d m
  refine ⟨s,hs,?_⟩
  let b (x : tateKernelSubmodule A d (m+1)) : tateKernelSubmodule A d m :=
    ⟨tateMap (ptBack A d m) x.val,by
      change tateStableProj A d m (tateMap (ptBack A d m) x.val) = 0
      rw [tateBack_stableProj,show tateStableProj A d (m+1) x.val = 0 from x.property,nsmul_zero]⟩
  exact split_tate_inverse p (tateMap (ptStep A d m)) (tateMap (ptBack A d m))
    (tateStableProj A d m) (tateStableProj A d (m+1)) s hs
    (tateStep_stableProj A d m) (tateBack_stableProj A d m)
    (fun x => Subtype.ext (funext fun k => pt_step_back A d m (x.val k)))
    b (fun _ => rfl) (back m hm)

/-- After saturation, the rectangle with backward gap `j` and forward
shift `a` is Cartesian on geometric points. The lift is constructed
by subtracting an actual orbit-kernel point. -/
theorem stable_tower_rectangle_points :
    ∃ N : ℕ, ∀ m ≥ N, ∀ a j : ℕ,
      ∀ (x : orbitQuotient A d.basis H (m+a+j)) (y : orbitQuotient A d.basis H m),
      ptBackK A d (m+a) j x = ptStepK A d m a y →
      ∃ v : Quad A, (Q) (m+a+j) v = x ∧ (Q) m (p^j • v) = y ∧
        ∀ w : Quad A, (Q) (m+a+j) w = x → (Q) m (p^j • w) = y →
          (Q) (m+j) w = (Q) (m+j) v := by
  obtain ⟨M,_,_,_,sat⟩ := kernel_saturated_pow A d
  refine ⟨M+1,fun m hm a j x y e => ?_⟩
  obtain ⟨u,eu⟩ := QuotientAddGroup.mk'_surjective ((K) (m+a+j)) x
  obtain ⟨t,et⟩ := QuotientAddGroup.mk'_surjective ((K) m) y
  change (Q) (m+a+j) u = x at eu
  change (Q) m t = y at et
  rw [← eu,← et,ptBackK_mk,ptStepK_mk] at e
  have diff : (p^j) • u - t ∈ (K) (m+a) := (project_zero A d.basis H _ _).mp
    (by rw [map_sub,e,sub_self])
  obtain ⟨b,hb,eb⟩ := (depth_drop A d (m+a) j _).mp diff
  let v := u-b
  have vf : (Q) (m+a+j) v = x := by
    rw [show v = u-b from rfl,map_sub,eu,(project_zero A d.basis H _ _).mpr hb,sub_zero]
  have vb : (Q) m (p^j • v) = y := by
    rw [show v = u-b from rfl,smul_sub,eb,sub_sub_cancel,et]
  refine ⟨v,vf,vb,fun w wf wb => ?_⟩
  have hf : w-v ∈ (K) (m+j+a) := by
    rw [Nat.add_right_comm m j a,← project_zero]
    rw [map_sub,wf,vf,sub_self]
  have hback : p^j • (w-v) ∈ (K) m := by
    rw [← project_zero,smul_sub,map_sub,wb,vb,sub_self]
  exact sub_eq_zero.mp (by
    rw [← map_sub,(project_zero A d.basis H _ _).mpr (sat m hm j a _ hf hback)])

/-- On the inverse image of the zero section of the fixed-base backward
map, the forward map has a unique inverse. A source point killed at
the fixed precision selects this branch without any additional
forward leg. -/
theorem stable_forward_zero_branch :
    ∃ N : ℕ, ∀ m ≥ N, ∀ a j : ℕ,
      ∀ v : Quad A, p^a • v ∈ (K) (m+j) →
        ∃! y : (Y) (m+a), ptBackK A d m a y = 0 ∧
          ptStepK A d (m+a) j y = (Q) (m+a+j) v := by
  obtain ⟨M,_,_,_,sat⟩ := kernel_saturated_pow A d
  refine ⟨M+1,fun m hm a j v hv => ?_⟩
  obtain ⟨w,hw,ew⟩ := (depth_drop A d (m+j) a _).mp hv
  have hw' : w ∈ (K) (m+a+j) := by rwa [Nat.add_right_comm]
  let u := v-w
  have eu : p^a • u = 0 := by
    change p^a • (v-w) = 0
    rw [smul_sub,ew,sub_self]
  have fu : (Q) (m+a+j) u = (Q) (m+a+j) v := by
    change (Q) (m+a+j) (v-w) = _
    rw [map_sub,(project_zero A d.basis H _ _).mpr hw',sub_zero]
  refine ⟨(Q) (m+a) u, ⟨?_,?_⟩,?_⟩
  · rw [ptBackK_mk,eu,map_zero]
  · rw [ptStepK_mk,fu]
  · rintro y ⟨bk,fw⟩
    obtain ⟨t,et⟩ := QuotientAddGroup.mk'_surjective ((K) (m+a)) y
    change (Q) (m+a) t = y at et
    rw [← et,ptBackK_mk,project_zero] at bk
    rw [← et,ptStepK_mk,← fu] at fw
    have hf : t-u ∈ (K) (m+a+j) := (project_zero A d.basis H _ _).mp
      (by rw [map_sub,fw,sub_self])
    have hb : p^a • (t-u) ∈ (K) m := by rw [smul_sub,eu,sub_zero]; exact bk
    have mem := sat m hm a j (t-u) hf hb
    apply sub_eq_zero.mp
    rw [← et,← map_sub,(project_zero A d.basis H _ _).mpr mem]

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
