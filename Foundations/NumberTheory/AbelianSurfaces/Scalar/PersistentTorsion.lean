/- Ravel Project, various models
Failure at any finite extension is witnessed by one fixed p-torsion
tuple at every depth of the principal tower. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PisotTorsion
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti TraceComparison CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj
noncomputable section
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "D" => orbitKernel A d.basis (H)

theorem killed_tuple (x : Quad A) (kill : p • x = 0) :
    ∃ X : Four ℤ_[p], matrixPoints A d.basis 1 X = x := by
  let y (i : Index) := Tate.prolong d.divide d.right (x i) (congrFun kill i)
  refine ⟨Matrix.of fun i j => d.basis.repr (y i) j,?_⟩
  funext i
  exact congrArg (fun t : Integral A p => t.val 1) (d.basis.sum_repr (y i))

def axial (i j : Index) : Quad A := Pi.single i (d.roots j)

theorem axial_killed (i j : Index) : p • axial A d i j = 0 := by
  funext k
  by_cases h : k = i
  · subst k; simp [axial,d.killed]
  · simp [axial,Pi.single_eq_of_ne h]

theorem axial_cover {m : ℕ} (all : ∀ i j, axial A d i j ∈ (D) m)
    (x : Quad A) (kill : p • x = 0) : x ∈ (D) m := by
  choose r hr using fun i => d.span (x i) (congrFun kill i)
  have e : x = ∑ i, ∑ j, (r i j).val • axial A d i j := by
    funext k
    rw [Finset.sum_apply,Finset.sum_eq_single k]
    · rw [Finset.sum_apply,← hr k]
      exact Finset.sum_congr rfl fun j _ => by simp [axial]
    · intro i _ h
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun j _ => by simp [axial,Pi.single_eq_of_ne (Ne.symm h)]
    · simp
  rw [e]
  exact AddSubgroup.sum_mem _ fun i _ => AddSubgroup.sum_mem _ fun j _ =>
    AddSubgroup.nsmul_mem _ (all i j) _

theorem axial_iff :
    uniformFrames A d.basis ↔ ∀ i j, ∃ m : ℕ, axial A d i j ∈ (D) m := by
  constructor
  · intro all i j
    obtain ⟨X,hX⟩ := killed_tuple A d _ (axial_killed A d i j)
    obtain ⟨m,hm⟩ := hits_of_mem A d.basis (H) X (by
      rw [(uniform_iff_principal A d.basis).mp all]; trivial)
    exact ⟨m+1,hX ▸ hm 1⟩
  · intro all
    choose depth hd using all
    let k := Finset.univ.sup (fun ij : Index × Index => depth ij.1 ij.2)
    have h (i j : Index) : axial A d i j ∈ (D) (k+1) :=
      kernel_mono A d.basis (H)
        (le_trans (Finset.le_sup (f := fun ij : Index × Index => depth ij.1 ij.2)
          (Finset.mem_univ (i,j))) (Nat.le_succ k)) (hd i j)
    apply (uniform_iff_principal A d.basis).mpr
    apply one_layer_full A d.basis (H) k
    intro X
    rw [shift_points]
    exact axial_cover A d h _ (by
      funext i
      change p • (Tate.synth d.basis (X i)).val 1 = 0
      simpa only [pow_one] using Tate.torsion (Tate.synth d.basis (X i)) 1)

theorem persistent_iff :
    ¬ uniformFrames A d.basis ↔
      ∃ i j, ∀ m, pointProjection A d (H) m (axial A d i j) ≠ 0 := by
  rw [axial_iff]
  push Not
  have e (m : ℕ) (x : Quad A) : pointProjection A d (H) m x ≠ 0 ↔ x ∉ (D) m := by
    rw [← exact_kernel A d (H) m]; rfl
  simp only [e]

theorem kernel_drop (n : ℕ) (x : Quad A) :
    x ∈ (D) n ↔ ∃ y ∈ (D) (n+1), p • y = x := by
  constructor
  · intro h
    induction h using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨g,rfl⟩ := hx
      exact ⟨_,AddSubgroup.subset_closure (Set.mem_range_self g),funext (snapshot_down A d.basis n g.val)⟩
    | zero => exact ⟨0,AddSubgroup.zero_mem _,smul_zero _⟩
    | add _ _ _ _ a b =>
      obtain ⟨v,hv,rfl⟩ := a
      obtain ⟨w,hw,rfl⟩ := b
      exact ⟨_,AddSubgroup.add_mem _ hv hw,smul_add _ _ _⟩
    | neg _ _ a =>
      obtain ⟨v,hv,rfl⟩ := a
      exact ⟨_,AddSubgroup.neg_mem _ hv,smul_neg _ _⟩
  · rintro ⟨y,hy,rfl⟩
    induction hy using AddSubgroup.closure_induction with
    | mem y h =>
      obtain ⟨g,rfl⟩ := h
      exact AddSubgroup.subset_closure ⟨g,(funext (snapshot_down A d.basis n g.val)).symm⟩
    | zero => rw [smul_zero]; exact AddSubgroup.zero_mem _
    | add _ _ _ _ a b => rw [smul_add]; exact AddSubgroup.add_mem _ a b
    | neg _ _ a => rw [smul_neg]; exact AddSubgroup.neg_mem _ a

theorem adjacent_return (n : ℕ) (all : ∀ i j, axial A d i j ∈ (D) (n+1)) :
    geometricReturn A d.basis (H) (n+1) n := by
  let f : Quad A →+ orbitQuotient A d.basis (H) n :=
    (projectOrbit A d.basis (H) n).comp (p • AddMonoidHom.id (Quad A))
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective ((D) n) y
    have e : p • (fun i => d.divide (x i)) = x := funext fun i => d.right (x i)
    exact ⟨_,congrArg (projectOrbit A d.basis (H) n) e⟩
  have ker : (D) (n+1) = f.ker := by
    ext x
    change _ ↔ projectOrbit A d.basis (H) n (p • x) = 0
    rw [project_zero,kernel_drop A d n]
    constructor
    · intro h; exact ⟨x,h,rfl⟩
    rintro ⟨y,hy,eq⟩
    have h := axial_cover A d all (x-y) (by rw [smul_sub,eq,sub_self])
    simpa using ((D) (n+1)).add_mem h hy
  let e := QuotientAddGroup.liftEquiv ((D) (n+1)) onto ker
  refine ⟨e,fun i j => ?_⟩
  have row (x : Points A) :
      corner A (throughOrbit A d.basis (H) (n+1) n e) i j x =
      p^(n+1) • ((Pi.single j x : Quad A) i) := by
    change (p^n • (p • (Pi.single j x : Quad A))) i = _
    rw [pow_succ,mul_smul]; rfl
  by_cases h : i = j
  · subst j
    exact ⟨affineMap A (p^(n+1)) 0,affine_over _ _ _,fun x => by
      rw [affine_eval,add_zero,row,Pi.single_eq_same]⟩
  · exact ⟨affineMap A 0 0,affine_over _ _ _,fun x => by
      rw [affine_eval,row,Pi.single_eq_of_ne h,smul_zero,zero_smul,add_zero]⟩

theorem eventual_return_iff (sc : scalarEndomorphisms A) :
    uniformFrames A d.basis ↔
    ∀ᶠ n in atTop, geometricReturn A d.basis (H) (n+1) n := by
  constructor
  · intro h
    have a (i j : Index) : ∀ᶠ n in atTop, axial A d i j ∈ (D) (n+1) := by
      obtain ⟨m,hm⟩ := (axial_iff A d).mp h i j
      filter_upwards [eventually_ge_atTop m] with n hn
      exact kernel_mono A d.basis (H) (hn.trans (Nat.le_succ _)) hm
    exact (eventually_all.mpr (fun i => eventually_all.mpr (a i))).mono (fun n => adjacent_return A d n)
  · intro h
    obtain ⟨n,r⟩ := h.exists
    exact (uniform_iff_principal A d.basis).mpr (one_return_full A _ _ sc (Nat.lt_succ_self n) r)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
