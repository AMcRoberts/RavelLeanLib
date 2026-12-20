/- Ravel Project, various models
Surjectivity of multiplication on geometric points by stabilization
of closed images and irreducibility. No tangent or degree formula. -/
import Mathlib
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

variable {M X : Type} [AddCommGroup M] (p : ℕ)

theorem finite_power_kernel (finite : Set.Finite {x : M | p • x = 0}) (n : ℕ) :
    Set.Finite {x : M | p^n • x = 0} := by
  induction n with
  | zero => simp
  | succ n ih =>
    have fibre (y : M) (_ : y ∈ {z : M | p^n • z = 0}) :
        Set.Finite {x : M | p • x = y} := by
      by_cases hit : ∃ x : M, p • x = y
      · obtain ⟨x,rfl⟩ := hit
        apply (finite.image (fun t => t + x)).subset
        intro z hz
        exact ⟨z-x,by rw [Set.mem_ofPred_eq,smul_sub,show p • z = _ from hz,sub_self],sub_add_cancel _ _⟩
      · have e : {x : M | p • x = y} = ∅ := Set.eq_empty_of_forall_notMem fun x hx => hit ⟨x,hx⟩
        rw [e]; exact Set.finite_empty
    apply (ih.biUnion fibre).subset
    intro x h
    rw [Set.mem_ofPred_eq,pow_succ,mul_smul] at h
    exact Set.mem_biUnion (show p • x ∈ {z : M | p^n • z = 0} from h) rfl

variable [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X] [IrreducibleSpace X] [QuasiSober X]

/-- A dense family of geometric points suffices. We only need that
multiplication and its translates have closed images on these points. -/
theorem divide_of_closed_images (point : M → X) (dense : DenseRange point)
    (finite : Set.Finite {x : M | p • x = 0})
    (realized : ∀ n : ℕ, ∀ t : M, ∃ Z : TopologicalSpace.Closeds X,
      ∀ x, point x ∈ Z ↔ ∃ y, p^n • y + t = x) :
    Function.Surjective (fun x : M => p • x) := by
  classical
  choose Z mem using realized
  let D (n : ℕ) : TopologicalSpace.Closeds X :=
    ⟨closure (Set.range fun x : M => point (p^n • x)),isClosed_closure⟩
  obtain ⟨C,⟨n,rfl⟩,minimal⟩ :=
    wellFounded_lt.has_min (Set.range D) (Set.range_nonempty D)
  have dec : D (n+1) ≤ D n := by
    apply closure_mono
    rintro _ ⟨x,rfl⟩
    exact ⟨p • x,by dsimp only; rw [pow_succ,mul_smul]⟩
  have stable : D n ≤ D (n+1) :=
    le_of_eq (dec.eq_or_lt.resolve_right (minimal _ ⟨n+1,rfl⟩)).symm
  have cover (x : M) : ∃ k : {x : M // p^n • x = 0}, point x ∈ Z 1 k.val := by
    have sub : D (n+1) ≤ Z (n+1) 0 := by
      apply closure_minimal _ (Z (n+1) 0).isClosed
      rintro _ ⟨y,rfl⟩
      exact (mem _ _ _).mpr ⟨y,add_zero _⟩
    have m : point (p^n • x) ∈ D n := subset_closure (Set.mem_range_self x)
    obtain ⟨y,hy⟩ := (mem _ _ _).mp (sub (stable m))
    rw [add_zero,pow_succ,mul_smul] at hy
    refine ⟨⟨x-p • y,by rw [smul_sub,hy,sub_self]⟩,(mem _ _ _).mpr ⟨y,?_⟩⟩
    simp
  have : Finite {x : M // p^n • x = 0} := (finite_power_kernel p finite n).to_subtype
  let U := ⋃ k : {x : M // p^n • x = 0}, (Z 1 k.val : Set X)
  have closed : IsClosed U := isClosed_iUnion_of_finite fun k => (Z 1 k.val).isClosed
  have all : genericPoint X ∈ U := by
    apply closure_minimal _ closed (dense (genericPoint X))
    rintro _ ⟨x,rfl⟩
    exact Set.mem_iUnion.mpr (cover x)
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp all
  have onto (x : M) := (mem 1 k.val x).mp
    ((genericPoint_specializes (point x)).mem_closed (Z 1 k.val).isClosed hk)
  intro x
  obtain ⟨y,hy⟩ := onto (x+k.val)
  exact ⟨y,by simpa using hy⟩
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
