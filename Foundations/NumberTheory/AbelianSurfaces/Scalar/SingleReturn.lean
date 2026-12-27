/- Ravel Project, various models
One return, at any two different depths, forces the whole rational
Tate algebra. No cofinal returns or a bounded catalogue are used. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PisotTate
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti TraceComparison CategoryTheory AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj
noncomputable section
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (b : Module.Basis Index ℤ_[p] (Integral A p))
  (H : Subgroup Galois)

theorem matrix_congruence {n : ℕ} {Y X : Four ℤ_[p]}
    (e : matrixPoints A b n Y = matrixPoints A b n X) :
    ∃ Z : Four ℤ_[p], Y = X + (p : ℤ_[p])^n • Z := by
  have div (i j : Index) : (p : ℤ_[p])^n ∣ (Y-X) i j := by
    rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker,
      Matrix.sub_apply,map_sub,sub_eq_zero]
    have h := coord_eq b n (Tate.synth b (Y i)) (Tate.synth b (X i)) (congrFun e i) j
    rwa [synth_row,synth_row] at h
  choose Z hZ using div
  refine ⟨Matrix.of Z,?_⟩
  rw [add_comm,← sub_eq_iff_eq_add]
  exact Matrix.ext hZ

theorem one_layer_full (m : ℕ)
    (layer : ∀ X : Four ℤ_[p],
      matrixPoints A b (m+1) ((p : ℤ_[p])^m • X) ∈ orbitKernel A b H (m+1)) :
    spinSpan A b H = ⊤ := by
  let D := deepAlgebra (integralDual b (action A)) H
  let S := (inside D).toSubmodule
  have le : (⊤ : Submodule ℤ_[p] (Four ℤ_[p])) ≤ S ⊔ maximalIdeal ℤ_[p] • ⊤ := by
    intro X _
    obtain ⟨Y,hy,e⟩ := orbit_matrix A b H (m+1) _ (layer X)
    obtain ⟨Z,rfl⟩ := matrix_congruence A b e
    have t : X + (p : ℤ_[p]) • Z ∈ S := by
      apply inside_cancel D _ m
      rw [smul_add,smul_smul,← pow_succ]
      rw [← action_span] at hy
      exact hy
    refine Submodule.mem_sup.mpr ⟨_,t,_,Submodule.smul_mem_smul
      (show (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p] by
        rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.subset_span rfl)
      (show -Z ∈ (⊤ : Submodule ℤ_[p] (Four ℤ_[p])) from trivial),?_⟩
    rw [smul_neg,add_neg_cancel_right]
  have sat : (⊤ : Submodule ℤ_[p] (Four ℤ_[p])) ≤ S :=
    Submodule.le_of_le_smul_of_le_jacobson_bot
      (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson _) le
  have unit (i j : Index) : Matrix.single i j (1 : ℚ_[p]) ∈ spinSpan A b H := by
    have h := sat (show Matrix.single i j (1 : ℤ_[p]) ∈
      (⊤ : Submodule ℤ_[p] (Four ℤ_[p])) from trivial)
    change (Matrix.single i j (1 : ℤ_[p])).map (algebraMap ℤ_[p] ℚ_[p]) ∈ D.toSubmodule at h
    rw [← action_span]
    simpa using h
  apply top_unique
  intro X _
  rw [Matrix.matrix_eq_sum_single X]
  apply Submodule.sum_mem; intro i _
  apply Submodule.sum_mem; intro j _
  simpa [Matrix.smul_single] using (spinSpan A b H).smul_mem (X i j) (unit i j)

/-- One return forces the whole span as soon as the geometric maps on points are scalar;
nothing about the scheme endomorphisms is used beyond that. -/
theorem one_return_full_of_geometry (sg : scalarGeometry A) {n m : ℕ} (lt : m < n)
    (r : geometricReturn A b H n m) : spinSpan A b H = ⊤ :=
  one_layer_full A b H m (return_at_depth A b H sg r lt le_rfl)

theorem one_return_full (sc : scalarEndomorphisms A) {n m : ℕ} (lt : m < n)
    (r : geometricReturn A b H n m) : spinSpan A b H = ⊤ :=
  one_return_full_of_geometry A b H (scalar_on_points A sc) lt r

variable (d : FirstLevel A p)
abbrev principalOrbit (n : ℕ) := closedOrbit A d (principalFrame A d.basis) n

theorem one_collision (sc : scalarEndomorphisms A) {n m : ℕ} (lt : m < n)
    (e : principalOrbit A d n ≅ principalOrbit A d m) [IsMonHom e.hom] :
    uniformFrames A d.basis :=
  (uniform_iff_principal A d.basis).mpr (one_return_full A d.basis _ sc lt
    (isomorphic_return A d.basis _ (orbit_presented A d _ n) (orbit_presented A d _ m) e))

theorem every_depth_distinct (sc : scalarEndomorphisms A) (bad : ¬ allComparisons A d.basis) :
    ∀ m n : ℕ, m < n → ∀ e : principalOrbit A d n ≅ principalOrbit A d m, ¬ IsMonHom e.hom :=
  fun _ _ lt e _ => bad (compare_frames A d.basis (one_collision A d sc lt e))

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
