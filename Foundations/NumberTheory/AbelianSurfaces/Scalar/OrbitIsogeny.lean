/- Ravel Project, various models
The isogeny sequence forced by failure of a Galois comparison.
Finite kernels, restriction action and the two multiplication identities
are constructed before any algebraic quotient is used. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IsogenyTargets
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti Matrix TraceComparison Topology Filter
open scoped CategoryTheory.MonObj
noncomputable section
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (b : Module.Basis Index ℤ_[p] (Integral A p))
  (H : Subgroup Galois)

theorem kernel_finite (n : ℕ) : Set.Finite (orbitKernel A b H n : Set (Quad A)) := by
  let eval : Four (ZMod (p^n)) → Quad A := fun M i => ∑ j, (M i j).val • (b j).val n
  apply (Set.finite_range eval).subset
  intro x hx
  obtain ⟨X,_,rfl⟩ := orbit_matrix A b H n x hx
  refine ⟨X.map (PadicInt.toZModPow n),?_⟩
  funext i
  rw [matrixPoints,Tate.synth_level]
  rfl

def quotientAction (n : ℕ) : H →* AddMonoid.End (orbitQuotient A b H n) where
  toFun g := QuotientAddGroup.map _ _ (diagonalAction A g.val) (orbit_stable A b H n g · ·)
  map_one' := by
    apply AddMonoidHom.ext
    intro y
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (orbitKernel A b H n) y
    change projectOrbit A b H n (diagonalAction A 1 x) = projectOrbit A b H n x
    congr 1
    funext i
    change action A 1 (x i) = _
    rw [map_one]; rfl
  map_mul' g h := by
    apply AddMonoidHom.ext
    intro y
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (orbitKernel A b H n) y
    change projectOrbit A b H n (diagonalAction A (g.val*h.val) x) =
      projectOrbit A b H n (diagonalAction A g.val (diagonalAction A h.val x))
    congr 1
    funext i
    change action A (g.val*h.val) (x i) = _
    rw [map_mul]; rfl

theorem quotient_local (n : ℕ) (y : orbitQuotient A b H n) (g : H) :
    ∀ᶠ h in 𝓝 g, quotientAction A b H n h y = quotientAction A b H n g y := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (orbitKernel A b H n) y
  have s : ∀ᶠ h in 𝓝 g, ∀ i, action A h.val (x i) = action A g.val (x i) :=
    eventually_all.mpr (fun i => (continuous_subtype_val.tendsto g).eventually
      (point_orbit A g.val (x i)))
  filter_upwards [s] with h eq
  exact congrArg (projectOrbit A b H n) (funext eq)

theorem reverse_equivariant (n : ℕ) (g : H) (y : orbitQuotient A b H n) :
    reverseOrbit A b H n (quotientAction A b H n g y) =
      diagonalAction A g.val (reverseOrbit A b H n y) := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (orbitKernel A b H n) y
  change p^n • diagonalAction A g.val x = diagonalAction A g.val (p^n • x)
  rw [map_nsmul]

theorem failure_depths (sc : scalarGeometry A) (fail : ¬ allComparisons A b) :
    ∃ K : Subgroup Galois, IsOpen (K : Set Galois) ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧
        ∀ i j, i < j → ¬ geometricReturn A b K (s j) (s i) := by
  classical
  have bad : ¬ uniformFrames A b := fun h => fail (compare_frames A b h)
  unfold uniformFrames at bad
  push Not at bad
  obtain ⟨K,fin,miss⟩ := bad
  have no : ¬ ∃ a : Fin 16 → K, (gram (fun i => matrixAction b (action A) (a i))).det ≠ 0 := by
    simpa using miss
  let N := K.topologicalClosure
  have : N.FiniteIndex := Subgroup.finiteIndex_of_le K.le_topologicalClosure
  have op : IsOpen (N : Set Galois) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ isClosed_closure
  have noN : ¬ ∃ a : Fin 16 → N, (gram (fun i => matrixAction b (action A) (a i))).det ≠ 0 := by
    rintro ⟨a,ha⟩
    apply no
    let R := matrixAction b (action A)
    have cover : ∀ g : N, R g ∈ spinSpan A b K := by
      intro g
      have c : IsClosed (R ⁻¹' (spinSpan A b K : Set (Four ℚ_[p]))) :=
        (spinSpan A b K).closed_of_finiteDimensional.preimage (continuous_rational A b)
      have le : (K : Set Galois) ⊆ R ⁻¹' (spinSpan A b K : Set (Four ℚ_[p])) :=
        fun x hx => Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩
      exact closure_minimal le c (show g.val ∈ closure (K : Set Galois) from g.property)
    have top : spinSpan A b K = ⊤ := by
      apply top_unique
      intro M _
      obtain ⟨v,rfl⟩ := (full (fun i => R (a i)) (by simp [Index]) ha).2 M
      change (∑ i, v i • R (a i)) ∈ spinSpan A b K
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (cover _)
    have sel := select_words _ top
    rw [show Fintype.card Index * Fintype.card Index = 16 by simp [Index]] at sel
    exact sel
  obtain ⟨s,mono,sep⟩ := separated_depths A b N sc noN
  exact ⟨N,op,s,mono,sep⟩

/-- Failure of any of the three comparisons selects a single open
subgroup and infinitely many depths, no two realizable on one target. -/
theorem failure_sequence (sc : scalarGeometry A) (fail : ¬ allComparisons A b) :
    ∃ K : Subgroup Galois, IsOpen (K : Set Galois) ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧
        (∀ i, Set.Finite (orbitKernel A b K (s i) : Set (Quad A))) ∧
        ∀ i j, i < j → ∀ Y : ClosedVariety, ∀ [GrpObj Y] [IsCommMonObj Y],
          ¬ (presentsOrbit A b K (s i) Y ∧ presentsOrbit A b K (s j) Y) := by
  obtain ⟨N,op,s,mono,sep⟩ := failure_depths A b sc fail
  refine ⟨N,op,s,mono,fun i => kernel_finite A b N _,?_⟩
  intro i j lt Y _ _ both
  exact sep i j lt (same_target A b N Y both.2 both.1)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
