/- Ravel Project, various models
The Pisot two-tuple criterion. The depth of the two targets is chosen
before the surface. No extension-specific witnesses enter the statement. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TorsionSaturation
import Foundations.NumberTheory.AbelianSurfaces.Scalar.OrbitMotion
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti TraceComparison CategoryTheory AlgebraicGeometry Spin IntermediateField
open scoped CategoryTheory.MonObj
noncomputable section
attribute [local instance] absoluteGalois
variable {p : ℕ} [Fact p.Prime]
local notation "O" => ℤ_[p]
local notation "K" => ℚ_[p]

theorem fixed_precision (p : ℕ) [Fact p.Prime] (σ : PisotSpec.Subst 4) (h : σ.InvertiblePisot)
    (e : Fin 4 ≃ Index) (i j : Index) :
    let T := placedIncidence σ e
    ∃ k, goodDigits p k (T.map (Int.castRingHom ℤ_[p]))
      ((T + Matrix.single i j 1).map (Int.castRingHom ℤ_[p])) := by
  intro T
  obtain ⟨det,β,pisot⟩ := h
  apply digits_of_pair T β _ _ i j
  · unfold T placedIncidence; rwa [charpoly_reindex]
  · unfold T placedIncidence; rwa [det_reindex_self]

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  (b : Module.Basis Index ℤ_[p] (Integral A p))

def hitPair (k : ℕ) (T U : Four O) : Prop :=
  ∃ m : ℕ, matrixPoints A b k T ∈ orbitKernel A b (principalFrame A b) (m+k) ∧
    matrixPoints A b k U ∈ orbitKernel A b (principalFrame A b) (m+k)

theorem hit_iff_uniform (k : ℕ) (T U : Four O) (good : goodDigits p k T U) :
    hitPair A b k T U ↔ uniformFrames A b := by
  rw [uniform_iff_principal]
  let H := principalFrame A b
  constructor
  · rintro ⟨m,t,u⟩
    obtain ⟨X,x,ex⟩ := mem_of_hit A b H T t
    obtain ⟨Y,y,ey⟩ := mem_of_hit A b H U u
    rw [← action_span,digits_force T U X Y good ex ey _ x y]
    rfl
  · intro full
    obtain ⟨m,hm⟩ := hits_of_mem A b H T (by unfold H; rw [full]; trivial)
    obtain ⟨n,hn⟩ := hits_of_mem A b H U (by unfold H; rw [full]; trivial)
    exact ⟨max m n,kernel_mono A b H (Nat.add_le_add_right (le_max_left _ _) k) (hm k),
      kernel_mono A b H (Nat.add_le_add_right (le_max_right _ _) k) (hn k)⟩

theorem hit_iff_absolute (k : ℕ) (T U : Four O) (good : goodDigits p k T U) :
    hitPair A b k T U ↔
    ∀ H : Subgroup Galois, H.FiniteIndex → ∀ (E : Type) [Field E] (emb : K →+* E),
      Representation.IsIrreducible (underlying ((extend (matrixAction b (action A)) emb).comp
        H.subtype)) := by
  rw [hit_iff_uniform A b k T U good]
  exact ⟨fun h H _ E _ emb => absolute_from_frame A b h H emb,
    fun h => uniform_of_absolute A b (h _ (principal_finite A b) (AlgebraicClosure K)
      (algebraMap K (AlgebraicClosure K)))⟩

theorem principal_open : IsOpen (principalFrame A b : Set Galois) := by
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  filter_upwards [matrix_local A b 2 1] with g e
  exact ((congruence_iff A b 2 g 1).mpr e).trans (map_one _)

abbrev principalField := fixedField (principalFrame A b)

theorem principal_number : NumberField (principalField A b) := by
  have := (field_degree (principal_open A b)).1
  exact NumberField.of_module_finite ℚ _

theorem principal_group : (principalField A b).fixingSubgroup = principalFrame A b :=
  InfiniteGalois.fixingSubgroup_fixedField
    ⟨_,Subgroup.isClosed_of_isOpen _ (principal_open A b)⟩

variable (d : FirstLevel A p)
theorem pair_or_separation (sc : scalarEndomorphisms A) (k : ℕ) (T U : Four O)
    (good : goodDigits p k T U) :
    (hitPair A d.basis k T U ∧ allComparisons A d.basis) ∨
      ((∀ m, matrixPoints A d.basis k T ∉ orbitKernel A d.basis (principalFrame A d.basis) m) ∨
       (∀ m, matrixPoints A d.basis k U ∉ orbitKernel A d.basis (principalFrame A d.basis) m)) ∧
      (∀ m n, m < n → ∀ e : principalOrbit A d n ≅ principalOrbit A d m, ¬ IsMonHom e.hom) := by
  classical
  by_cases hit : hitPair A d.basis k T U
  · exact Or.inl ⟨hit,compare_frames A d.basis ((hit_iff_uniform A d.basis k T U good).mp hit)⟩
  right
  constructor
  · by_contra! h
    obtain ⟨⟨m,hm⟩,⟨n,hn⟩⟩ := h
    apply hit
    exact ⟨m+n,kernel_mono A d.basis _ (by omega : m ≤ m+n+k) hm,
      kernel_mono A d.basis _ (by omega : n ≤ m+n+k) hn⟩
  · intro m n lt e he
    exact hit ((hit_iff_uniform A d.basis k T U good).mpr (one_collision A d sc lt e))

theorem pisot_tate_transfer (p : ℕ) [Fact p.Prime] (σ : PisotSpec.Subst 4) (h : σ.InvertiblePisot)
    (e : Fin 4 ≃ Index) (i j : Index) :
    let M := placedIncidence σ e
    let T := M.map (Int.castRingHom ℤ_[p])
    let U := (M + Matrix.single i j 1).map (Int.castRingHom ℤ_[p])
    ∃ k, goodDigits p k T U ∧
      ∀ (X : Variety) [GrpObj X] [IsProper X.hom] [GeometricallyIntegral X.hom]
        (c : Module.Basis Index ℤ_[p] (Integral X p)),
      (hitPair X c k T U ↔
        ∀ H : Subgroup Galois, H.FiniteIndex → ∀ (E : Type) [Field E] (emb : ℚ_[p] →+* E),
          Representation.IsIrreducible (underlying ((extend (matrixAction c (action X)) emb).comp
            H.subtype))) ∧ (hitPair X c k T U → allComparisons X c) := by
  intro M T U
  obtain ⟨k,good⟩ := fixed_precision p σ h e i j
  refine ⟨k,good,?_⟩
  intro X _ _ _ c
  exact ⟨hit_iff_absolute X c k T U good,fun hit =>
    compare_frames X c ((hit_iff_uniform X c k T U good).mp hit)⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
