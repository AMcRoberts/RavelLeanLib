import Foundations.Substitutions.Dynamics.OverlapCoincidence
import Foundations.Substitutions.Dynamics.PisotComplete
import Foundations.Substitutions.Dynamics.SplitSlow
import Foundations.Spectral.PFExistence
import Foundations.Substitutions.SpectralBridge.PisotSpectrum

/-! The realized-overlap theorem, certificate-machine nonhalting and pure point
spectrum of the physical substitution tiling flow. -/
namespace PisotSpec.Resolution

open Matrix Polynomial Subst OverlapCoincidence
open MeasureTheory Foundations.Substitutions.Geometry
open Foundations.Substitutions.Geometry.PhysicalWordRealization CompactOriginalPhysicalSource

variable {n : ℕ} {σ : Subst n} {β : ℝ}

theorem pisot_conjecture : PisotConjectureTrap := by
  rintro n σ ⟨det, _⟩ ⟨β, ℓ, pisot, lengths, T, ⟨o, ho, real⟩, noncoin, closed⟩
  exact PisotSpec.SplitSlow.no_real_trap_all pisot lengths (fun h => absurd h det)
    ⟨fun o ho => (noncoin o ho).1, fun o ho => (noncoin o ho).2, closed⟩ o ho real

/-- The exhaustive certificate recognizer rejects every input. -/
theorem neverHalts : NeverHalts :=
  neverHalts_iff_conjecture.mpr pisot_conjecture

/-- The Pisot root determines positive tile lengths on the original letters. -/
theorem exists_lengthVec (det : σ.mat.det ≠ 0) (pisot : IsPisotPoly σ.mat.charpoly β) :
    ∃ ℓ : Fin n → ℝ, σ.LengthVec β ℓ := by
  classical
  let A := σ.mat.map (Int.castRingHom ℂ)
  have P : A.charpoly = σ.mat.charpoly.map (Int.castRingHom ℂ) :=
    Matrix.charpoly_map _ _
  have nonzero := (pisot.1.map (Int.castRingHom ℂ)).ne_zero
  have root : A.charpoly.IsRoot (β : ℂ) := by
    rw [P]
    exact (rootMultiplicity_pos nonzero).mp (by rw [pisot.2.2.1]; norm_num)
  have singular : (Matrix.scalar (Fin n) (β : ℂ) - A).det = 0 := by
    rw [← Matrix.eval_charpoly]
    exact root
  obtain ⟨v,v0,kernel⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr singular
  have eigen (a : Fin n) : ∑ b, (σ.mat a b : ℂ) * v b = (β : ℂ) * v a := by
    rw [Matrix.sub_mulVec,sub_eq_zero,Matrix.scalar_apply, Matrix.diagonal_const_mulVec] at kernel
    simpa [A,Matrix.mulVec,dotProduct] using (congrFun kernel a).symm
  obtain ⟨a,ha⟩ : ∃ a, v a ≠ 0 := by
    by_contra! no
    exact v0 (funext no)
  by_cases size : 2 ≤ n
  · have : Nonempty (Fin n) := ⟨a⟩
    have : Nontrivial (Fin n) :=
      ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by
        intro eq
        have h := congrArg Fin.val eq
        change (0 : ℕ) = 1 at h
        omega⟩⟩
    let B := σ.mat.map (Int.castRingHom ℝ)
    let C := Bᵀ
    have primitive := σ.invertiblePisot_isPrimitive ⟨det, β, pisot⟩
    obtain ⟨k,_,power⟩ := primitive.exists_pos_pow
    have connected (i j : Fin n) : ∃ k, 0 < (C^k) i j := by
      refine ⟨k, ?_⟩
      rw [show C^k = (B^k)ᵀ by simp [C, transpose_pow]]
      change 0 < (B^k) j i
      rw [show B^k = (σ.mat^k).map (Int.castRingHom ℝ) by
        exact ((Int.castRingHom ℝ).mapMatrix.map_pow σ.mat k).symm]
      change 0 < ((σ.mat^k) j i : ℝ)
      exact_mod_cast power j i
    have M0 (i j : Fin n) : 0 ≤ σ.mat i j := by simp [Subst.mat]
    obtain ⟨ℓ,gamma,gammapos,lpos,left⟩ :=
      Foundations.Spectral.perron_exists_of_irreducible C
        (fun i j => by show 0 ≤ (σ.mat j i : ℝ); exact_mod_cast M0 j i) connected
    have length_eq (a : Fin n) : ∑ b, ℓ b * (σ.mat b a : ℝ) = gamma * ℓ a := by
      simpa [C,B,mul_comm] using left a
    have vl : ℓ ≠ 0 := fun h => (lpos a).ne' (congrFun h a)
    have gammaroot : A.charpoly.IsRoot (gamma : ℂ) := by
      rw [IsRoot,Matrix.eval_charpoly]
      apply Matrix.exists_vecMul_eq_zero_iff.mp
      refine ⟨fun a => (ℓ a : ℂ), ?_, ?_⟩
      · intro h
        apply vl
        funext i
        have e : (ℓ i : ℂ) = 0 := congrFun h i
        change ℓ i = 0
        exact_mod_cast e
      · rw [Matrix.vecMul_sub,sub_eq_zero,Matrix.scalar_apply,Matrix.vecMul_diagonal_const]
        funext b
        simpa [A,Matrix.vecMul,dotProduct,mul_comm] using
          (show ((gamma * ℓ b : ℝ) : ℂ) = ((∑ i, ℓ i * (σ.mat i b : ℝ) : ℝ) : ℂ) by
            rw [length_eq])
    have spectral_bound (i : Fin n) : β * ‖v i‖ ≤ ∑ j, (σ.mat i j : ℝ) * ‖v j‖ := by
      have h := norm_sum_le (s := (Finset.univ : Finset (Fin n)))
        (f := fun j => (σ.mat i j : ℂ) * v j)
      rw [eigen, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans pisot.2.1)] at h
      exact h.trans_eq (Finset.sum_congr rfl fun j _ => by
        have pos : 0 ≤ (σ.mat i j : ℝ) := by exact_mod_cast M0 i j
        rw [norm_mul, Complex.norm_intCast, abs_of_nonneg pos])
    have η : 0 < ∑ i, ℓ i * ‖v i‖ :=
      (mul_pos (lpos a) (norm_pos_iff.mpr ha)).trans_le
        (Finset.single_le_sum (fun i _ => mul_nonneg (lpos i).le (norm_nonneg _))
          (Finset.mem_univ a))
    have compare : β * (∑ i, ℓ i * ‖v i‖) ≤ gamma * (∑ i, ℓ i * ‖v i‖) := by
      calc
        _ = ∑ i, ℓ i * (β * ‖v i‖) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
        _ ≤ ∑ i, ℓ i * ∑ j, (σ.mat i j : ℝ) * ‖v j‖ :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (spectral_bound i) (lpos i).le
        _ = ∑ i, ∑ j, ℓ i * ((σ.mat i j : ℝ) * ‖v j‖) := by
          exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        _ = ∑ j, ∑ i, ℓ i * ((σ.mat i j : ℝ) * ‖v j‖) := Finset.sum_comm
        _ = ∑ j, (∑ i, ℓ i * (σ.mat i j : ℝ)) * ‖v j‖ := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [length_eq, mul_assoc]
    have βgamma : β ≤ gamma := le_of_mul_le_mul_right compare η
    have eq : gamma = β := by
      by_contra ne
      rw [P] at gammaroot
      have other := pisot.2.2.2 _ ((mem_roots nonzero).mpr gammaroot)
        (fun h => ne (Complex.ofReal_injective h))
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos gammapos] at other
      linarith [pisot.2.1]
    exact ⟨ℓ,lpos,fun b => by rw [length_eq, eq, mul_comm]⟩
  · have one : n = 1 := by have := a.isLt; omega
    subst n
    have lab : a = 0 := Subsingleton.elim _ _
    subst a
    have e := eigen 0
    rw [Fin.sum_univ_one] at e
    have e' : (σ.mat 0 0 : ℂ) = (β : ℂ) := by
      have temp : ((σ.mat 0 0 : ℂ)-(β : ℂ)) * v 0 = 0 := by linear_combination e
      exact sub_eq_zero.mp ((mul_eq_zero.mp temp).resolve_right ha)
    have eReal : (σ.mat 0 0 : ℝ) = β := by exact_mod_cast e'
    refine ⟨fun _ => 1, fun _ => one_pos, fun b => ?_⟩
    rw [show b = 0 from Subsingleton.elim _ _]
    simp [eReal]

/-- At the natural tile lengths, the original physical tiling flow of every primitive substitution with
finitely many, trap-free realized overlaps, at every eigenvalue, admits an invariant probability measure
exactly when it has a tiling, and its translation eigenfunctions span `L²` for every invariant
probability measure. -/
theorem tiling_pure_point (prim : σ.mat.IsPrimitive) {ℓ : Fin n → ℝ}
    (lengths : σ.LengthVec β ℓ) (finite : {o : Subst.Overlap n | σ.RealOverlap β ℓ o}.Finite)
    (noTrap : SplitSlow.TrapFree σ β ℓ) :
    (Nonempty (PhysicalTiling σ.img ℓ) ↔ ∃ μ : Measure (PhysicalTiling σ.img ℓ), IsProbabilityMeasure μ ∧
      ∀ t, MeasurePreserving ((physicalFlow σ.img ℓ).act t) μ μ) ∧
    ∀ (μ : Measure (PhysicalTiling σ.img ℓ)) [IsProbabilityMeasure μ]
      (preserving : ∀ t, MeasurePreserving ((physicalFlow σ.img ℓ).act t) μ μ),
      PureDiscreteSpectra (flowProfile (physicalFlow σ.img ℓ) μ preserving) :=
  SpectralBridge.PisotSpectrum.flow_spectrum prim lengths finite noTrap

/-- Every invertible Pisot substitution on a nonempty alphabet (no irreducibility) has a
physical realization at positive Perron lengths with pure point spectrum. -/
theorem invertiblePisot_tiling_spectrum (hirr : σ.InvertiblePisot) (a : Fin n) :
    ∃ β : ℝ, ∃ ℓ : Fin n → ℝ, IsPisotPoly σ.mat.charpoly β ∧ σ.LengthVec β ℓ ∧
      (∃ μ : Measure (PhysicalTiling σ.img ℓ), IsProbabilityMeasure μ ∧
        ∀ t, MeasurePreserving ((physicalFlow σ.img ℓ).act t) μ μ) ∧
      ∀ (μ : Measure (PhysicalTiling σ.img ℓ)) [IsProbabilityMeasure μ]
        (preserving : ∀ t, MeasurePreserving ((physicalFlow σ.img ℓ).act t) μ μ),
        PureDiscreteSpectra (flowProfile (physicalFlow σ.img ℓ) μ preserving) := by
  obtain ⟨det, β, pisot⟩ := hirr
  obtain ⟨ℓ, lengths⟩ := exists_lengthVec det pisot
  have spectrum := tiling_pure_point (σ.invertiblePisot_isPrimitive ⟨det, β, pisot⟩) lengths
    (OverlapCoincidence.realized_finite pisot lengths) (SplitSlow.no_real_trap_of_det_ne_zero pisot lengths det)
  exact ⟨β, ℓ, pisot, lengths,
    spectrum.1.mp ((SpectralBridge.PisotSpectrum.tiling_nonempty_iff lengths a).mpr pisot.2.1), spectrum.2⟩

end PisotSpec.Resolution
