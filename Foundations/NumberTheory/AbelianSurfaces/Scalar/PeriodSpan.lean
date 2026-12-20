/- Ravel Project, various models
Every translated period on a finite-dimensional space of continuous
columns is determined by finitely many actual orbit integrals. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PeriodEnergy
import Foundations.NumberTheory.AbelianSurfaces.Scalar.Support
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open MeasureTheory Betti Matrix
noncomputable section

variable {F V : Type} [Field F] [NumberField F]
    [∀ p, MeasurableSpace (Orbit F p)] [∀ p, BorelSpace (Orbit F p)]
    [∀ p, CompactSpace (Orbit F p)] (ν : ∀ p, Measure (Orbit F p)) [∀ p, IsProbabilityMeasure (ν p)]
    [AddCommGroup V] [Module ℂ V] (W : V →ₗ[ℂ] Ambient F → ℂ)
    (cont : ∀ v, Continuous (W v)) (p : Parabolic)

def row (cont : ∀ v, Continuous (W v)) (g : Global F) : V →ₗ[ℂ] ℂ where
  toFun v := constantTerm ν (W v) p g
  map_add' v w := by
    rw [map_add]
    exact integral_add (compact_integrable (μ := ν p) ((cont v).comp
      ((embed_continuous F p).const_smul g)))
      (compact_integrable (μ := ν p) ((cont w).comp ((embed_continuous F p).const_smul g)))
  map_smul' a v := by
    change constantTerm ν (W (a • v)) p g = _
    rw [map_smul]
    simp only [constantTerm,Pi.smul_apply,smul_eq_mul,integral_const_mul,RingHom.id_apply]

include cont in
theorem translated (v : V) (g : Global F) (r : ℕ) (a : Fin r → Global F) :
    constantTerm ν (translates r a (W v)) p g =
      ∑ i, constantTerm ν (W v) p ((a i)⁻¹*g) := by
  simp only [constantTerm,translates,mul_smul]
  exact integral_finsetSum _ (fun i _ => compact_integrable
    ((cont v).comp (((embed_continuous F p).const_smul g).const_smul (a i)⁻¹)))

include cont in
theorem finite_periods [FiniteDimensional ℂ V] :
    ∃ (s : Finset (V →ₗ[ℂ] ℂ)) (b : s → Global F) (c : Global F → s → ℂ),
      (∀ g v, constantTerm ν (W v) p g =
        ∑ i, c g i * constantTerm ν (W v) p (b i)) ∧
      ∀ r (a : Fin r → Global F) v,
        periods ν p b (translates r a (W v)) =
          (Matrix.of fun i l => ∑ j, c ((a j)⁻¹*b i) l) *ᵥ periods ν p b (W v) := by
  classical
  let D := row ν W p cont
  obtain ⟨s,sub,span⟩ := finite_tests (R := ℂ) (Set.range D)
  choose b hb using fun i : s => (show ∃ g, D g = i.val from sub i.property)
  choose c hc using fun g => span (D g) ⟨g,rfl⟩
  have read (g : Global F) (v : V) : constantTerm ν (W v) p g =
      ∑ i, c g i * constantTerm ν (W v) p (b i) := by
    change D g v = ∑ i, c g i * D (b i) v
    simp only [hb]
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
      using (congrArg (fun f : V →ₗ[ℂ] ℂ => f v) (hc g)).symm
  refine ⟨s,b,c,read,?_⟩
  intro r a v
  funext i
  rw [periods,translated ν W cont,Matrix.mulVec,dotProduct]
  simp only [Matrix.of_apply,Finset.sum_mul,periods]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => read _ v

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
