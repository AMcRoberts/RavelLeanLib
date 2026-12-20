import Foundations.Substitutions.WilsonTick.RavelCloverNativeBandSelection

/-! # The nine native directions span the actual insertion and all its Wilson moments -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Bands
open CompactlySupported
open scoped InnerProductSpace
variable {d : ℕ}


abbrev Letter := Option (Option (Option Directions))
abbrev Token := (RavelTraceToken ⊕ ℂ) ⊕ ℂ

def basis : Letter → Token
  | none => .inr 1
  | some none => .inl (.inr 1)
  | some (some d) => .inl (.inl (traceBasis d))

def coeff : Token → Letter → ℂ
  | .inr c, none => c
  | .inl (.inr c), some none => c
  | .inl (.inl v), some (some d) => traceCoefficient v d
  | _, _ => 0

theorem expand (slope : ℝ) (N p : ℕ) (v : Token)
    (x : Site (ravelLattice g slope N p)) (U : Configuration g (ravelLattice g slope N p)) :
    (family g slope).insertion N p v x U =
      ∑ d, coeff v d * (family g slope).insertion N p (basis d) x U := by
  rw [Fintype.sum_option,Fintype.sum_option,Fintype.sum_option]
  rcases v with ((v|c)|c)
  · cases v <;> simp [coeff,basis,traceCoefficient,traceBasis,family,cloverFamily,criticalFamily,
      ravelTraceWilsonFamily]
  · simp [coeff,basis,family,cloverFamily]
  · simp [coeff,basis,family,cloverFamily,mul_left_comm]

def weight {n : ℕ} (v : Fin n → Token)
    (a : Fin n → Letter) : ℂ :=
  ∏ i, coeff (v i) (a i)

/-- An exact change of basis under the original Wilson integral. -/
theorem expand_moment {slope : ℝ} (hs : 0 < slope)
    (N p : ℕ) {n : ℕ} (v : Fin n → Token)
    (x : Fin n → Site (ravelLattice g slope N p)) :
    let C := family g slope
    C.finiteMoment N p v x =
      ∑ a : Fin n → Letter, weight v a *
        C.finiteMoment N p (basis ∘ a) x := by
  let C := family g slope
  have : IsProbabilityMeasure C.haar := C.probability
  let μ := wilsonLaw g (ravelLattice g slope N p) (C.beta N p) C.haar
  let F (a : Fin n → Letter) (U : Configuration g (ravelLattice g slope N p)) :=
    ∏ i, C.insertion N p (basis (a i)) (x i) U
  have h (a) : Integrable (fun U => weight v a * F a U) μ := by
    have hc : Continuous (F a) := continuous_finsetProd _ fun i _ =>
      (regular g hs).continuous N p (basis (a i)) (x i)
    exact (hc.const_mul _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e (U : Configuration g (ravelLattice g slope N p)) :
      ∏ i, C.insertion N p (v i) (x i) U = ∑ a, weight v a * F a U := by
    calc
      _ = ∏ i, ∑ d, coeff (v i) d * C.insertion N p (basis d) (x i) U :=
        Finset.prod_congr rfl fun i _ => expand slope N p (v i) (x i) U
      _ = _ := by
        rw [Fintype.prod_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.prod_mul_distrib
  change (∫ U, ∏ i, C.insertion N p (v i) (x i) U ∂μ) = _
  simp_rw [e]
  rw [integral_finsetSum _ fun a _ => h a]
  exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _



end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
