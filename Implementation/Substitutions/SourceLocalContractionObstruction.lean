import Implementation.Substitutions.SourceMTRealization
import Implementation.Substitutions.SourceLocalFactor

/-! The selected rational-prime product still includes beta-unit directions.
This concerns the current full Q_p power-basis carrier, not HNF correctness. -/
namespace Implementation.Substitutions.SourceLocalContractionObstruction

open Foundations.Substitutions Foundations.Spectral
open Foundations.FiniteAdelicCarrier.Executable Matrix
open scoped BigOperators

def exampleCertificate : GreedyBoundCertificate [2,3] :=
  (certificateCandidate [2,3] 0).getD
    ⟨⟨0,0,0,0⟩,⟨0,0,0,0,0,0⟩⟩

-- #eval (List.range 24).filter (certificateAccepted [2,3])
-- 
set_option maxRecDepth 10000 in
theorem exampleCertificate_checked : exampleCertificate.check = true := by decide +kernel

theorem example_law : GreedyMethod.InternalLaw [2,3] :=
  exampleCertificate.law_of_check (by decide) exampleCertificate_checked

def orbit : ℕ → Fin 2 → ℤ
  | 0 => ![0,1]
  | n+1 => (betaCompanionMatrix ⟨2,[-2,-3]⟩).mulVec (orbit n)

theorem companion_step (v : Fin 2 → ℤ) :
    (betaCompanionMatrix ⟨2,[-2,-3]⟩).mulVec v = ![2*v 1,v 0+3*v 1] := by
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,betaCompanionMatrix_apply,zcoeff]

theorem orbit_parity (n : ℕ) : orbit n 0 % 2 = 0 ∧ orbit n 1 % 2 = 1 := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    rw [orbit,companion_step]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
    constructor
    · omega
    · omega

instance : Fact (Nat.Prime 2) := ⟨by decide⟩

theorem orbit_second_norm (n : ℕ) : ‖(orbit n 1 : ℚ_[2])‖ = 1 := by
  have hnot : ¬ ‖(orbit n 1 : ℚ_[2])‖ < 1 := by
    rw [Padic.norm_intCast_lt_one_iff]
    intro h
    have hz := Int.emod_eq_zero_of_dvd h
    have ho := (orbit_parity n).2
    omega
  exact le_antisymm (Padic.norm_int_le_one _) (le_of_not_gt hnot)

theorem orbit_not_tendsto_zero :
    ¬ Filter.Tendsto (fun n => fun i : Fin 2 => (orbit n i : ℚ_[2]))
      Filter.atTop (nhds 0) := by
  intro h
  have hcoord := (continuous_apply (1 : Fin 2)).tendsto (0 : Fin 2 → ℚ_[2]) |>.comp h
  have hn := (continuous_norm.tendsto (0 : ℚ_[2])).comp hcoord
  change Filter.Tendsto (fun n => ‖(orbit n 1 : ℚ_[2])‖) Filter.atTop (nhds ‖(0 : ℚ_[2])‖) at hn
  simp only [Pi.zero_apply,norm_zero,orbit_second_norm] at hn
  have he : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hn
  exact one_ne_zero he

/-- Prime 2 is selected, but one of the two local roots is a unit.
Hensel lifts the simple residue root 1 of X^2-3X-2. -/
theorem example_local_unit_root :
    ∃ a : ℚ_[2], a^2-3*a-2 = 0 ∧ ‖a‖ = 1 := by
  let f : Polynomial ℤ := Polynomial.X^2-Polynomial.C 3*Polynomial.X-Polynomial.C 2
  have hf : f.aeval (1 : ℤ_[2]) = (-4 : ℤ_[2]) := by
    norm_num [f,Polynomial.aeval_def]
  have hd : f.derivative.aeval (1 : ℤ_[2]) = (-1 : ℤ_[2]) := by
    norm_num [f,Polynomial.derivative_pow,Polynomial.aeval_def]
  have hnorm : ‖f.aeval (1 : ℤ_[2])‖ < ‖f.derivative.aeval (1 : ℤ_[2])‖^2 := by
    simp only [hf,hd,norm_neg,norm_one,one_pow]
    simpa using (PadicInt.norm_int_lt_one_iff_dvd (p := 2) 4).mpr (by norm_num)
  obtain ⟨a,ha,hclose,_,_⟩ := hensels_lemma hnorm
  have har : a^2-3*a-2 = 0 := by simpa [f,Polynomial.aeval_def] using ha
  refine ⟨(a : ℚ_[2]),?_,?_⟩
  · have h := congrArg (fun x : ℤ_[2] => (x : ℚ_[2])) har
    simpa only [PadicInt.coe_sub,PadicInt.coe_mul,PadicInt.coe_pow,PadicInt.coe_zero,
      show ((3 : ℤ_[2]) : ℚ_[2]) = 3 from rfl,
      show ((2 : ℤ_[2]) : ℚ_[2]) = 2 from rfl] using h
  · have hdist : ‖(a : ℚ_[2])-1‖ < ‖(1 : ℚ_[2])‖ := by
      rw [hd,norm_neg,norm_one] at hclose
      simpa [PadicInt.norm_def] using hclose
    simpa using Padic.norm_eq_of_norm_sub_lt_right hdist

-- #eval (List.range 5).map fun n => List.ofFn (orbit n)
-- 
/-! ### The regression is now a theorem about the corrected carrier

The orbit above does not tend to zero in the full `ℚ_2²` because `[2,3]` has a unit root
modulo `2`.  The local carrier of the Boundary is the β-primary quotient, on which the same
companion matrix drives every point to zero. -/

open Foundations.Spectral.BetaPrimary Implementation.Substitutions in
theorem betaPrimary_carrier_contracts
    (i : Fin (betaPrimes (⟨2,[-2,-3]⟩ : ExactPowerBasisRing)).length)
    (z : Prim ((betaPrimes (⟨2,[-2,-3]⟩ : ExactPowerBasisRing)).get i)
      (betaCompanionMatrix (⟨2,[-2,-3]⟩ : ExactPowerBasisRing))) :
    Filter.Tendsto (fun k => (primAct ((betaPrimes (⟨2,[-2,-3]⟩ : ExactPowerBasisRing)).get i)
      (betaCompanionMatrix (⟨2,[-2,-3]⟩ : ExactPowerBasisRing))
      (companion_det_ne_zero _ (by decide) (by simp [zcoeff])))^[k] z)
      Filter.atTop (nhds 0) :=
  betaLocal_contracting _ (by decide) (by simp [zcoeff]) i z

end Implementation.Substitutions.SourceLocalContractionObstruction
