import Foundations.Spectral.CompanionSolenoidCoordinates
import Implementation.Substitutions.SourceNeighborGlue

/-! Exact character requests and row-bound companion-solenoid coordinates.
Clock convention: the principal real height of the flow direction is one;
positive time adds physical displacement. Tile labels do not select a unique
solenoid phase or a unique boundary tile. The Parry-hull transfer is separate. -/

namespace Implementation.Substitutions
open Foundations Foundations.Substitutions Foundations.Spectral
open Foundations.FiniteAdelicCarrier.Executable Foundations.Spectral.RationalLyapunov
open Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
open scoped BigOperators
namespace SourceCoordinates

def companion (p : ParrySourceParam) := betaCompanionMatrix ⟨p.rel.length,p.rel.map Neg.neg⟩
abbrev PhaseSpace (p : ParrySourceParam) := CompanionSolenoid.Solenoid (companion p)

theorem companion_real (p : ParrySourceParam) :
    (companion p).map (Int.castRingHom ℝ) = realGreedyCompanion p.rel := by
  ext i j
  simp [companion,realGreedyCompanion,greedyBoundMatrix]

noncomputable def direction (p : ParrySourceParam) : CompanionSolenoid.Direction (companion p) where
  beta := p.domain.β
  beta_ne_zero := by have := p.domain.one_lt; linarith
  vector := (realEvaluation p.domain.β (principalRight p.domain))⁻¹ • principalRight p.domain
  eigen := by
    rw [companion_real,Matrix.mulVec_smul,principalRight_eigen]
    exact smul_comm _ _ _

theorem direction_height_one (p : ParrySourceParam) :
    realEvaluation p.domain.β (direction p).vector = 1 := by
  have hp := pP_pos p
  change realEvaluation p.domain.β ((realEvaluation p.domain.β (principalRight p.domain))⁻¹ •
    principalRight p.domain) = 1
  have hs : ∀ c : ℝ, realEvaluation p.domain.β (c • principalRight p.domain) =
      c * realEvaluation p.domain.β (principalRight p.domain) := by
    intro c
    simp [realEvaluation,Finset.mul_sum,mul_assoc]
  rw [hs,inv_mul_cancel₀ hp.ne']

structure FrequencyRequest where
  level : ℕ
  integerCoefficients : List ℤ
  deriving Repr, DecidableEq

def coefficients (p : ParrySourceParam) (r : FrequencyRequest) : Fin p.rel.length → ℤ :=
  fun i => r.integerCoefficients.getD i.val 0

/-- Exact finite description of a frequency: numerator(beta)/denominator(beta).
Both coefficient lists are rational power-basis data, with no root approximation. -/
structure ExactFrequency where
  relation : List ℤ
  numerator : List ℚ
  denominator : List ℚ
  deriving Repr, DecidableEq

def frequencyNumerator (p : ParrySourceParam) (r : FrequencyRequest) : QV p.rel :=
  (invβ p.rel)^[r.level] (∑ i, (coefficients p r i : ℚ) • rq p.rel i)

theorem qeval_inverse (p : ParrySourceParam) (q : QV p.rel) :
    qeval p.domain.β (invβ p.rel q) = p.domain.β⁻¹*qeval p.domain.β q := by
  have h0 : (p.rel.getD 0 0 : ℚ) ≠ 0 := by exact_mod_cast p.rel0_ne
  have hb : p.domain.β ≠ 0 := by have := p.domain.one_lt; linarith
  have he := qeval_mulβ p.pos p.domain.β p.domain.root (invβ p.rel q)
  rw [mulβ_invβ p.rel h0] at he
  rw [he]
  field_simp

theorem qeval_inverse_iterate (p : ParrySourceParam) (k : ℕ) (q : QV p.rel) :
    qeval p.domain.β ((invβ p.rel)^[k] q) = (p.domain.β^k)⁻¹*qeval p.domain.β q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',qeval_inverse,ih,pow_succ,_root_.mul_inv_rev]
    ring

theorem frequency_recipe_correct (p : ParrySourceParam) (r : FrequencyRequest) :
    qeval p.domain.β (frequencyNumerator p r) / qeval p.domain.β (derivq p.rel) =
      CompanionSolenoid.frequency (companion p) (direction p) r.level (coefficients p r) := by
  rw [frequencyNumerator,qeval_inverse_iterate,qeval_sum,qeval_derivq]
  simp only [qeval_smul,qeval_rq,Rat.cast_intCast]
  simp only [CompanionSolenoid.frequency,direction,Pi.smul_apply,smul_eq_mul]
  rw [Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

def exactFrequency (p : ParrySourceParam) (r : FrequencyRequest) : ExactFrequency :=
  ⟨p.rel,(List.finRange p.rel.length).map (frequencyNumerator p r),
    (List.finRange p.rel.length).map (derivq p.rel)⟩

noncomputable def character (p : ParrySourceParam) (r : FrequencyRequest) : PhaseSpace p → ℂ :=
  CompanionSolenoid.character (companion p) r.level (coefficients p r)

noncomputable def flow (p : ParrySourceParam) :=
  CompanionSolenoid.translationFlow (companion p) (direction p)

theorem character_eigenfunction (p : ParrySourceParam) (r : FrequencyRequest) :
    IsFlowEigenfunction (flow p)
      (CompanionSolenoid.frequency (companion p) (direction p) r.level (coefficients p r))
      (character p r) :=
  CompanionSolenoid.character_eigenfunction _ _ _ _

/-- The physical length of a tile is the exact greedy-orbit weight evaluated
at beta, before any unit-vector Perron normalization. -/
def exactTileLengths (p : ParrySourceParam) : List (ℕ × List ℤ) :=
  (List.finRange p.scan.N).map fun b => (b.val,p.weight b)

def refineRequest (p : ParrySourceParam) (r : FrequencyRequest) : FrequencyRequest :=
  ⟨r.level+1,(List.finRange p.rel.length).map ((companion p).transpose.mulVec (coefficients p r))⟩

theorem coefficients_encode (p : ParrySourceParam) (k : ℕ) (m : Fin p.rel.length → ℤ) :
    coefficients p ⟨k,List.ofFn m⟩ = m := by
  funext i
  simp [coefficients,List.getD_eq_getElem?_getD]

theorem refine_character (p : ParrySourceParam) (r : FrequencyRequest) (z : PhaseSpace p) :
    character p (refineRequest p r) z = character p r z := by
  have he : coefficients p (refineRequest p r) =
      (companion p).transpose.mulVec (coefficients p r) := by
    funext i
    simp [coefficients,refineRequest,List.finRange,List.getD_eq_getElem?_getD]
  unfold character
  rw [he]
  change fourier 1 (CompanionSolenoid.phase (companion p) (r.level+1)
    ((companion p).transpose.mulVec (coefficients p r)) z) =
      fourier 1 (CompanionSolenoid.phase (companion p) r.level (coefficients p r) z)
  exact congrArg (fourier 1) (CompanionSolenoid.phase_refine (companion p) r.level
    (coefficients p r) z).symm

/-- A finite exact phase recipe. Corrections are integer carries, not tile
labels. Unspecified future carries are zero. This supplies a candidate phase;
it is not a claim of a unique Parry configuration over that phase. -/
structure PhaseSeedCode where
  baseCoordinates : List ℚ
  carries : List (List ℤ)
  deriving Repr, DecidableEq

def seedState (p : ParrySourceParam) (s : PhaseSeedCode) : ℕ → QV p.rel
  | 0 => fun i => s.baseCoordinates.getD i.val 0
  | k+1 => invβ p.rel (seedState p s k +
      fun i => (((s.carries.getD k []).getD i.val 0 : ℤ) : ℚ))

theorem seedState_bond (p : ParrySourceParam) (s : PhaseSeedCode) (k : ℕ) :
    mulβ p.rel (seedState p s (k+1)) = seedState p s k +
      fun i => (((s.carries.getD k []).getD i.val 0 : ℤ) : ℚ) := by
  exact mulβ_invβ p.rel (by exact_mod_cast p.rel0_ne) _

noncomputable def seedPhase (p : ParrySourceParam) (s : PhaseSeedCode) : PhaseSpace p where
  coord k i := ((seedState p s k i : ℚ) : ℝ)
  bond k := by
    rw [CompanionSolenoid.torusEnd_real,companion_real]
    rw [← cast_mulβ p.rel (seedState p s (k+1)),seedState_bond]
    funext i
    change (((seedState p s k i + ((s.carries.getD k []).getD i.val 0 : ℤ) : ℚ) : ℝ) : UnitAddCircle) = _
    push_cast
    simp

/-- Exact angle of the requested eigenfunction on an exact candidate seed.
Its complex value is exp(2*pi*I*angle); reducing modulo one is optional. -/
def seedCharacterAngle (p : ParrySourceParam) (s : PhaseSeedCode) (r : FrequencyRequest) : ℚ :=
  ∑ i, (coefficients p r i : ℚ) * seedState p s r.level i

theorem seed_character_value (p : ParrySourceParam) (s : PhaseSeedCode) (r : FrequencyRequest) :
    character p r (seedPhase p s) =
      Complex.exp (2*Real.pi*Complex.I*(seedCharacterAngle p s r : ℝ)) := by
  unfold character CompanionSolenoid.character CompanionSolenoid.phase seedPhase
  simp only [← QuotientAddGroup.mk_zsmul,zsmul_eq_mul]
  rw [← QuotientAddGroup.mk_sum,fourier_coe_apply]
  simp only [Int.cast_one,Complex.ofReal_one,one_mul,div_one,seedCharacterAngle]
  push_cast
  simp only [mul_one]

noncomputable def tileLength (p : ParrySourceParam) (b : Fin p.scan.N) : ℝ :=
  qeval p.domain.β (wvec p b)

theorem tileLength_zero (p : ParrySourceParam) : tileLength p ⟨0,p.scan_pos⟩ = 1 := by
  rw [tileLength,wvec_zero,qeval_qone p.pos]

theorem tileLength_positive (p : ParrySourceParam) (b : Fin p.scan.N) : 0 < tileLength p b := by
  obtain ⟨c,hc,hv⟩ := source_value_scale_pos p
  have he := (p.expanding () ()).letter b
  change (p.expanding () ()).value (wvec p b) = _ at he
  rw [hv] at he
  have hp := (p.perronData () ()).omega_dual_pos b
  change 0 < qeval p.domain.β (wvec p b)
  change c*qeval p.domain.β (wvec p b) = _ at he
  nlinarith

/-- Endpoint phase rule for a chosen label. Existence/selection of that tile
in a Parry configuration is not inferred from its label and phase alone. -/
noncomputable def nextEndpointPhase (p : ParrySourceParam) (b : Fin p.scan.N)
    (z : PhaseSpace p) : PhaseSpace p :=
  CompanionSolenoid.shift (companion p) (direction p) (tileLength p b) z

theorem character_nextEndpoint (p : ParrySourceParam) (b : Fin p.scan.N)
    (r : FrequencyRequest) (z : PhaseSpace p) :
    character p r (nextEndpointPhase p b z) =
      circleCharacter (CompanionSolenoid.frequency (companion p) (direction p)
        r.level (coefficients p r)) (tileLength p b) * character p r z :=
  character_eigenfunction p r (tileLength p b) z

end SourceCoordinates
end Implementation.Substitutions
