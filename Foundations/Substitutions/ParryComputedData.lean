import Foundations.Substitutions.GreedyCertificateSearch
import Foundations.Substitutions.ParryWeightTransport

/-! # Executable Parry data and integer digit replay

All definition bodies here use computed digits and integer/rational operations.
The classical orbit occurs only in the specification theorems and the
proof-only canonical real orbit used by the semantic layer.
-/

namespace Foundations.Substitutions

open ParryReturn ParryEndpoint Foundations.WordSubstitution
open Foundations.FiniteAdelicCarrier.Executable

namespace ParrySourceParam

theorem parryData_isSome (p : ParrySourceParam) : p.parryData.isSome = true := by
  rw [p.parryData_eq]
  rfl

def scan (p : ParrySourceParam) : ScanResult := p.parryData.get p.parryData_isSome

theorem scan_eq (p : ParrySourceParam) :
    p.scan = ⟨greedyDigits p.domain,greedyCut p.domain,greedyWrap p.domain⟩ := by
  unfold scan
  simp [p.parryData_eq]

theorem scan_N_eq (p : ParrySourceParam) : p.scan.N = greedyCut p.domain :=
  congrArg ScanResult.N p.scan_eq
theorem scan_digits_eq (p : ParrySourceParam) : p.scan.digits = greedyDigits p.domain :=
  congrArg ScanResult.digits p.scan_eq
theorem scan_wrap_eq (p : ParrySourceParam) : p.scan.wrap = greedyWrap p.domain :=
  congrArg ScanResult.wrap p.scan_eq

theorem scan_pos (p : ParrySourceParam) : 0 < p.scan.N := by
  rw [p.scan_N_eq]
  exact greedyCut_pos p.domain

def sigma (p : ParrySourceParam) : Substitution (Fin p.scan.N) :=
  parrySubstitution p.scan.digits p.scan.N p.scan.wrap p.scan_pos

def vector (p : ParrySourceParam) : ℕ → Fin p.1.length → ℤ
  | 0 => scanStart p.1
  | k+1 => greedyStep p.1 p.pos (p.scan.digits.getD k 0 : ℤ) (p.vector k)

theorem vector_eq (p : ParrySourceParam) (k : ℕ) (hk : k ≤ p.scan.N) :
    p.vector k = greedyVec p.domain k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkc : k < greedyCut p.domain := by rw [← p.scan_N_eq];omega
    have hd := greedyDigits_getD p.domain k hkc
    rw [← p.scan_digits_eq] at hd
    change greedyStep p.1 p.pos (p.scan.digits.getD k 0 : ℤ) (p.vector k) =
      greedyStep p.1 p.domain.pos ⌊p.domain.β * greedyState p.domain k⌋ (greedyVec p.domain k)
    rw [ih (by omega),hd]

def digit (p : ParrySourceParam) (b : Fin p.scan.N) : QCoordinateState p.1.length :=
  fun j => ((p.vector b.val j : ℤ) : ℚ)

def weight (p : ParrySourceParam) (b : Fin p.scan.N) : ZVector := List.ofFn (p.vector b.val)

theorem weight_eq (p : ParrySourceParam) (b : Fin p.scan.N) :
    p.weight b = List.ofFn (greedyVec p.domain b.val) := by
  unfold weight
  rw [p.vector_eq b.val b.isLt.le]

/-- A real specification object, never used by executable constructor data. -/
noncomputable def canonicalOrbit (p : ParrySourceParam) :
    CanonicalGreedyOrbit p.scan.digits p.scan.N p.scan.wrap where
  beta := p.domain.β
  beta_gt_one := p.domain.one_lt
  state := greedyState p.domain
  initial := greedyState_zero p.domain
  positive := by
    intro k hk
    exact (greedyCanonicalOrbit p.domain).positive k (by rwa [← p.scan_N_eq])
  proper := by
    intro k hk hkN
    exact (greedyCanonicalOrbit p.domain).proper k hk (by rwa [← p.scan_N_eq])
  step := by
    intro k hk
    have h := (greedyCanonicalOrbit p.domain).step k (by rwa [← p.scan_N_eq])
    simpa only [p.scan_digits_eq,greedyCanonicalOrbit] using h
  greedyDigit := by
    intro k hk
    have h := (greedyCanonicalOrbit p.domain).greedyDigit k (by rwa [← p.scan_N_eq])
    simpa only [p.scan_digits_eq,greedyCanonicalOrbit] using h
  distinct := by
    intro i j hi hj he
    exact (greedyCanonicalOrbit p.domain).distinct i j
      (by rwa [← p.scan_N_eq]) (by rwa [← p.scan_N_eq]) he
  finite := by
    intro hwrap
    have h := (greedyCanonicalOrbit p.domain).finite (by rwa [← p.scan_wrap_eq])
    simpa only [p.scan_N_eq,greedyCanonicalOrbit] using h
  periodic := by
    intro m hwrap
    have h := (greedyCanonicalOrbit p.domain).periodic m (by rwa [← p.scan_wrap_eq])
    simpa only [p.scan_N_eq,greedyCanonicalOrbit] using h

theorem canonicalOrbit_beta (p : ParrySourceParam) : p.canonicalOrbit.beta = p.domain.β := by
  rfl

theorem canonicalOrbit_state (p : ParrySourceParam) (k : ℕ) :
    p.canonicalOrbit.state k = greedyState p.domain k := by
  rfl

end ParrySourceParam
end Foundations.Substitutions
