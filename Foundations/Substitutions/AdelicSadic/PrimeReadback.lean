/- Ravel Project, various models
Exact finite-place readback via the original FiniteAdelicCarrier.
No equality of real approximants is used to test a residue cylinder. -/
import Foundations.Substitutions.AdelicSadic.InternalAction
import Foundations.FiniteAdelicCarrier.IncidenceRealization
namespace PisotSpec.AdelicSadic
open Matrix Foundations.FiniteAdelicCarrier Foundations.FiniteAdelicCarrier.Executable
noncomputable section
variable {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
local notation "Z" => Fin d → ℤ

def determinantPlaces (D : ℕ) : PrimeFamily where
  count := D.primeFactors.card
  prime i := (D.primeFactors.equivFin.symm i).val
  prime_fact i := Nat.prime_of_mem_primeFactors (D.primeFactors.equivFin.symm i).property

def exactPrecision (D : ℕ) : Precision (determinantPlaces D) :=
  fun i => D.factorization ((determinantPlaces D).prime i) - 1

theorem precision_eq (D : ℕ) (i : Fin (determinantPlaces D).count) :
    modulus (determinantPlaces D) (exactPrecision D) i =
      let p := (determinantPlaces D).prime i
      p ^ D.factorization p := by
  let p := (determinantPlaces D).prime i
  obtain ⟨hp,dvd,nz⟩ := Nat.mem_primeFactors.mp (show p ∈ D.primeFactors from
    (D.primeFactors.equivFin.symm i).property)
  have le : 1 ≤ D.factorization p :=
    (hp.pow_dvd_iff_le_factorization nz).mp (by rwa [pow_one])
  exact congrArg (p ^ ·) (Nat.sub_add_cancel le)

theorem all_residues (D : ℕ) (nz : D ≠ 0) (x : Z) :
    latticeToResidues (determinantPlaces D) (exactPrecision D) x = 0 ↔
      ∀ j, (D:ℤ) ∣ x j := by
  constructor
  · intro h j
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p n hp dvd
    by_cases z : n = 0
    · simp [z]
    have t : p ∈ D.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self p z).trans dvd,nz⟩
    let i : Fin (determinantPlaces D).count := D.primeFactors.equivFin ⟨p,t⟩
    have a := congrFun (congrFun h i) j
    change ((x j : ℤ) : ZMod (modulus (determinantPlaces D) (exactPrecision D) i)) = 0 at a
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,precision_eq] at a
    have ei : (determinantPlaces D).prime i = p := by simp [determinantPlaces,i]
    dsimp only at a
    rw [ei] at a
    have b := Int.natAbs_dvd_natAbs.mpr a
    rw [Int.natAbs_natCast] at b
    exact (pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization nz).mp dvd)).trans b
  · intro h
    funext i j
    change ((x j : ℤ) : ZMod (modulus (determinantPlaces D) (exactPrecision D) i)) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,precision_eq]
    have t := ((determinantPlaces D).prime_fact i).pow_dvd_iff_le_factorization (k := D.factorization ((determinantPlaces D).prime i)) nz
    exact dvd_trans (Int.natCast_dvd_natCast.mpr (t.mpr le_rfl)) (h j)

theorem matrix_divisibility (det : M.det ≠ 0) (x : Z) :
    (∃ z, M *ᵥ z = x) ↔ ∀ j, M.det ∣ (M.adjugate *ᵥ x) j := by
  constructor
  · rintro ⟨z,rfl⟩ j
    rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul]
    exact dvd_mul_right _ _
  · intro h
    choose z hz using h
    have e : M.adjugate *ᵥ x = M.det • z := funext hz
    have a := congrArg M.mulVec e
    rw [mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec,mulVec_smul] at a
    refine ⟨z,?_⟩
    ext i
    exact mul_left_cancel₀ det (congrFun a.symm i)

theorem exact_prime_readback (det : M.det ≠ 0) (n : ℕ) (x y : Z) :
    read M n (diagonal M x) = read M n (diagonal M y) ↔
      let D := (M^n).det.natAbs
      latticeToResidues (determinantPlaces D) (exactPrecision D)
        ((M^n).adjugate *ᵥ (x-y)) = 0 := by
  have a : (M^n).det ≠ 0 := by rw [det_pow]; exact pow_ne_zero _ det
  simp only [read_diag,residue_eq,matrix_divisibility _ a,
    all_residues _ (Int.natAbs_ne_zero.mpr a),Int.natAbs_dvd]
end
end PisotSpec.AdelicSadic
