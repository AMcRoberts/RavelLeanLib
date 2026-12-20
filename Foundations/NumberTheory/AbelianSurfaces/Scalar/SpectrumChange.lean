/- Ravel Project, various models
Base change for the companion and all its exterior shifts. Reduction
commutes even at primes where the reduced polynomial has repeated roots. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.RadialProduct
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiDomain
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Radial
open Matrix Polynomial Betti
variable {K L : Type} [CommRing K] [CommRing L]

def canonical (P : K[X]) : FourByFour K :=
  companion (-P.coeff 3) (P.coeff 2) (-P.coeff 1) (P.coeff 0)

theorem canonical_origin (P : K[X]) : value (canonical P) origin = 1 := normalized _ _ _ _

theorem canonical_char [IsDomain K] [Infinite K] (M : Four K) :
    (canonical M.charpoly).charpoly = M.charpoly := by
  have deg : M.charpoly.natDegree = 4 := by rw [charpoly_natDegree_eq_dim]; simp [Index]
  have h4 := M.charpoly_monic.coeff_natDegree
  rw [deg] at h4
  apply Polynomial.funext
  intro x
  rw [canonical,companion_char,Polynomial.eval_eq_sum_range,deg]
  norm_num [Finset.sum_range_succ,h4]
  ring

theorem canonical_map (φ : K →+* L) (P : K[X]) :
    (canonical P).map φ = canonical (P.map φ) := by
  simp only [canonical,companion_entries,coeff_map]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem row_change (φ : K →+* L) (M : FourByFour K) (n : ℕ) (j : Fin 4) :
    φ (row M n j) = row (M.map φ) n j := by
  induction n generalizing j with
  | zero => fin_cases j <;> simp [row]
  | succ n ih =>
    simp only [row,vecMul,dotProduct,map_sum,map_mul,ih,Matrix.map_apply]

theorem value_change (φ : K →+* L) (P : K[X]) (n : Exponents) :
    φ (value (canonical P) n) = value (canonical (P.map φ)) n := by
  rw [value,value,← canonical_map, RingHom.map_det]
  congr 1
  ext i j
  exact row_change φ _ _ _

variable {Ω : Type}
noncomputable section

def system (P : Ω → K[X]) := globalValue (fun v => canonical (P v))

theorem system_change (φ : K →+* L) (P : Ω → K[X]) (x : Profile Ω) :
    φ (system P x) = system (fun v => (P v).map φ) x := by
  simp only [system,globalValue,Finsupp.prod,map_prod,value_change]

theorem system_unit (P : Ω → K[X]) : system P 0 = 1 := global_one _

theorem action_change (φ : K →+* L) (P : Ω → K[X]) (x : Profile Ω) (v : Ω) (r : ℕ) :
    φ (operator v r (system P) x) =
      operator v r (system (fun w => (P w).map φ)) x := by
  simp only [operator,LinearMap.coe_mk,AddHom.coe_mk,map_sum,apply_ite,map_zero,system_change]

theorem eigen [IsDomain K] [Infinite K] (M : Ω → Four K) (v : Ω) (r : ℕ) (hr : r ≤ 4) :
    operator v r (system (fun w => (M w).charpoly)) =
      ((-1:K)^r * (M v).charpoly.coeff (4-r)) • system (fun w => (M w).charpoly) := by
  have h := simultaneous (fun w => canonical (M w).charpoly)
    (fun _ => canonical_origin _) v r hr
  rw [canonical_char] at h
  exact h

theorem specialized_eigen [IsDomain K] [Infinite K] (φ : K →+* L) (M : Ω → Four K)
    (v : Ω) (r : ℕ) (hr : r ≤ 4) :
    operator v r (system (fun w => (M w).charpoly.map φ)) =
      ((-1:L)^r * ((M v).charpoly.map φ).coeff (4-r)) • system (fun w => (M w).charpoly.map φ) := by
  funext x
  have e := congrArg φ (congrFun (eigen M v r hr) x)
  rw [action_change,Pi.smul_apply,smul_eq_mul,map_mul,map_mul,map_pow,map_neg,map_one,
    system_change] at e
  rw [Pi.smul_apply,smul_eq_mul,coeff_map]
  exact e
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Radial
