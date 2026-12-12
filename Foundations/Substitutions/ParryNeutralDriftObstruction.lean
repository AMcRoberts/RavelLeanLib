import Foundations.Substitutions.ParrySchema
import Foundations.Substitutions.Geometry.QNativeAdelicRealization

/-!
# Neutral drift in the full letter-space stable realization

This obstruction concerns the OLD letter-space carrier, not the new
weight-based beta-conjugate carrier in CarrierMTRealization.

The plastic beta's finite greedy presentation is `10001`. Its five-letter
Parry substitution has a sixth-root-of-unity factor. The legal six-edge
loop below has nonzero drift in that factor. Thus removing only the Perron
direction does not give bounded exact Q images for this substitution.
-/

namespace Foundations.Substitutions.ParryNeutralDrift

open Foundations.WordSubstitution Foundations.Substitutions.Dynamics
open Foundations.Substitutions.Dynamics.ExactQCarrier
open Foundations.FiniteAdelicCarrier.Executable Foundations.Spectral
open Foundations.Substitutions.Geometry
open scoped BigOperators

def sigma : Substitution (Fin 5) := ![[0,1],[2],[3],[4],[0]]

theorem sigma_is_parry : sigma = ParryEndpoint.parrySubstitution [1,0,0,0,1] 5 none (by decide) := by
  funext a
  fin_cases a <;> decide

theorem plastic_parry_polynomial_factorization :
    (Polynomial.X^5-Polynomial.X^4-1 : Polynomial ℚ) =
      (Polynomial.X^3-Polynomial.X-1)*(Polynomial.X^2-Polynomial.X+1) := by ring

def zeroEdge : PrefixSuffixStep (Fin 5) := ⟨0,0,[],[1]⟩
def digitEdge : PrefixSuffixStep (Fin 5) := ⟨0,1,[0],[]⟩
def edge12 : PrefixSuffixStep (Fin 5) := ⟨1,2,[],[]⟩
def edge23 : PrefixSuffixStep (Fin 5) := ⟨2,3,[],[]⟩
def edge34 : PrefixSuffixStep (Fin 5) := ⟨3,4,[],[]⟩
def edge40 : PrefixSuffixStep (Fin 5) := ⟨4,0,[],[]⟩

def cycleStep (x : StrandLattice (Fin 5)) : StrandLattice (Fin 5) :=
  mtExactStep sigma zeroEdge (mtExactStep sigma edge40 (mtExactStep sigma edge34
    (mtExactStep sigma edge23 (mtExactStep sigma edge12 (mtExactStep sigma digitEdge x)))))

def ray : ℕ → StrandLattice (Fin 5)
  | 0 => 0
  | n+1 => cycleStep (ray n)

def U (x : Fin 5 → ℝ) : ℝ := x 0-x 1-x 2+x 4
def V (x : Fin 5 → ℝ) : ℝ := x 1-x 3-x 4
def intU (x : StrandLattice (Fin 5)) : ℤ := x 0-x 1-x 2+x 4

theorem incidence_int (x : StrandLattice (Fin 5)) :
    (incidenceMatrixInt sigma).mulVec x = ![x 0+x 4,x 0,x 1,x 2,x 3] := by
  funext i
  fin_cases i <;> simp [incidenceMatrixInt,incidenceMatrix_apply,sigma,Matrix.mulVec,
    dotProduct,Fin.sum_univ_succ]

theorem incidence_real (x : Fin 5 → ℝ) :
    incidenceApplyReal sigma x = ![x 0+x 4,x 0,x 1,x 2,x 3] := by
  funext i
  fin_cases i <;> simp [incidenceApplyReal,incidenceMatrix_apply,sigma,Fin.sum_univ_succ]

theorem neutral_rotation (x : Fin 5 → ℝ) :
    U (incidenceApplyReal sigma x) = -V x ∧
    V (incidenceApplyReal sigma x) = U x+V x := by
  rw [incidence_real]
  simp [U,V]
  constructor <;> ring

theorem U_smul (c : ℝ) (x : Fin 5 → ℝ) : U (c • x) = c*U x := by simp [U];ring
theorem V_smul (c : ℝ) (x : Fin 5 → ℝ) : V (c • x) = c*V x := by simp [V];ring

theorem U_omega_zero (P : PerronData sigma) : U P.omega = 0 := by
  have he : incidenceApplyReal sigma P.omega = P.lam • P.omega := by
    funext i
    exact P.eigen_omega i
  obtain ⟨hU,hV⟩ := neutral_rotation P.omega
  rw [he,U_smul] at hU
  rw [he,V_smul] at hV
  have hprod : (P.lam^2-P.lam+1)*U P.omega = 0 := by
    have hh := congrArg (fun t : ℝ => P.lam*t) hU
    nlinarith
  have hp : 0 < P.lam^2-P.lam+1 := by nlinarith [sq_nonneg (P.lam-1/2)]
  exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hp)

theorem U_prs (P : PerronData sigma) (x : Fin 5 → ℝ) : U (P.prs x) = U x := by
  have he : U (P.prs x) = U x-(∑ i, x i*P.omega_dual i)*U P.omega := by
    simp only [U,PerronData.prs,PerronData.pru,Pi.sub_apply]
    ring
  rw [he,U_omega_zero,mul_zero,sub_zero]

theorem cycle_drift (x : StrandLattice (Fin 5)) : intU (cycleStep x) = intU x+1 := by
  simp only [cycleStep,mtExactStep,incidence_int]
  simp [PrefixSuffixStep.digit,zeroEdge,digitEdge,edge12,edge23,edge34,edge40,
    wordVector,parikh,intU,basisVector]
  ring

theorem ray_drift (n : ℕ) : intU (ray n) = n := by
  induction n with
  | zero => simp [ray,intU]
  | succ n ih => rw [ray,cycle_drift,ih];simp

theorem zero_mem : (0 : StrandLattice (Fin 5)) ∈ exactQ sigma 0 := by
  refine ⟨[],?_,by simp [mtPathLatticeAddress]⟩
  refine ⟨trivial,trivial,?_⟩
  intro n
  have hvalid : PrefixSuffixPathValid sigma (List.replicate n zeroEdge) := by
    induction n with
    | zero => trivial
    | succ n ih =>
      cases n with
      | zero => exact ⟨rfl,trivial⟩
      | succ n => exact ⟨rfl,rfl,ih⟩
  refine ⟨List.replicate n zeroEdge,by simp,?_,?_,?_⟩
  · intro e he
    have heq := (List.mem_replicate.mp he).2
    subst e
    rfl
  · simpa using hvalid
  · cases n <;> simp [PrefixSuffixPathEndsAt,List.getLast?_replicate,zeroEdge]

theorem cycle_mem {x : StrandLattice (Fin 5)} (hx : x ∈ exactQ sigma 0) :
    cycleStep x ∈ exactQ sigma 0 := by
  apply exactQ_step (σ := sigma) (e := zeroEdge) rfl rfl rfl
  apply exactQ_step (σ := sigma) (e := edge40) rfl rfl rfl
  apply exactQ_step (σ := sigma) (e := edge34) rfl rfl rfl
  apply exactQ_step (σ := sigma) (e := edge23) rfl rfl rfl
  apply exactQ_step (σ := sigma) (e := edge12) rfl rfl rfl
  exact exactQ_step (σ := sigma) (e := digitEdge) rfl rfl rfl hx

theorem ray_mem (n : ℕ) : ray n ∈ exactQ sigma 0 := by
  induction n with
  | zero => exact zero_mem
  | succ n ih => exact cycle_mem ih

theorem stable_ray_drift (P : PerronData sigma) (n : ℕ) :
    U ((stableExactQRealization P).point (ray n)) = n := by
  change U (P.prs (latticeToReal (ray n))) = (n : ℝ)
  rw [U_prs]
  have h := congrArg (fun t : ℤ => (t : ℝ)) (ray_drift n)
  simpa [U,intU,latticeToReal] using h

theorem U_bound (x : Fin 5 → ℝ) : |U x| ≤ 4*‖x‖ := by
  have h0 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0
  have h1 : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 1
  have h2 : |x 2| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 2
  have h4 : |x 4| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 4
  have ha := abs_add_le (x 0-x 1-x 2) (x 4)
  have hb := abs_sub (x 0-x 1) (x 2)
  have hc := abs_sub (x 0) (x 1)
  unfold U
  linarith

/-- The precise stable boundedness input requested by parryBoundaryOf is
false for this canonical finite Parry substitution, for any Perron data. -/
theorem stable_qImage_not_bounded (P : PerronData sigma) :
    ¬ Bornology.IsBounded ((stableExactQRealization P).qImage 0) := by
  intro hb
  obtain ⟨C,hC⟩ := hb.exists_norm_le
  obtain ⟨n,hn⟩ := exists_nat_gt (4*C)
  have hm : (stableExactQRealization P).point (ray n) ∈ (stableExactQRealization P).qImage 0 :=
    ⟨ray n,ray_mem n,rfl⟩
  have hu := U_bound ((stableExactQRealization P).point (ray n))
  rw [stable_ray_drift,abs_of_nonneg (Nat.cast_nonneg n)] at hu
  have hc := hC _ hm
  linarith

#print axioms stable_qImage_not_bounded

-- #eval (List.range 2).map fun n => (n,(List.finRange 5).map (ray n),intU (ray n))
-- 
end Foundations.Substitutions.ParryNeutralDrift
