import Foundations.Substitutions.Dynamics.GapIdentity
import Foundations.Substitutions.Dynamics.LengthCap
import Foundations.Substitutions.Model.SourceMassBudget

/-!
# Physical dwell and original owner in the blind mass budget

The normalized transfer uses the overlap length at both ends of an edge.
A field-valued row supersolution supplies a lower bound for the spectral
defect without requiring the exact dwell solution. Geometry is obtained
from cofactors of partial integer length demands.
-/
namespace PisotSpec.SourceMassBudget

open Matrix Polynomial

section Dwell
variable {V : Type*} [Fintype V]

/-- A left eigenmeasure for counts becomes a left eigenmeasure for physical
survival after weighting it by the actual overlap masses. -/
theorem physical_eigenmeasure (A : Matrix V V ℝ) (m μ : V → ℝ) {β ρ : ℝ}
    (hβ : 0 < β) (hm : ∀ s, 0 < m s) (eig : μ ᵥ* A = ρ • μ) :
    (fun s => μ s * m s) ᵥ* Foundations.Substitutions.Model.survivalMatrix β m A =
      (ρ/β) • (fun s => μ s * m s) := by
  funext t
  have h := congrFun eig t
  change ∑ s, μ s * A s t = ρ * μ t at h
  change (∑ s, (μ s * m s) * (A s t * m t / (β * m s))) = ρ / β * (μ t * m t)
  calc
    _ = (∑ s, μ s * A s t) * (m t / β) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      field_simp [hβ.ne',(hm s).ne']
    _ = _ := by rw [h]; ring

/-- If Q = m*f and K*f ≤ f-1, the defect is at least the reciprocal
of the maximum of f. The eigenmeasure-weighted bound between the two
can be sharper. Q need only satisfy the one-sided field inequalities. -/
theorem defect_from_mass_trial (A : Matrix V V ℝ) (m Q μ : V → ℝ) (β ρ T : ℝ)
    (hβ : 0 < β) (hm : ∀ s, 0 < m s) (hA : ∀ i j, 0 ≤ A i j)
    (hQ : ∀ s, 0 ≤ Q s) (cap : ∀ s, Q s ≤ T * m s)
    (eig : μ ᵥ* A = ρ • μ) (hμ : ∀ s, 0 ≤ μ s) (nz : ∃ s, 0 < μ s)
    (row : ∀ s, (A *ᵥ Q) s + β * m s ≤ β * Q s) :
    1 / T ≤ (μ ⬝ᵥ m) / (μ ⬝ᵥ Q) ∧ (μ ⬝ᵥ m) / (μ ⬝ᵥ Q) ≤ 1 - ρ / β := by
  obtain ⟨j,hj⟩ := nz
  have qpos (s : V) : 0 < Q s := by
    have h0 : 0 ≤ (A *ᵥ Q) s := Finset.sum_nonneg fun t _ => mul_nonneg (hA s t) (hQ t)
    have h := (add_pos_of_nonneg_of_pos h0 (mul_pos hβ (hm s))).trans_le (row s)
    exact pos_of_mul_pos_right h hβ.le
  have mpos : 0 < μ ⬝ᵥ m := (mul_pos hj (hm j)).trans_le
    (Finset.single_le_sum (fun s _ => mul_nonneg (hμ s) (hm s).le) (Finset.mem_univ j))
  have den : 0 < μ ⬝ᵥ Q := (mul_pos hj (qpos j)).trans_le
    (Finset.single_le_sum (fun s _ => mul_nonneg (hμ s) (hQ s)) (Finset.mem_univ j))
  have ht : 0 < T := pos_of_mul_pos_left ((qpos j).trans_le (cap j)) (hm j).le
  constructor
  · rw [div_le_div_iff₀ ht den,one_mul]
    change (∑ s, μ s * Q s) ≤ (∑ s, μ s * m s) * T
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun s _ => by nlinarith only [mul_le_mul_of_nonneg_left (cap s) (hμ s)]
  · have summed : (μ ⬝ᵥ (A *ᵥ Q)) + β * (μ ⬝ᵥ m) ≤ β * (μ ⬝ᵥ Q) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun s _ => by nlinarith only [mul_le_mul_of_nonneg_left (row s) (hμ s)]
    rw [dotProduct_mulVec,eig,smul_dotProduct,smul_eq_mul] at summed
    rw [div_le_iff₀ den]
    have h : 1 - ρ/β = (β-ρ)/β := by field_simp
    rw [h,div_mul_eq_mul_div,le_div_iff₀ hβ]
    linarith

end Dwell

section Restart
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Each missing row fraction is reinjected at the chosen restart state. -/
def restart (K : Matrix V V ℝ) (d : V → ℝ) (r : V) : Matrix V V ℝ :=
  fun i j => K i j + if j = r then d i else 0

theorem restart_stochastic (K : Matrix V V ℝ) (d : V → ℝ) (r : V)
    (partition : ∀ i, (∑ j, K i j) + d i = 1) (i : V) :
    ∑ j, restart K d r i j = 1 := by
  simpa [restart,Finset.sum_add_distrib] using partition i

/-- Stationarity equates the mean drift of any observable with the
reinjected physical leakage flux times its value at the restart state. -/
theorem restart_balance (K : Matrix V V ℝ) (d π f : V → ℝ) (r : V)
    (stationary : π ᵥ* restart K d r = π) :
    π ⬝ᵥ (f - K *ᵥ f) = (π ⬝ᵥ d) * f r := by
  have step : restart K d r *ᵥ f = K *ᵥ f + (fun i => d i * f r) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, restart, add_mul, Finset.sum_add_distrib, Pi.add_apply]
    simp [ite_mul]
  have h := congrArg (fun v => v ⬝ᵥ f) stationary
  change (π ᵥ* restart K d r) ⬝ᵥ f = π ⬝ᵥ f at h
  rw [← dotProduct_mulVec,step,dotProduct_add] at h
  have factor : π ⬝ᵥ (fun i => d i * f r) = (π ⬝ᵥ d) * f r := by
    simp only [dotProduct,Finset.sum_mul,mul_assoc]
  rw [factor] at h
  rw [dotProduct_sub]
  linarith

/-- The physical dwell from a chosen state is the reciprocal of stationary
leakage after restart there, with no reversibility assumption. -/
theorem restart_dwell_flux (K : Matrix V V ℝ) (d π f : V → ℝ) (r : V)
    (stationary : π ᵥ* restart K d r = π) (probability : ∑ i, π i = 1)
    (dwell : f - K *ᵥ f = fun _ => 1) : (π ⬝ᵥ d) * f r = 1 := by
  rw [← restart_balance K d π f r stationary, dwell, dotProduct]
  simpa using probability

theorem restart_flux_of_trial (K : Matrix V V ℝ) (d π f : V → ℝ) (r : V)
    (stationary : π ᵥ* restart K d r = π) (probability : ∑ i, π i = 1) (positive : ∀ i, 0 ≤ π i)
    (trial : ∀ i, 1 ≤ f i - (K *ᵥ f) i) :
    1 ≤ (π ⬝ᵥ d) * f r := by
  rw [← restart_balance K d π f r stationary,← probability,dotProduct]
  exact Finset.sum_le_sum fun i _ => by simpa using mul_le_mul_of_nonneg_left (trial i) (positive i)

end Restart

section Owner
variable {n : ℕ} [Nonempty (Fin n)]

/-- Omitting some parent demand suffices to recover the primitive length
ray up to a nonzero scale. All omitted-parent choices can be generated
from n and the arity profile. -/
theorem exists_cofactor_ray (M : Matrix (Fin n) (Fin n) ℤ)
    (β : ℝ) (ell : Fin n → ℝ) (positive : ∀ a, 0 < ell a)
    (eig : ell ᵥ* (M.map (Int.cast : ℤ → ℝ)) = β • ell)
    (primitive : ∃ k : ℕ, ∀ i j, 0 < ((M.map (Int.cast : ℤ → ℝ))^k) i j) :
    ∃ i c, c ≠ (0 : ℝ) ∧ ∀ j, (M.charmatrix.map (LengthCap.evalR β)).adjugate i j = c * ell j := by
  obtain ⟨k,hk⟩ := primitive
  let A := M.charmatrix.map (LengthCap.evalR β)
  have null : ell ᵥ* A = 0 := (LengthCap.vecMul_charmatrix_eq_zero M β ell).mpr eig
  have parallel (u : Fin n → ℝ) (h : u ᵥ* A = 0) : ∃ c : ℝ, u = c • ell :=
    LengthCap.left_parallel_of_primitive _ k hk β ell positive eig u
      ((LengthCap.vecMul_charmatrix_eq_zero M β u).mp h)
  obtain ⟨i,j,hnz⟩ := LengthCap.adjugate_ne_zero_of_parallel A ell positive null parallel
  have hdet : A.det = 0 := Matrix.exists_vecMul_eq_zero_iff.mp
    ⟨ell,fun h => (positive j).ne' (congrFun h j),null⟩
  have prod : A.adjugate * A = 0 := by rw [Matrix.adjugate_mul,hdet,zero_smul]
  have rowNull : (fun b => A.adjugate i b) ᵥ* A = 0 := by
    funext b
    exact congrFun (congrFun prod i) b
  obtain ⟨c,ray⟩ := parallel _ rowNull
  exact ⟨i,c,fun h => hnz (by simpa [h] using congrFun ray j),fun b => congrFun ray b⟩

/-- An adjugate row is fixed by every column except the omitted one.
In the library convention an incidence column belongs to the parent letter. -/
theorem cofactor_row_ignores_parent {R : Type*} [CommRing R] (A B : Matrix (Fin n) (Fin n) R)
    (i : Fin n) (agree : ∀ u v, v ≠ i → A u v = B u v) (j : Fin n) :
    A.adjugate i j = B.adjugate i j := by
  change A.adjugate.transpose j i = B.adjugate.transpose j i
  rw [Matrix.adjugate_transpose, Matrix.adjugate_transpose, Matrix.adjugate_apply, Matrix.adjugate_apply]
  congr 1
  ext u v
  by_cases h : u=i
  · subst u
    simp
  · simpa [Matrix.updateRow_ne h] using agree v u h

/-- The independent ownership test for a certified closed source uses
the degree of the field in its positive length equation. -/
theorem low_degree_owner (M : Matrix (Fin n) (Fin n) ℤ) (β : ℝ) (ell : Fin n → ℝ)
    (positive : ∀ a, 0 < ell a) (eig : ell ᵥ* (M.map (Int.cast : ℤ → ℝ)) = β • ell)
    (degree : (minpoly ℚ β).natDegree < n) :
    ¬ Irreducible (M.charpoly.map (Int.castRingHom ℚ)) := by
  intro irred
  let j : Fin n := Classical.arbitrary _
  have det := Matrix.exists_vecMul_eq_zero_iff.mp
    ⟨ell, fun h => (positive j).ne' (congrFun h j), (LengthCap.vecMul_charmatrix_eq_zero M β ell).mpr eig⟩
  have hr : LengthCap.evalR β M.charpoly = 0 := (RingHom.map_det _ M.charmatrix).trans det
  have hroot : aeval β (M.charpoly.map (Int.castRingHom ℚ)) = 0 := by
    rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap, aeval_def]
    simpa [LengthCap.evalR, eval_map] using hr
  have hmin := minpoly.eq_of_irreducible_of_monic irred hroot (M.charpoly_monic.map _)
  rw [← hmin, M.charpoly_monic.natDegree_map] at degree
  simpa [Matrix.charpoly_natDegree_eq_dim] using degree

end Owner
end PisotSpec.SourceMassBudget
