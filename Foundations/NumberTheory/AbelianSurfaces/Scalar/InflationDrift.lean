/- Ravel Project, various models
The moment operator of a nonsingular Pisot substitution in dimension
at least three has no fixed vector. A pair of reciprocal roots would
leave a nonempty product of strictly contracting conjugates. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SlowCut
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec Matrix Polynomial
noncomputable section
variable {n : ℕ} {sigma : Subst n} {beta : ℝ}
theorem reciprocal_excluded (hn : 3 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (det : sigma.mat.det ≠ 0) :
    ¬ (sigma.mat.charpoly.map (Int.castRingHom ℂ)).IsRoot (beta : ℂ)⁻¹ := by
  classical
  intro inv
  let P := sigma.mat.charpoly.map (Int.castRingHom ℂ)
  have mon : P.Monic := pisot.1.map _
  have mul : P.roots.count (beta : ℂ) = 1 := (count_roots P).trans pisot.2.2.1
  have mem : (beta : ℂ) ∈ P.roots := Multiset.count_pos.mp (by rw [mul]; decide)
  have nz : (beta : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans pisot.2.1).ne'
  have ne : (beta : ℂ)⁻¹ ≠ beta := by
    have h : beta⁻¹ < beta := lt_trans (inv_lt_one_of_one_lt₀ pisot.2.1) pisot.2.1
    exact_mod_cast h.ne
  obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem mem
  have a : (beta : ℂ)⁻¹ ∈ P.roots := (mem_roots mon.ne_zero).mpr inv
  rw [hs,Multiset.mem_cons] at a
  obtain ⟨u,hu⟩ := Multiset.exists_cons_of_mem (a.resolve_left ne)
  rw [hs,Multiset.count_cons_self] at mul
  have sm (z : ℂ) (hz : z ∈ u) : ‖z‖ < 1 := by
    have h : z ∈ s := by rw [hu]; exact Multiset.mem_cons_of_mem hz
    apply pisot.2.2.2 z (by change z ∈ P.roots; rw [hs]; exact Multiset.mem_cons_of_mem h)
    rintro rfl
    have := Multiset.count_pos.mpr h
    omega
  have spl : P.Splits := IsAlgClosed.splits _
  have card : P.roots.card = n := by
    rw [splits_iff_card_roots.mp spl]
    simp [P,pisot.1.natDegree_map,charpoly_natDegree_eq_dim]
  have nu : u ≠ 0 := by
    intro h
    rw [hs,hu,h,Multiset.card_cons,Multiset.card_cons,Multiset.card_zero] at card
    omega
  have small : ‖P.coeff 0‖ < 1 := by
    rw [spl.coeff_zero_eq_prod_roots_of_monic mon,hs,hu,Multiset.prod_cons,Multiset.prod_cons,
      ← mul_assoc (beta : ℂ),mul_inv_cancel₀ nz,one_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    exact norm_prod_lt_one _ sm nu
  have h : |(sigma.mat.charpoly.coeff 0 : ℝ)| < 1 := by
    simpa [P,coeff_map] using small
  have z := Int.abs_lt_one_iff.mp (show |sigma.mat.charpoly.coeff 0| < 1 by exact_mod_cast h)
  exact det (by rw [Matrix.det_eq_sign_charpoly_coeff,z,mul_zero])

def inflationOp (sigma : Subst n) (beta : ℝ) : Module.End ℝ (Fin n → ℝ) :=
  beta • Matrix.toLin' (sigma.mat.map (Int.castRingHom ℝ))

theorem drift_injective (hn : 3 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (det : sigma.mat.det ≠ 0) :
    Function.Injective (inflationOp sigma beta - (LinearMap.id : Module.End ℝ (Fin n → ℝ))) := by
  let R := sigma.mat.map (Int.castRingHom ℝ)
  have nz : (Matrix.scalar (Fin n) beta⁻¹ - R).det ≠ 0 := by
    rw [← Matrix.eval_charpoly]
    intro z
    have h : R.charpoly.IsRoot beta⁻¹ := z
    have c := h.map (f := Complex.ofRealHom)
    apply reciprocal_excluded hn pisot det
    unfold R at c
    rw [Matrix.charpoly_map,Polynomial.map_map, RingHom.ext_int (Complex.ofRealHom.comp (Int.castRingHom ℝ)) (Int.castRingHom ℂ)] at c
    simpa using c
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  change beta • (R *ᵥ x) - x = 0 at hx
  have h : beta⁻¹ • x = R *ᵥ x := by
    exact (inv_smul_eq_iff₀ (zero_lt_one.trans pisot.2.1).ne').mpr (sub_eq_zero.mp hx).symm
  apply Matrix.eq_zero_of_mulVec_eq_zero nz
  rw [Matrix.sub_mulVec,← h,sub_eq_zero]
  ext i
  simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
