import Foundations.Substitutions.Dynamics.NonunitConjugateProducts

/-! A Galois maximum principle for the UNIT branch. The checked complete
Pisot conjugate family has only the full-norm multiplicative relation.
No NC-to-mode extraction or phase descent is presumed. -/
namespace Foundations.Substitutions.Dynamics.PisotConjugateRelations

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {I : Type*} [Fintype I] [Nonempty I]

theorem logarithmic_maximum_principle (weight : I → I → ℝ) (c : I → ℝ)
    (rows : ∀ i, (∑ j, weight i j)=0)
    (off : ∀ i j, j≠i → weight i j < 0)
    (relations : ∀ i, (∑ j, weight i j*c j)=0) : ∀ i j, c i=c j := by
  classical
  obtain ⟨m,_,maximal⟩ := Finset.exists_max_image Finset.univ c Finset.univ_nonempty
  have nonpositive (j : I) : weight m j*(c m-c j) ≤ 0 := by
    by_cases same : j=m
    · subst j; simp
    · exact mul_nonpos_of_nonpos_of_nonneg (off m j same).le
        (sub_nonneg.mpr (maximal j (Finset.mem_univ j)))
  have total : (∑ j, weight m j*(c m-c j))=0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,rows,relations]
    simp
  have each := (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => nonpositive j)).mp total
  have constant (j : I) : c m=c j := by
    by_cases same : j=m
    · simp [same]
    · have product := each j (Finset.mem_univ j)
      exact sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_left (off m j same).ne)
  intro i j
  exact (constant i).symm.trans (constant j)

variable {L : Type*} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L] [Normal ℚ L]

/-- All hypotheses are checked conjugate-family data: no group action or
phase linearity is supplied as an extra assumption. Galois moves follow
from normality and conjugacy, uniformly for the whole family. -/
theorem unit_conjugate_relation_constant (embed : L →ₐ[ℚ] ℂ)
    (eigenvalue : I → L) (injective : Function.Injective eigenvalue) (perron : I)
    (conjugates : ∀ i, IsConjRoot ℚ (eigenvalue perron) (eigenvalue i))
    (complete : ∀ x : L, IsConjRoot ℚ (eigenvalue perron) x → ∃ i, eigenvalue i=x)
    (expanding : 1 < ‖embed (eigenvalue perron)‖)
    (stable : ∀ i, i≠perron → ‖embed (eigenvalue i)‖ < 1)
    (unit : (∏ i, eigenvalue i)=1 ∨ (∏ i, eigenvalue i)= -1)
    (k : I → ℤ) (relation : (∏ i, (eigenvalue i)^(k i))=1) :
    ∀ i j, k i=k j := by
  classical
  let sigma (i : I) : L ≃ₐ[ℚ] L := Classical.choose (conjugates i).exists_algEquiv
  have moves (i : I) : sigma i (eigenvalue i)=eigenvalue perron :=
    Classical.choose_spec (conjugates i).exists_algEquiv
  have prod_nonzero : (∏ i, eigenvalue i)≠0 := by rcases unit with h | h <;> rw [h] <;> simp
  have root_nonzero (j : I) : eigenvalue j≠0 :=
    Finset.prod_ne_zero_iff.mp prod_nonzero j (Finset.mem_univ j)
  have row_positive (i j : I) : 0 < ‖embed (sigma i (eigenvalue j))‖ := by
    apply norm_pos_iff.mpr
    intro zero
    apply root_nonzero j
    apply (sigma i).injective
    apply embed.injective
    simpa using zero
  let weight (i j : I) := Real.log ‖embed (sigma i (eigenvalue j))‖
  have rows (i : I) : (∑ j, weight i j)=0 := by
    have norm_product : (∏ j, ‖embed (sigma i (eigenvalue j))‖)=1 := by
      rw [← norm_prod,← map_prod,← map_prod]
      rcases unit with h | h <;> rw [h] <;> simp
    have logs := Real.log_prod (s := Finset.univ) (fun j _ => (row_positive i j).ne')
    rw [norm_product,Real.log_one] at logs
    exact logs.symm
  have off (i j : I) (different : j≠i) : weight i j < 0 := by
    have conjugate := (conjugates j).trans (isConjRoot_of_algEquiv (eigenvalue j) (sigma i))
    obtain ⟨r,hr⟩ := complete _ conjugate
    have not_perron : r≠perron := by
      intro same
      have equal : sigma i (eigenvalue j)=sigma i (eigenvalue i) := by
        rw [moves,← hr,same]
      exact different (injective ((sigma i).injective equal))
    have below := stable r not_perron
    rw [hr] at below
    exact Real.log_neg (row_positive i j) below
  have log_relations (i : I) : (∑ j, weight i j*(k j : ℝ))=0 := by
    have norm_product : (∏ j, ‖embed (sigma i (eigenvalue j))‖^(k j))=1 := by
      calc
        _ = ‖embed (sigma i (∏ j, (eigenvalue j)^(k j)))‖ := by
          simp only [map_prod,map_zpow₀,norm_prod,norm_zpow]
        _ = 1 := by rw [relation]; simp
    have logs := Real.log_prod (s := Finset.univ)
      (f := fun j => ‖embed (sigma i (eigenvalue j))‖^(k j))
      (fun j _ => zpow_ne_zero (k j) (row_positive i j).ne')
    rw [norm_product,Real.log_one] at logs
    simp_rw [Real.log_zpow] at logs
    simpa only [weight,mul_comm] using logs.symm
  have constant := logarithmic_maximum_principle weight (fun j => (k j : ℝ)) rows off log_relations
  intro i j
  exact_mod_cast constant i j

end Foundations.Substitutions.Dynamics.PisotConjugateRelations
