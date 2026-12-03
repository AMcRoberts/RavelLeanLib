import Mathlib
import Foundations.Substitutions.Dynamics.TrapSwapRank

/-!
# No extensive skew-pair eigenmode in a Pisot eigenbasis

The proof uses explicit diagonal entries and complex absolute values; no
exterior-power spectral classification is assumed. Passing an actual matrix
to this eigenbasis and constructing a nonzero extensive NC pair mode are
separate obligations, not hidden premises of an LCP claim.
-/
namespace Foundations.Substitutions.Dynamics.PisotExteriorExclusion

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem distinct_product_norm_lt (beta : ℝ) (expanding : 1 < beta)
    (eigenvalue : I → ℂ) (perron : I)
    (dominant : eigenvalue perron=(beta : ℂ))
    (stable : ∀ i, i≠perron → ‖eigenvalue i‖<1)
    (i j : I) (distinct : i≠j) : ‖eigenvalue i*eigenvalue j‖<beta := by
  have hb : 0 < beta := lt_trans zero_lt_one expanding
  have hn : ‖(beta : ℂ)‖=beta := by
    simp [Complex.norm_real,abs_of_pos hb]
  rw [norm_mul]
  by_cases hi : i=perron
  · subst i
    have hj : j≠perron := Ne.symm distinct
    rw [dominant,hn]
    nlinarith [stable j hj]
  · by_cases hj : j=perron
    · subst j
      rw [dominant,hn]
      nlinarith [stable i hi]
    · have hleft := stable i hi
      have hright := stable j hj
      have hprod := mul_nonneg (sub_nonneg.mpr hleft.le) (norm_nonneg (eigenvalue j))
      nlinarith

theorem diagonal_skew_eigenmode_zero (beta : ℝ) (expanding : 1 < beta)
    (eigenvalue : I → ℂ) (perron : I)
    (dominant : eigenvalue perron=(beta : ℂ))
    (stable : ∀ i, i≠perron → ‖eigenvalue i‖<1)
    (Q : Matrix I I ℂ) (skew : ∀ i j, Q i j= -Q j i)
    (extensive : Matrix.diagonal eigenvalue*Q*(Matrix.diagonal eigenvalue).transpose=
      (beta : ℂ) • Q) : Q=0 := by
  ext i j
  by_cases equal : i=j
  · subst j
    have hs := skew i i
    change Q i i=0
    linear_combination (1/2 : ℂ) * hs
  · by_contra nonzero
    have hq : Q i j≠0 := nonzero
    have he := congrArg (fun T : Matrix I I ℂ => T i j) extensive
    simp only [Matrix.diagonal_transpose,Matrix.mul_diagonal,Matrix.diagonal_mul,
      Matrix.smul_apply,smul_eq_mul] at he
    have same : eigenvalue i*eigenvalue j=(beta : ℂ) := by
      apply mul_right_cancel₀ hq
      calc
        eigenvalue i*eigenvalue j*Q i j = eigenvalue i*Q i j*eigenvalue j := by ring
        _ = (beta : ℂ)*Q i j := he
    have hn := distinct_product_norm_lt beta expanding eigenvalue perron dominant stable i j equal
    rw [same] at hn
    have hb : 0 < beta := lt_trans zero_lt_one expanding
    simpa [Complex.norm_real,abs_of_pos hb] using hn

/-- Coordinate-free consumer of an explicit Pisot eigenbasis. The basis
and its inverse are checked matrix data, not a spectral classification axiom. -/
theorem skew_eigenmode_zero (beta : ℝ) (expanding : 1 < beta)
    (eigenvalue : I → ℂ) (perron : I)
    (dominant : eigenvalue perron=(beta : ℂ))
    (stable : ∀ i, i≠perron → ‖eigenvalue i‖<1)
    (M U V : Matrix I I ℂ) (inverse : V*U=1)
    (basis : U*M=Matrix.diagonal eigenvalue*U)
    (Q : Matrix I I ℂ) (skew : Q.transpose= -Q)
    (extensive : M*Q*M.transpose=(beta : ℂ) • Q) : Q=0 := by
  let T := U*Q*U.transpose
  have ht : T.transpose= -T := by
    simp only [T,Matrix.transpose_mul,Matrix.transpose_transpose,skew,
      Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]
  have he : Matrix.diagonal eigenvalue*T*(Matrix.diagonal eigenvalue).transpose=
      (beta : ℂ) • T := by
    calc
      _ = (Matrix.diagonal eigenvalue*U)*Q*(Matrix.diagonal eigenvalue*U).transpose := by
        simp only [T,Matrix.transpose_mul,Matrix.mul_assoc]
      _ = (U*M)*Q*(U*M).transpose := by rw [← basis]
      _ = U*(M*Q*M.transpose)*U.transpose := by
        simp only [Matrix.transpose_mul,Matrix.mul_assoc]
      _ = (beta : ℂ) • T := by
        rw [extensive]
        simp only [T,Matrix.mul_smul,Matrix.smul_mul]
  have hz : T=0 := diagonal_skew_eigenmode_zero beta expanding eigenvalue perron
    dominant stable T (fun i j => congrArg (fun X : Matrix I I ℂ => X j i) ht) he
  calc
    Q = (V*U)*Q*(V*U).transpose := by rw [inverse]; simp
    _ = V*T*V.transpose := by simp only [T,Matrix.transpose_mul,Matrix.mul_assoc]
    _ = 0 := by rw [hz]; simp

/-- At one conjugate where the largest exponent is on the expanding root,
the logarithmic relation has one norm term and a nonnegative sum over the
contracting roots. Thus there is no cancellation between unequal powers. -/
theorem pisot_log_resonance_exponents_equal (c : I → ℤ) (l : I → ℝ) (j : I)
    (maximal : ∀ i, c i ≤ c j) (nonneg : 0 ≤ c j)
    (stable : ∀ i, i ≠ j → l i < 0)
    (norm_ge : 0 ≤ ∑ i, l i) (relation : ∑ i, (c i : ℝ) * l i = 0) :
    (∀ i, c i = c j) ∧ (c j : ℝ) * (∑ i, l i) = 0 := by
  have hterms (i : I) : 0 ≤ ((c i : ℝ) - (c j : ℝ)) * l i := by
    by_cases hi : i = j
    · simp [hi]
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast maximal i))
        (stable i hi).le
  have hsum : ∑ i, ((c i : ℝ) - (c j : ℝ)) * l i = 0 := by
    have he : ∑ i, ((c i : ℝ) - (c j : ℝ)) * l i = -(c j : ℝ) * (∑ i, l i) := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, relation, zero_sub, neg_mul]
    have hn : 0 ≤ (c j : ℝ) * (∑ i, l i) := mul_nonneg (by exact_mod_cast nonneg) norm_ge
    linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => hterms i)]
  refine ⟨?_, ?_⟩
  · intro i
    by_cases hi : i = j
    · simp [hi]
    · have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hterms i)).mp hsum i (Finset.mem_univ i)
      exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (stable i hi).ne)
  · simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, relation, zero_sub, neg_eq_zero] at hsum
    exact hsum

/-- For an irreducible Pisot spectrum, test each exponent at a conjugate
which sends it to the expanding place. An exponent relation has constant
exponents, and a nonunit spectrum admits only the zero relation.
`transitive_relation` is the logarithmic form of applying the conjugations
to the same multiplicative relation. -/
theorem pisot_resonance_of_conjugate_relations (c : I → ℤ) (l : I → ℝ) (perron : I)
    (nonneg_total : 0 ≤ ∑ i, c i) (stable : ∀ i, i ≠ perron → l i < 0)
    (norm_ge : 0 ≤ ∑ i, l i)
    (transitive_relation : ∀ j : I, ∃ g : Equiv.Perm I, g j = perron ∧
      ∑ i, (c i : ℝ) * l (g i) = 0) :
    ∃ t : ℤ, (∀ i, c i = t) ∧ (t : ℝ) * (∑ i, l i) = 0 := by
  classical
  have : Nonempty I := ⟨perron⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ c Finset.univ_nonempty
  have hmax (i : I) : c i ≤ c j := hj i (Finset.mem_univ i)
  have hj0 : 0 ≤ c j := by
    by_contra! hn
    exact (not_lt_of_ge nonneg_total) (Finset.sum_neg (fun i _ => (hmax i).trans_lt hn) Finset.univ_nonempty)
  obtain ⟨g, hg, hr⟩ := transitive_relation j
  have hs : ∀ i, i ≠ j → l (g i) < 0 := fun i hi => stable _ (fun he => hi (g.injective (he.trans hg.symm)))
  have hn : (∑ i, l (g i)) = ∑ i, l i := Equiv.sum_comp g l
  have hh := pisot_log_resonance_exponents_equal c (fun i => l (g i)) j hmax hj0 hs (hn.symm ▸ norm_ge) hr
  exact ⟨c j, hh.1, by simpa only [hn] using hh.2⟩

/-- A higher tensor degree can have eigenvalue `beta` only in a norm-one
spectrum, and its degree must be one modulo the field degree. A
conjugation sends the entire eigenvalue equation to another such equation. -/
theorem pisot_higher_tensor_resonance (root : I → ℂ) (perron : I) (a : I → ℕ)
    (hne : ∀ i, root i ≠ 0) (stable : ∀ i, i ≠ perron → ‖root i‖ < 1)
    (norm_ge : 1 ≤ ∏ i, ‖root i‖) (degree : 1 < ∑ i, a i)
    (conjugate : ∀ j : I, ∃ g : Equiv.Perm I, g j = perron ∧
      (∏ i, root (g i) ^ a i) = root (g perron)) :
    (∏ i, ‖root i‖) = 1 ∧ ∃ t : ℕ, 0 < t ∧ (∑ i, a i) = Fintype.card I * t + 1 := by
  classical
  let c : I → ℤ := fun i => (a i : ℤ) - if i = perron then 1 else 0
  have hn (i) : 0 < ‖root i‖ := norm_pos_iff.mpr (hne i)
  have total : (∑ i, c i) = ((∑ i, a i : ℕ) : ℤ) - 1 := by
    simp [c, Finset.sum_sub_distrib]
  have total_pos : 0 < ∑ i, c i := by rw [total]; exact sub_pos.mpr (by exact_mod_cast degree)
  have hnorm : 0 ≤ ∑ i, Real.log ‖root i‖ := by
    rw [← Real.log_prod (fun i _ => (hn i).ne')]
    exact Real.log_nonneg norm_ge
  have hcon : ∀ j : I, ∃ g : Equiv.Perm I, g j = perron ∧
      ∑ i, (c i : ℝ) * Real.log ‖root (g i)‖ = 0 := by
    intro j
    obtain ⟨g, hg, h⟩ := conjugate j
    refine ⟨g, hg, ?_⟩
    have hlog := congrArg (fun z : ℂ => Real.log ‖z‖) h
    simp only [norm_prod, norm_pow] at hlog
    rw [Real.log_prod (fun i _ => pow_ne_zero _ (hn (g i)).ne')] at hlog
    simp only [Real.log_pow] at hlog
    rw [show (∑ i, (c i : ℝ) * Real.log ‖root (g i)‖) =
        (∑ i, (a i : ℝ) * Real.log ‖root (g i)‖) - Real.log ‖root (g perron)‖ by
      simp only [c, Int.cast_sub, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib,
        Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]]
    rw [hlog, sub_self]
  obtain ⟨t, ht, hz⟩ := pisot_resonance_of_conjugate_relations c
    (fun i => Real.log ‖root i‖) perron total_pos.le
    (fun i hi => Real.log_neg (hn i) (stable i hi)) hnorm hcon
  have hsum : (∑ i, c i) = (Fintype.card I : ℤ) * t := by simp [ht]
  have htpos : 0 < t := by
    rw [hsum] at total_pos
    exact pos_of_mul_pos_right total_pos (by positivity)
  have hzlog := (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast htpos.ne')
  rw [← Real.log_prod (fun i _ => (hn i).ne')] at hzlog
  have hprod : 0 < ∏ i, ‖root i‖ := Finset.prod_pos fun i _ => hn i
  have hunit : (∏ i, ‖root i‖) = 1 := by
    rw [← Real.exp_log hprod, hzlog, Real.exp_zero]
  refine ⟨hunit, t.toNat, by omega, ?_⟩
  have hd : ((∑ i, a i : ℕ) : ℤ) = (Fintype.card I : ℤ) * t + 1 := by linarith [total, hsum]
  exact_mod_cast hd.trans (by rw [Int.toNat_of_nonneg htpos.le] : _ =
    (Fintype.card I : ℤ) * (t.toNat : ℤ) + 1)

omit [DecidableEq I] in
theorem pisot_root_permutation {L : Type*} [Field L] [Algebra ℚ L]
    [Normal ℚ L] (root : I → L) (perron j : I)
    (distinct : Function.Injective root) (hAlg : IsAlgebraic ℚ (root perron))
    (roots : ∀ x : L, Polynomial.aeval x (minpoly ℚ (root perron)) = 0 ↔ ∃ i, root i = x) :
    ∃ (σ : L ≃ₐ[ℚ] L) (g : Equiv.Perm I), g j = perron ∧ ∀ i, root (g i) = σ (root i) := by
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root hAlg ((roots _).2 ⟨j, rfl⟩)
  have hs (i : I) : ∃ k, root k = σ (root i) := by
    apply (roots _).1
    rw [Polynomial.aeval_algHom_apply σ (root i), (roots _).2 ⟨i, rfl⟩, map_zero]
  classical
  choose f hf using hs
  have hfinj : Function.Injective f := fun i j h => distinct (σ.injective (by rw [← hf i, ← hf j, h]))
  let g : Equiv.Perm I := Equiv.ofBijective f ⟨hfinj, Finite.surjective_of_injective hfinj⟩
  exact ⟨σ, g, distinct ((hf j).trans hσ), hf⟩

/-- In an actual normal field containing the irreducible spectrum,
the equations at the conjugates follow from the single proposed tensor
eigenvalue equation. -/
theorem irreducible_pisot_tensor_resonance {L : Type*} [Field L] [Algebra ℚ L] [Normal ℚ L]
    (root : I → L) (arch : L →+* ℂ) (perron : I) (a : I → ℕ)
    (distinct : Function.Injective root) (hAlg : IsAlgebraic ℚ (root perron))
    (roots : ∀ x : L, Polynomial.aeval x (minpoly ℚ (root perron)) = 0 ↔ ∃ i, root i = x)
    (hne : ∀ i, root i ≠ 0) (stable : ∀ i, i ≠ perron → ‖arch (root i)‖ < 1)
    (norm_ge : 1 ≤ ∏ i, ‖arch (root i)‖) (degree : 1 < ∑ i, a i)
    (relation : (∏ i, root i ^ a i) = root perron) :
    (∏ i, ‖arch (root i)‖) = 1 ∧ ∃ t : ℕ, 0 < t ∧ (∑ i, a i) = Fintype.card I * t + 1 := by
  apply pisot_higher_tensor_resonance (fun i => arch (root i)) perron a
    (fun i => (map_ne_zero_iff arch arch.injective).mpr (hne i)) stable norm_ge degree
  intro j
  obtain ⟨σ, g, hg, hf⟩ := pisot_root_permutation root perron j distinct hAlg roots
  refine ⟨g, hg, ?_⟩
  simp_rw [hf, ← map_pow]
  rw [← map_prod, ← map_prod, relation]

/-- Conjugating a maximal exponent onto the expanding root gives a
lower bound on that conjugate in terms of the field norm. -/
theorem pisot_tensor_max_power_le {L : Type*} [Field L] [Algebra ℚ L] [Normal ℚ L]
    (root : I → L) (arch : L →+* ℂ) (perron j : I) (a : I → ℕ)
    (distinct : Function.Injective root) (hAlg : IsAlgebraic ℚ (root perron))
    (roots : ∀ x : L, Polynomial.aeval x (minpoly ℚ (root perron)) = 0 ↔ ∃ i, root i = x)
    (stable : ∀ i, i ≠ perron → ‖arch (root i)‖ ≤ 1)
    (maximal : ∀ i, a i ≤ a j) (bound : ℝ)
    (conjugate_bound : ∀ σ : L ≃ₐ[ℚ] L, ‖arch (σ (∏ i, root i ^ a i))‖ ≤ bound) :
    (∏ i, ‖arch (root i)‖) ^ a j ≤ bound := by
  obtain ⟨σ, g, hg, hf⟩ := pisot_root_permutation root perron j distinct hAlg roots
  calc
    (∏ i, ‖arch (root i)‖) ^ a j = ∏ i, ‖arch (root (g i))‖ ^ a j := by
      rw [Finset.prod_pow, Equiv.prod_comp g (fun i => ‖arch (root i)‖)]
    _ ≤ ∏ i, ‖arch (root (g i))‖ ^ a i := by
      refine Finset.prod_le_prod (fun i _ => pow_nonneg (norm_nonneg _) _) (fun i _ => ?_)
      by_cases hi : i = j
      · simp [hi]
      · exact pow_le_pow_of_le_one (norm_nonneg _)
          (stable _ (fun he => hi (g.injective (he.trans hg.symm)))) (maximal i)
    _ = ‖arch (σ (∏ i, root i ^ a i))‖ := by
      simp only [hf, map_prod, map_pow, norm_prod, norm_pow]
    _ ≤ bound := conjugate_bound σ

/-- Exact degree bound for a homogeneous tensor eigenvalue all of whose
conjugates lie in a fixed disk. For a nonunit norm the allowed degrees
are bounded independently of the tensor eigenvalue's phase. -/
theorem pisot_tensor_degree_bound {L : Type*} [Field L] [Algebra ℚ L] [Normal ℚ L]
    (root : I → L) (arch : L →+* ℂ) (perron : I) (a : I → ℕ)
    (distinct : Function.Injective root) (hAlg : IsAlgebraic ℚ (root perron))
    (roots : ∀ x : L, Polynomial.aeval x (minpoly ℚ (root perron)) = 0 ↔ ∃ i, root i = x)
    (stable : ∀ i, i ≠ perron → ‖arch (root i)‖ ≤ 1)
    (norm_ge : 1 ≤ ∏ i, ‖arch (root i)‖) (bound : ℝ)
    (conjugate_bound : ∀ σ : L ≃ₐ[ℚ] L, ‖arch (σ (∏ i, root i ^ a i))‖ ≤ bound) :
    (∏ i, ‖arch (root i)‖) ^ (∑ i, a i) ≤ bound ^ Fintype.card I := by
  have : Nonempty I := ⟨perron⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  have hm (i : I) : a i ≤ a j := hj i (Finset.mem_univ i)
  have htotal : (∑ i, a i) ≤ a j * Fintype.card I := by
    calc
      (∑ i, a i) ≤ ∑ _i : I, a j := Finset.sum_le_sum fun i _ => hm i
      _ = a j * Fintype.card I := by simp [Nat.mul_comm]
  let normProd := ∏ i, ‖arch (root i)‖
  have hb := pisot_tensor_max_power_le root arch perron j a distinct hAlg roots stable hm
    bound conjugate_bound
  change normProd ^ (∑ i, a i) ≤ bound ^ Fintype.card I
  change normProd ^ a j ≤ bound at hb
  calc
    normProd ^ (∑ i, a i) ≤ normProd ^ (a j * Fintype.card I) :=
      pow_le_pow_right₀ norm_ge htotal
    _ ≤ bound ^ Fintype.card I := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans norm_ge) _) hb _

/-- A bounded conjugacy orbit also bounds the spread of the exponents.
For units this controls tensor monomials after removal of a common
determinant power, even at unbounded total degree. -/
theorem pisot_tensor_exponent_spread {L : Type*} [Field L] [Algebra ℚ L] [Normal ℚ L]
    (root : I → L) (arch : L →+* ℂ) (perron i j : I) (a : I → ℕ)
    (distinct : Function.Injective root) (hAlg : IsAlgebraic ℚ (root perron))
    (roots : ∀ x : L, Polynomial.aeval x (minpoly ℚ (root perron)) = 0 ↔ ∃ i, root i = x)
    (rate bound : ℝ) (rate_le : rate ≤ 1) (bound_nonneg : 0 ≤ bound)
    (stable : ∀ t, t ≠ perron → ‖arch (root t)‖ ≤ rate)
    (maximal : ∀ t, a t ≤ a j) (different : i ≠ j)
    (conjugate_bound : ∀ σ : L ≃ₐ[ℚ] L, ‖arch (σ (∏ t, root t ^ a t))‖ ≤ bound) :
    (∏ t, ‖arch (root t)‖) ^ a j ≤ bound * rate ^ (a j - a i) := by
  obtain ⟨σ, g, hg, hf⟩ := pisot_root_permutation root perron j distinct hAlg roots
  let r (t : I) := ‖arch (root (g t))‖
  let e (t : I) := if t = i then a j - a i else 0
  have hstable (t : I) (ht : t ≠ j) : r t ≤ rate :=
    stable _ (fun he => ht (g.injective (he.trans hg.symm)))
  have hr (t : I) : 0 ≤ r t := norm_nonneg _
  have he (t : I) : a t + e t ≤ a j := by
    by_cases ht : t = i
    · subst t
      simp [e, Nat.add_sub_of_le (maximal i)]
    · simpa [e, ht] using maximal t
  have hmono (t : I) : r t ^ a j ≤ r t ^ (a t + e t) := by
    by_cases ht : t = j
    · simp [ht, e, different.symm]
    · exact pow_le_pow_of_le_one (hr t) ((hstable t ht).trans rate_le) (he t)
  have hproduct : (∏ t, r t ^ a t) = ‖arch (σ (∏ t, root t ^ a t))‖ := by
    simp only [r, hf, map_prod, map_pow, norm_prod, norm_pow]
  calc
    (∏ t, ‖arch (root t)‖) ^ a j = ∏ t, r t ^ a j := by
      rw [Finset.prod_pow, show (∏ t, r t) = ∏ t, ‖arch (root t)‖ from
        Equiv.prod_comp g (fun t => ‖arch (root t)‖)]
    _ ≤ ∏ t, r t ^ (a t + e t) :=
      Finset.prod_le_prod (fun t _ => pow_nonneg (hr t) _) (fun t _ => hmono t)
    _ = ‖arch (σ (∏ t, root t ^ a t))‖ * r i ^ (a j - a i) := by
      simp_rw [pow_add]
      rw [Finset.prod_mul_distrib, hproduct]
      congr 1
      simp [e, pow_ite]
    _ ≤ bound * rate ^ (a j - a i) :=
      mul_le_mul (conjugate_bound σ)
        (pow_le_pow_left₀ (hr i) (hstable i different) _)
        (pow_nonneg (hr i) _) bound_nonneg

/-- A positive left weight that scales by `β` bounds all characteristic
roots of a nonnegative matrix, including roots with signed eigenvectors. -/
theorem weighted_charpoly_root_norm_le {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J J ℤ) (w : J → ℝ) (β : ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hw : ∀ i, 0 < w i)
    (balance : ∀ j, ∑ i, w i * (A i j : ℝ) = β * w j) (z : ℂ)
    (hz : A.charpoly.eval₂ (Int.castRingHom ℂ) z = 0) : ‖z‖ ≤ β := by
  let C := A.map (Int.castRingHom ℂ)
  have hC : C.charpoly.eval z = 0 := by
    rw [Matrix.charpoly_map, Polynomial.eval_map]
    exact hz
  rw [Matrix.eval_charpoly] at hC
  obtain ⟨v, hv, hvEq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hC
  have hscalar : Matrix.scalar J z = z • (1 : Matrix J J ℂ) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [Matrix.scalar]
    · simp [Matrix.scalar, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  rw [hscalar, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hvEq
  have hvec (i : J) : ‖z‖ * ‖v i‖ ≤ ∑ j, (A i j : ℝ) * ‖v j‖ := by
    have hi := congrFun hvEq i
    change z * v i = ∑ j, ((A i j : ℤ) : ℂ) * v j at hi
    rw [← norm_mul, hi]
    calc
      ‖∑ j, ((A i j : ℤ) : ℂ) * v j‖ ≤ ∑ j, ‖((A i j : ℤ) : ℂ) * v j‖ :=
        norm_sum_le _ _
      _ = ∑ j, (A i j : ℝ) * ‖v j‖ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [norm_mul, Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast hA i j)]
  have hpos : 0 < ∑ i, w i * ‖v i‖ := by
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hw i).le (norm_nonneg _))
      ⟨j, Finset.mem_univ _, mul_pos (hw j) (norm_pos_iff.mpr hj)⟩
  apply le_of_mul_le_mul_right _ hpos
  calc
    ‖z‖ * (∑ i, w i * ‖v i‖) = ∑ i, w i * (‖z‖ * ‖v i‖) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i, w i * ∑ j, (A i j : ℝ) * ‖v j‖ :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hvec i) (hw i).le
    _ = ∑ j, (∑ i, w i * (A i j : ℝ)) * ‖v j‖ := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
      exact Finset.sum_comm
    _ = β * (∑ j, w j * ‖v j‖) := by
      simp_rw [balance, mul_assoc, Finset.mul_sum]

/-- Every conjugate of an algebraic root of the native closed overlap
matrix lies in the disk of radius `β`. The positive weights are the
actual lengths of overlap intervals, and all indexed edges are counted. -/
theorem trap_charpoly_conjugate_norm_le {n : ℕ} (σ : PisotSpec.Subst n)
    {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β)
    {T : Finset (PisotSpec.Subst.Overlap n)} (hT : σ.IsTrapSet β ℓ T)
    {L : Type*} [Field L] [Algebra ℚ L] (arch : L →+* ℂ) (z : L)
    (hz : (σ.trapMat β ℓ T).charpoly.eval₂ (Int.castRingHom L) z = 0)
    (τ : L ≃ₐ[ℚ] L) : ‖arch (τ z)‖ ≤ β := by
  classical
  let A := σ.trapMat β ℓ T
  have hpos (o : {o // o ∈ PisotSpec.Subst.swapClose T}) : 0 < PisotSpec.Subst.olen ℓ o.1 :=
    PisotSpec.Subst.olen_pos_of_isOverlap hℓ.1 ((hT.swapClose σ).1 o.1 o.2).1
  refine weighted_charpoly_root_norm_le A (fun o => PisotSpec.Subst.olen ℓ o.1) β ?_ hpos
    (σ.trapMat_eigen hℓ hβ hT) (arch (τ z)) ?_
  · intro i j
    simp [A, PisotSpec.Subst.trapMat]
  · let f := arch.comp τ.toRingHom
    have hf : f.comp (Int.castRingHom L) = Int.castRingHom ℂ := by
      ext k
      simp [f]
    have hc := congrArg f hz
    rw [Polynomial.hom_eval₂, hf, map_zero] at hc
    exact hc

/-- A tensor monomial in the native closed overlap spectrum has bounded
degree when the Pisot norm exceeds one. This uses the full overlap matrix
and requires no nonzero projection onto its Perron eigenspace. -/
theorem trap_tensor_degree_bound {n : ℕ} (σ : PisotSpec.Subst n)
    {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β)
    {T : Finset (PisotSpec.Subst.Overlap n)} (hT : σ.IsTrapSet β ℓ T)
    {L : Type*} [Field L] [Algebra ℚ L] [Normal ℚ L]
    (root : I → L) (arch : L →+* ℂ) (perron : I) (a : I → ℕ)
    (distinct : Function.Injective root) (hAlg : IsAlgebraic ℚ (root perron))
    (roots : ∀ x : L, Polynomial.aeval x (minpoly ℚ (root perron)) = 0 ↔ ∃ i, root i = x)
    (stable : ∀ i, i ≠ perron → ‖arch (root i)‖ ≤ 1)
    (norm_ge : 1 ≤ ∏ i, ‖arch (root i)‖)
    (hz : (σ.trapMat β ℓ T).charpoly.eval₂ (Int.castRingHom L) (∏ i, root i ^ a i) = 0) :
    (∏ i, ‖arch (root i)‖) ^ (∑ i, a i) ≤ β ^ Fintype.card I :=
  pisot_tensor_degree_bound root arch perron a distinct hAlg roots stable norm_ge β
    (trap_charpoly_conjugate_norm_le σ hℓ hβ hT arch _ hz)

/-- All tensor monomials that occur in the overlap spectrum have a
uniformly bounded exponent spread, including when the norm is one.
Consequently there are only finitely many exponent patterns after
subtracting the minimum exponent from every coordinate. -/
theorem trap_tensor_uniform_spread {n : ℕ} (σ : PisotSpec.Subst n)
    {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β)
    {T : Finset (PisotSpec.Subst.Overlap n)} (hT : σ.IsTrapSet β ℓ T)
    {L : Type*} [Field L] [Algebra ℚ L] [Normal ℚ L]
    (root : I → L) (arch : L →+* ℂ) (perron : I)
    (distinct : Function.Injective root) (hAlg : IsAlgebraic ℚ (root perron))
    (roots : ∀ x : L, Polynomial.aeval x (minpoly ℚ (root perron)) = 0 ↔ ∃ i, root i = x)
    (rate : ℝ) (rate_nonneg : 0 ≤ rate) (rate_lt : rate < 1)
    (stable : ∀ i, i ≠ perron → ‖arch (root i)‖ ≤ rate)
    (norm_ge : 1 ≤ ∏ i, ‖arch (root i)‖) :
    ∃ K : ℕ, 0 < K ∧ ∀ a : I → ℕ,
      (σ.trapMat β ℓ T).charpoly.eval₂ (Int.castRingHom L) (∏ i, root i ^ a i) = 0 →
      ∀ i j, a j - a i < K := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hβ) rate_lt
  have hk' : β * rate ^ k < 1 := by
    calc
      β * rate ^ k < β * β⁻¹ := mul_lt_mul_of_pos_left hk hβ
      _ = 1 := mul_inv_cancel₀ hβ.ne'
  refine ⟨k + 1, Nat.succ_pos _, fun a hz i j => ?_⟩
  have : Nonempty I := ⟨perron⟩
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  have hm' (t : I) : a t ≤ a m := hm t (Finset.mem_univ t)
  suffices h : a m - a i < k + 1 by
    exact lt_of_le_of_lt (Nat.sub_le_sub_right (hm' j) _) h
  by_cases hne : i = m
  · simp [hne]
  · have hb := pisot_tensor_exponent_spread root arch perron i m a distinct hAlg roots
      rate β rate_lt.le hβ.le stable hm' hne (trap_charpoly_conjugate_norm_le σ hℓ hβ hT arch _ hz)
    by_contra! hge
    have hlt : β * rate ^ (a m - a i) < 1 :=
      lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one rate_nonneg rate_lt.le (by omega)) hβ.le) hk'
    exact (not_lt_of_ge ((one_le_pow₀ norm_ge).trans hb)) hlt

omit [DecidableEq I] in
/-- Removing two copies of each root preserves the entire monomial for a
unit spectrum, including its sign. Bounded exponent spread ensures that
every sufficiently high degree monomial can be reduced this way. -/
theorem unit_tensor_support_eventually_periodic {L : Type*} [CommMonoid L]
    (root : I → L) (accepts : L → Prop) (K : ℕ) (hI : 0 < Fintype.card I)
    (hunit : (∏ i, root i) ^ 2 = 1)
    (spread : ∀ a : I → ℕ, accepts (∏ i, root i ^ a i) → ∀ i j, a j - a i < K)
    (k : ℕ) (hk : Fintype.card I * K ≤ k) (z : L) (hz : accepts z) :
    (∃ a : I → ℕ, (∑ i, a i) = k ∧ (∏ i, root i ^ a i) = z) ↔
      (∃ a : I → ℕ, (∑ i, a i) = k + 2 * Fintype.card I ∧ (∏ i, root i ^ a i) = z) := by
  have add_two (a : I → ℕ) : (∏ i, root i ^ (a i + 2)) = ∏ i, root i ^ a i := by
    simp_rw [pow_add, Finset.prod_mul_distrib, Finset.prod_pow, hunit, mul_one]
  have sum_add_two (a : I → ℕ) : (∑ i, (a i + 2)) = (∑ i, a i) + 2 * Fintype.card I := by
    simp [Finset.sum_add_distrib, Nat.mul_comm]
  constructor
  · rintro ⟨a, ha, he⟩
    exact ⟨fun i => a i + 2, (sum_add_two a).trans (by rw [ha]), (add_two a).trans he⟩
  · rintro ⟨a, ha, he⟩
    have hspread := spread a (he ▸ hz)
    have ht (i : I) : 2 ≤ a i := by
      by_contra! hi
      have hsum : (∑ j, a j) ≤ ∑ _j : I, K := Finset.sum_le_sum fun j _ => by
        specialize hspread i j
        omega
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
      change (∑ j, a j) ≤ Fintype.card I * K at hsum
      omega
    let b (i : I) := a i - 2
    have hb (i : I) : b i + 2 = a i := Nat.sub_add_cancel (ht i)
    refine ⟨b, ?_, ?_⟩
    · have hs := sum_add_two b
      simp_rw [hb] at hs
      omega
    · have hp := add_two b
      simp_rw [hb] at hp
      exact hp.symm.trans he

private theorem geom_sum_norm_bounds (z : ℂ) (k : ℕ) :
    max (1 - ‖z‖ ^ k) (‖z‖ ^ k - 1) ≤ ‖∑ i ∈ Finset.range k, z ^ i‖ * (‖z‖ + 1) := by
  have h₁ := norm_sub_norm_le (z ^ k) (1 : ℂ)
  have h₂ := norm_sub_norm_le (1 : ℂ) (z ^ k)
  rw [norm_sub_rev] at h₂
  have h₃ : ‖z ^ k - 1‖ ≤ ‖∑ i ∈ Finset.range k, z ^ i‖ * (‖z‖ + 1) := by
    rw [← geom_sum_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (by simpa using norm_sub_le z (1 : ℂ)) (norm_nonneg _)
  apply max_le
  · simpa using h₂.trans h₃
  · simpa using h₁.trans h₃

/-- The norm of the geometric sum grows beyond one for every sufficiently
large length. The contracting places supply fixed positive lower bounds
and the distinguished expanding place supplies the growth. -/
theorem pisot_geom_sum_nonunit {K : Type*} [Field K] [NumberField K]
    (b : NumberField.RingOfIntegers K) (arch : K →ₐ[ℚ] ℂ)
    (expands : 1 < ‖arch (b : K)‖)
    (stable : ∀ σ : K →ₐ[ℚ] ℂ, σ ≠ arch → ‖σ (b : K)‖ < 1) :
    ∃ N : ℕ, ∀ k ≥ N, ¬ IsUnit (∑ j ∈ Finset.range k, b ^ j) := by
  classical
  let places := (Finset.univ : Finset (K →ₐ[ℚ] ℂ)).erase arch
  let c (σ : K →ₐ[ℚ] ℂ) := (1 - ‖σ (b : K)‖) / (‖σ (b : K)‖ + 1)
  let C := ∏ σ ∈ places, c σ
  have hc : 0 < C := Finset.prod_pos fun σ hσ =>
    div_pos (sub_pos.mpr (stable σ (Finset.mem_erase.mp hσ).1)) (by positivity)
  let x := ‖arch (b : K)‖
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((x + 1) / C + 1) expands
  refine ⟨N + 1, fun k hk hu => ?_⟩
  have hk' : x + 1 < (x ^ k - 1) * C := by
    apply (div_lt_iff₀ hc).mp
    have hle : x ^ N ≤ x ^ k := pow_le_pow_right₀ expands.le (by omega)
    linarith [hN.trans_le hle]
  let val (σ : K →ₐ[ℚ] ℂ) := ‖∑ i ∈ Finset.range k, (σ (b : K)) ^ i‖
  have hmain : 1 < val arch * C := by
    have hbound := (le_max_right _ _).trans (geom_sum_norm_bounds (arch (b : K)) k)
    change x ^ k - 1 ≤ val arch * (x + 1) at hbound
    have hmul := mul_le_mul_of_nonneg_right hbound hc.le
    have hprod : (x + 1) * 1 < (x + 1) * (val arch * C) := by
      calc
        (x + 1) * 1 = x + 1 := mul_one _
        _ < (x ^ k - 1) * C := hk'
        _ ≤ (val arch * (x + 1)) * C := hmul
        _ = (x + 1) * (val arch * C) := by ring
    exact lt_of_mul_lt_mul_left hprod (by positivity)
  have hprod : C ≤ ∏ σ ∈ places, val σ := by
    refine Finset.prod_le_prod (fun σ hσ => (div_pos
      (sub_pos.mpr (stable σ (Finset.mem_erase.mp hσ).1)) (by positivity)).le) ?_
    intro σ hσ
    have hs := stable σ (Finset.mem_erase.mp hσ).1
    have hkpow : ‖σ (b : K)‖ ^ k ≤ ‖σ (b : K)‖ ^ 1 :=
      pow_le_pow_of_le_one (norm_nonneg _) hs.le (by omega)
    apply (div_le_iff₀ (by positivity)).mpr
    have hb := (le_max_left _ _).trans (geom_sum_norm_bounds (σ (b : K)) k)
    exact (sub_le_sub_left (by simpa using hkpow) _).trans hb
  have hfull : 1 < ∏ σ : K →ₐ[ℚ] ℂ, val σ := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ arch)]
    exact hmain.trans_le (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
  have hnorm := congrArg (fun z : ℂ => ‖z‖)
    (Algebra.norm_eq_prod_embeddings ℚ ℂ ((∑ j ∈ Finset.range k, b ^ j :
      NumberField.RingOfIntegers K) : K))
  rw [eq_ratCast, Complex.norm_ratCast, norm_prod] at hnorm
  have hval : ∀ σ : K →ₐ[ℚ] ℂ,
      ‖σ ((∑ j ∈ Finset.range k, b ^ j : NumberField.RingOfIntegers K) : K)‖ = val σ := by
    intro σ
    simp [val, ← NumberField.RingOfIntegers.coe_eq_algebraMap, map_sum, map_pow]
  rw [Finset.prod_congr rfl (fun σ _ => hval σ)] at hnorm
  have hone := NumberField.isUnit_iff_norm.mp hu
  rw [RingOfIntegers.coe_norm] at hone
  have hone' : |((Algebra.norm ℚ ((∑ j ∈ Finset.range k, b ^ j :
      NumberField.RingOfIntegers K) : K)) : ℝ)| = 1 := by exact_mod_cast hone
  exact (not_lt_of_ge (hnorm.symm.trans hone').le) hfull

/-- A Pisot element has reductions of arbitrarily large odd prime
multiplicative order. The prime ideal is obtained from a geometric sum
of that length, and the constant term of the minimal polynomial of
`b - 1` excludes reduction to the trivial root. -/
theorem pisot_exists_residue_large_prime_order {K : Type*} [Field K] [NumberField K]
    (b : NumberField.RingOfIntegers K) (arch : K →ₐ[ℚ] ℂ)
    (expands : 1 < ‖arch (b : K)‖)
    (stable : ∀ σ : K →ₐ[ℚ] ℂ, σ ≠ arch → ‖σ (b : K)‖ < 1) (L : ℕ) :
    ∃ (q : ℕ) (P : Ideal (NumberField.RingOfIntegers K)),
      L < q ∧ 2 < q ∧ q.Prime ∧ P.IsMaximal ∧ orderOf (Ideal.Quotient.mk P b) = q := by
  classical
  let O := NumberField.RingOfIntegers K
  obtain ⟨N, hN⟩ := pisot_geom_sum_nonunit b arch expands stable
  have hz : b - 1 ≠ 0 := by
    intro h
    have hb : b = 1 := sub_eq_zero.mp h
    simp [hb] at expands
  let f := minpoly ℤ (b - 1)
  let c := f.coeff 0
  have hc : c ≠ 0 := by
    change (minpoly ℤ (b - 1)).coeff 0 ≠ 0
    have hint : IsIntegral ℤ (b - 1) := Algebra.IsIntegral.isIntegral _
    let x := (algebraMap (NumberField.RingOfIntegers K) K) (b - 1)
    have hx : x ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hz
    have hcoef := minpoly.coeff_zero_ne_zero (Algebra.IsSeparable.isIntegral ℚ x) hx
    change (minpoly ℚ ((algebraMap (NumberField.RingOfIntegers K) K) (b - 1))).coeff 0 ≠ 0 at hcoef
    rw [minpoly.isIntegrallyClosed_eq_field_fractions ℚ K hint, Polynomial.coeff_map] at hcoef
    exact fun h => hcoef (by rw [h, map_zero])
  obtain ⟨q, hq, prime⟩ := Nat.exists_infinite_primes (max (max N L) (max 2 c.natAbs) + 1)
  have hNq : N ≤ q := by omega
  have hLq : L < q := by omega
  have h2q : 2 < q := by omega
  have hcq : c.natAbs < q := by omega
  let g : O := ∑ i ∈ Finset.range q, b ^ i
  obtain ⟨P, hP, hgeom⟩ := Ideal.exists_le_maximal (Ideal.span ({g} : Set O))
    (fun he => hN q hNq (Ideal.span_singleton_eq_top.mp he))
  let red := Ideal.Quotient.mk P
  have hg : red g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hgeom (Ideal.subset_span (by simp)))
  have hpow : red b ^ q = 1 := by
    have h := congrArg red (geom_sum_mul b q)
    change red (g * (b - 1)) = red (b ^ q - 1) at h
    simp only [map_mul, hg, zero_mul, map_sub, map_pow, map_one] at h
    exact sub_eq_zero.mp h.symm
  have hnot : red b ≠ 1 := by
    intro he
    have hq0 : (q : O ⧸ P) = 0 := by simpa [g, map_sum, map_pow, he] using hg
    have hf : Polynomial.aeval (b - 1) f = 0 := minpoly.aeval ℤ (b - 1)
    have hred : red (b - 1) = 0 := by simp [he]
    have hi : algebraMap ℤ (O ⧸ P) = red.comp (algebraMap ℤ O) := Subsingleton.elim _ _
    have h0 := congrArg red hf
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, ← hi, hred, map_zero] at h0
    have hc0 : (c : O ⧸ P) = 0 := by
      simpa [c, Polynomial.eval₂_at_zero] using h0
    have cop : IsCoprime (q : ℤ) c := Int.isCoprime_iff_nat_coprime.mpr (by
      simpa using (prime.coprime_iff_not_dvd.mpr fun h =>
        (not_le_of_gt hcq) (Nat.le_of_dvd (Int.natAbs_pos.mpr hc) h)))
    have hcop := cop.map (Int.castRingHom (O ⧸ P))
    have : Nontrivial (O ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hP.ne_top
    obtain ⟨x, y, hxy⟩ := hcop
    have hq0' : (Int.castRingHom (O ⧸ P)) (q : ℤ) = 0 := by simpa using hq0
    have hc0' : (Int.castRingHom (O ⧸ P)) c = 0 := hc0
    rw [hq0', hc0', mul_zero, mul_zero, add_zero] at hxy
    exact zero_ne_one hxy
  have : Fact q.Prime := ⟨prime⟩
  exact ⟨q, P, hLq, h2q, prime, hP, orderOf_eq_prime hpow hnot⟩

/-- Large residue order also keeps any prescribed finite set of nonzero
algebraic integers nonzero. This can retain the distinctions between
the finitely many native occurrence coordinates in the same residue field. -/
theorem pisot_exists_residue_prime_order_avoiding {K : Type*} [Field K] [NumberField K]
    (b : NumberField.RingOfIntegers K) (arch : K →ₐ[ℚ] ℂ)
    (expands : 1 < ‖arch (b : K)‖)
    (stable : ∀ σ : K →ₐ[ℚ] ℂ, σ ≠ arch → ‖σ (b : K)‖ < 1)
    (L : ℕ) (avoid : Finset (NumberField.RingOfIntegers K))
    (hne : ∀ x ∈ avoid, x ≠ 0) :
    ∃ (q : ℕ) (P : Ideal (NumberField.RingOfIntegers K)),
      L < q ∧ 2 < q ∧ q.Prime ∧ P.IsMaximal ∧ orderOf (Ideal.Quotient.mk P b) = q ∧
      ∀ x ∈ avoid, Ideal.Quotient.mk P x ≠ 0 := by
  let O := NumberField.RingOfIntegers K
  let bound : ℕ := ∑ x ∈ avoid, Ideal.absNorm (Ideal.span ({x} : Set O))
  obtain ⟨q, P, hq, htwo, hprime, hP, horder⟩ :=
    pisot_exists_residue_large_prime_order b arch expands stable (max L bound)
  refine ⟨q, P, (le_max_left _ _).trans_lt hq, htwo, hprime, hP, horder, fun x hx hkill => ?_⟩
  let J := Ideal.span ({x} : Set O)
  have hJ : J ≠ ⊥ := by
    intro he
    have hm : x ∈ J := Ideal.subset_span (by simp)
    rw [he, Ideal.mem_bot] at hm
    exact hne x hx hm
  have hJP : J ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr (Ideal.Quotient.eq_zero_iff_mem.mp hkill)
  have hP0 : P ≠ ⊥ := fun h => hJ (le_bot_iff.mp (h ▸ hJP))
  have : Finite (O ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp
    (fun hz => hP0 (Ideal.absNorm_eq_zero_iff.mp hz))
  have hcard : q ≤ Ideal.absNorm P := by
    rw [← horder]
    exact orderOf_le_card
  have hmul : Ideal.absNorm P ≤ Ideal.absNorm J := Nat.le_of_dvd
    (Nat.pos_of_ne_zero (fun hz => hJ (Ideal.absNorm_eq_zero_iff.mp hz)))
    (Ideal.absNorm_dvd_absNorm_of_le hJP)
  have hbound : Ideal.absNorm J ≤ bound :=
    Finset.single_le_sum (f := fun y => Ideal.absNorm (Ideal.span ({y} : Set O)))
      (fun _ _ => Nat.zero_le _) hx
  exact (not_le_of_gt ((le_max_right _ _).trans_lt hq)) (hcard.trans (hmul.trans hbound))

end Foundations.Substitutions.Dynamics.PisotExteriorExclusion
