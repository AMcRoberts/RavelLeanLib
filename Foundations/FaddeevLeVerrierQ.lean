import Mathlib

/-!
# Faddeev–LeVerrier correctness, over `ℚ`

The substitution constructor's coupling law uses an executable, Q-native
Faddeev--LeVerrier characteristic-polynomial algorithm (`qCharpoly`, now exposed through
the constructor modules).  The algorithm previously lived in the retired
`BargeKwapiszUniversalMoment` scratch workbench; that name is historical provenance, not
a current dependency.  This file proves the underlying Faddeev--LeVerrier correctness
generically for any `n × n` matrix over `ℚ`.

The proof has three independent pieces:
1. Jacobi's formula for `charmatrix M` specifically: `charpoly' = trace (adjugate
   (charmatrix M))`, proved directly from the permutation expansion of `det`
   (no eigenvalues, no algebraic closure).
2. The coefficient recursion coming from `adjugate A * A = det A • 1`.
3. An abstract theorem: any sequence `Mseq, c` satisfying the *defining*
   Faddeev–LeVerrier recursion (exactly as `qCharpoly`'s `Id.run do` loop
   computes it) reproduces the true characteristic-polynomial coefficients of
   `M`. Connecting that abstract theorem to `qCharpoly`'s actual loop is a
   remaining mechanical (not mathematical) translation step.
-/

namespace Foundations.FaddeevLeVerrierQ

open Polynomial Matrix BigOperators

variable {n : ℕ}

/-! ## Jacobi's formula for `charmatrix M` -/

theorem charmatrix_deriv_row (M : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    (Matrix.charmatrix M i j).derivative = if i = j then 1 else 0 := by
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

/-- Row `i` of `charmatrix M`, replaced by the standard basis row `e i`. -/
noncomputable def charmatrixRowUnit (M : Matrix (Fin n) (Fin n) ℚ) (i : Fin n) :
    Matrix (Fin n) (Fin n) (Polynomial ℚ) :=
  Matrix.updateRow (Matrix.charmatrix M) i (fun j => if i = j then 1 else 0)

theorem det_charmatrixRowUnit (M : Matrix (Fin n) (Fin n) ℚ) (i : Fin n) :
    (charmatrixRowUnit M i).det =
      ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => σ i = i),
        Equiv.Perm.sign σ • ∏ j ∈ Finset.univ.erase i, Matrix.charmatrix M (σ j) j := by
  rw [Matrix.det_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun σ : Equiv.Perm (Fin n) => σ i = i)]
  have hzero : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ¬ σ i = i),
      Equiv.Perm.sign σ • ∏ k, charmatrixRowUnit M i (σ k) k = 0 := by
    apply Finset.sum_eq_zero
    intro σ hσ
    simp only [Finset.mem_filter] at hσ
    have hne : σ.symm i ≠ i := by
      intro h
      apply hσ.2
      have h2 := congrArg σ h
      rw [Equiv.apply_symm_apply] at h2
      exact h2.symm
    have hz : (∏ k, charmatrixRowUnit M i (σ k) k) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ (σ.symm i))
      simp only [Equiv.apply_symm_apply, charmatrixRowUnit, Matrix.updateRow_self]
      simp [Ne.symm hne]
    rw [hz, smul_zero]
  rw [hzero, add_zero]
  apply Finset.sum_congr rfl
  intro σ hσ
  simp only [Finset.mem_filter] at hσ
  congr 1
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
  have h1 : charmatrixRowUnit M i (σ i) i = 1 := by
    rw [hσ.2]
    simp [charmatrixRowUnit, Matrix.updateRow_self]
  rw [h1, mul_one]
  apply Finset.prod_congr rfl
  intro k hk
  simp only [Finset.mem_erase] at hk
  have hσk : σ k ≠ i := by
    rw [← hσ.2]
    exact fun h => hk.1 (σ.injective h)
  simp only [charmatrixRowUnit, Matrix.updateRow_ne hσk]

theorem det_charmatrix_deriv (M : Matrix (Fin n) (Fin n) ℚ) :
    (Matrix.charmatrix M).det.derivative =
      ∑ i, (charmatrixRowUnit M i).det := by
  classical
  rw [Matrix.det_apply, Polynomial.derivative_sum]
  have hstep : ∀ σ : Equiv.Perm (Fin n),
      Polynomial.derivative (Equiv.Perm.sign σ • ∏ i, Matrix.charmatrix M (σ i) i) =
        Equiv.Perm.sign σ •
          ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => σ i = i),
            ∏ j ∈ Finset.univ.erase i, Matrix.charmatrix M (σ j) j := by
    intro σ
    rw [Polynomial.derivative_smul, derivative_prod_finset, Finset.sum_filter]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [charmatrix_deriv_row]
    by_cases h : σ i = i
    · rw [if_pos h, if_pos h, mul_one]
    · rw [if_neg h, if_neg h, mul_zero]
  simp_rw [hstep]
  calc ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ •
        ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => σ i = i),
          ∏ j ∈ Finset.univ.erase i, Matrix.charmatrix M (σ j) j
      = ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
          (if σ i = i then Equiv.Perm.sign σ • ∏ j ∈ Finset.univ.erase i,
            Matrix.charmatrix M (σ j) j else 0) := by
        apply Finset.sum_congr rfl
        intro σ _
        rw [Finset.smul_sum, Finset.sum_filter]
    _ = ∑ i : Fin n, ∑ σ : Equiv.Perm (Fin n),
          (if σ i = i then Equiv.Perm.sign σ • ∏ j ∈ Finset.univ.erase i,
            Matrix.charmatrix M (σ j) j else 0) := by
        rw [Finset.sum_comm]
    _ = ∑ i : Fin n, ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => σ i = i),
          Equiv.Perm.sign σ • ∏ j ∈ Finset.univ.erase i, Matrix.charmatrix M (σ j) j := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_filter]
    _ = ∑ i, (charmatrixRowUnit M i).det := by
        apply Finset.sum_congr rfl
        intro i _
        rw [det_charmatrixRowUnit]

theorem det_charmatrixRowUnit_eq_adjugate (M : Matrix (Fin n) (Fin n) ℚ) (i : Fin n) :
    (charmatrixRowUnit M i).det = Matrix.adjugate (Matrix.charmatrix M) i i := by
  rw [Matrix.adjugate_apply]
  congr 1
  unfold charmatrixRowUnit
  congr 1
  funext j
  simp [Pi.single_apply, eq_comm]

/-- Jacobi's formula, specialized to `charmatrix M`: the derivative of the
characteristic polynomial equals the trace of the adjugate. -/
theorem charpoly_derivative_eq_trace_adjugate (M : Matrix (Fin n) (Fin n) ℚ) :
    (Matrix.charpoly M).derivative = Matrix.trace (Matrix.adjugate (Matrix.charmatrix M)) := by
  rw [Matrix.charpoly, det_charmatrix_deriv]
  simp_rw [det_charmatrixRowUnit_eq_adjugate]
  rfl

/-! ## The coefficient recursion from `adjugate A * A = det A • 1` -/

theorem charmatrix_apply_natDegree_le (M : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    (Matrix.charmatrix M i j).natDegree ≤ (if i = j then 1 else 0) := by
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply]
  split_ifs <;> simp [Polynomial.natDegree_X_le]

theorem adjugate_charmatrix_natDegree_le (M : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    (Matrix.adjugate (Matrix.charmatrix M) i j).natDegree ≤ n - 1 := by
  rw [Matrix.adjugate_apply, Matrix.det_apply']
  apply le_trans (Polynomial.natDegree_sum_le_of_forall_le _ _ ?_) le_rfl
  intro σ _
  apply le_trans (Polynomial.natDegree_mul_le)
  have hsign : ((↑(Equiv.Perm.sign σ) : ℤ) : Polynomial ℚ).natDegree = 0 := by simp
  rw [hsign, zero_add]
  apply le_trans (Polynomial.natDegree_prod_le _ _)
  have hbound : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      ((Matrix.charmatrix M).updateRow j (Pi.single i 1) (σ k) k).natDegree ≤
        (if k = σ.symm j then 0 else 1) := by
    intro k _
    by_cases hk : k = σ.symm j
    · subst hk
      simp only [if_pos rfl, Equiv.apply_symm_apply, Matrix.updateRow_self, Pi.single_apply]
      split_ifs <;> simp
    · have hσk : σ k ≠ j := by
        intro h
        apply hk
        have := congrArg σ.symm h
        simpa using this
      simp only [if_neg hk, Matrix.updateRow_ne hσk]
      apply le_trans (charmatrix_apply_natDegree_le M (σ k) k)
      split_ifs <;> norm_num
  apply le_trans (Finset.sum_le_sum hbound)
  have hmem : σ.symm j ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  rw [← Finset.sum_erase_add Finset.univ (fun k => if k = σ.symm j then (0:ℕ) else 1) hmem]
  simp only [if_pos rfl, add_zero]
  rw [Finset.sum_congr rfl (fun k hk => by
    simp only [Finset.mem_erase] at hk
    rw [if_neg hk.1])]
  simp [Finset.card_erase_of_mem hmem]

theorem adjCoeff_eq_zero_of_ge (M : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) (hk : n ≤ k) (i j : Fin n) :
    (Matrix.adjugate (Matrix.charmatrix M) i j).coeff k = 0 := by
  have hn : 0 < n := i.pos
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  apply lt_of_le_of_lt (adjugate_charmatrix_natDegree_le M i j)
  omega

/-- The polynomial-level identity coming from `adjugate A * A = det A • 1` applied to
`A = charmatrix M`, with the "row times diagonal" part isolated. -/
theorem adj_mul_charmatrix_apply (M : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    Matrix.adjugate (Matrix.charmatrix M) i j * Polynomial.X -
        ∑ l, Matrix.adjugate (Matrix.charmatrix M) i l * Polynomial.C (M l j) =
      (if i = j then Matrix.charpoly M else 0) := by
  have h := congrFun (congrFun (Matrix.adjugate_mul (Matrix.charmatrix M)) i) j
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Matrix.charmatrix_apply, Matrix.diagonal_apply, mul_sub] at h
  rw [Finset.sum_sub_distrib] at h
  rw [Finset.sum_eq_single j (fun l _ hl => by simp [hl])
    (fun hj => absurd (Finset.mem_univ j) hj)] at h
  simpa [Matrix.charpoly] using h

theorem adjCoeff_recursion (M : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) (i j : Fin n) :
    (Matrix.adjugate (Matrix.charmatrix M) i j).coeff k -
        ∑ l, (Matrix.adjugate (Matrix.charmatrix M) i l).coeff (k + 1) * M l j =
      (if i = j then (Matrix.charpoly M).coeff (k + 1) else 0) := by
  have h := congrArg (fun p => p.coeff (k + 1)) (adj_mul_charmatrix_apply M i j)
  simp only [Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.finsetSum_coeff,
    Polynomial.coeff_mul_C] at h
  rwa [show ((if i = j then Matrix.charpoly M else (0 : Polynomial ℚ))).coeff (k + 1) =
      (if i = j then (Matrix.charpoly M).coeff (k + 1) else 0) from by
    split_ifs <;> simp] at h

/-- Coefficient-`k` matrix of `adjugate (charmatrix M)`. -/
noncomputable def adjCoeff (M : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => (Matrix.adjugate (Matrix.charmatrix M) i j).coeff k

theorem adjCoeff_recursion' (M : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) :
    adjCoeff M k - (adjCoeff M (k + 1)) * M =
      (Matrix.charpoly M).coeff (k + 1) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
  funext i j
  simp only [Matrix.sub_apply, adjCoeff, Matrix.of_apply, Matrix.mul_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact adjCoeff_recursion M k i j

theorem adjCoeff_eq_zero_of_ge' (M : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) (hk : n ≤ k) :
    adjCoeff M k = 0 := by
  funext i j
  exact adjCoeff_eq_zero_of_ge M k hk i j

theorem trace_adjCoeff (M : Matrix (Fin n) (Fin n) ℚ) (d : ℕ) :
    Matrix.trace (adjCoeff M d) = ((d : ℚ) + 1) * (Matrix.charpoly M).coeff (d + 1) := by
  have hJ := charpoly_derivative_eq_trace_adjugate M
  have hc := congrArg (fun p => p.coeff d) hJ
  simp only [Polynomial.coeff_derivative] at hc
  have htrace_coeff : (Matrix.adjugate (Matrix.charmatrix M)).trace.coeff d =
      Matrix.trace (adjCoeff M d) := by
    simp [Matrix.trace, Matrix.diag_apply, adjCoeff, Polynomial.finsetSum_coeff]
  rw [← htrace_coeff, ← hc]
  ring

theorem adjCoeff_boundary_zero (M : Matrix (Fin n) (Fin n) ℚ) :
    Matrix.trace (adjCoeff M 0 * M) = -(n : ℚ) * (Matrix.charpoly M).coeff 0 := by
  have h : ∀ i j : Fin n, - ∑ l, (adjCoeff M 0) i l * M l j =
      (if i = j then (Matrix.charpoly M).coeff 0 else 0) := by
    intro i j
    have h := congrArg (fun p => p.coeff 0) (adj_mul_charmatrix_apply M i j)
    simp only [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C,
      adjCoeff, Matrix.of_apply] at h ⊢
    have hX0 : (Matrix.adjugate (Matrix.charmatrix M) i j * Polynomial.X).coeff 0 = 0 := by
      simp [Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero]
    rw [hX0, zero_sub] at h
    rw [show ((if i = j then Matrix.charpoly M else (0 : Polynomial ℚ))).coeff 0 =
        (if i = j then (Matrix.charpoly M).coeff 0 else 0) from by split_ifs <;> simp] at h
    linarith [h]
  have hmat : - (adjCoeff M 0 * M) = (Matrix.charpoly M).coeff 0 • (1 : Matrix (Fin n) (Fin n) ℚ) := by
    funext i j
    simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    exact h i j
  have := congrArg Matrix.trace hmat
  simp only [Matrix.trace_neg, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at this
  rw [Fintype.card_fin] at this
  linarith [this]

theorem adjCoeff_top (M : Matrix (Fin n) (Fin n) ℚ) (hn : 0 < n) :
    adjCoeff M (n - 1) = 1 := by
  have hr := adjCoeff_recursion' M (n - 1)
  have hidx : n - 1 + 1 = n := by omega
  rw [hidx, adjCoeff_eq_zero_of_ge' M n le_rfl, zero_mul, sub_zero] at hr
  have hdeg : (Matrix.charpoly M).natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim]; exact Fintype.card_fin n
  have hcoeff : (Matrix.charpoly M).coeff n = 1 := by
    have h1 := (Matrix.charpoly_monic M).coeff_natDegree
    rwa [hdeg] at h1
  rw [hcoeff] at hr
  simpa using hr

theorem trace_adjCoeff_mul_succ (M : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) :
    Matrix.trace (adjCoeff M (k + 1) * M) =
      ((k : ℚ) + 1 - n) * (Matrix.charpoly M).coeff (k + 1) := by
  have hr := congrArg Matrix.trace (adjCoeff_recursion' M k)
  simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    Fintype.card_fin] at hr
  rw [trace_adjCoeff M k] at hr
  nlinarith [hr]

/-- `adjCoeff M j` is (by construction) a polynomial in `M`, so it commutes
with `M`. -/
theorem adjCoeff_comm_aux (M : Matrix (Fin n) (Fin n) ℚ) (hn : 0 < n) :
    ∀ k, k ≤ n - 1 → adjCoeff M (n - 1 - k) * M = M * adjCoeff M (n - 1 - k) := by
  intro k
  induction k with
  | zero =>
      intro _
      simp only [Nat.sub_zero, adjCoeff_top M hn, one_mul, mul_one]
  | succ k ih =>
      intro hk
      have hk' : k ≤ n - 1 := by omega
      have hstep : n - 1 - k = (n - 1 - (k + 1)) + 1 := by omega
      have hr := adjCoeff_recursion' M (n - 1 - (k + 1))
      rw [← hstep] at hr
      have heq : adjCoeff M (n - 1 - (k + 1)) =
          adjCoeff M (n - 1 - k) * M +
            (Matrix.charpoly M).coeff (n - 1 - k) • (1 : Matrix (Fin n) (Fin n) ℚ) :=
        sub_eq_iff_eq_add'.mp hr
      rw [heq, add_mul, mul_add]
      congr 1
      · rw [ih hk', Matrix.mul_assoc, ih hk']
      · simp

/-- Unified trace formula, covering the `m = 0` boundary and the general
recursion in one statement, valid for every `m : ℕ`. -/
theorem trace_adjCoeff_mul (M : Matrix (Fin n) (Fin n) ℚ) (m : ℕ) :
    Matrix.trace (adjCoeff M m * M) = ((m : ℚ) - n) * (Matrix.charpoly M).coeff m := by
  cases m with
  | zero => rw [adjCoeff_boundary_zero]; push_cast; ring
  | succ m => rw [trace_adjCoeff_mul_succ]; push_cast; ring

/-! ## The abstract Faddeev–LeVerrier correctness theorem -/

/-- Any sequence `Mseq, c` satisfying the defining FLV recursion (exactly as
`qCharpoly`/`charpolyIntFLVFin` compute it: `Mseq 1 = M`, `c 1 = -tr(Mseq 1)`,
`Mseq (k+1) = M * (Mseq k + c k • 1)`, `c k = -tr(Mseq k)/k` for `k ≥ 2`)
reproduces the actual characteristic-polynomial coefficients of `M`, at index
`n - k`. -/
theorem flv_abstract_correctness (M : Matrix (Fin n) (Fin n) ℚ) (hn : 0 < n)
    (Mseq : ℕ → Matrix (Fin n) (Fin n) ℚ) (c : ℕ → ℚ)
    (hM1 : Mseq 1 = M)
    (hc1 : c 1 = -Matrix.trace (Mseq 1))
    (hMstep : ∀ k, 1 ≤ k → Mseq (k + 1) = M * (Mseq k + c k • (1 : Matrix (Fin n) (Fin n) ℚ)))
    (hcstep : ∀ k, 2 ≤ k → c k = -Matrix.trace (Mseq k) / (k : ℚ)) :
    ∀ k, 1 ≤ k → k ≤ n →
      c k = (Matrix.charpoly M).coeff (n - k) ∧ Mseq k = adjCoeff M (n - k) * M := by
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro _ hkn
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0
      have hM1' : Mseq 1 = adjCoeff M (n - 1) * M := by
        rw [hM1, adjCoeff_top M hn, one_mul]
      refine ⟨?_, hM1'⟩
      rw [hc1, hM1']
      have := trace_adjCoeff_mul M (n - 1)
      rw [this]
      have hcast : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
        have : 1 ≤ n := hn
        push_cast [Nat.cast_sub this]
        ring
      rw [hcast]
      ring
    · have hkn' : k ≤ n := by omega
      obtain ⟨hck, hMk⟩ := ih hkpos hkn'
      have hidx : n - k = (n - (k + 1)) + 1 := by omega
      have hstepM : Mseq k + c k • (1 : Matrix (Fin n) (Fin n) ℚ) = adjCoeff M (n - (k + 1)) := by
        rw [hMk, hck]
        have hr := adjCoeff_recursion' M (n - (k + 1))
        rw [← hidx] at hr
        exact (sub_eq_iff_eq_add'.mp hr).symm
      have hcomm : adjCoeff M (n - (k + 1)) * M = M * adjCoeff M (n - (k + 1)) := by
        have hthis := adjCoeff_comm_aux M hn (n - 1 - (n - (k + 1))) (by omega)
        have heq : n - 1 - (n - 1 - (n - (k + 1))) = n - (k + 1) := by omega
        rwa [heq] at hthis
      have hMk1 : Mseq (k + 1) = adjCoeff M (n - (k + 1)) * M := by
        rw [hMstep k hkpos, hstepM, hcomm]
      refine ⟨?_, hMk1⟩
      rw [hcstep (k + 1) (by omega), hMk1, trace_adjCoeff_mul]
      have hcast : ((n - (k + 1) : ℕ) : ℚ) = (n : ℚ) - (k + 1) := by
        have : (k:ℕ) + 1 ≤ n := by omega
        push_cast [Nat.cast_sub this]
        ring
      rw [hcast]
      have hk1pos : ((k:ℚ) + 1) ≠ 0 := by positivity
      field_simp
      push_cast
      ring

end Foundations.FaddeevLeVerrierQ
