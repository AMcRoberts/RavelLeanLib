import Foundations.Substitutions.Geometry.PairedOccurrenceEnumeration

/-! Uniform ambiguity of the opposite occurrence over one fixed tile.
The bound holds for arbitrary words, hence at every substitution depth.
It concerns a physical observation of complete indexed geometry; it does
not replace the full arithmetic state or identify coincidence with labels. -/
namespace PairedOccurrenceEnumeration.OverlapIndexCapacity

variable {A : Type*}

theorem prefix_gap_lower (ell : A → ℝ) (m : ℝ) (lower : ∀ a, m ≤ ell a)
    (w : List A) (i j : ℕ) (ordered : i ≤ j) (valid : j ≤ w.length) :
    ((j-i : ℕ) : ℝ)*m ≤ prefixOffset ell w j-prefixOffset ell w i := by
  induction w generalizing i j with
  | nil =>
    have hj : j=0 := by simpa using valid
    have hi : i=0 := by omega
    subst i; subst j
    simp [prefixOffset]
  | cons a w ih =>
    cases i with
    | zero =>
      cases j with
      | zero => simp
      | succ j =>
        have hj : j≤w.length := by simpa using valid
        have h := ih 0 j (Nat.zero_le _) hj
        have ha := lower a
        simp only [prefixOffset, Nat.sub_zero, Nat.cast_add, Nat.cast_one] at h ⊢
        nlinarith
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        have h := ih i j (by omega) (by simpa using valid)
        simpa only [Nat.succ_sub_succ_eq_sub, prefixOffset, add_sub_add_left_eq_sub] using h

/-- Every selected index is a TRUE interior overlap with the fixed plus
interval. No lower bound on the positive OVERLAP lengths is required. -/
theorem selected_indices_card_le (ell : A → ℝ) (m L : ℝ)
    (mpos : 0 < m) (lower : ∀ a, m ≤ ell a) (upper : ∀ a, ell a ≤ L)
    (B : ℕ) (budget : 2*L ≤ (B : ℝ)*m)
    (w : List A) (x y len : ℝ) (len_bound : len ≤ L) (S : Finset ℕ)
    (selected : ∀ j ∈ S, ∃ hj : j < w.length,
      x < y+prefixOffset ell w j+ell w[j] ∧
      y+prefixOffset ell w j < x+len) : S.card ≤ B := by
  classical
  by_cases nonempty : S.Nonempty
  · let k := S.min' nonempty
    have hk : k ∈ S := S.min'_mem nonempty
    obtain ⟨hkv,leftk,rightk⟩ := selected k hk
    have subset : S ⊆ Finset.Ico k (k+B) := by
      intro j hj
      have order : k ≤ j := S.min'_le j hj
      obtain ⟨hjv,leftj,rightj⟩ := selected j hj
      have gap := prefix_gap_lower ell m lower w k j order hjv.le
      have boundk := upper w[k]
      have short : prefixOffset ell w j-prefixOffset ell w k < 2*L := by
        linarith
      have indexgap : j-k < B := by
        by_contra hn
        have large : B ≤ j-k := Nat.le_of_not_gt hn
        have cast : (B : ℝ) ≤ ((j-k : ℕ) : ℝ) := by exact_mod_cast large
        have := mul_le_mul_of_nonneg_right cast mpos.le
        linarith
      exact Finset.mem_Ico.mpr ⟨order,by omega⟩
    have count := Finset.card_le_card subset
    simpa using count
  · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]

/-- For any finite positive alphabet the ambiguity budget is uniform over
ALL words and all translations, not chosen from an observed depth. -/
theorem exists_uniform_index_budget [Fintype A] [Nonempty A]
    (ell : A → ℝ) (positive : ∀ a, 0 < ell a) :
    ∃ B : ℕ, ∀ (w : List A) (x y : ℝ) (a : A) (S : Finset ℕ),
      (∀ j ∈ S, ∃ hj : j < w.length,
        x < y+prefixOffset ell w j+ell w[j] ∧
        y+prefixOffset ell w j < x+ell a) → S.card ≤ B := by
  classical
  obtain ⟨a₀,_,minimal⟩ := Finset.exists_min_image Finset.univ ell Finset.univ_nonempty
  let L := ∑ a, ell a
  have upper (a : A) : ell a ≤ L :=
    Finset.single_le_sum (fun b _ => (positive b).le) (Finset.mem_univ a)
  obtain ⟨B,hB⟩ := exists_nat_gt (2*L/ell a₀)
  have budget : 2*L ≤ (B : ℝ)*ell a₀ :=
    ((div_lt_iff₀ (positive a₀)).mp hB).le
  refine ⟨B,fun w x y a S selected => ?_⟩
  exact selected_indices_card_le ell (ell a₀) L (positive a₀)
    (fun b => minimal b (Finset.mem_univ b)) upper B budget w x y (ell a)
    (upper a) S selected

/-- Complete pairs grow by at most a fixed multiple of the plus-word
length. Indexed pairs are counted separately even if their STATES agree. -/
theorem paired_indices_card_le (ell : A → ℝ) (m L : ℝ)
    (mpos : 0 < m) (lower : ∀ a, m ≤ ell a) (upper : ∀ a, ell a ≤ L)
    (B : ℕ) (budget : 2*L ≤ (B : ℝ)*m)
    (u w : List A) (x y : ℝ) (P : Finset (ℕ × ℕ))
    (selected : ∀ ij ∈ P, ∃ hi : ij.1 < u.length, ∃ hj : ij.2 < w.length,
      x+prefixOffset ell u ij.1 < y+prefixOffset ell w ij.2+ell w[ij.2] ∧
      y+prefixOffset ell w ij.2 < x+prefixOffset ell u ij.1+ell u[ij.1]) :
    P.card ≤ u.length*B := by
  classical
  have maps : (P : Set (ℕ × ℕ)).MapsTo Prod.fst (Finset.range u.length) := by
    intro ij hij
    exact Finset.mem_range.mpr (selected ij hij).choose
  rw [Finset.card_eq_sum_card_fiberwise maps]
  calc
    _ ≤ ∑ i ∈ Finset.range u.length, B := by
      apply Finset.sum_le_sum
      intro i hi
      let F := P.filter (fun ij => ij.1=i)
      let S := F.image Prod.snd
      have count : S.card=F.card := Finset.card_image_of_injOn (by
        intro ij hij kl hkl same
        apply Prod.ext
        · exact (Finset.mem_filter.mp hij).2.trans (Finset.mem_filter.mp hkl).2.symm
        · exact same)
      have iv : i < u.length := Finset.mem_range.mp hi
      have overlap : ∀ j ∈ S, ∃ hj : j < w.length,
          x+prefixOffset ell u i < y+prefixOffset ell w j+ell w[j] ∧
          y+prefixOffset ell w j < x+prefixOffset ell u i+ell u[i] := by
        intro j hj
        obtain ⟨ij,hij,eqj⟩ := Finset.mem_image.mp hj
        obtain ⟨hp,eqi⟩ := Finset.mem_filter.mp hij
        obtain ⟨hiv,hjv,left,right⟩ := selected ij hp
        subst i
        subst j
        exact ⟨hjv,left,right⟩
      have bound := selected_indices_card_le ell m L mpos lower upper B budget w
        (x+prefixOffset ell u i) y (ell u[i]) (upper u[i]) S overlap
      simpa only [count] using bound
    _ = _ := by simp

/-- An elementary finite entropy bound, derived from the scalar logarithm
inequality. It applies to arbitrary conditional weights, including zeros. -/
theorem entropy_le_log_budget {I : Type*} (S : Finset I) (p : I → ℝ)
    (nonnegative : ∀ i ∈ S, 0 ≤ p i) (row : (∑ i ∈ S, p i)=1)
    (B : ℕ) (capacity : S.card ≤ B) :
    (∑ i ∈ S, Real.negMulLog (p i)) ≤ Real.log (B : ℝ) := by
  have nonempty : S.Nonempty := by
    by_contra hn
    have : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [this] at row
  have Bpos : 0 < (B : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (Finset.card_pos.mpr nonempty) capacity
  have h := Finset.sum_le_sum (fun i hi =>
    Real.negMulLog_le_one_sub_self (mul_nonneg Bpos.le (nonnegative i hi)))
  simp_rw [Real.negMulLog_mul] at h
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.mul_sum, row] at h
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at h
  have cap : (S.card : ℝ) ≤ (B : ℝ) := by exact_mod_cast capacity
  change -(B : ℝ)*Real.log (B : ℝ) +
    (B : ℝ)*(∑ i ∈ S, Real.negMulLog (p i)) ≤ (S.card : ℝ)-(B : ℝ) at h
  nlinarith

end PairedOccurrenceEnumeration.OverlapIndexCapacity
