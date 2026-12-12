import Mathlib

/-!
# Extending a core supersolution over a dead-end envelope

A finite graph `Z = C ∪ E` (core `C`, envelope `E`) with edge multiplicities `N`.  Suppose
* no envelope vertex has an edge into the core,
* the envelope is acyclic (a depth `dep` strictly decreases along envelope edges),
* the core carries positive weights `w` with a *strict* supersolution `Σ_{C} N w ≤ s' w`, `s' < s`.

Then `Z` carries positive weights `u` with `Σ_{Z} N u ≤ s u`: envelope weights come from the
backward recursion `s e(t) = Σ_E N e + 1`, and core weights are rescaled by a large constant so that
the (bounded) flow into the envelope fits in the slack `s - s'`.  This is the shape of the
project's `driftOK` on the closed vertex list.
-/

namespace Foundations.Substitutions

variable {α : Type*} [DecidableEq α]

/-- Envelope weights by backward recursion. -/
theorem envelope_weights (E : Finset α) (N : α → α → ℕ) (s : ℚ) (hs : 0 < s) (dep : α → ℕ)
    (hdep : ∀ t ∈ E, ∀ t' ∈ E, 0 < N t t' → dep t' < dep t) :
    ∃ e : α → ℚ, (∀ t ∈ E, 0 < e t) ∧
      ∀ t ∈ E, ∑ t' ∈ E, (N t t' : ℚ) * e t' + 1 = s * e t := by
  let Φ : (α → ℚ) → α → ℚ := fun f t => (∑ t' ∈ E, (N t t' : ℚ) * f t' + 1) / s
  let f : ℕ → α → ℚ := fun k => Nat.rec (fun _ => 0) (fun _ g => Φ g) k
  have hf0 : f 0 = fun _ => 0 := rfl
  have hfs : ∀ k, f (k + 1) = Φ (f k) := fun k => rfl
  have hnonneg : ∀ k, ∀ t, 0 ≤ f k t := by
    intro k
    induction k with
    | zero => intro t; simp [hf0]
    | succ k ih =>
      intro t
      rw [hfs]
      apply div_nonneg _ hs.le
      have : 0 ≤ ∑ t' ∈ E, (N t t' : ℚ) * f k t' :=
        Finset.sum_nonneg fun t' _ => mul_nonneg (Nat.cast_nonneg _) (ih t')
      linarith
  have hstab : ∀ k, ∀ t ∈ E, dep t < k → f (k + 1) t = f k t := by
    intro k
    induction k with
    | zero => intro t _ h; omega
    | succ k ih =>
      intro t ht hk
      rw [hfs (k + 1), hfs k]
      show (∑ t' ∈ E, (N t t' : ℚ) * f (k + 1) t' + 1) / s = (∑ t' ∈ E, (N t t' : ℚ) * f k t' + 1) / s
      congr 2
      apply Finset.sum_congr rfl
      intro t' ht'
      by_cases hN : 0 < N t t'
      · rw [ih t' ht' (by have := hdep t ht t' ht' hN; omega)]
      · have : N t t' = 0 := by omega
        simp [this]
  let D := E.sup dep
  refine ⟨f (D + 1), ?_, ?_⟩
  · intro t _
    rw [hfs]
    apply div_pos _ hs
    have : 0 ≤ ∑ t' ∈ E, (N t t' : ℚ) * f D t' :=
      Finset.sum_nonneg fun t' _ => mul_nonneg (Nat.cast_nonneg _) (hnonneg D t')
    linarith
  · intro t ht
    have hd : dep t < D + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := dep) ht)
    have h := hstab (D + 1) t ht hd
    rw [hfs (D + 1)] at h
    have h' : (∑ t' ∈ E, (N t t' : ℚ) * f (D + 1) t' + 1) / s = f (D + 1) t := h
    field_simp at h'
    linarith

/-- **Envelope extension.** -/
theorem extend_over_envelope (C E : Finset α) (hCE : Disjoint C E) (N : α → α → ℕ) (s s' : ℚ)
    (hs' : s' < s) (hs0 : 0 < s)
    (hEC : ∀ t ∈ E, ∀ v ∈ C, N t v = 0)
    (dep : α → ℕ) (hdep : ∀ t ∈ E, ∀ t' ∈ E, 0 < N t t' → dep t' < dep t)
    (w : α → ℚ) (hw : ∀ v ∈ C, 0 < w v)
    (hcore : ∀ v ∈ C, ∑ v' ∈ C, (N v v' : ℚ) * w v' ≤ s' * w v) :
    ∃ u : α → ℚ, (∀ v ∈ C ∪ E, 0 < u v) ∧
      ∀ v ∈ C ∪ E, ∑ v' ∈ C ∪ E, (N v v' : ℚ) * u v' ≤ s * u v := by
  obtain ⟨e, he, hrec⟩ := envelope_weights E N s hs0 dep hdep
  -- scale for the core
  let r : α → ℚ := fun v => ∑ t ∈ E, (N v t : ℚ) * e t
  let K : ℚ := ∑ v ∈ C, r v / ((s - s') * w v) + 1
  have hsub : 0 < s - s' := by linarith
  have hr0 : ∀ v, 0 ≤ r v := fun v =>
    Finset.sum_nonneg fun t ht => mul_nonneg (Nat.cast_nonneg _) (he t ht).le
  have hK : ∀ v ∈ C, r v ≤ K * ((s - s') * w v) := by
    intro v hv
    have hwv := hw v hv
    have hpos : 0 < (s - s') * w v := mul_pos hsub hwv
    have hterm : r v / ((s - s') * w v) ≤ ∑ v'' ∈ C, r v'' / ((s - s') * w v'') :=
      Finset.single_le_sum (f := fun v'' => r v'' / ((s - s') * w v''))
        (fun v'' hv'' => div_nonneg (hr0 v'') (mul_pos hsub (hw v'' hv'')).le) hv
    have : r v / ((s - s') * w v) ≤ K := by simp only [K]; linarith
    calc r v = r v / ((s - s') * w v) * ((s - s') * w v) := by field_simp
      _ ≤ K * ((s - s') * w v) := mul_le_mul_of_nonneg_right this hpos.le
  have hKpos : 0 < K := by
    have : 0 ≤ ∑ v ∈ C, r v / ((s - s') * w v) :=
      Finset.sum_nonneg fun v hv => div_nonneg (hr0 v) (mul_pos hsub (hw v hv)).le
    simp only [K]; linarith
  let u : α → ℚ := fun v => if v ∈ C then K * w v else e v
  refine ⟨u, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_union.1 hv with hC | hE
    · simp only [u, if_pos hC]; exact mul_pos hKpos (hw v hC)
    · have : v ∉ C := fun h => Finset.disjoint_left.1 hCE h hE
      simp only [u, if_neg this]; exact he v hE
  · intro v hv
    rw [Finset.sum_union hCE]
    have hsumC : ∑ v' ∈ C, (N v v' : ℚ) * u v' = ∑ v' ∈ C, (N v v' : ℚ) * (K * w v') :=
      Finset.sum_congr rfl (fun v' hv' => by simp only [u, if_pos hv'])
    have hsumE : ∑ v' ∈ E, (N v v' : ℚ) * u v' = ∑ v' ∈ E, (N v v' : ℚ) * e v' :=
      Finset.sum_congr rfl (fun v' hv' => by
        simp only [u, if_neg (fun hc => Finset.disjoint_left.1 hCE hc hv')])
    rw [hsumC, hsumE]
    rcases Finset.mem_union.1 hv with hC | hE
    · simp only [u, if_pos hC]
      have h1 : ∑ v' ∈ C, (N v v' : ℚ) * (K * w v') = K * ∑ v' ∈ C, (N v v' : ℚ) * w v' := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v' _; ring
      rw [h1]
      have h2 := hcore v hC
      have h3 := hK v hC
      have h4 : K * ∑ v' ∈ C, (N v v' : ℚ) * w v' ≤ K * (s' * w v) := mul_le_mul_of_nonneg_left h2 hKpos.le
      have : (∑ t ∈ E, (N v t : ℚ) * e t) = r v := rfl
      rw [this]
      nlinarith
    · have hnc : v ∉ C := fun h => Finset.disjoint_left.1 hCE h hE
      simp only [u, if_neg hnc]
      have hz : ∑ v' ∈ C, (N v v' : ℚ) * (K * w v') = 0 := by
        apply Finset.sum_eq_zero; intro v' hv'; simp [hEC v hE v' hv']
      rw [hz, zero_add]
      have := hrec v hE
      linarith

end Foundations.Substitutions

#print axioms Foundations.Substitutions.extend_over_envelope
