import Mathlib

/-! The simultaneous fixed-space test for commuting involutive exchanges. -/

namespace Foundations.Spectral.ExchangeCoverage

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def stay (u : H ≃ₗᵢ[ℝ] H) (x : H) : H := (2 : ℝ)⁻¹ • (x + u x)

noncomputable def leave (u : H ≃ₗᵢ[ℝ] H) (x : H) : H := (2 : ℝ)⁻¹ • (x - u x)

lemma energy_split (u : H ≃ₗᵢ[ℝ] H) (x : H) :
    ‖stay u x‖ ^ 2 + ‖leave u x‖ ^ 2 = ‖x‖ ^ 2 := by
  unfold stay leave
  rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
  simp only [mul_pow, norm_add_sq_real, norm_sub_sq_real, u.norm_map]
  ring

lemma stay_contraction (u : H ≃ₗᵢ[ℝ] H) (x : H) : ‖stay u x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  linarith only [energy_split u x, sq_nonneg ‖leave u x‖]

lemma stay_fixed (u : H ≃ₗᵢ[ℝ] H) (hu : ∀ x, u (u x) = x) (x : H) :
    u (stay u x) = stay u x := by
  simp only [stay, map_smul, map_add, hu, add_comm]

lemma leave_stay (u v : H ≃ₗᵢ[ℝ] H) (h : ∀ x, u (v x) = v (u x)) (x : H) :
    leave u (stay v x) = stay v (leave u x) := by
  simp only [stay, leave, map_smul, map_add, map_sub, h, ← smul_add, ← smul_sub]
  congr 1
  abel_nf

def exchange (u : List (H ≃ₗᵢ[ℝ] H)) (x : H) : H := u.foldr (fun v z => v z) x

noncomputable def common (u : List (H ≃ₗᵢ[ℝ] H)) (x : H) : H := u.foldr stay x

lemma common_neg (us : List (H ≃ₗᵢ[ℝ] H)) (x : H) : common us (-x) = -common us x := by
  induction us with
  | nil => rfl
  | cons u us ih =>
      change stay u (common us (-x)) = -stay u (common us x)
      rw [ih]
      simp only [stay, map_neg, ← neg_add, smul_neg]

lemma common_fixed (us : List (H ≃ₗᵢ[ℝ] H)) (v : H ≃ₗᵢ[ℝ] H)
    (comm : ∀ u ∈ us, ∀ x, v (u x) = u (v x)) (x : H) :
    v (common us x) = common us (v x) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
      change v (stay u (common us x)) = stay u (common us (v x))
      simp only [stay, map_smul, map_add, comm u (List.mem_cons_self ..)]
      rw [ih (fun p hp => comm p (List.mem_cons_of_mem _ hp))]

lemma leave_common (us : List (H ≃ₗᵢ[ℝ] H)) (v : H ≃ₗᵢ[ℝ] H)
    (comm : ∀ u ∈ us, ∀ x, v (u x) = u (v x)) (x : H) :
    leave v (common us x) = common us (leave v x) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
      change leave v (stay u (common us x)) = stay u (common us (leave v x))
      rw [leave_stay v u (comm u (List.mem_cons_self ..)),
        ih (fun p hp => comm p (List.mem_cons_of_mem _ hp))]

lemma common_contraction (us : List (H ≃ₗᵢ[ℝ] H)) (x : H) :
    ‖common us x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  induction us with
  | nil => rfl
  | cons u us ih => exact (stay_contraction u (common us x)).trans ih

lemma common_energy (us : List (H ≃ₗᵢ[ℝ] H))
    (comm : us.Pairwise fun u v => ∀ x, u (v x) = v (u x)) (x : H) :
    ‖x‖ ^ 2 ≤ ‖common us x‖ ^ 2 + (us.map fun u => ‖leave u x‖ ^ 2).sum := by
  induction us with
  | nil => simp [common]
  | cons u us ih =>
      have h := List.pairwise_cons.mp comm
      have e := energy_split u (common us x)
      have hc := common_contraction us (leave u x)
      rw [← leave_common us u h.1 x] at hc
      change ‖x‖ ^ 2 ≤ ‖stay u (common us x)‖ ^ 2 +
        (‖leave u x‖ ^ 2 + (us.map fun v => ‖leave v x‖ ^ 2).sum)
      linarith only [ih h.2, e, hc]

lemma exchange_common (us : List (H ≃ₗᵢ[ℝ] H))
    (comm : us.Pairwise fun u v => ∀ x, u (v x) = v (u x))
    (inv : ∀ u ∈ us, ∀ x, u (u x) = x) (x : H) :
    common us (exchange us x) = common us x := by
  induction us with
  | nil => rfl
  | cons u us ih =>
      have h := List.pairwise_cons.mp comm
      change stay u (common us (u (exchange us x))) = stay u (common us x)
      rw [← common_fixed us u h.1, ih h.2 (fun v hv => inv v (List.mem_cons_of_mem _ hv))]
      simp only [stay, inv u (List.mem_cons_self ..), add_comm]

/-- Every globally odd vector is detected by the individual exchanges, with no factor
of the length of the list in the lower bound. -/
theorem covers_odd (us : List (H ≃ₗᵢ[ℝ] H))
    (comm : us.Pairwise fun u v => ∀ x, u (v x) = v (u x))
    (inv : ∀ u ∈ us, ∀ x, u (u x) = x) (x : H) (odd : exchange us x = -x) :
    ‖x‖ ^ 2 ≤ (us.map fun u => ‖leave u x‖ ^ 2).sum := by
  have e := exchange_common us comm inv x
  rw [odd, common_neg] at e
  have hzero : common us x = 0 := by
    have he : (2 : ℝ) • common us x = 0 := by
      rw [two_smul]
      exact (congrArg (· + common us x) e.symm).trans (neg_add_cancel _)
    exact (smul_eq_zero.mp he).resolve_left (by norm_num)
  simpa only [hzero, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] using common_energy us comm x

lemma stay_stay (u v : H ≃ₗᵢ[ℝ] H) (h : ∀ x, u (v x) = v (u x)) (x : H) :
    stay u (stay v x) = stay v (stay u x) := by
  simp only [stay, map_smul, map_add, h, ← smul_add]
  congr 1
  abel_nf

lemma stay_common (us : List (H ≃ₗᵢ[ℝ] H)) (v : H ≃ₗᵢ[ℝ] H)
    (comm : ∀ u ∈ us, ∀ x, v (u x) = u (v x)) (x : H) :
    stay v (common us x) = common us (stay v x) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
      change stay v (stay u (common us x)) = stay u (common us (stay v x))
      rw [stay_stay v u (comm u (List.mem_cons_self ..)),
        ih (fun p hp => comm p (List.mem_cons_of_mem _ hp))]

section Marked

variable {I : Type*} (u : I → H ≃ₗᵢ[ℝ] H)

def commutesOn (is : List I) : Prop := is.Pairwise fun i j => ∀ x, u i (u j x) = u j (u i x)

private lemma tail_comm {i : I} {is : List I} (h : commutesOn u (i :: is))
    (v : H ≃ₗᵢ[ℝ] H) (hv : v ∈ is.map u) : ∀ x, u i (v x) = v (u i x) := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
  exact (List.pairwise_cons.mp h).1 _ hj

private lemma filter_comm {i : I} {is : List I} (h : commutesOn u (i :: is))
    (mark : I → Bool) (v : H ≃ₗᵢ[ℝ] H) (hv : v ∈ (is.filter mark).map u) :
    ∀ x, u i (v x) = v (u i x) := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
  exact (List.pairwise_cons.mp h).1 _ (List.mem_filter.mp hj).1

lemma common_filter_comparison (is : List I) (h : commutesOn u is) (mark : I → Bool) (x : H) :
    ‖common (is.map u) x‖ ^ 2 ≤ ‖common ((is.filter mark).map u) x‖ ^ 2 := by
  induction is generalizing x with
  | nil => rfl
  | cons i is ih =>
      have htail := (List.pairwise_cons.mp h).2
      cases hi : mark i
      · simp only [List.filter_cons, hi, Bool.false_eq_true, ↓reduceIte, List.map_cons]
        exact (stay_contraction (u i) (common (is.map u) x)).trans (ih htail x)
      · simp only [List.filter_cons, hi, ↓reduceIte, List.map_cons]
        change ‖stay (u i) (common (is.map u) x)‖ ^ 2 ≤
          ‖stay (u i) (common ((is.filter mark).map u) x)‖ ^ 2
        rw [stay_common _ _ (tail_comm u h), stay_common _ _ (filter_comm u h mark)]
        exact ih htail (stay (u i) x)

/-- The orthogonal loss charged to each first exposed exchange. -/
noncomputable def lossPieces (x : H) : List I → List (I × ℝ)
  | [] => []
  | i :: is => (i, ‖leave (u i) (common (is.map u) x)‖ ^ 2) :: lossPieces x is

theorem lossPieces_full (is : List I) (x : H) :
    ((lossPieces u x is).map Prod.snd).sum = ‖x‖ ^ 2 - ‖common (is.map u) x‖ ^ 2 := by
  induction is with
  | nil => simp [lossPieces, common]
  | cons i is ih =>
      have he := energy_split (u i) (common (is.map u) x)
      change _ + ((lossPieces u x is).map Prod.snd).sum =
        ‖x‖ ^ 2 - ‖stay (u i) (common (is.map u) x)‖ ^ 2
      rw [ih]
      linarith only [he]

theorem marked_dominates_pieces (is : List I) (h : commutesOn u is) (mark : I → Bool) (x : H) :
    (((lossPieces u x is).filter fun r => mark r.1).map Prod.snd).sum ≤
      ‖x‖ ^ 2 - ‖common ((is.filter mark).map u) x‖ ^ 2 := by
  induction is with
  | nil => simp [lossPieces, common]
  | cons i is ih =>
      have htail := (List.pairwise_cons.mp h).2
      have he := energy_split (u i) (common ((is.filter mark).map u) x)
      have hcmp := common_filter_comparison u is htail mark (leave (u i) x)
      rw [← leave_common _ _ (tail_comm u h), ← leave_common _ _ (filter_comm u h mark)] at hcmp
      cases hm : mark i
      · simpa only [lossPieces, List.filter_cons, hm, Bool.false_eq_true, ↓reduceIte] using ih htail
      · simp only [lossPieces, List.filter_cons, hm, ↓reduceIte, List.map_cons, List.sum_cons]
        change ‖leave (u i) (common (is.map u) x)‖ ^ 2 +
          (((lossPieces u x is).filter fun r => mark r.1).map Prod.snd).sum ≤
          ‖x‖ ^ 2 - ‖stay (u i) (common ((is.filter mark).map u) x)‖ ^ 2
        linarith only [he, hcmp, ih htail]

private theorem average_pieces {Ω : Type*} [Fintype Ω] (weight : Ω → ℝ)
    (mark : Ω → I → Bool) (p : ℝ) (minor : ∀ i, p ≤ ∑ ω, if mark ω i then weight ω else 0)
    (is : List I) (x : H) :
    p * ((lossPieces u x is).map Prod.snd).sum ≤
      ∑ ω, weight ω * (((lossPieces u x is).filter fun r => mark ω r.1).map Prod.snd).sum := by
  induction is with
  | nil => simp [lossPieces]
  | cons i is ih =>
      let a := ‖leave (u i) (common (is.map u) x)‖ ^ 2
      let tail := fun ω => (((lossPieces u x is).filter fun r => mark ω r.1).map Prod.snd).sum
      have e (ω : Ω) :
          weight ω * (((lossPieces u x (i :: is)).filter fun r => mark ω r.1).map Prod.snd).sum =
            (if mark ω i then weight ω else 0) * a + weight ω * tail ω := by
        cases h : mark ω i
        · simp [lossPieces, h, tail]
        · simp [lossPieces, h, tail, a, mul_add]
      simp_rw [e]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      change p * (a + ((lossPieces u x is).map Prod.snd).sum) ≤
        (∑ ω, if mark ω i then weight ω else 0) * a + ∑ ω, weight ω * tail ω
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (minor i) (sq_nonneg _)) ih

/-- Every globally odd sector loses at the individual marking rate. The law of
the marks may be correlated. The number of exchanges does not enter the bound. -/
theorem expected_marked_contraction {Ω : Type*} [Fintype Ω] (is : List I) (h : commutesOn u is)
    (x : H) (weight : Ω → ℝ) (positive : ∀ ω, 0 ≤ weight ω) (total : ∑ ω, weight ω = 1)
    (mark : Ω → I → Bool) (p : ℝ) (minor : ∀ i, p ≤ ∑ ω, if mark ω i then weight ω else 0) :
    (∑ ω, weight ω * ‖common (((is.filter (mark ω)).map u)) x‖ ^ 2) ≤
      (1 - p) * ‖x‖ ^ 2 + p * ‖common (is.map u) x‖ ^ 2 := by
  have hh := (average_pieces u weight mark p minor is x).trans
    (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
      (marked_dominates_pieces u is h (mark ω) x) (positive ω))
  simp_rw [mul_sub] at hh
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, total, one_mul, lossPieces_full] at hh
  linarith only [hh]

theorem expected_marked_odd_contraction {Ω : Type*} [Fintype Ω] (is : List I) (h : commutesOn u is)
    (x : H) (inv : ∀ i ∈ is, ∀ y, u i (u i y) = y) (odd : exchange (is.map u) x = -x)
    (weight : Ω → ℝ) (positive : ∀ ω, 0 ≤ weight ω) (total : ∑ ω, weight ω = 1)
    (mark : Ω → I → Bool) (p : ℝ) (minor : ∀ i, p ≤ ∑ ω, if mark ω i then weight ω else 0) :
    (∑ ω, weight ω * ‖common (((is.filter (mark ω)).map u)) x‖ ^ 2) ≤
      (1 - p) * ‖x‖ ^ 2 := by
  have comm : (is.map u).Pairwise fun a b => ∀ y, a (b y) = b (a y) :=
    List.pairwise_map.mpr h
  have hinv : ∀ a ∈ is.map u, ∀ y, a (a y) = y := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact inv i hi
  have e := exchange_common (is.map u) comm hinv x
  rw [odd, common_neg] at e
  have hzero : common (is.map u) x = 0 := by
    have he : (2 : ℝ) • common (is.map u) x = 0 := by
      rw [two_smul]
      exact (congrArg (· + common (is.map u) x) e.symm).trans (neg_add_cancel _)
    exact (smul_eq_zero.mp he).resolve_left (by norm_num)
  simpa [hzero] using expected_marked_contraction u is h x weight positive total mark p minor

end Marked

end Foundations.Spectral.ExchangeCoverage
