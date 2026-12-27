import Foundations.Substitutions.Dynamics.PisotSignVec
import Foundations.Substitutions.Dynamics.PisotBracket

/-!
# Fine rational brackets exist

`bracket_exists`: for a Pisot polynomial `p` with root `β` and finitely many coefficient
vectors with nonzero value at `β`, there is a rational bracket `1 < lo ≤ β ≤ hi` with
`p(lo) < 0 < p(hi)` on which every sign test passes.
-/

open Polynomial Filter Topology

namespace PisotSpec

variable {N : ℕ}

lemma realVal_continuous (w : Fin N → ℚ) : Continuous (realVal w) := by
  unfold realVal; fun_prop

lemma bndVec_mono (w : Fin N → ℚ) {R R' : ℚ} (h0 : 0 ≤ R) (h : R ≤ R') : bndVec w R ≤ bndVec w R' := by
  unfold bndVec
  exact Finset.sum_le_sum fun i _ => by
    have : R ^ ((i : ℕ) - 1) ≤ R' ^ ((i : ℕ) - 1) := pow_le_pow_left₀ h0 h _
    exact mul_le_mul_of_nonneg_left this (by positivity)

lemma bndVec_nonneg (w : Fin N → ℚ) {R : ℚ} (h0 : 0 ≤ R) : 0 ≤ bndVec w R := by
  unfold bndVec; exact Finset.sum_nonneg fun i _ => by positivity

/-- Sign of a Pisot polynomial on each side of `β`. -/
lemma pisot_sign_near (p : ℤ[X]) (β : ℝ) (hP : IsPisotPoly p β) :
    ∃ δ > 0, 1 < β - δ ∧ (∀ x, β - δ < x → x < β → (p.map (Int.castRingHom ℝ)).eval x < 0) ∧
      (∀ x, β < x → x < β + δ → 0 < (p.map (Int.castRingHom ℝ)).eval x) := by
  set P := p.map (Int.castRingHom ℝ)
  have hPm : P.Monic := hP.1.map _
  have hβroot : P.IsRoot β := by
    have hr : (p.map (Int.castRingHom ℂ)).IsRoot (β : ℂ) := by
      by_contra hn
      have := hP.2.2.1
      rw [rootMultiplicity_eq_zero hn] at this
      exact absurd this (by norm_num)
    rw [IsRoot.def] at hr ⊢
    have e : (p.map (Int.castRingHom ℂ)).eval (β : ℂ) = ((P.eval β : ℝ) : ℂ) := by
      simp [P, eval_map, eval₂_eq_sum_range]
    rw [e] at hr; exact_mod_cast hr
  -- P = (X - β) q
  set q := P /ₘ (X - C β)
  have hfac : P = (X - C β) * q := (mul_divByMonic_eq_iff_isRoot.2 hβroot).symm
  -- every real root ≥ 1 equals β
  have hroots : ∀ x : ℝ, 1 ≤ x → P.eval x = 0 → x = β := fun x hx h0 =>
    real_root_ge_one_eq hP h0 hx
  -- q(β) ≠ 0 (simple root)
  have hqβ : q.eval β ≠ 0 := by
    intro h0
    have hq : q = (X - C β) * (q /ₘ (X - C β)) := (mul_divByMonic_eq_iff_isRoot.2 h0).symm
    -- then (X - β)^2 ∣ P, contradicting multiplicity 1 over ℂ
    have hdvd : (X - C (β : ℂ)) ^ 2 ∣ p.map (Int.castRingHom ℂ) := by
      have hPC : p.map (Int.castRingHom ℂ) = P.map (algebraMap ℝ ℂ) := by
        simp only [P, Polynomial.map_map]; congr 1
      rw [hPC, hfac, hq]
      refine ⟨(q /ₘ (X - C β)).map (algebraMap ℝ ℂ), ?_⟩
      simp [Polynomial.map_mul, Polynomial.map_sub, sq, mul_assoc]
    have := (le_rootMultiplicity_iff ((hP.1.map _).ne_zero)).2 hdvd
    rw [hP.2.2.1] at this; norm_num at this
  -- q(β) > 0: otherwise a second root above β
  have hqpos : 0 < q.eval β := by
    rcases lt_or_gt_of_ne hqβ with hneg | hpos
    · exfalso
      obtain ⟨ε, hε, hεq⟩ : ∃ ε > 0, ∀ x, |x - β| < ε → q.eval x < 0 := by
        have := (q.continuous.tendsto β).eventually (gt_mem_nhds hneg)
        obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 this
        exact ⟨ε, hε, fun x hx => h (by rw [Real.dist_eq]; exact hx)⟩
      set x0 := β + ε / 2
      have hx0 : P.eval x0 < 0 := by
        rw [hfac, eval_mul]; simp only [eval_sub, eval_X, eval_C]
        have hd : x0 - β = ε / 2 := by simp only [x0]; ring
        refine mul_neg_of_pos_of_neg (by rw [hd]; linarith) (hεq x0 ?_)
        rw [hd, abs_of_pos (by linarith)]; linarith
      have hdeg : 0 < P.natDegree := by
        by_contra h; push Not at h
        have : P = 1 := eq_one_of_monic_natDegree_zero hPm (by omega)
        rw [this] at hβroot; simp at hβroot
      have htend : Tendsto (fun x => P.eval x) atTop atTop :=
        P.tendsto_atTop_of_leadingCoeff_nonneg (by rw [degree_eq_natDegree hPm.ne_zero]; exact_mod_cast hdeg)
          (by rw [hPm.leadingCoeff]; norm_num)
      obtain ⟨x1, hx1⟩ := (htend.eventually (eventually_gt_atTop 0)).and (eventually_ge_atTop x0) |>.exists
      obtain ⟨r, ⟨hr1, hr2⟩, hr0⟩ := intermediate_value_Icc hx1.2 P.continuous.continuousOn
        ⟨hx0.le, hx1.1.le⟩
      have := hroots r (by simp [x0] at hr1; linarith [hP.2.1]) hr0
      simp [x0] at hr1; linarith
    · exact hpos
  obtain ⟨ε, hε, hεq⟩ : ∃ ε > 0, ∀ x, |x - β| < ε → 0 < q.eval x := by
    have := (q.continuous.tendsto β).eventually (lt_mem_nhds hqpos)
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 this
    exact ⟨ε, hε, fun x hx => h (by rw [Real.dist_eq]; exact hx)⟩
  set δ := min (ε / 2) ((β - 1) / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith [hP.2.1])
  refine ⟨δ, hδ, by have := min_le_right (ε / 2) ((β - 1) / 2); linarith, ?_, ?_⟩
  · intro x hx1 hx2
    rw [hfac, eval_mul]; simp only [eval_sub, eval_X, eval_C]
    have := min_le_left (ε / 2) ((β - 1) / 2)
    exact mul_neg_of_neg_of_pos (by linarith) (hεq x (by rw [abs_lt]; constructor <;> linarith))
  · intro x hx1 hx2
    rw [hfac, eval_mul]; simp only [eval_sub, eval_X, eval_C]
    have := min_le_left (ε / 2) ((β - 1) / 2)
    exact mul_pos (by linarith) (hεq x (by rw [abs_lt]; constructor <;> linarith))

theorem bracket_exists (p : ℤ[X]) (β : ℝ) (hP : IsPisotPoly p β) (W : List (Fin N → ℚ))
    (hW : ∀ w ∈ W, realVal w β ≠ 0) :
    ∃ lo hi : ℚ, 1 < lo ∧ lo ≤ hi ∧ (p.map (Int.castRingHom ℚ)).eval lo < 0 ∧
      0 < (p.map (Int.castRingHom ℚ)).eval hi ∧ (lo : ℝ) ≤ β ∧ β ≤ hi ∧
      ∀ w ∈ W, (hi - lo) * bndVec w (max |lo| |hi|) < |evalVec w lo| := by
  obtain ⟨δ0, hδ0, h1δ, hneg, hpos⟩ := pisot_sign_near p β hP
  -- a rational upper bound for the radius
  obtain ⟨Rb, hRb⟩ := exists_rat_gt (β + 1)
  -- per-vector continuity margins
  have hmarg : ∀ w ∈ W, ∃ η > 0, ∀ x : ℝ, |x - β| < η → |realVal w β| / 2 < |realVal w x| := by
    intro w hw
    have hc : 0 < |realVal w β| / 2 := by have := abs_pos.2 (hW w hw); linarith
    have := ((realVal_continuous w).tendsto β).eventually
      (Metric.ball_mem_nhds (realVal w β) hc)
    obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 this
    refine ⟨η, hη, fun x hx => ?_⟩
    have := h (by rw [Real.dist_eq]; exact hx)
    simp only [Metric.mem_ball, Real.dist_eq] at this
    have := abs_sub_abs_le_abs_sub (realVal w β) (realVal w x)
    rw [abs_sub_comm] at this
    linarith
  choose! η hη hηw using hmarg
  -- width bound per vector
  set B : ℝ := (W.map fun w => (bndVec w Rb : ℝ) / (|realVal w β| / 2)).sum + 1
  set m : ℝ := (W.map fun w => η w).foldr min 1
  have hmpos : 0 < m := by
    simp only [m]
    induction W with
    | nil => simp
    | cons w W ih =>
      simp only [List.map_cons, List.foldr_cons]
      exact lt_min (hη w List.mem_cons_self) (ih (fun v hv => hW v (List.mem_cons_of_mem _ hv))
        (fun v hv => hη v (List.mem_cons_of_mem _ hv)) (fun v hv => hηw v (List.mem_cons_of_mem _ hv)))
  have hmle : ∀ w ∈ W, m ≤ η w := by
    intro w hw
    simp only [m]
    clear hmpos
    induction W with
    | nil => simp at hw
    | cons v W ih =>
      simp only [List.map_cons, List.foldr_cons]
      rcases List.mem_cons.1 hw with rfl | hw'
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih (fun u hu => hW u (List.mem_cons_of_mem _ hu))
          (fun u hu => hη u (List.mem_cons_of_mem _ hu)) (fun u hu => hηw u (List.mem_cons_of_mem _ hu)) hw')
  have hB1 : 1 ≤ B := by
    have : 0 ≤ (W.map fun w => (bndVec w Rb : ℝ) / (|realVal w β| / 2)).sum := by
      apply List.sum_nonneg; intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
      have h0 : (0 : ℚ) ≤ Rb := by
        have : (0 : ℝ) < Rb := by linarith [hP.2.1]
        exact_mod_cast this.le
      exact div_nonneg (by exact_mod_cast bndVec_nonneg w h0) (by positivity)
    simp only [B]; linarith
  have hB : 0 < B := by linarith
  set γ : ℝ := min (min (δ0 / 2) (m / 2)) (min (1 / 2) (1 / (2 * B)))
  have hγ : 0 < γ := by
    simp only [γ]; refine lt_min (lt_min (by linarith) (by linarith)) (lt_min (by norm_num) (by positivity))
  obtain ⟨lo, hlo1, hlo2⟩ := exists_rat_btwn (show β - γ < β by linarith)
  obtain ⟨hi, hhi1, hhi2⟩ := exists_rat_btwn (show β < β + γ by linarith)
  have hγδ : γ ≤ δ0 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hγm : γ ≤ m / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hγ1 : γ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hγB : γ ≤ 1 / (2 * B) := (min_le_right _ _).trans (min_le_right _ _)
  have hlo1' : (1 : ℝ) < lo := by linarith
  refine ⟨lo, hi, by exact_mod_cast hlo1', by exact_mod_cast (hlo2.trans hhi1).le, ?_, ?_, hlo2.le, hhi1.le, ?_⟩
  · have := hneg lo (by linarith) hlo2
    have e : (p.map (Int.castRingHom ℝ)).eval (lo : ℝ) = (((p.map (Int.castRingHom ℚ)).eval lo : ℚ) : ℝ) := by
      simp [eval_map, eval₂_eq_sum_range]
    rw [e] at this; exact_mod_cast this
  · have := hpos hi hhi1 (by linarith)
    have e : (p.map (Int.castRingHom ℝ)).eval (hi : ℝ) = (((p.map (Int.castRingHom ℚ)).eval hi : ℚ) : ℝ) := by
      simp [eval_map, eval₂_eq_sum_range]
    rw [e] at this; exact_mod_cast this
  · intro w hw
    have hRle : max |lo| |hi| ≤ Rb := by
      have : (0 : ℝ) < lo := by linarith
      have h1 : |(lo : ℝ)| ≤ Rb := by rw [abs_of_pos this]; linarith
      have h2 : |(hi : ℝ)| ≤ Rb := by rw [abs_of_pos (by linarith)]; linarith
      have : (max |(lo : ℝ)| |(hi : ℝ)|) ≤ Rb := max_le h1 h2
      exact_mod_cast this
    have hR0 : (0 : ℚ) ≤ max |lo| |hi| := le_max_of_le_left (abs_nonneg _)
    have hbnd : (bndVec w (max |lo| |hi|) : ℝ) ≤ bndVec w Rb := by exact_mod_cast bndVec_mono w hR0 hRle
    have hval : |realVal w β| / 2 < |((evalVec w lo : ℚ) : ℝ)| := by
      rw [← realVal_rat]; apply hηw w hw
      rw [abs_lt]; constructor <;> linarith [hmle w hw]
    have hcw : 0 < |realVal w β| / 2 := by have := abs_pos.2 (hW w hw); linarith
    have hterm : (bndVec w Rb : ℝ) / (|realVal w β| / 2) ≤ B - 1 := by
      simp only [B, add_sub_cancel_right]
      apply List.single_le_sum (fun x hx => ?_) _ (List.mem_map.2 ⟨w, hw, rfl⟩)
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
      have h0 : (0 : ℚ) ≤ Rb := le_trans hR0 hRle
      have := abs_pos.2 (hW v hv)
      exact div_nonneg (by exact_mod_cast bndVec_nonneg v h0) (by positivity)
    have hwidth : ((hi : ℝ) - lo) < 2 * γ := by linarith
    have hfinal : ((hi : ℝ) - lo) * bndVec w (max |lo| |hi|) ≤ |realVal w β| / 2 := by
      have hb0 : (0 : ℝ) ≤ bndVec w Rb := by exact_mod_cast bndVec_nonneg w (le_trans hR0 hRle)
      have h1 : (bndVec w Rb : ℝ) ≤ (B - 1) * (|realVal w β| / 2) := by
        rwa [div_le_iff₀ hcw] at hterm
      have hw0 : (0 : ℝ) ≤ (hi : ℝ) - lo := by linarith
      have h2γ : 2 * γ ≤ 1 / B := by
        calc 2 * γ ≤ 2 * (1 / (2 * B)) := by linarith
          _ = 1 / B := by field_simp
      have hBc : (B - 1) * (|realVal w β| / 2) ≤ B * (|realVal w β| / 2) := by linear_combination hcw
      have hBc0 : 0 ≤ (B - 1) * (|realVal w β| / 2) := mul_nonneg (by linarith) hcw.le
      calc ((hi : ℝ) - lo) * bndVec w (max |lo| |hi|) ≤ ((hi : ℝ) - lo) * bndVec w Rb :=
            mul_le_mul_of_nonneg_left hbnd hw0
        _ ≤ (2 * γ) * ((B - 1) * (|realVal w β| / 2)) := mul_le_mul hwidth.le h1 hb0 (by positivity)
        _ ≤ (1 / B) * (B * (|realVal w β| / 2)) := mul_le_mul h2γ hBc hBc0 (by positivity)
        _ = |realVal w β| / 2 := by field_simp
    have := hfinal.trans_lt hval
    exact_mod_cast this

end PisotSpec
