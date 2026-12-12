import Foundations.Substitutions.WilsonTick.FieldContinuumJointMatch

namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped symmDiff

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

theorem framed_odds_abs_bm {β : ℝ} (hβ : 0 ≤ β)
    (H : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (E : Finset (PinnedLink N a n)) :
    BM (fun w => |contourOdds (heldFramedMaskAction β H U E w)|) := by
  have m := (held_framed_mask_action_bm hβ H U Um E).1
  refine ⟨(continuous_contourOdds.measurable.comp m).abs,1,fun w => ?_⟩
  rw [abs_abs]
  exact (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _))

theorem abs_contour_odds_le_one (A : ℝ) : |contourOdds A| ≤ 1 :=
  (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _))

/-- The survivor of an ordered family of stages. -/
def stageSurvivor (β : ℝ) (H : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (D : ℕ → Finset (PinnedLink N a n)) (R : ℕ) (z : PairedHistory N a n) : ℝ :=
  ∏ r ∈ Finset.range R, |contourOdds (heldFramedMaskAction β H U (D r) z)|

theorem stage_survivor_bm {β : ℝ} (hβ : 0 ≤ β) (H : Finset (PinnedLink N a n))
    (U : ShellInteriorField H → Thread SUtwo a n) (Um : Measurable U)
    (D : ℕ → Finset (PinnedLink N a n)) (R : ℕ) : BM (stageSurvivor β H U D R) := by
  refine ⟨Finset.measurable_prod _ (fun r _ => (framed_odds_abs_bm hβ H U Um (D r)).1),1,fun z => ?_⟩
  unfold stageSurvivor
  rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _)]
  exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => abs_contour_odds_le_one _)

theorem stage_survivor_range (β : ℝ) (H : Finset (PinnedLink N a n))
    (U : ShellInteriorField H → Thread SUtwo a n) (D : ℕ → Finset (PinnedLink N a n)) (R : ℕ)
    (z : PairedHistory N a n) : 0 ≤ stageSurvivor β H U D R z ∧ stageSurvivor β H U D R z ≤ 1 :=
  ⟨Finset.prod_nonneg fun _ _ => abs_nonneg _,
    Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => abs_contour_odds_le_one _)⟩

set_option maxHeartbeats 4000000 in
/-- `UnmatchedDecay.unmatched_small` on the Wilson law: Codex's forced match
iterated over time-ordered blocks of bounded caps. Each block, while the
surviving mass is at least `η`, selects a compound cap that removes a fixed
mass `δ'`; earlier stages are frozen by the time separation. After `R`
blocks the survivor is at most `max η (1 - R δ')`, with `M` and `δ'`
independent of refinement, volume and `β ≥ 1`. -/
theorem native_forced_match_iterated_decay (a : Axis) (L J : Type*) [Fintype L] [Fintype J]
    (C η ε : ℝ) (C0 : 0 ≤ C) (η0 : 0 < η) (ε0 : 0 < ε) :
    ∃ (M : ℕ) (δ : ℝ), 0 < M ∧ 0 < δ ∧
      ∀ {n : Side} {N : ℕ}, 2 ≤ n.val → ∀ {β : ℝ}, 1 ≤ β →
      ∀ (H : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n), Measurable U →
      ∀ (cuts : ℕ → Fin M → Finset (PinnedLink N a n))
        (ends : ℕ → Fin M → L → PinnedLink N a n)
        (faces : ∀ r j, J ≃ ↥(pinnedCutInteractions (cuts r j))),
        (∀ r j, Disjoint (cuts r j) H) →
        (∀ r j e, (0,e) ∉ cuts r j) →
        (∀ r j e, (Fin.last N,e) ∉ cuts r j) →
        (∀ r i j, i < j → ∀ l, ends r j l ∉ cuts r i) →
        (∀ r i j, i < j → ∀ x ∈ cuts r i, ∀ y ∈ cuts r j, x.1.val+1 < y.1.val) →
        (∀ s r, s < r → ∀ i k, ∀ x ∈ cuts s i, ∀ y ∈ cuts r k, x.1.val+1 < y.1.val) →
        let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
        let A := heldFramedMaskAction β H U
        (∀ r j, (∫ z,|A (cuts r j) z| ∂μ) ≤ C) →
        ∀ R : ℕ, ∃ D : ℕ → Finset (PinnedLink N a n),
          (∀ r, D r = ∅ ∨ ∃ i j : Fin M, i < j ∧ D r = cuts r i ∆ cuts r j) ∧
          (∫ z, stageSurvivor β H U D R z ∂μ) ≤
            max η (1 - (R:ℝ)*(δ*Real.exp (-(2*(Fintype.card J:ℝ)*ε)))) := by
  classical
  obtain ⟨M,δ,M0,δ0,forced⟩ := native_joint_packet_forced_match a L J C η ε C0 η0 ε0
  refine ⟨M,δ,M0,δ0,?_⟩
  intro n N hn β hβ H U Um cuts ends faces dH d0 dT dEnds dIn dOut μ A small R
  have β0 := zero_le_one.trans hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  let δ' := δ*Real.exp (-(2*(Fintype.card J:ℝ)*ε))
  -- every candidate stage lies inside its block
  have subBlock (D : ℕ → Finset (PinnedLink N a n))
      (hD : ∀ r, D r = ∅ ∨ ∃ i j : Fin M, i < j ∧ D r = cuts r i ∆ cuts r j)
      (r : ℕ) (x : PinnedLink N a n) (hx : x ∈ D r) : ∃ i : Fin M, x ∈ cuts r i := by
    rcases hD r with h|⟨i,j,_,h⟩
    · rw [h] at hx; exact absurd hx (Finset.notMem_empty _)
    · rw [h] at hx
      rcases Finset.mem_symmDiff.mp hx with ⟨h,_⟩|⟨h,_⟩
      · exact ⟨i,h⟩
      · exact ⟨j,h⟩
  induction R with
  | zero =>
    refine ⟨fun _ => ∅,fun _ => Or.inl rfl,?_⟩
    simp only [stageSurvivor,Finset.range_zero,Finset.prod_empty,integral_const,probReal_univ,
      smul_eq_mul,mul_one,Nat.cast_zero,zero_mul,sub_zero]
    exact le_max_right _ _
  | succ R ih =>
    obtain ⟨D,hD,mass⟩ := ih
    let W := stageSurvivor β H U D R
    have Wb := stage_survivor_bm β0 H U Um D R
    have Wr := stage_survivor_range β H U D R
    -- the earlier stages are frozen by every exchange of block R
    have frozen (j : Fin M) (z : PairedHistory N a n) :
        W (exchangeHeldFramedLinks H U (cuts R j) z) = W z := by
      unfold W stageSurvivor
      apply Finset.prod_congr rfl
      intro r hr
      have hr' := Finset.mem_range.mp hr
      have fix := held_framed_mask_action_fixed_by_separated_end β H (D r) (cuts R j) U (dH R j) (d0 R j)
        (fun x hx y hy => by
          obtain ⟨i,hi⟩ := subBlock D hD r x hx
          exact Or.inl (dOut r R hr' i j x hi y hy)) z
      rw [fix]
    -- the new stage, from the forced match when enough mass survives
    by_cases live : η ≤ ∫ z,W z ∂μ
    · obtain ⟨i,j,lt,_,_,_,_,_,pay⟩ := forced (n := n) (N := N) hn hβ H U Um (cuts R) (ends R)
        (faces R) (dH R) (d0 R) (dT R) (dEnds R) (dIn R) W Wb (fun z => (Wr z).1) (fun z => (Wr z).2)
        frozen live (small R)
      refine ⟨Function.update D R (cuts R i ∆ cuts R j),?_,?_⟩
      · intro r
        by_cases h : r = R
        · subst h; right; exact ⟨i,j,lt,by simp⟩
        · rw [Function.update_of_ne h]; exact hD r
      · have step : stageSurvivor β H U (Function.update D R (cuts R i ∆ cuts R j)) (R+1) =
            fun z => W z*|contourOdds (A (cuts R i ∆ cuts R j) z)| := by
          funext z
          unfold stageSurvivor W
          rw [Finset.prod_range_succ,Function.update_self]
          congr 1
          apply Finset.prod_congr rfl
          intro r hr
          rw [Function.update_of_ne (Finset.mem_range.mp hr).ne]
        rw [step]
        have cur : (∫ z,W z*|contourOdds (A (cuts R i ∆ cuts R j) z)| ∂μ) ≤ (∫ z,W z ∂μ) - δ' := by
          linarith [pay]
        refine cur.trans ?_
        rcases le_max_iff.mp mass with h|h
        · have : (∫ z,W z ∂μ) = η := le_antisymm h live
          have dpos : 0 < δ' := mul_pos δ0 (Real.exp_pos _)
          exact (by linarith : (∫ z,W z ∂μ) - δ' ≤ η).trans (le_max_left _ _)
        · refine le_trans ?_ (le_max_right _ _)
          push_cast
          linarith
    · refine ⟨Function.update D R ∅,?_,?_⟩
      · intro r
        by_cases h : r = R
        · subst h; left; simp
        · rw [Function.update_of_ne h]; exact hD r
      · have step : stageSurvivor β H U (Function.update D R ∅) (R+1) =
            fun z => W z*|contourOdds (A ∅ z)| := by
          funext z
          unfold stageSurvivor W
          rw [Finset.prod_range_succ,Function.update_self]
          congr 1
          apply Finset.prod_congr rfl
          intro r hr
          rw [Function.update_of_ne (Finset.mem_range.mp hr).ne]
        rw [step]
        have le : (∫ z,W z*|contourOdds (A ∅ z)| ∂μ) ≤ ∫ z,W z ∂μ :=
          integral_mono (Wb.mul (framed_odds_abs_bm β0 H U Um ∅)).int Wb.int
            (fun z => mul_le_of_le_one_right (Wr z).1 (abs_contour_odds_le_one _))
        exact le.trans ((lt_of_not_ge live).le.trans (le_max_left _ _))

end

end Foundations.Substitutions.WilsonTick
