import Foundations.Substitutions.Bell.OccurrenceRetry

namespace Foundations.Substitutions.Bell.FaceRace
noncomputable section

/-- Each specified pair of signs has a quarter of the decisive mass. -/
theorem pair_mass (m n : ℕ) (s t : Bool) :
    (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
      if vote m i = some s ∧ vote n j = some t then (1:ℝ) else 0) /
        (m*n : ℝ) = decisive m n / 4 := by
  have e (i : ℕ) := vote_sum n (fun v => if vote m i = some s ∧ v = some t then (1:ℝ) else 0)
  rw [Finset.sum_congr (rfl : Finset.range m = _) (fun i _ => e i)]
  let g (v : Option Bool) := (↑(n/2 : ℕ) : ℝ) *
      ((if v = some s ∧ some false = some t then (1:ℝ) else 0) +
       (if v = some s ∧ some true = some t then (1:ℝ) else 0)) +
      (↑(n%2 : ℕ) : ℝ) * (if v = some s ∧ none = some t then (1:ℝ) else 0)
  change (∑ i ∈ Finset.range m, g (vote m i)) / _ = _
  rw [vote_sum]
  cases s <;> cases t <;> simp [g,decisive] <;> ring

/-- Mass of a specified preparation prefix and an active (or inactive)
terminal report. Unfinished records are assigned no mass. -/
def eventMass (active want : Bool) : ℕ → List (ℕ × ℕ) → ℝ
  | 0, l =>
      let h := ranksRead active (fun _ => if want then 0 else 1) l 1
      if want then h else 1-h
  | _+1, [] => 0
  | r+1, (m,n)::l =>
      (1-decisive m n)*eventMass active want (r+1) l +
        (decisive m n/4)*eventMass active want r l
termination_by _ l => l.length

theorem event_error (active want : Bool) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (fix : retry p = p) (l : List (ℕ × ℕ))
    (rich : ∀ b ∈ l, 2 ≤ b.1 ∧ 2 ≤ b.2) (r : ℕ) :
    |eventMass active want r l - (if want then p else 1-p)/4^r| ≤
      (8/9:ℝ)^l.length := by
  have base (v : List (ℕ × ℕ)) (hv : ∀ b ∈ v, 2 ≤ b.1 ∧ 2 ≤ b.2) :
      |eventMass active want 0 v - (if want then p else 1-p)/4^0| ≤ (8/9:ℝ)^v.length := by
    have e := ranks_error active (fun _ => if want then 0 else 1)
      (by intro k; split <;> constructor <;> norm_num) hp fix v hv 1
    rw [show hit p 1 = p by simp [hit]] at e
    rw [eventMass,pow_zero,div_one]
    cases want
    · simp only [Bool.false_eq_true, if_false] at e ⊢
      rw [sub_sub_sub_cancel_left,abs_sub_comm]
      exact e
    · exact e
  induction l generalizing r with
  | nil =>
    cases r with
    | zero => exact base _ rich
    | succ r =>
      rw [eventMass,zero_sub,abs_neg,List.length_nil,pow_zero]
      have a : (if want then p else 1-p) ∈ Set.Icc (0:ℝ) 1 := by
        split
        · exact hp
        · constructor <;> linarith [hp.1,hp.2]
      rw [abs_of_nonneg (div_nonneg a.1 (by positivity)),div_le_iff₀ (by positivity),one_mul]
      exact a.2.trans (one_le_pow₀ (by norm_num))
  | cons b l ih =>
    cases r with
    | zero => exact base _ rich
    | succ r =>
      obtain ⟨m,n⟩ := b
      obtain ⟨hm,hn⟩ := rich (m,n) (by simp)
      have h := decisive_bounds hm hn
      have i := ih (fun b hb => rich b (List.mem_cons_of_mem _ hb))
      let d := decisive m n
      let x := if want then p else 1-p
      let t := (8/9:ℝ)^l.length
      let a := eventMass active want (r+1) l
      let c := eventMass active want r l
      rw [eventMass,List.length_cons,pow_succ _ l.length]
      have e : (1-d)*a + d/4*c - x/4^(r+1) =
          (1-d)*(a-x/4^(r+1)) + d/4*(c-x/4^r) := by rw [pow_succ]; ring
      rw [e]
      have ha : 0 ≤ 1-d := sub_nonneg.mpr h.2
      have hc : 0 ≤ d/4 := by unfold d; linarith [h.1]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hc]
      apply (add_le_add (mul_le_mul_of_nonneg_left (i (r+1)) ha)
        (mul_le_mul_of_nonneg_left (i r) hc)).trans
      change (1-d)*t+d/4*t ≤ t*(8/9)
      have ht : 0 ≤ t := by unfold t; positivity
      linarith [mul_le_mul_of_nonneg_right (show 4/9 ≤ d from h.1) ht]


def pathJoint (l : List (ℕ × ℕ)) (x y a b : Bool) :=
  ∑ s : Bool, ∑ t : Bool, ∑ z : Bool,
    if outA s t x = a ∧ outB s t y z = b then
      eventMass (s ^^ t) (decide (y = (s ^^ t))) 2 l else 0

theorem substitution_events {n : ℕ} (σ : PisotSpec.Subst n) (hn : 2 ≤ n)
    (prim : σ.mat.IsPrimitive) :
    ∃ L : ℕ, 0 < L ∧ ∀ (v : ℕ → Fin n) (x y a b : Bool),
      Filter.Tendsto (fun r => pathJoint (rankBlocks σ L v r) x y a b)
        Filter.atTop (nhds ((1 + spin (x && y) * spin a * spin b * (Real.sqrt 2 / 2))/16)) := by
  obtain ⟨L,hl,rich⟩ := rich_blocks σ hn prim
  refine ⟨L,hl,?_⟩
  intro v x y a b
  let p := Real.sqrt 2 / 2
  have hp : p ∈ Set.Icc (0:ℝ) 1 := by
    dsimp [p]; constructor
    · positivity
    · nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have fix : retry p = p := (retry_fixed hp.1).mpr (by rw [duty_score]; unfold p; ring)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 8/9) (by norm_num : (8:ℝ)/9 < 1)
  rw [← joint_eq]
  unfold pathJoint joint
  apply tendsto_finsetSum
  intro s _
  apply tendsto_finsetSum
  intro t _
  apply tendsto_finsetSum
  intro z _
  by_cases ok : outA s t x = a ∧ outB s t y z = b
  · simp only [if_pos ok]
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp ht ε hε
    refine ⟨N,fun r hr => ?_⟩
    have bound := event_error (s ^^ t) (decide (y = (s ^^ t))) hp fix
      (rankBlocks σ L v r) (by
        intro c hc
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
        exact ⟨rich _ _,rich _ _⟩) 2
    have e : (if (decide (y = (s ^^ t))) then p else 1-p)/4^2 =
        gateWeight p s t x y z := by norm_num [gateWeight]
    rw [e] at bound
    rw [Real.dist_eq]
    apply bound.trans_lt
    simp only [rankBlocks,List.length_map,List.length_range]
    have h := hN r hr
    rwa [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at h
  · simp only [if_neg ok]
    exact tendsto_const_nhds

end
end Foundations.Substitutions.Bell.FaceRace
