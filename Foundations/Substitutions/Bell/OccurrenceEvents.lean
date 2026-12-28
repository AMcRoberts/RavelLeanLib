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

namespace Foundations.Substitutions.Bell.FaceRace
noncomputable section

/-- Propagate only the remaining work. A resolved success or failure
has zero continuation. A tie retains its original rank multiplicity. -/
def openRanks (f : ℕ → ℝ) : List (ℕ × ℕ) → ℕ → ℝ
  | [], k => f k
  | _ :: _, 0 => 0
  | (m,n) :: l, k+1 =>
      (1-decisive m n) * openRanks f l (k+1) +
      decisive m n * (openRanks f l k + 2 * openRanks f l (k+2))/4

theorem ranks_balance (active : Bool) (f : ℕ → ℝ) {p : ℝ} (fix : retry p = p)
    (l : List (ℕ × ℕ)) (rich : ∀ b ∈ l, 2 ≤ b.1 ∧ 2 ≤ b.2) (k : ℕ) :
    ranksRead active f l k + openRanks (fun j => hit p j - f j) l k = hit p k := by
  induction l generalizing k with
  | nil => exact add_sub_cancel _ _
  | cons a l ih =>
    obtain ⟨m,n⟩ := a
    obtain ⟨hm,hn⟩ := rich _ List.mem_cons_self
    have rest := ih (fun b hb => rich b (List.mem_cons_of_mem _ hb))
    cases k with
    | zero => simp [ranksRead,openRanks,stepAvg,hit]
    | succ k =>
      rw [ranksRead,step_eq hm hn,openRanks]
      let d := decisive m n
      let v := ranksRead active f l
      let u := openRanks (fun j => hit p j - f j) l
      calc
        _ = (1-d)*(v (k+1)+u (k+1)) +
            d*((1+(v k+u k)+2*(v (k+2)+u (k+2)))/4) := by unfold d v u; ring
        _ = hit p (k+1) := by
          unfold v u
          rw [rest,rest,rest,← harmonic_hit fix]
          ring

/-- Continuation value of the unfinished preparation and report branches.
The boundary values are the fixed point of the detector retry law. -/
def openEvent (p : ℝ) (want : Bool) : ℕ → List (ℕ × ℕ) → ℝ
  | 0, l => if want then openRanks (hit p) l 1
            else openRanks (fun j => 1 - hit p j) l 1
  | r+1, [] => (if want then p else 1-p)/4^(r+1)
  | r+1, (m,n)::l => (1-decisive m n)*openEvent p want (r+1) l +
      (decisive m n/4)*openEvent p want r l
termination_by _ l => l.length

theorem event_balance (active want : Bool) {p : ℝ} (fix : retry p = p)
    (l : List (ℕ × ℕ)) (rich : ∀ b ∈ l, 2 ≤ b.1 ∧ 2 ≤ b.2) (r : ℕ) :
    eventMass active want r l + openEvent p want r l =
      (if want then p else 1-p)/4^r := by
  have base (v : List (ℕ × ℕ)) (hv : ∀ b ∈ v, 2 ≤ b.1 ∧ 2 ≤ b.2) :
      eventMass active want 0 v + openEvent p want 0 v = (if want then p else 1-p)/4^0 := by
    rw [eventMass,openEvent,pow_zero,div_one]
    have one : hit p 1 = p := by simp [hit]
    cases want with
    | true =>
      have h := ranks_balance active (fun _ => 0) fix v hv 1
      simpa only [sub_zero,one,if_true] using h
    | false =>
      have h := ranks_balance active (fun _ => 1) fix v hv 1
      have neg (k : ℕ) : openRanks (fun j => 1 - hit p j) v k =
          -openRanks (fun j => hit p j - 1) v k := by
        clear h hv
        induction v generalizing k with
        | nil => exact (neg_sub _ _).symm
        | cons a v ih =>
          obtain ⟨m,n⟩ := a
          cases k with
          | zero => simp [openRanks]
          | succ k => rw [openRanks,openRanks,ih,ih,ih]; ring
      rw [one] at h
      simp only [Bool.false_eq_true,if_false,neg]
      rw [← sub_eq_add_neg,← sub_add_eq_sub_sub,h]
  induction l generalizing r with
  | nil =>
    cases r with
    | zero => exact base _ rich
    | succ r => rw [eventMass,openEvent,zero_add]
  | cons a l ih =>
    cases r with
    | zero => exact base _ rich
    | succ r =>
      obtain ⟨m,n⟩ := a
      have rest := ih (fun b hb => rich b (List.mem_cons_of_mem _ hb))
      rw [eventMass,openEvent]
      let d := decisive m n
      calc
        _ = (1-d)*(eventMass active want (r+1) l + openEvent p want (r+1) l) +
            d/4*(eventMass active want r l + openEvent p want r l) := by unfold d; ring
        _ = _ := by rw [rest,rest,pow_succ]; ring

end
end Foundations.Substitutions.Bell.FaceRace

namespace Foundations.Substitutions.Bell.FaceRace
noncomputable section

def openJoint (p : ℝ) (l : List (ℕ × ℕ)) (x y a b : Bool) :=
  ∑ s : Bool, ∑ t : Bool, ∑ z : Bool,
    if outA s t x = a ∧ outB s t y z = b then
      openEvent p (decide (y = (s ^^ t))) 2 l else 0

/-- Every finite depth, with the current work still on the books. -/
theorem joint_balance {p : ℝ} (fix : retry p = p)
    (l : List (ℕ × ℕ)) (rich : ∀ b ∈ l, 2 ≤ b.1 ∧ 2 ≤ b.2)
    (x y a b : Bool) :
    pathJoint l x y a b + openJoint p l x y a b = joint p x y a b := by
  unfold pathJoint openJoint joint
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  split
  · rw [event_balance _ _ fix l rich]
    norm_num [gateWeight]
  · exact zero_add _

theorem substitution_exact_events {n : ℕ} (σ : PisotSpec.Subst n) (hn : 2 ≤ n)
    (prim : σ.mat.IsPrimitive) :
    ∃ L : ℕ, 0 < L ∧ ∀ (v : ℕ → Fin n) (r : ℕ) (x y a b : Bool),
      let l := rankBlocks σ L v r
      pathJoint l x y a b + openJoint (Real.sqrt 2 / 2) l x y a b =
        (1 + spin (x && y) * spin a * spin b * (Real.sqrt 2 / 2))/16 := by
  obtain ⟨L,hl,rich⟩ := rich_blocks σ hn prim
  have hp : 0 ≤ Real.sqrt 2 / 2 := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  have fix := (retry_fixed hp).mpr (by rw [duty_score]; ring)
  refine ⟨L,hl,?_⟩
  intro v r x y a b l
  rw [joint_balance fix l _ x y a b,joint_eq]
  intro c hc
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
  exact ⟨rich _ _,rich _ _⟩

/-- The detector's setting y is independent of the two completion flags
exactly at equal duty. Uniform marginal settings alone do not imply this. -/
theorem gate_independent_iff (p : ℝ) :
    (∀ s t x z, gateWeight p s t x false z = gateWeight p s t x true z) ↔ p = 1/2 := by
  constructor
  · intro h
    have e : p/16 = (1-p)/16 := h false false false false
    have eq := (div_left_inj' (by norm_num : (16:ℝ) ≠ 0)).mp e
    rw [eq_sub_iff_add_eq,← two_mul,mul_comm] at eq
    exact (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr eq
  · rintro rfl s t x z
    norm_num [gateWeight]

end
end Foundations.Substitutions.Bell.FaceRace
#print axioms Foundations.Substitutions.Bell.FaceRace.substitution_exact_events
#print axioms Foundations.Substitutions.Bell.FaceRace.gate_independent_iff

namespace Foundations.Substitutions.Bell.FaceRace
noncomputable section

/-- Joint law of the two source flags and the selected setting, after
summing out the other setting and the tie bit. -/
def flagsSetting (p : ℝ) (s t y : Bool) :=
  ∑ x : Bool, ∑ z : Bool, gateWeight p s t x y z

theorem flags_setting_exact (p : ℝ) (s t y : Bool) :
    flagsSetting p s t y = (if y = (s ^^ t) then p else 1-p)/4 := by
  simp only [flagsSetting,Fintype.sum_bool,gateWeight]
  ring

theorem flags_marginal (p : ℝ) (s t : Bool) :
    ∑ y, flagsSetting p s t y = 1/4 := by
  rw [Fintype.sum_bool,flags_setting_exact,flags_setting_exact]
  cases s ^^ t <;> norm_num <;> ring

theorem setting_marginal (p : ℝ) (y : Bool) :
    ∑ s, ∑ t, flagsSetting p s t y = 1/2 := by
  cases y <;> simp only [Fintype.sum_bool,flags_setting_exact] <;> norm_num <;> ring

theorem source_setting_iff (p : ℝ) :
    (∀ s t y, flagsSetting p s t y =
      (∑ z, flagsSetting p s t z) * (∑ a, ∑ b, flagsSetting p a b y)) ↔ p = 1/2 := by
  simp only [flags_marginal,setting_marginal]
  simp only [flags_setting_exact]
  constructor
  · intro h
    have eq : p / 4 = (1:ℝ)/4 * (1/2) := h false false false
    exact (div_eq_iff (by norm_num : (4:ℝ) ≠ 0)).mp eq |>.trans (by norm_num)
  · rintro rfl s t y
    split <;> norm_num

/-- The stationary retry law has uniform marginals but cannot factor
through the source flags. This is an exact detector identity. -/
theorem retry_setting_dependence {p : ℝ} (fix : retry p = p) :
    ¬ ∀ s t y, flagsSetting p s t y =
      (∑ z, flagsSetting p s t z) * (∑ a, ∑ b, flagsSetting p a b y) := by
  intro independent
  rw [(source_setting_iff p).mp independent] at fix
  norm_num [retry] at fix

theorem completed_flags {p : ℝ} (fix : retry p = p)
    (l : List (ℕ × ℕ)) (rich : ∀ b ∈ l, 2 ≤ b.1 ∧ 2 ≤ b.2)
    (s t y : Bool) :
    (∑ _x : Bool, ∑ _z : Bool,
      (eventMass (s ^^ t) (decide (y = (s ^^ t))) 2 l +
       openEvent p (decide (y = (s ^^ t))) 2 l)) = flagsSetting p s t y := by
  simp only [event_balance _ _ fix l rich,flagsSetting,gateWeight,decide_eq_true_eq]
  norm_num

end
end Foundations.Substitutions.Bell.FaceRace

#print axioms Foundations.Substitutions.Bell.FaceRace.retry_setting_dependence
#print axioms Foundations.Substitutions.Bell.FaceRace.completed_flags
