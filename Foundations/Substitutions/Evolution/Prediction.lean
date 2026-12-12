import Foundations.Substitutions.Evolution.TwoFrameRule

/-! When the two-frame rule lets the future be known.

Two places that agree out to distance `R`, however far apart they are, have the same future for `R`
ticks. If marked cells occur with bounded gaps, every state returns to itself after one fixed number
of ticks. -/

namespace Foundations.Substitutions.Evolution

theorem tick_first (marked : ℤ → Prop) [DecidablePred marked] (s : Frames) (i : ℤ) : (tick marked s).1 i = s.2 i := rfl

theorem tick_second (marked : ℤ → Prop) [DecidablePred marked] (s : Frames) (i : ℤ) :
    (tick marked s).2 i = s.1 i + if marked i then 1 else s.2 (i-1) * s.2 (i+1) := rfl

/-- Agreement out to distance `R` gives the same future for `R` ticks, at any separation. -/
theorem agree_future (marked marked' : ℤ → Prop) [DecidablePred marked] [DecidablePred marked'] (i j : ℤ) (R : ℕ) {s t : Frames}
    (cells : ∀ m : ℤ, |m| ≤ R → (marked (i+m) ↔ marked' (j+m)))
    (bits : ∀ m : ℤ, |m| ≤ R → s.1 (i+m) = t.1 (j+m) ∧ s.2 (i+m) = t.2 (j+m)) (k : ℕ) (hk : k ≤ R) :
    ∀ m : ℤ, |m| ≤ R - k → ((tick marked)^[k] s).1 (i+m) = ((tick marked')^[k] t).1 (j+m) ∧
      ((tick marked)^[k] s).2 (i+m) = ((tick marked')^[k] t).2 (j+m) := by
  induction k with
  | zero => intro m hm; exact bits m (by simpa using hm)
  | succ k ih =>
    intro m hm
    have IH := ih (by omega)
    push_cast at hm
    have b := abs_le.mp hm
    have h₀ := IH m (by rw [abs_le]; constructor <;> omega)
    have h₁ := IH (m-1) (by rw [abs_le]; constructor <;> omega)
    have h₂ := IH (m+1) (by rw [abs_le]; constructor <;> omega)
    have c := cells m (by rw [abs_le]; constructor <;> omega)
    simp only [Function.iterate_succ_apply',tick_first,tick_second]
    refine ⟨h₀.2,?_⟩
    rw [h₀.1]
    congr 1
    by_cases h : marked (i+m)
    · rw [if_pos h,if_pos (c.mp h)]
    · rw [if_neg h,if_neg fun q => h (c.mpr q),show i+m-1 = i+(m-1) by ring,show i+m+1 = i+(m+1) by ring,
        show j+m-1 = j+(m-1) by ring,show j+m+1 = j+(m+1) by ring,h₁.2,h₂.2]

/-- Agreement on a stretch between two marked cells is kept. -/
theorem stretch_forward (marked : ℤ → Prop) [DecidablePred marked] {a b : ℤ} (ha : marked a) (hb : marked b) {s t : Frames}
    (same : ∀ i, a ≤ i → i ≤ b → s.1 i = t.1 i ∧ s.2 i = t.2 i) :
    ∀ i, a ≤ i → i ≤ b → (tick marked s).1 i = (tick marked t).1 i ∧ (tick marked s).2 i = (tick marked t).2 i := by
  intro i h₁ h₂
  rw [tick_first,tick_first,tick_second,tick_second]
  refine ⟨(same i h₁ h₂).2,?_⟩
  rw [(same i h₁ h₂).1]
  congr 1
  by_cases h : marked i
  · rw [if_pos h,if_pos h]
  · have l : a < i := lt_of_le_of_ne h₁ fun e => h (e ▸ ha)
    have r : i < b := lt_of_le_of_ne h₂ fun e => h (e ▸ hb)
    rw [if_neg h,if_neg h,(same (i-1) (by omega) (by omega)).2,(same (i+1) (by omega) (by omega)).2]

/-- And it is kept backwards: the present of the stretch determines its past. -/
theorem stretch_backward (marked : ℤ → Prop) [DecidablePred marked] {a b : ℤ} (ha : marked a) (hb : marked b) {s t : Frames}
    (same : ∀ i, a ≤ i → i ≤ b → (tick marked s).1 i = (tick marked t).1 i ∧ (tick marked s).2 i = (tick marked t).2 i) :
    ∀ i, a ≤ i → i ≤ b → s.1 i = t.1 i ∧ s.2 i = t.2 i := by
  have two : ∀ i, a ≤ i → i ≤ b → s.2 i = t.2 i := fun i h₁ h₂ => (same i h₁ h₂).1
  intro i h₁ h₂
  refine ⟨?_,two i h₁ h₂⟩
  have e := (same i h₁ h₂).2
  rw [tick_second,tick_second] at e
  by_cases h : marked i
  · rw [if_pos h,if_pos h] at e
    exact add_right_cancel e
  · have l : a < i := lt_of_le_of_ne h₁ fun e => h (e ▸ ha)
    have r : i < b := lt_of_le_of_ne h₂ fun e => h (e ▸ hb)
    rw [if_neg h,if_neg h,two (i-1) (by omega) (by omega),two (i+1) (by omega) (by omega)] at e
    exact add_right_cancel e

/-- With marked cells at bounded gaps, every state returns after one fixed number of ticks. -/
theorem uniform_period (marked : ℤ → Prop) [DecidablePred marked] (L : ℕ)
    (gaps : ∀ i : ℤ, (∃ a, a ≤ i ∧ i - a ≤ L ∧ marked a) ∧ ∃ b, i ≤ b ∧ b - i ≤ L ∧ marked b) (s : Frames) :
    (tick marked)^[(4^(2*L+1)).factorial] s = s := by
  let N := 4^(2*L+1)
  have cell (i : ℤ) : ((tick marked)^[N.factorial] s).1 i = s.1 i ∧ ((tick marked)^[N.factorial] s).2 i = s.2 i := by
    obtain ⟨⟨a,ai,aL,ha⟩,b,ib,bL,hb⟩ := gaps i
    let view : ℕ → (Fin (2*L+1) → ZMod 2 × ZMod 2) := fun k j =>
      if a + j ≤ b then (((tick marked)^[k] s).1 (a+j),((tick marked)^[k] s).2 (a+j)) else (0,0)
    have read {k l : ℕ} (e : view k = view l) : ∀ x, a ≤ x → x ≤ b →
        ((tick marked)^[k] s).1 x = ((tick marked)^[l] s).1 x ∧ ((tick marked)^[k] s).2 x = ((tick marked)^[l] s).2 x := by
      intro x hx hx'
      have c := congrFun e ⟨(x-a).toNat,by omega⟩
      have y : a + (((x-a).toNat : ℕ) : ℤ) = x := by omega
      simp only [view,y,if_pos hx',Prod.mk.injEq] at c
      exact c
    have back : ∀ k l : ℕ, (∀ x, a ≤ x → x ≤ b →
        ((tick marked)^[k+l] s).1 x = ((tick marked)^[k] s).1 x ∧ ((tick marked)^[k+l] s).2 x = ((tick marked)^[k] s).2 x) →
        ∀ x, a ≤ x → x ≤ b → ((tick marked)^[l] s).1 x = s.1 x ∧ ((tick marked)^[l] s).2 x = s.2 x := by
      intro k l
      induction k with
      | zero => intro h; simpa using h
      | succ k ih =>
        intro h
        refine ih (stretch_backward marked ha hb ?_)
        intro x hx hx'
        have := h x hx hx'
        rw [show k+1+l = (k+l)+1 by ring,Function.iterate_succ_apply',Function.iterate_succ_apply'] at this
        exact this
    have card : Fintype.card (Fin (2*L+1) → ZMod 2 × ZMod 2) = N := by simp [N]
    obtain ⟨k,l,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (N+1) => view k) (by rw [card,Fintype.card_fin]; omega)
    wlog lt : k < l generalizing k l
    · exact this l k ne.symm e.symm (lt_of_le_of_ne (not_lt.mp lt) ne.symm)
    have kl : k.1 < l.1 := lt
    let d := l.1 - k.1
    have dN : d ≤ N := by have := l.2; omega
    have d0 : 0 < d := by omega
    have per := back k d (fun x hx hx' => by
      have := read e.symm x hx hx'
      rwa [show (k:ℕ)+d = l by omega])
    have many : ∀ r : ℕ, ∀ x, a ≤ x → x ≤ b →
        ((tick marked)^[r*d] s).1 x = s.1 x ∧ ((tick marked)^[r*d] s).2 x = s.2 x := by
      intro r
      induction r with
      | zero => intro x _ _; simp
      | succ r ih =>
        have fwd : ∀ m : ℕ, ∀ x, a ≤ x → x ≤ b →
            ((tick marked)^[m] ((tick marked)^[r*d] s)).1 x = ((tick marked)^[m] s).1 x ∧
              ((tick marked)^[m] ((tick marked)^[r*d] s)).2 x = ((tick marked)^[m] s).2 x := by
          intro m
          induction m with
          | zero => exact ih
          | succ m im =>
            intro x hx hx'
            rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
            exact stretch_forward marked ha hb im x hx hx'
        intro x hx hx'
        have f := fwd d x hx hx'
        rw [← Function.iterate_add_apply,show d + r*d = (r+1)*d by ring] at f
        exact ⟨f.1.trans (per x hx hx').1,f.2.trans (per x hx hx').2⟩
    obtain ⟨r,hr⟩ := Nat.dvd_factorial d0 dN
    have := many r i ai ib
    rwa [mul_comm r d,← hr] at this
  exact Prod.ext (funext fun i => (cell i).1) (funext fun i => (cell i).2)

end Foundations.Substitutions.Evolution
