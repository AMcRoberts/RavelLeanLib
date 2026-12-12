import Foundations.Substitutions.WilsonTick.Reflection

/-! The links of the Wilson lattice split into the two fixed planes, the upper half, and the mirror of
the upper half. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Set _root_.YangMills

noncomputable section

variable {g : GaugeGroup} {l : ℕ+}

/-- Space links in the two fixed planes. -/
def Shared (h : ℕ) (e : Link l) : Prop := e.2 ≠ timeAxis ∧ ((timeOf e.1).val = 0 ∨ (timeOf e.1).val = h)

/-- The other links of the upper half. -/
def UpperOnly (h : ℕ) (e : Link l) : Prop :=
  (e.2 ≠ timeAxis ∧ 0 < (timeOf e.1).val ∧ (timeOf e.1).val < h) ∨ (e.2 = timeAxis ∧ (timeOf e.1).val < h)

/-- Reflect a link. -/
def reflLink (e : Link l) : Link l := if e.2 = timeAxis then (refl e.1 - tstep l,timeAxis) else (refl e.1,e.2)

theorem reflLink_reflLink (e : Link l) : reflLink (reflLink e) = e := by
  obtain ⟨x,i⟩ := e
  by_cases t : i = timeAxis
  · subst t
    have q : refl (refl x - tstep l) = x + tstep l := by rw [← refl_up,refl_refl]
    simp [reflLink,q]
  · simp [reflLink,t,refl_refl]

theorem reflect_apply (U : Configuration g l) (e : Link l) :
    reflect U e = if e.2 = timeAxis then (U (reflLink e))⁻¹ else U (reflLink e) := by
  by_cases t : e.2 = timeAxis <;> simp [reflect,reflLink,t]

variable {h : ℕ} (half : (l : ℕ) = 2 * h)
include half

theorem reflLink_time_space (e : Link l) (t : e.2 ≠ timeAxis) :
    (timeOf (reflLink e).1).val = if (timeOf e.1).val = 0 then 0 else 2*h - (timeOf e.1).val := by
  simp only [reflLink,if_neg t]
  exact val_neg_time half e.1

theorem reflLink_time_time (e : Link l) (t : e.2 = timeAxis) : (timeOf (reflLink e).1).val = 2*h - 1 - (timeOf e.1).val := by
  simp only [reflLink,if_pos t]
  exact val_back_time half e.1

theorem reflLink_dir (e : Link l) : (reflLink e).2 = e.2 := by
  by_cases t : e.2 = timeAxis <;> simp [reflLink,t]

theorem shared_fixed (e : Link l) (s : Shared h e) : reflLink e = e := by
  obtain ⟨x,i⟩ := e
  have lp := l.pos
  simp only [reflLink,if_neg s.1]
  refine Prod.ext ?_ rfl
  funext a
  by_cases ha : a = timeAxis
  · subst ha
    simp only [refl,Function.update_self]
    have hv : (timeOf x).val = 0 ∨ (timeOf x).val = h := s.2
    have two : timeOf x + timeOf x = 0 := by
      have : NeZero (l : ℕ) := ⟨l.ne_zero⟩
      rcases hv with z | z
      · rw [(ZMod.val_eq_zero _).mp z,add_zero]
      · have : ((timeOf x + timeOf x).val) = 0 := by
          rw [ZMod.val_add,z,half]
          simp [← two_mul]
        exact (ZMod.val_eq_zero _).mp this
    exact neg_eq_of_add_eq_zero_right two
  · simp [refl,Function.update_of_ne ha]

theorem shared_not_upper (e : Link l) (s : Shared h e) : ¬ UpperOnly h e := by
  rintro (⟨_,a,b⟩ | ⟨t,_⟩)
  · rcases s.2 with z | z <;> omega
  · exact s.1 t

theorem upper_to_lower (e : Link l) (u : UpperOnly h e) : ¬ Shared h (reflLink e) ∧ ¬ UpperOnly h (reflLink e) := by
  have lt := val_lt half e.1
  rcases u with ⟨t,a,b⟩ | ⟨t,a⟩
  · have v := reflLink_time_space half e t
    rw [if_neg (by omega)] at v
    have d : (reflLink e).2 ≠ timeAxis := by rw [reflLink_dir half]; exact t
    refine ⟨fun s => ?_,fun q => ?_⟩
    · rcases s.2 with z | z <;> omega
    · rcases q with ⟨_,_,c⟩ | ⟨c,_⟩
      · omega
      · exact d c
  · have v := reflLink_time_time half e t
    have d : (reflLink e).2 = timeAxis := by rw [reflLink_dir half]; exact t
    refine ⟨fun s => s.1 d,fun q => ?_⟩
    rcases q with ⟨c,_,_⟩ | ⟨_,c⟩
    · exact c d
    · omega

theorem lower_to_upper (e : Link l) (s : ¬ Shared h e) (u : ¬ UpperOnly h e) : UpperOnly h (reflLink e) := by
  have lt := val_lt half e.1
  by_cases t : e.2 = timeAxis
  · have v := reflLink_time_time half e t
    have d : (reflLink e).2 = timeAxis := by rw [reflLink_dir half]; exact t
    refine Or.inr ⟨d,?_⟩
    have : ¬ (timeOf e.1).val < h := fun c => u (Or.inr ⟨t,c⟩)
    omega
  · have v := reflLink_time_space half e t
    have d : (reflLink e).2 ≠ timeAxis := by rw [reflLink_dir half]; exact t
    have n0 : (timeOf e.1).val ≠ 0 := fun c => s ⟨t,Or.inl c⟩
    have nh : (timeOf e.1).val ≠ h := fun c => s ⟨t,Or.inr c⟩
    have nl : ¬ (0 < (timeOf e.1).val ∧ (timeOf e.1).val < h) := fun c => u (Or.inl ⟨t,c⟩)
    rw [if_neg n0] at v
    refine Or.inl ⟨d,?_,?_⟩ <;> omega

open Classical in
/-- Every link is shared, in the upper half, or the reflection of a link in the upper half. -/
def linkSplit : Link l ≃ {e : Link l // Shared h e} ⊕ ({e : Link l // UpperOnly h e} ⊕ {e : Link l // UpperOnly h e}) where
  toFun e := if s : Shared h e then .inl ⟨e,s⟩ else if u : UpperOnly h e then .inr (.inl ⟨e,u⟩)
    else .inr (.inr ⟨reflLink e,lower_to_upper half e s u⟩)
  invFun := Sum.elim (fun s => s.1) (Sum.elim (fun a => a.1) (fun a => reflLink a.1))
  left_inv e := by
    by_cases s : Shared h e
    · simp [s]
    · by_cases u : UpperOnly h e
      · simp [s,u]
      · simp [s,u,reflLink_reflLink]
  right_inv := by
    rintro (s | a | a)
    · simp [s.2]
    · simp [a.2]
      intro q
      exact shared_not_upper half a.1 q a.2
    · have c := upper_to_lower half a.1 a.2
      simp [c.1,c.2,reflLink_reflLink]

end

end Foundations.Substitutions.WilsonTick
