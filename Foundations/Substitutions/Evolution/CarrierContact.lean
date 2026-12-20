import Foundations.Substitutions.Evolution.CarrierSwitch

/-! Locating the second arrival in a single unmodified schedule. -/
namespace Foundations.Substitutions.Evolution.CarrierContact
open CausalSectors BoundaryClock AncestryMemory CarrierSwitch
open PisotSpec PisotSpec.Subst PisotSpec.NonunitReturnSeparation
noncomputable section
variable {n : ℕ} {S : Finset (Addr n)} {u : Fin n → ℝ} {x r s : Addr n}

theorem first_on_interval {R : Finset (Addr n)} {v y : Addr n}
    (hv : v ∈ R) (hy : y ∈ R) (vy : v ≤ y) (yx : y ≤ x)
    (first : firstHeight R u x = observedLength u v) :
    firstHeight R u y = observedLength u v := by
  have ub := first_le (u:=u) hv vy
  obtain ⟨z,m,le,e⟩ := first_attained R u hy
  apply le_antisymm ub
  rw [e,← first]
  exact first_le m (le.trans yx)

/-- When the runner-up lies above the original winner, it must be
an immediate successor. Otherwise both are original roots. -/
theorem classification (cut : ConvexCut S)
    (hs : s ∈ Roots (S.erase r)) :
    Edge r s ∨ s ∈ Roots S := by
  have sm := (Finset.mem_erase.mp hs.1).2
  by_cases h : s ∈ Roots S
  · exact .inr h
  left
  obtain ⟨v,hv,vs⟩ : ∃ v ∈ S, v < s := by
    by_contra! e
    exact h ⟨sm,fun v hv lt => (e v hv) lt⟩
  have vr : v = r := by
    by_contra ne
    exact hs.2 v (Finset.mem_erase.mpr ⟨ne,hv⟩) vs
  subst v
  obtain ⟨w,edge,ws⟩ := first_step vs
  have wr := (edge_lt edge).ne'
  have wm := cut r hv s sm w (edge_lt edge).le ws
  have eq := ws.eq_or_lt.resolve_right (hs.2 w (Finset.mem_erase.mpr ⟨wr,wm⟩))
  exact eq ▸ edge

/-- For incomparable origins the earlier face actually waits at
the coordinatewise join. -/
theorem contact (cut : ConvexCut S) (hr : r ∈ S) (hx : x ∈ S)
    (rx : r ≤ x) (hs : s ∈ S.erase r) (sx : s ≤ x) (rs : ¬ r ≤ s)
    (a : firstHeight S u x = observedLength u r)
    (b : firstHeight (S.erase r) u x = observedLength u s) :
    ∃ p ∈ S, ∃ j : Fin n, r ⊔ s = p + Pi.single j 1 ∧
      firstHeight S u p = observedLength u s ∧
      date S u (r ⊔ s) - (date S u p + u j) =
        date S u x - date (S.erase r) u x := by
  obtain ⟨j,hj⟩ : ∃ j, s j < r j := by
    by_contra! e
    exact rs e
  let p := (r ⊔ s) - Pi.single j (1:ℤ)
  have sp : s ≤ p := by
    intro i
    by_cases e : i = j
    · subst i; simp [p,Pi.sup_apply]; omega
    · simp [p,e]
  have eq : r ⊔ s = p + Pi.single j 1 := (sub_add_cancel _ _).symm
  have px := (edge_lt (show Edge p (r ⊔ s) from ⟨j,eq⟩)).le.trans (sup_le rx sx)
  have pm := cut s (Finset.mem_erase.mp hs).2 x hx p sp px
  have rp : ¬ r ≤ p := by
    intro e
    have t := e j
    simp [p,Pi.sup_apply] at t
    omega
  have f : firstHeight S u p = observedLength u s := by
    apply le_antisymm (first_le (Finset.mem_erase.mp hs).2 sp)
    obtain ⟨v,hv,vp,e⟩ := first_attained S u pm
    have ne : v ≠ r := by rintro rfl; exact rp vp
    rw [e,← b]
    exact first_le (Finset.mem_erase.mpr ⟨ne,hv⟩) (vp.trans px)
  have g := first_on_interval hr (cut r hr x hx _ le_sup_left (sup_le rx sx)) (show r ≤ r ⊔ s from le_sup_left) (sup_le rx sx) a
  refine ⟨p,pm,j,eq,f,?_⟩
  unfold date
  rw [g,f,a,b,eq,weight_step]
  ring

theorem step_gap (a : firstHeight S u x = observedLength u r)
    (b : firstHeight (S.erase r) u x = observedLength u s)
    (j : Fin n) (step : s = r + Pi.single j 1) :
    date S u x - date (S.erase r) u x = u j := by
  unfold date
  rw [a,b,step,weight_step]
  ring

end
end Foundations.Substitutions.Evolution.CarrierContact
