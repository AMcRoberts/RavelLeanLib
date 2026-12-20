import Foundations.Substitutions.Evolution.RetainedDelay

/-! A temporary timing distinction on a common cut has a visible
incoming witness. The mark points back to the removed root. -/
namespace Foundations.Substitutions.Evolution.VisibleCarrier
open CausalSectors BoundaryClock CutMemory AncestryMemory RetainedDelay
open PisotSpec PisotSpec.Subst PisotSpec.NonunitReturnSeparation
noncomputable section
open scoped Classical
variable {n : ℕ} {σ : Subst n} {β t : ℝ} {u : Fin n → ℝ}
    {S V : Finset (Addr n)} {r : Addr n}

theorem locate (det : σ.mat.det ≠ 0) (p : IsPisotPoly σ.mat.charpoly β)
    (cost : σ.LengthVec β u) (cs : ConvexCut S)
    (sub : V ⊆ S) (only : ∀ z ∈ S, z ≠ r → z ∈ V)
    (now : 0 ≤ t) (same : future S (date S u) t = future V (date V u) t)
    (changed : ∃ y ∈ future S (date S u) t, 0 < lead S V u y) :
    ∃ y ∈ future S (date S u) t, 0 < lead S V u y ∧
      (∀ v ∈ future S (date S u) t, 0 < lead S V u v → date V u y ≤ date V u v) ∧
      ∃ x ∈ S, x ∉ future S (date S u) t ∧ ∃ j : Fin n,
        y = x + Pi.single j 1 ∧
        t < observedLength u (mark S u x j) ∧
        y - mark S u x j = r ∧
        pending V u (date V u) t x j < pending S u (date S u) t x j := by
  let C := (future S (date S u) t).filter (fun y => 0 < lead S V u y)
  have ne : C.Nonempty := by
    obtain ⟨z,h,e⟩ := changed
    exact ⟨z,Finset.mem_filter.mpr ⟨h,e⟩⟩
  obtain ⟨y,ym,minimal⟩ := Finset.exists_min_image C (date V u) ne
  obtain ⟨ys,d⟩ := Finset.mem_filter.mp ym
  obtain ⟨sy,ty⟩ := Finset.mem_filter.mp ys
  have yv := ys
  rw [same] at yv
  obtain ⟨vy,_⟩ := Finset.mem_filter.mp yv
  obtain ⟨x,sx,j,h,tight⟩ := date_no_idle cs u y sy (now.trans_lt ty)
  have outside : x ∉ future S (date S u) t := by
    intro xl
    have live := xl
    rw [same] at live
    have vx := (Finset.mem_filter.mp live).1
    have bound := (date_legal V u).2 x vx j (h ▸ vy)
    rw [← h] at bound
    have lit : 0 < lead S V u x := by
      unfold lead at d ⊢
      linarith
    have e := minimal x (Finset.mem_filter.mpr ⟨xl,lit⟩)
    linarith [cost.1 j]
  refine ⟨y,ys,d,fun v hv dv => minimal v (Finset.mem_filter.mpr ⟨hv,dv⟩),
    x,sx,outside,j,h,?_⟩
  have eq : history S u y = mark S u x j := by
    rw [h] at tight sy ⊢
    exact propagate_mark det p cost j sx sy tight
  have src := shared_origin sub only vy d
  refine ⟨by rwa [← eq,history_date u sy],by rw [← eq,history,src]; abel,?_⟩
  unfold lead at d
  unfold pending
  rw [if_pos sx,max_eq_right (by linarith : 0 ≤ date S u x + u j - t)]
  split
  · rename_i vx
    have bound := (date_legal V u).2 x vx j (h ▸ vy)
    rw [← h] at bound
    exact max_lt (by linarith) (by linarith)
  · linarith
end
end Foundations.Substitutions.Evolution.VisibleCarrier
