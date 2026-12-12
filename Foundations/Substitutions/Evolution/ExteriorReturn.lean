import Foundations.Substitutions.Evolution.CrossingCuts
import Foundations.Substitutions.Dynamics.OverlapCoincidence

/-! What an exterior record keeps at the inflated returns.

Where two shifted copies of a tiling coincide, the letter counts between the two places are those
of the shift. So a record that only adds charges is the same at all coincidences, and the average
of any phase of it comes back to full size. Ordered products differ by the prefix at the place. -/

namespace Foundations.Substitutions.Evolution

open PisotSpec PisotSpec.Subst PisotSpec.OverlapCoincidence PisotSpec.StaggeredReturnFamily

section Crossing

variable {U V : Type*} [Monoid U] [Monoid V]

/-- Cells acting on signals by automorphisms refine exactly in cells and signals. -/
theorem action_pasting (act : U → V →* V) (one : act 1 = MonoidHom.id V) (mul : ∀ u u', act (u*u') = (act u').comp (act u)) :
    Pasting (fun (u : U) (_ : V) => u) (fun u v => act u v) where
  l_one _ := rfl
  r_one v := by rw [one]; rfl
  l_mul _ _ _ := rfl
  r_mul u u' v := by rw [mul]; rfl
  l_unit _ := rfl
  r_unit u := map_one (act u)
  l_act _ _ _ := rfl
  r_act u v v' := map_mul (act u) v v'

/-- Moving the two ends of a path inside equal blocks conjugates its ordered product by the prefix. -/
theorem prefix_conjugates {G : Type*} [Group G] (p w V : G) (h : p*w = V*p) : w = p⁻¹*V*p := by
  rw [mul_assoc,← h,inv_mul_cancel_left]

end Crossing

variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}

theorem pos_counts (ℓ : Fin n → ℝ) (w : List (Fin n)) (i : ℕ) : pos ℓ w i = ∑ a, ℓ a * (((w.take i).count a : ℤ) : ℝ) := by
  unfold pos
  induction w.take i with
  | nil => simp
  | cons b u ih =>
    rw [List.map_cons,List.sum_cons,ih]
    have : ∀ a, ((b :: u).count a : ℤ) = (u.count a : ℤ) + if b = a then 1 else 0 := by
      intro a
      rw [List.count_cons]
      by_cases h : b = a <;> simp [h]
    simp only [this]
    push_cast
    simp [mul_add,Finset.sum_add_distrib]
    ring

/-- At a coincidence the letter counts between the two places are those of the return. -/
theorem coincident_counts (pisot : IsPisotPoly σ.mat.charpoly β) (det : σ.mat.det ≠ 0) (lengths : σ.LengthVec β ℓ)
    (w : List (Fin n)) (i j r₁ r₂ : ℕ) (zero : pos ℓ w j - (pos ℓ w r₁ - pos ℓ w r₂) - pos ℓ w i = 0) (a : Fin n) :
    ((w.take j).count a : ℤ) - (w.take i).count a = (w.take r₁).count a - (w.take r₂).count a := by
  have z := σ.lam_injective_of_irredPisot ⟨det,β,pisot⟩ pisot lengths
    (fun a => ((w.take j).count a : ℤ) - (w.take i).count a - ((w.take r₁).count a - (w.take r₂).count a)) (by
      simp only [pos_counts] at zero
      push_cast at zero ⊢
      simp only [mul_sub,Finset.sum_sub_distrib]
      linarith)
  have := congrFun z a
  simp only [Pi.zero_apply] at this
  omega

/-- The phase of an additive record is the same at every coincidence of one return. -/
theorem coincident_charge (pisot : IsPisotPoly σ.mat.charpoly β) (det : σ.mat.det ≠ 0) (lengths : σ.LengthVec β ℓ)
    {A : Type*} [AddCommGroup A] (x : Fin n → A) (w : List (Fin n)) (i j r₁ r₂ : ℕ)
    (zero : pos ℓ w j - (pos ℓ w r₁ - pos ℓ w r₂) - pos ℓ w i = 0) :
    ∑ a, (((w.take j).count a : ℤ) - (w.take i).count a) • x a = ∑ a, (((w.take r₁).count a : ℤ) - (w.take r₂).count a) • x a :=
  Finset.sum_congr rfl fun a _ => by rw [coincident_counts pisot det lengths w i j r₁ r₂ zero a]

/-- Weighted sum of a phase over a list of overlaps. -/
noncomputable def phaseSum (ℓ : Fin n → ℝ) (ph : Overlap n → ℂ) (row : List (Overlap n)) : ℂ :=
  (row.map fun o => (ovLen ℓ o : ℂ) * ph o).sum

theorem phaseSum_close (ph : Overlap n → ℂ) (c : ℂ) (unit : ∀ o, ‖ph o‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (row : List (Overlap n)) (nonneg : ∀ o ∈ row, 0 ≤ ovLen ℓ o) (same : ∀ o ∈ row, coincident o → ph o = c) :
    ‖phaseSum ℓ ph row - c * ((row.map (ovLen ℓ)).sum : ℝ)‖ ≤ 2*(row.map (unmatchedWeight ℓ)).sum := by
  classical
  induction row with
  | nil => simp [phaseSum]
  | cons o row ih =>
    have t := ih (fun p hp => nonneg p (List.mem_cons_of_mem _ hp)) (fun p hp => same p (List.mem_cons_of_mem _ hp))
    have o0 := nonneg o List.mem_cons_self
    have head : ‖(ovLen ℓ o : ℂ) * ph o - c * (ovLen ℓ o : ℂ)‖ ≤ 2*unmatchedWeight ℓ o := by
      by_cases h : coincident o
      · rw [same o List.mem_cons_self h]
        simp [unmatchedWeight,h,mul_comm]
      · have e : (ovLen ℓ o : ℂ) * ph o - c * (ovLen ℓ o : ℂ) = (ovLen ℓ o : ℂ) * (ph o - c) := by ring
        rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg o0,unmatchedWeight,if_neg h]
        have : ‖ph o - c‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [unit o])
        nlinarith
    have e : phaseSum ℓ ph (o :: row) - c * (((o :: row).map (ovLen ℓ)).sum : ℝ) =
        ((ovLen ℓ o : ℂ) * ph o - c * (ovLen ℓ o : ℂ)) + (phaseSum ℓ ph row - c * ((row.map (ovLen ℓ)).sum : ℝ)) := by
      simp only [phaseSum,List.map_cons,List.sum_cons]
      push_cast
      ring
    rw [e,List.map_cons,List.sum_cons,mul_add]
    exact (norm_add_le _ _).trans (add_le_add head t)

/-- A phase that is constant at coincidences returns to full size, geometrically in the inflation level. -/
theorem phase_returns (pisot : IsPisotPoly σ.mat.charpoly β) (irr : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly))
    (det : σ.mat.det ≠ 0) (lengths : σ.LengthVec β ℓ) : ∃ (K : ℕ) (θ : ℝ), 0 < K ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ o, σ.RealOverlap β ℓ o → ∀ (j : ℕ) (ph : Overlap n → ℂ) (c : ℂ), (∀ p, ‖ph p‖ ≤ 1) → ‖c‖ ≤ 1 →
        (∀ p ∈ wordIter (σ.trapSub β ℓ) (j*K) o, coincident p → ph p = c) →
        ‖phaseSum ℓ ph (wordIter (σ.trapSub β ℓ) (j*K) o) -
          c * (((wordIter (σ.trapSub β ℓ) (j*K) o).map (ovLen ℓ)).sum : ℝ)‖ ≤ 2*(θ^j*(β^(j*K)*ovLen ℓ o)) := by
  obtain ⟨K,θ,hK,h0,h1,decay⟩ := unmatched_decay pisot irr det lengths
  have hb := zero_lt_one.trans pisot.2.1
  refine ⟨K,θ,hK,h0,h1,fun o real j ph c unit hc same => ?_⟩
  have actual : ∀ k, ∀ p ∈ wordIter (σ.trapSub β ℓ) k o, σ.RealOverlap β ℓ p := by
    intro k
    induction k with
    | zero =>
      intro p hp
      have eq : p = o := by simpa [wordIter] using hp
      exact eq.symm ▸ real
    | succ k ih =>
      intro p hp
      obtain ⟨q,hq,edge⟩ := List.mem_flatMap.mp hp
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,ov⟩ := ih q hq
      exact realOverlap_child_realized σ β hb ℓ lengths (ih q hq) (σ.trapSub_mem lengths hb ov edge)
  refine (phaseSum_close ph c unit hc _ (fun p hp => ?_) same).trans (mul_le_mul_of_nonneg_left (decay o real j) (by norm_num))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,ov⟩ := actual _ p hp
  exact (ovLen_pos lengths.1 ov).le

end Foundations.Substitutions.Evolution
