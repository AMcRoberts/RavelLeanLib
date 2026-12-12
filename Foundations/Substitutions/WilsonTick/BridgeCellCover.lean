import Foundations.Substitutions.WilsonTick.BridgeFrontier

/-! A cutoff-independent partition of a periodic Wilson middle slice.
Every spatial plaquette sees at most one link of a given class. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open scoped Quaternion BigOperators

noncomputable section

private def circleColor {n : Side} (x : Per n) : Fin 3 :=
  ⟨if x.val + 1 = n.val then 2 else x.val % 2, by split <;> omega⟩

private theorem circleColor_step {n : Side} (hn : 2 ≤ n.val) (x : Per n) :
    circleColor x ≠ circleColor (x + 1) := by
  intro eq
  have v := congrArg Fin.val eq
  have h1 : ((1 : Per n)).val = 1 := ZMod.val_one'' (by omega)
  have hx := ZMod.val_lt x
  rw [circleColor, circleColor] at v
  change (if x.val + 1 = n.val then 2 else x.val % 2) =
    (if (x+1).val + 1 = n.val then 2 else (x+1).val % 2) at v
  by_cases h : x.val + 1 = n.val
  · have hv : (x + 1).val = 0 := by rw [ZMod.val_add, h1, h, Nat.mod_self]
    simp [h, hv, show 1 ≠ n.val by omega] at v
  · have hv : (x + 1).val = x.val + 1 := by
      rw [ZMod.val_add, h1, Nat.mod_eq_of_lt (by omega)]
    rw [if_neg h, hv] at v
    split at v <;> omega

/-- A direction and one of three cyclic colors in each transverse
coordinate. The special color on the last site handles odd periods. -/
def bridgeCellClass {a : Axis} {n : Side} (e : Tile a n) : Flat a × (Flat a → Fin 3) :=
  (e.2, fun i => circleColor (e.1 i))

private theorem bridgeCellClass_advance {a : Axis} {n : Side} (hn : 2 ≤ n.val)
    (x : Row a n) (d c : Flat a) :
    bridgeCellClass (x,c) ≠ bridgeCellClass (forward a x d,c) := by
  intro h
  have hh := congrArg (fun q : Flat a × (Flat a → Fin 3) => q.2 d) h
  change circleColor (x d) = circleColor (forward a x d d) at hh
  have hstep : forward a x d d = x d + 1 := by
    simp [forward]
  exact circleColor_step hn (x d) (hstep ▸ hh)

/-- A plaquette sees distinct classes on all its distinct links.
In particular an entire class may be conditionally matched at once. -/
theorem bridge_cells_separated {a : Axis} {n : Side} (hn : 2 ≤ n.val)
    (f : SmallFace a n) (e d : Tile a n)
    (he : touches a ({e} : Finset (Tile a n)) f)
    (hd : touches a ({d} : Finset (Tile a n)) f)
    (hc : bridgeCellClass e = bridgeCellClass d) : e = d := by
  have hab : f.2.val.1 ≠ f.2.val.2 := fun h =>
    (ne_of_lt f.2.property) (congrArg Subtype.val h)
  have hB := bridgeCellClass_advance hn f.1 f.2.val.2 f.2.val.1
  have hD := bridgeCellClass_advance hn f.1 f.2.val.1 f.2.val.2
  unfold touches at he hd
  simp only [Finset.mem_singleton] at he hd
  rcases he with (rfl | rfl | rfl | rfl) <;>
    rcases hd with (rfl | rfl | rfl | rfl) <;>
    try rfl
  all_goals first
    | exact False.elim (hB hc)
    | exact False.elim (hB hc.symm)
    | exact False.elim (hD hc)
    | exact False.elim (hD hc.symm)
    | exact False.elim (hab (congrArg Prod.fst hc))
    | exact False.elim (hab (congrArg Prod.fst hc).symm)

theorem bridge_cell_class_count (a : Axis) : Fintype.card (Flat a × (Flat a → Fin 3)) = 81 := by
  fin_cases a <;> decide

/-- One pass of the fixed cover. This conditions the full Wilson
bridge, and all links in this class can be matched independently. -/
theorem bridge_cell_class_law {a : Axis} {n : Side} (hn : 2 ≤ n.val)
    (β : ℝ) (s : Tile a n → ℍ[ℝ]) (c : Flat a × (Flat a → Fin 3))
    (Y V : Leaf SUtwo a n) :
    let B := Finset.univ.filter (fun e : Tile a n => bridgeCellClass e = c)
    middleCellLaw β s B Y V = ∏ e ∈ B, middleCellLaw β s {e} Y V := by
  classical
  intro B
  apply middle_cell_law_sparse
  intro f e d he hd hfe hfd
  exact bridge_cells_separated hn f e d hfe hfd
    ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hd).2.symm)

/-- A fixed fraction of any weighted set of candidate links lies in one
pass of the cover. The weights may already include the history law. -/
theorem bridge_cell_cover_weight {a : Axis} {n : Side}
    (S : Finset (Tile a n)) (w : Tile a n → ℝ) :
    ∃ c : Flat a × (Flat a → Fin 3),
      (∑ e ∈ S, w e) ≤ 81 * ∑ e ∈ S.filter (fun e => bridgeCellClass e = c), w e := by
  classical
  let weight := fun c : Flat a × (Flat a → Fin 3) =>
    ∑ e ∈ S.filter (fun e => bridgeCellClass e = c), w e
  have nonempty : (Finset.univ : Finset (Flat a × (Flat a → Fin 3))).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ, bridge_cell_class_count]; decide)
  obtain ⟨c, _, greatest⟩ := Finset.exists_max_image Finset.univ weight nonempty
  have eq : (∑ c, weight c) = ∑ e ∈ S, w e := Finset.sum_fiberwise S bridgeCellClass w
  refine ⟨c, ?_⟩
  change (∑ e ∈ S, w e) ≤ 81 * weight c
  rw [← eq]
  calc
    _ ≤ ∑ _ : Flat a × (Flat a → Fin 3), weight c :=
      Finset.sum_le_sum fun d hd => greatest d hd
    _ = _ := by simp [nsmul_eq_mul]

/-- The finite pass bound permits a choice of pairing at each cell.
Matching signals and frontiers can be checked link by link in the class. -/
theorem bridge_class_laws_match {a : Axis} {n : Side} (hn : 2 ≤ n.val)
    (β : ℝ) (s t : Tile a n → ℍ[ℝ]) (c : Flat a × (Flat a → Fin 3))
    (Y Y' : Leaf SUtwo a n)
    (frontier : ∀ e, bridgeCellClass e = c →
      ∀ d ∈ middleFrontier ({e} : Finset (Tile a n)), Y d = Y' d)
    (signal : ∀ e, bridgeCellClass e = c → s e = t e) :
    let B := Finset.univ.filter (fun e : Tile a n => bridgeCellClass e = c)
    middleCellLaw β s B Y = middleCellLaw β t B Y' := by
  classical
  intro B
  funext V
  have hS := bridge_cell_class_law hn β s c Y V
  have hT := bridge_cell_class_law hn β t c Y' V
  dsimp only at hS hT
  rw [hS, hT]
  refine Finset.prod_congr rfl fun e he => ?_
  have hc := (Finset.mem_filter.mp he).2
  exact congrFun (middle_cell_law_eq β {e} (frontier e hc)
    (fun d hd => by simpa [Finset.mem_singleton.mp hd] using signal e hc)) V


/-- A cell may match endpoint factors in either order. This is the
local version of reciprocal threaded proposals, with the order
chosen separately at each link of the class. -/
theorem bridge_class_laws_match_reordered {a : Axis} {n : Side} (hn : 2 ≤ n.val)
    (β : ℝ) (X Z X' Z' Y Y' : Leaf SUtwo a n) (u v u' v' : Thread SUtwo a n)
    (c : Flat a × (Flat a → Fin 3))
    (frontier : ∀ e, bridgeCellClass e = c →
      ∀ d ∈ middleFrontier ({e} : Finset (Tile a n)), Y d = Y' d)
    (pairing : ∀ e, bridgeCellClass e = c →
      (repaint a X u⁻¹ e = repaint a X' (u')⁻¹ e ∧ repaint a Z v e = repaint a Z' v' e) ∨
      (repaint a X u⁻¹ e = repaint a Z' v' e ∧ repaint a Z v e = repaint a X' (u')⁻¹ e)) :
    let B := Finset.univ.filter (fun e : Tile a n => bridgeCellClass e = c)
    middleCellLaw β (endSignal X Z u v) B Y =
      middleCellLaw β (endSignal X' Z' u' v') B Y' := by
  apply bridge_class_laws_match hn β _ _ c Y Y' frontier
  intro e he
  rcases pairing e he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · simp only [endSignal, h₁, h₂]
  · simp only [endSignal, h₁, h₂, add_comm]

/-- The number of passes and the loss per matched cell can be paid
together. The weight may already depend on the parent histories. -/
theorem bridge_cell_weighted_common_mass {a : Axis} {n : Side} {β d : ℝ} (hβ : 0 ≤ β)
    (s t : Tile a n → ℍ[ℝ]) (Y Y' : Leaf SUtwo a n)
    (S : Finset (Tile a n)) (w : Tile a n → ℝ) (hw : ∀ e ∈ S, 0 ≤ w e)
    (frontier : ∀ e ∈ S, ∀ k ∈ middleFrontier ({e} : Finset (Tile a n)), Y k = Y' k)
    (budget : ∀ e ∈ S, β * ‖s e - t e‖ ≤ d) :
    ∃ c : Flat a × (Flat a → Fin 3),
      Real.exp (-2 * d) * (∑ e ∈ S, w e) ≤
        81 * ∑ e ∈ S.filter (fun e => bridgeCellClass e = c), w e *
          (∫ V, min (middleCellLaw β s {e} Y V) (middleCellLaw β t {e} Y' V) ∂trans n SUtwo a) := by
  classical
  obtain ⟨c,hc⟩ := bridge_cell_cover_weight S w
  refine ⟨c, (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le).trans ?_⟩
  rw [← mul_assoc, mul_comm (Real.exp (-2 * d)) 81, mul_assoc,
    Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine Finset.sum_le_sum fun e he => ?_
  have hs := (Finset.mem_filter.mp he).1
  rw [mul_comm (Real.exp (-2 * d))]
  exact mul_le_mul_of_nonneg_left (middle_cell_common_mass hβ s t {e} Y Y'
    (frontier e hs) (by simpa using budget e hs)) (hw e hs)


end

end Foundations.Substitutions.WilsonTick
