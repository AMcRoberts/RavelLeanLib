import Foundations.Substitutions.WilsonTick.TorusEndBudget

/-! A coordinate forest and a ranked plaquette elimination on the four-torus. -/

namespace Foundations.Substitutions.WilsonTick.Orient.TorusPlaquetteOrder

open Finset MeasureTheory YM YM.Lattice YM.Wilson YM.Next.Foundations

noncomputable section

variable {n : Side}

def axes (x : Site n) : Finset Axis := univ.filter fun i => 0 < (x i).val

def firstAxis (x : Site n) : Axis := if h : (axes x).Nonempty then (axes x).min' h else 0

lemma firstAxis_pos {x : Site n} (h : (axes x).Nonempty) : 0 < (x (firstAxis x)).val := by
  rw [firstAxis, dif_pos h]
  exact (Finset.mem_filter.mp (min'_mem (axes x) h)).2

lemma firstAxis_le {x : Site n} {i : Axis} (hi : 0 < (x i).val) : firstAxis x ≤ i := by
  have hm : i ∈ axes x := Finset.mem_filter.mpr ⟨mem_univ _, hi⟩
  have h : (axes x).Nonempty := ⟨i, hm⟩
  rw [firstAxis, dif_pos h]
  exact min'_le (axes x) i hm

lemma firstAxis_zero_below (x : Site n) {j : Axis} (hj : j < firstAxis x) : (x j).val = 0 := by
  by_contra h
  exact (not_le_of_gt hj) (firstAxis_le (Nat.pos_of_ne_zero h))

lemma firstAxis_eq {x : Site n} {i : Axis} (hi : 0 < (x i).val)
    (hbelow : ∀ j, j < i → (x j).val = 0) : firstAxis x = i := by
  apply le_antisymm (firstAxis_le hi)
  by_contra! hn
  have hx : (axes x).Nonempty := ⟨i, Finset.mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  exact (firstAxis_pos hx).ne' (hbelow _ hn)

def depth (x : Site n) : ℕ := ∑ i, (x i).val

lemma axes_of_depth_ne_zero {x : Site n} (h : depth x ≠ 0) : (axes x).Nonempty := by
  by_contra h'
  apply h
  apply Finset.sum_eq_zero
  intro i _
  by_contra hv
  exact h' ⟨i, Finset.mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero hv⟩⟩

lemma val_one (hn : 2 ≤ (n : ℕ)) : (1 : Per n).val = 1 := by
  rw [ZMod.val_one_eq_one_mod]
  exact Nat.mod_eq_of_lt hn

lemma prev_other (x : Site n) {i j : Axis} (h : j ≠ i) :
    (x - (step (S := Per n) i)) j = x j := by simp [step_apply, h]

lemma next_other (x : Site n) {i j : Axis} (h : j ≠ i) :
    (x + (step (S := Per n) i)) j = x j := by simp [step_apply, h]

lemma prev_val (hn : 2 ≤ (n : ℕ)) (x : Site n) {i : Axis} (h : 0 < (x i).val) :
    ((x - (step (S := Per n) i)) i).val = (x i).val - 1 := by
  simp only [Pi.sub_apply, step_apply, if_true]
  rw [ZMod.val_sub, val_one hn]
  rw [val_one hn]
  exact h

lemma next_val (hn : 2 ≤ (n : ℕ)) (x : Site n) (i : Axis) :
    ((x + (step (S := Per n) i)) i).val = ((x i).val + 1) % n.val := by
  simp only [Pi.add_apply, step_apply, if_true]
  rw [ZMod.val_add, val_one hn]

lemma depth_prev (hn : 2 ≤ (n : ℕ)) (x : Site n) {i : Axis} (h : 0 < (x i).val) :
    depth (x - step i) < depth x := by
  unfold depth
  rw [← Finset.sum_erase_add _ _ (mem_univ i), ← Finset.sum_erase_add _ _ (mem_univ i),
    prev_val hn x h]
  have he : ∑ j ∈ (univ : Finset Axis).erase i, ((x - (step (S := Per n) i)) j).val =
      ∑ j ∈ (univ : Finset Axis).erase i, (x j).val := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [prev_other x (ne_of_mem_erase hj)]
  rw [he]
  omega

def coordinateForest (hn : 2 ≤ (n : ℕ)) : Forest n where
  depth := depth
  up x := (x - step (firstAxis x), firstAxis x)
  head _ := true
  up_end x hx := ⟨fun _ => sub_add_cancel _ _, fun h => by contradiction⟩
  parent_lt x hx := by
    simpa using depth_prev hn x (firstAxis_pos (axes_of_depth_ne_zero hx))

def wraps (e : Edge (Site n)) : Prop := n.val ≤ (e.1 e.2).val + 1

instance (e : Edge (Site n)) : Decidable (wraps e) := inferInstanceAs (Decidable (_ ≤ _))

lemma in_tree (hn : 2 ≤ (n : ℕ)) (e : Edge (Site n)) :
    e ∈ (coordinateForest hn).T ↔
      ¬wraps e ∧ ∀ j, j < e.2 → (e.1 j).val = 0 := by
  classical
  rcases e with ⟨x, i⟩
  constructor
  · intro he
    obtain ⟨y, hy, hy'⟩ := Finset.mem_image.mp he
    have hdep : depth y ≠ 0 := (Finset.mem_filter.mp hy).2
    have hl : firstAxis y = i := congrArg Prod.snd hy'
    have hs : y - step i = x := by
      have h := congrArg Prod.fst hy'
      change y - step (firstAxis y) = x at h
      rwa [hl] at h
    have hyx : y = x + step i := by rw [← hs, sub_add_cancel]
    have hypos : 0 < (y i).val := hl ▸ firstAxis_pos (axes_of_depth_ne_zero hdep)
    constructor
    · intro hw
      have horig := ZMod.val_lt (x i)
      change n.val ≤ (x i).val + 1 at hw
      have hh : (x i).val + 1 = n.val := by omega
      rw [hyx, next_val hn, hh, Nat.mod_self] at hypos
      exact (lt_irrefl 0) hypos
    · intro j hj
      have hh : j < firstAxis y := by simpa [hl] using hj
      have hz := firstAxis_zero_below y hh
      rwa [hyx, next_other x (ne_of_lt hj)] at hz
  · rintro ⟨hwrap, hbelow⟩
    let y := x + step i
    have hnowrap : (x i).val + 1 < n.val := Nat.lt_of_not_ge hwrap
    have hyv : (y i).val = (x i).val + 1 := by
      unfold y
      rw [next_val hn, Nat.mod_eq_of_lt hnowrap]
    have hya : firstAxis y = i := firstAxis_eq (by omega) fun j hj => by
      change ((x + step (S := Per n) i) j).val = 0
      rw [next_other x (ne_of_lt hj)]
      exact hbelow j hj
    have hdepth : depth y ≠ 0 := by
      have h := Finset.single_le_sum (f := fun j : Axis => (y j).val)
        (fun j hj => Nat.zero_le _) (mem_univ i)
      change (y i).val ≤ depth y at h
      omega
    apply Finset.mem_image.mpr
    refine ⟨y, Finset.mem_filter.mpr ⟨mem_univ _, hdepth⟩, ?_⟩
    change (y - step (firstAxis y), firstAxis y) = (x, i)
    rw [hya]
    dsimp [y]
    rw [add_sub_cancel_right]

/-- Coordinates available to move a link back towards its axial anchor. -/
def rankAxes (e : Edge (Site n)) : Finset Axis :=
  univ.filter fun j => if wraps e then j ≠ e.2 else j < e.2

def reducibleAxes (e : Edge (Site n)) : Finset Axis :=
  (rankAxes e).filter fun j => 0 < (e.1 j).val

def rankedLinks (n : Side) : Finset (Edge (Site n)) :=
  univ.filter fun e => (reducibleAxes e).Nonempty

def moveAxis (e : Edge (Site n)) : Axis :=
  if h : (reducibleAxes e).Nonempty then (reducibleAxes e).min' h else 0

lemma move_mem {e : Edge (Site n)} (h : (reducibleAxes e).Nonempty) :
    moveAxis e ∈ reducibleAxes e := by
  rw [moveAxis, dif_pos h]
  exact min'_mem _ _

lemma move_ne {e : Edge (Site n)} (h : (reducibleAxes e).Nonempty) : moveAxis e ≠ e.2 := by
  have hm := Finset.mem_filter.mp (Finset.mem_filter.mp (move_mem h)).1
  by_cases hw : wraps e
  · simpa [hw] using hm.2
  · exact ne_of_lt (by simpa [hw] using hm.2)

lemma ranked_not_tree (hn : 2 ≤ (n : ℕ)) {e : Edge (Site n)} (he : e ∈ rankedLinks n) :
    e ∉ (coordinateForest hn).T := by
  intro ht
  have tr := (in_tree hn e).mp ht
  obtain ⟨j,hj⟩ := (Finset.mem_filter.mp he).2
  have jlt : j < e.2 := by
    have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    simpa [tr.1] using h
  exact (Finset.mem_filter.mp hj).2.ne' (tr.2 j jlt)

def level (e : Edge (Site n)) : ℕ :=
  (if wraps e then 4 * n.val else 0) + ∑ j ∈ rankAxes e, (e.1 j).val

lemma nonwrap_level_lt {e : Edge (Site n)} (h : ¬wraps e) : level e < 4 * n.val := by
  unfold level
  rw [if_neg h, zero_add]
  have hsum : ∑ j ∈ rankAxes e, (e.1 j).val ≤ ∑ j : Axis, (e.1 j).val :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hb : ∑ j : Axis, (e.1 j).val < ∑ _j : Axis, n.val :=
    Finset.sum_lt_sum_of_nonempty (by simp) (fun _ _ => ZMod.val_lt _)
  exact hsum.trans_lt (by simpa using hb)

lemma rank_move (hn : 2 ≤ (n : ℕ)) {e : Edge (Site n)}
    (he : (reducibleAxes e).Nonempty) : level (e.1 - step (moveAxis e), e.2) < level e := by
  let j := moveAxis e
  let e' : Edge (Site n) := (e.1 - step j, e.2)
  have hmem : j ∈ rankAxes e := (Finset.mem_filter.mp (move_mem he)).1
  have hp : 0 < (e.1 j).val := (Finset.mem_filter.mp (move_mem he)).2
  have hnq : j ≠ e.2 := move_ne he
  have hewrap : wraps e' ↔ wraps e := by
    unfold wraps
    change n.val ≤ ((e.1 - step (S := Per n) j) e.2).val + 1 ↔ _
    rw [prev_other _ hnq.symm]
  have haxes : rankAxes e' = rankAxes e := by
    ext i
    simp [rankAxes, hewrap, e']
  change level e' < level e
  unfold level
  simp only [hewrap, haxes]
  have hprev : (e'.1 j).val = (e.1 j).val - 1 := prev_val hn _ hp
  have hs : ∑ i ∈ (rankAxes e).erase j, (e'.1 i).val =
      ∑ i ∈ (rankAxes e).erase j, (e.1 i).val := by
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg ZMod.val (prev_other _ (ne_of_mem_erase hi))
  rw [← Finset.sum_erase_add _ _ hmem, ← Finset.sum_erase_add _ _ hmem, hs, hprev]
  omega

lemma side_moves (hn : 2 ≤ (n : ℕ)) {e : Edge (Site n)} (he : (reducibleAxes e).Nonempty) :
    let j := moveAxis e
    let x := e.1 - step j
    ((x,j) ∈ (coordinateForest hn).T ∨ level (x,j) < level e) ∧
    ((x + step e.2,j) ∈ (coordinateForest hn).T ∨ level (x + step e.2,j) < level e) := by
  let j := moveAxis e
  let x : Site n := e.1 - step j
  let y : Site n := x + step e.2
  change ((x,j) ∈ _ ∨ _) ∧ ((y,j) ∈ _ ∨ _)
  have hpos : 0 < (e.1 j).val := (Finset.mem_filter.mp (move_mem he)).2
  have hval : (x j).val = (e.1 j).val - 1 := prev_val hn _ hpos
  have hval' : y j = x j := next_other x (move_ne he)
  have hnwrap : ¬wraps (x,j) := by
    have hlt := ZMod.val_lt (e.1 j)
    change ¬ n.val ≤ (x j).val + 1
    omega
  have hnwrap' : ¬wraps (y,j) := by
    simpa only [wraps, Prod.fst, Prod.snd, hval'] using hnwrap
  by_cases hw : wraps e
  · have hlev : 4 * n.val ≤ level e := by simp [level, hw]
    exact ⟨Or.inr ((nonwrap_level_lt hnwrap).trans_le hlev),
      Or.inr ((nonwrap_level_lt hnwrap').trans_le hlev)⟩
  · have hjlt : j < e.2 := by
      have h := (Finset.mem_filter.mp (Finset.mem_filter.mp (move_mem he)).1).2
      simpa [hw] using h
    have hz (k : Axis) (hk : k < j) : (e.1 k).val = 0 := by
      by_contra hc
      have km : k ∈ rankAxes e := by simp [rankAxes, hw, hk.trans hjlt]
      have hm : k ∈ reducibleAxes e := Finset.mem_filter.mpr ⟨km, Nat.pos_of_ne_zero hc⟩
      have hle : j ≤ k := by
        dsimp [j]
        rw [moveAxis, dif_pos he]
        exact Finset.min'_le _ _ hm
      exact (not_le_of_gt hk) hle
    have hx (k : Axis) (hk : k < j) : (x k).val = 0 := by
      change ((e.1 - step (S := Per n) j) k).val = 0
      rw [prev_other _ (ne_of_lt hk)]
      exact hz k hk
    have hy (k : Axis) (hk : k < j) : (y k).val = 0 := by
      change ((x + step (S := Per n) e.2) k).val = 0
      rw [next_other _ (ne_of_lt (hk.trans hjlt))]
      exact hx k hk
    exact ⟨Or.inl ((in_tree hn (x,j)).mpr ⟨hnwrap,hx⟩),
      Or.inl ((in_tree hn (y,j)).mpr ⟨hnwrap',hy⟩)⟩

def privateFace (e : Edge (Site n)) : Face (Per n) :=
  (e.1 - step (moveAxis e),
    if h : moveAxis e < e.2 then ⟨(moveAxis e, e.2), h⟩
    else if h : e.2 < moveAxis e then ⟨(e.2, moveAxis e), h⟩
    else ⟨(0, 1), by decide⟩)

def privatePosition (e : Edge (Site n)) : Fin 4 := if moveAxis e < e.2 then 1 else 2

theorem privateFace_contains {e : Edge (Site n)} (h : (reducibleAxes e).Nonempty) :
    flink (privateFace e) (privatePosition e) = e := by
  obtain hlt | hgt := lt_or_gt_of_ne (move_ne h)
  · rw [privatePosition, if_pos hlt, (flink_vals (privateFace e)).2.1]
    simp [privateFace, hlt]
  · rw [privatePosition, if_neg (not_lt_of_gt hgt), (flink_vals (privateFace e)).2.2.1]
    simp [privateFace, not_lt_of_gt hgt, hgt]

theorem privateFace_ranked (hn : 2 ≤ (n : ℕ)) {e : Edge (Site n)} (h : (reducibleAxes e).Nonempty)
    (k : Fin 4) (hk : k ≠ privatePosition e) :
    flink (privateFace e) k ∈ (coordinateForest hn).T ∨ level (flink (privateFace e) k) < level e := by
  obtain ⟨s₀,s₁⟩ := side_moves hn h
  have hp := rank_move hn h
  obtain ⟨f₀,f₁,f₂,f₃⟩ := flink_vals (privateFace e)
  obtain hlt | hgt := lt_or_gt_of_ne (move_ne h)
  · rw [privatePosition, if_pos hlt] at hk
    have h₀ : flink (privateFace e) 0 = (e.1 - step (moveAxis e), moveAxis e) := by
      simpa [privateFace, hlt] using f₀
    have h₂ : flink (privateFace e) 2 = (e.1 - step (moveAxis e) + step e.2, moveAxis e) := by
      simpa [privateFace, hlt] using f₂
    have h₃ : flink (privateFace e) 3 = (e.1 - step (moveAxis e), e.2) := by
      simpa [privateFace, hlt] using f₃
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk' with rfl | rfl | rfl | rfl
    · rw [h₀]; exact s₀
    · contradiction
    · rw [h₂]; exact s₁
    · rw [h₃]; exact Or.inr hp
  · have hnlt := not_lt_of_gt hgt
    rw [privatePosition, if_neg hnlt] at hk
    have h₀ : flink (privateFace e) 0 = (e.1 - step (moveAxis e), e.2) := by
      simpa [privateFace, hnlt, hgt] using f₀
    have h₁ : flink (privateFace e) 1 = (e.1 - step (moveAxis e) + step e.2, moveAxis e) := by
      simpa [privateFace, hnlt, hgt] using f₁
    have h₃ : flink (privateFace e) 3 = (e.1 - step (moveAxis e), moveAxis e) := by
      simpa [privateFace, hnlt, hgt] using f₃
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk' with rfl | rfl | rfl | rfl
    · rw [h₀]; exact Or.inr hp
    · rw [h₁]; exact s₁
    · contradiction
    · rw [h₃]; exact s₀

/-- One winding edge per coordinate direction. -/
def windingEdge (n : Side) (i : Axis) : Edge (Site n) :=
  (Pi.single i ((n.val - 1 : ℕ) : Per n), i)

def windingEdges (n : Side) : Finset (Edge (Site n)) := univ.image (windingEdge n)

def chordLinks (hn : 2 ≤ (n : ℕ)) : Finset (Edge (Site n)) :=
  univ \ (coordinateForest hn).T

lemma remaining_subset_windings (hn : 2 ≤ (n : ℕ)) :
    chordLinks hn \ rankedLinks n ⊆ windingEdges n := by
  rintro ⟨x,i⟩ he
  obtain ⟨hch,hno⟩ := Finset.mem_sdiff.mp he
  have hr : ¬ (reducibleAxes (x,i)).Nonempty := by
    intro hr
    exact hno (Finset.mem_filter.mpr ⟨mem_univ _, hr⟩)
  have hz (j : Axis) (hj : j ∈ rankAxes (x,i)) : (x j).val = 0 := by
    by_contra hm
    exact hr ⟨j, Finset.mem_filter.mpr ⟨hj, Nat.pos_of_ne_zero hm⟩⟩
  have hwr : wraps (x,i) := by
    by_contra hw
    apply (Finset.mem_sdiff.mp hch).2
    apply (in_tree hn (x,i)).mpr
    refine ⟨hw, fun j hj => hz j ?_⟩
    exact Finset.mem_filter.mpr ⟨mem_univ _, by simpa [hw] using hj⟩
  have hx : (x i).val = n.val - 1 := by
    have hu := ZMod.val_lt (x i)
    change n.val ≤ (x i).val + 1 at hwr
    omega
  apply Finset.mem_image.mpr
  refine ⟨i, mem_univ _, ?_⟩
  unfold windingEdge
  congr 1
  funext j
  apply ZMod.val_injective
  by_cases hj : j = i
  · subst j
    simp only [Pi.single_eq_same, hx]
    exact ZMod.val_natCast_of_lt (by omega)
  · simp only [Pi.single_eq_of_ne hj, ZMod.val_zero]
    exact (hz j (Finset.mem_filter.mpr ⟨mem_univ _, by simpa [hwr] using hj⟩)).symm

theorem remaining_eq_windings (hn : 2 ≤ (n : ℕ)) :
    chordLinks hn \ rankedLinks n = windingEdges n := by
  apply Finset.Subset.antisymm (remaining_subset_windings hn)
  intro e he
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  have hwr : wraps (windingEdge n i) := by
    unfold wraps windingEdge
    simp only [Pi.single_eq_same]
    rw [ZMod.val_natCast_of_lt (by omega : n.val - 1 < n.val)]
    omega
  have hnt : windingEdge n i ∉ (coordinateForest hn).T := fun h =>
    ((in_tree hn _).mp h).1 hwr
  have hnr : windingEdge n i ∉ rankedLinks n := by
    intro hr
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hr).2
    have hjne : j ≠ i := by
      have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
      rw [if_pos hwr] at h
      exact h
    have hjpos := (Finset.mem_filter.mp hj).2
    simp [windingEdge, Pi.single_eq_of_ne hjne] at hjpos
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_univ _, hnt⟩, hnr⟩

theorem end_card (hn : 2 ≤ (n : ℕ)) : (chordLinks hn \ rankedLinks n).card = 4 := by
  rw [remaining_eq_windings hn, windingEdges]
  rw [Finset.card_image_of_injective _ (fun i j h => congrArg Prod.snd h)]
  simp

private lemma face_word {G : Gauge} (U : Config G n) (p : Face (Per n)) :
    faceValue U p = U (flink p 0) * U (flink p 1) * (U (flink p 2))⁻¹ * (U (flink p 3))⁻¹ := by
  obtain ⟨f₀,f₁,f₂,f₃⟩ := flink_vals p
  rw [faceValue, Slice.square_val, f₀, f₁, f₂, f₃]

private lemma private_link_from_face {G : Gauge} (U V : Config G n) (e : Edge (Site n))
    (h : (reducibleAxes e).Nonempty)
    (hface : faceValue U (privateFace e) = faceValue V (privateFace e))
    (others : ∀ k, k ≠ privatePosition e → U (flink (privateFace e) k) = V (flink (privateFace e) k)) :
    U e = V e := by
  rw [← privateFace_contains h]
  rw [face_word, face_word] at hface
  by_cases hs : moveAxis e < e.2
  · have hp : privatePosition e = 1 := if_pos hs
    rw [hp] at others ⊢
    rw [others 0 (by decide), others 2 (by decide), others 3 (by decide)] at hface
    exact mul_left_cancel (mul_right_cancel (mul_right_cancel hface))
  · have hp : privatePosition e = 2 := if_neg hs
    rw [hp] at others ⊢
    rw [others 0 (by decide), others 1 (by decide), others 3 (by decide)] at hface
    exact inv_injective (mul_left_cancel (mul_right_cancel hface))

/-- In a common forest chart, the private plaquette values and the four
winding coordinates determine the full link configuration. -/
theorem ranked_coordinates_determine {G : Gauge} (hn : 2 ≤ (n : ℕ)) (U V : Config G n)
    (hT : ∀ e ∈ (coordinateForest hn).T, U e = V e)
    (hwind : ∀ e ∈ windingEdges n, U e = V e)
    (hface : ∀ e ∈ rankedLinks n, faceValue U (privateFace e) = faceValue V (privateFace e)) :
    U = V := by
  funext e
  induction hd : level e using Nat.strong_induction_on generalizing e with
  | _ k ih =>
      by_cases ht : e ∈ (coordinateForest hn).T
      · exact hT e ht
      by_cases he : e ∈ rankedLinks n
      · have ha := (Finset.mem_filter.mp he).2
        apply private_link_from_face U V e ha (hface e he)
        intro j hj
        rcases privateFace_ranked hn ha j hj with ht' | hl
        · exact hT _ ht'
        · rw [hd] at hl
          exact ih _ hl _ rfl
      · exact hwind _ (remaining_subset_windings hn
          (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_univ _, ht⟩, he⟩))

/-- The reconstruction on nonwrapping links uses only local ranked
plaquettes. The winding coordinates never enter this induction. -/
theorem nonwrapping_coordinates_determine {G : Gauge} (hn : 2 ≤ (n : ℕ)) (U V : Config G n)
    (hT : ∀ e ∈ (coordinateForest hn).T, U e = V e)
    (hface : ∀ e ∈ rankedLinks n, ¬wraps e →
      faceValue U (privateFace e) = faceValue V (privateFace e)) :
    ∀ e, ¬wraps e → U e = V e := by
  intro e
  induction hd : level e using Nat.strong_induction_on generalizing e with
  | _ k ih =>
      intro hw
      by_cases ht : e ∈ (coordinateForest hn).T
      · exact hT e ht
      have her : e ∈ rankedLinks n := by
        by_contra! hnR
        have hend := remaining_subset_windings hn
          (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_univ _, ht⟩, hnR⟩)
        have hEq := remaining_eq_windings hn
        have hw' : e ∈ chordLinks hn \ rankedLinks n := hEq ▸ hend
        have hnon : ¬ (reducibleAxes e).Nonempty := fun h => hnR (Finset.mem_filter.mpr ⟨mem_univ _, h⟩)
        apply ht
        apply (in_tree hn e).mpr
        refine ⟨hw, fun j hj => ?_⟩
        by_contra hc
        exact hnon ⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨mem_univ _, by simpa [hw] using hj⟩, Nat.pos_of_ne_zero hc⟩⟩
      have ha := (Finset.mem_filter.mp her).2
      apply private_link_from_face U V e ha (hface e her hw)
      intro j hj
      rcases privateFace_ranked hn ha j hj with htree | hlt
      · exact hT _ htree
      · have hnwrap : ¬wraps (flink (privateFace e) j) := by
          intro hwrap
          have hlev : 4 * n.val ≤ level (flink (privateFace e) j) := by simp [level, hwrap]
          exact (not_lt_of_ge hlev) (hlt.trans (nonwrap_level_lt hw))
        rw [hd] at hlt
        exact ih _ hlt _ rfl hnwrap

/-- Changing a ranked link cannot change an earlier private plaquette. -/
theorem earlier_private_unchanged (hn : 2 ≤ (n : ℕ)) (U : Config SUtwo n)
    {e d : Edge (Site n)} (he : e ∈ rankedLinks n) (hd : d ∈ rankedLinks n)
    (before : level d < level e) (q : SUtwo.El) :
    faceValue (Function.update U e q) (privateFace d) = faceValue U (privateFace d) := by
  rw [face_update_out]
  intro k hk
  have hra := (Finset.mem_filter.mp hd).2
  by_cases hkey : k = privatePosition d
  · rw [hkey, privateFace_contains hra] at hk
    exact (ne_of_lt before) (congrArg level hk)
  · rcases privateFace_ranked hn hra k hkey with hT | hl
    · exact (ranked_not_tree hn he) (hk ▸ hT)
    · exact (not_lt_of_ge before.le) (hk ▸ hl)

/-- A pair with equal end coordinates cannot hide its first disagreement.
The private plaquette exposes it, and the one-link match preserves the
entire preceding plaquette record. -/
theorem forced_first_match (hn : 2 ≤ (n : ℕ)) (U V : Config SUtwo n)
    (hT : ∀ e ∈ (coordinateForest hn).T, U e = V e)
    (hwind : ∀ e ∈ windingEdges n, U e = V e) (neq : U ≠ V) :
    ∃ e ∈ rankedLinks n,
      U e ≠ V e ∧
      faceValue U (privateFace e) ≠ faceValue V (privateFace e) ∧
      faceValue U (privateFace e) = faceValue (Function.update V e (U e)) (privateFace e) ∧
      ∀ d ∈ rankedLinks n, level d < level e →
        faceValue U (privateFace d) = faceValue V (privateFace d) ∧
        faceValue V (privateFace d) = faceValue (Function.update V e (U e)) (privateFace d) := by
  classical
  let S := (rankedLinks n).filter fun e => U e ≠ V e
  have hs : S.Nonempty := by
    by_contra h
    apply neq
    funext e
    by_cases et : e ∈ (coordinateForest hn).T
    · exact hT e et
    by_cases en : e ∈ rankedLinks n
    · by_contra! ne
      exact h ⟨e, Finset.mem_filter.mpr ⟨en, ne⟩⟩
    · exact hwind e (remaining_subset_windings hn
        (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_univ _, et⟩, en⟩))
  obtain ⟨e,he,hmin⟩ := S.exists_min_image level hs
  obtain ⟨her,heUV⟩ := Finset.mem_filter.mp he
  have lower (d : Edge (Site n)) (hd : level d < level e) : U d = V d := by
    by_cases dt : d ∈ (coordinateForest hn).T
    · exact hT d dt
    by_cases dr : d ∈ rankedLinks n
    · by_contra! ne
      exact (not_le_of_gt hd) (hmin d (Finset.mem_filter.mpr ⟨dr, ne⟩))
    · exact hwind d (remaining_subset_windings hn
        (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_univ _, dt⟩, dr⟩))
  have ha := (Finset.mem_filter.mp her).2
  have others (j : Fin 4) (hj : j ≠ privatePosition e) :
      U (flink (privateFace e) j) = V (flink (privateFace e) j) :=
    (privateFace_ranked hn ha j hj).elim (hT _) (lower _)
  refine ⟨e,her,heUV,fun h => heUV (private_link_from_face U V e ha h others),?_,?_⟩
  · have eall (k : Fin 4) :
        U (flink (privateFace e) k) = Function.update V e (U e) (flink (privateFace e) k) := by
      by_cases hk : k = privatePosition e
      · rw [hk, privateFace_contains ha, Function.update_self]
      · have hne : flink (privateFace e) k ≠ e := fun hh =>
          hk (flink_inj hn (privateFace e) (hh.trans (privateFace_contains ha).symm))
        rw [Function.update_of_ne hne, others k hk]
    rw [face_word, face_word, eall 0, eall 1, eall 2, eall 3]
  · intro d hd hbefore
    refine ⟨?_,(earlier_private_unchanged hn V her hd hbefore (U e)).symm⟩
    have hda := (Finset.mem_filter.mp hd).2
    have prior (j : Fin 4) : U (flink (privateFace d) j) = V (flink (privateFace d) j) := by
      by_cases hj : j = privatePosition d
      · rw [hj, privateFace_contains hda]
        exact lower d hbefore
      · exact (privateFace_ranked hn hda j hj).elim (hT _) (fun h => lower _ (h.trans hbefore))
    rw [face_word, face_word, prior 0, prior 1, prior 2, prior 3]

/-- In its private plaquette, resampling the ranked link gives an exact Haar
plaquette value, independently of the three other link values. -/
theorem coordinate_haar (hn : 2 ≤ (n : ℕ)) (U : Config SUtwo n) (e : Edge (Site n))
    (he : e ∈ rankedLinks n) {f : SUtwo.El → ℝ} (hf : Continuous f) :
    (∫ u, f (faceValue (Function.update U e u) (privateFace e)) ∂SUtwo.probHaar) =
      ∫ u, f u ∂SUtwo.probHaar := by
  classical
  let p := privateFace e
  let k := privatePosition e
  have hk : flink p k = e := privateFace_contains (Finset.mem_filter.mp he).2
  have hfix (u : SUtwo.El) (j : Fin 4) (hj : j ≠ k) :
      Function.update U e u (flink p j) = U (flink p j) := by
    apply Function.update_of_ne
    intro h
    exact hj (flink_inj hn p (h.trans hk.symm))
  have hh (u : SUtwo.El) : Function.update U e u (flink p k) = u := by rw [hk, Function.update_self]
  by_cases hs : moveAxis e < e.2
  · have hpos : k = 1 := if_pos hs
    have hvalue (u : SUtwo.El) :
        faceValue (Function.update U e u) p =
          U (flink p 0) * u * ((U (flink p 2))⁻¹ * (U (flink p 3))⁻¹) := by
      rw [hpos] at hfix hh
      rw [face_word, hfix u 0 (by decide), hfix u 2 (by decide), hfix u 3 (by decide),
        hh, mul_assoc (U (flink p 0) * u)]
    change (∫ u, f (faceValue (Function.update U e u) p) ∂SUtwo.probHaar) = _
    simp_rw [hvalue]
    have mp := SUtwo.preserve_two_sided (U (flink p 0)) ((U (flink p 2))⁻¹ * (U (flink p 3))⁻¹)
    rw [← integral_map mp.measurable.aemeasurable hf.aestronglyMeasurable, mp.map_eq]
  · have hpos : k = 2 := if_neg hs
    have hvalue (u : SUtwo.El) :
        faceValue (Function.update U e u) p =
          (U (flink p 0) * U (flink p 1)) * u⁻¹ * (U (flink p 3))⁻¹ := by
      rw [hpos] at hfix hh
      rw [face_word, hfix u 0 (by decide), hfix u 1 (by decide), hfix u 3 (by decide), hh]
    change (∫ u, f (faceValue (Function.update U e u) p) ∂SUtwo.probHaar) = _
    simp_rw [hvalue]
    have mp := (SUtwo.preserve_two_sided (U (flink p 0) * U (flink p 1))
      (U (flink p 3))⁻¹).comp SUtwo.preserve_inv
    have h := integral_map (μ := SUtwo.probHaar) mp.measurable.aemeasurable hf.aestronglyMeasurable
    rw [mp.map_eq] at h
    exact h.symm

def replaceCoordinate (hn : 2 ≤ (n : ℕ)) (e : Edge (Site n)) (U : Config SUtwo n) :
    Config SUtwo n :=
  Function.update U e (faceValue (fixT (coordinateForest hn).T U) (privateFace e))

/-- An elementary ranked coordinate change preserves the whole reference integral,
including arbitrary tests of all the other coordinates. -/
theorem replaceCoordinate_integral (hn : 2 ≤ (n : ℕ)) (e : Edge (Site n))
    (he : e ∈ rankedLinks n) {F : Config SUtwo n → ℝ} (hF : Continuous F)
    {C : ℝ} (bound : ∀ U, |F U| ≤ C) :
    ∫ U, F (replaceCoordinate hn e U) ∂prior SUtwo n = ∫ U, F U ∂prior SUtwo n := by
  classical
  let T := (coordinateForest hn).T
  let p := privateFace e
  have hlink (j : Fin 4) : Continuous (fun U : Config SUtwo n => fixT T U (flink p j)) :=
    (continuous_apply (flink p j)).comp (fixT_cont T)
  have hface : Continuous (fun U : Config SUtwo n => faceValue (fixT T U) p) :=
    ((((hlink 0).mul (hlink 1)).mul (hlink 2).inv).mul (hlink 3).inv).congr
      (fun U => (face_word (fixT T U) p).symm)
  have hm : Measurable (replaceCoordinate hn e) :=
    (continuous_id.update e hface).measurable
  have heT := ranked_not_tree hn he
  rw [prior_update e (F := fun U => F (replaceCoordinate hn e U))
      (hF.measurable.comp hm) (fun U => bound (replaceCoordinate hn e U)),
    prior_update e (F := F) hF.measurable bound]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun U => ?_
  have hpoint (u : SUtwo.El) :
      replaceCoordinate hn e (Function.update U e u) = Function.update U e
        (faceValue (Function.update (fixT (coordinateForest hn).T U) e u) (privateFace e)) := by
    unfold replaceCoordinate
    rw [fixT_update _ _ _ heT, Function.update_idem]
  simp_rw [hpoint]
  exact coordinate_haar hn (fixT T U) e he (f := fun u => F (Function.update U e u))
    (hF.comp (continuous_const.update e continuous_id))

def residualFaces (n : Side) : Finset (Face (Per n)) :=
  univ \ (rankedLinks n).image privateFace

/-- In the ranked coordinates, the Wilson action splits into unary plaquette
terms and the interactions left after those terms are extracted. -/
theorem energy_ranked_split (hn : 2 ≤ (n : ℕ)) (U : Config SUtwo n) :
    energy U = (∑ e ∈ rankedLinks n, SUtwo.price (faceValue U (privateFace e))) +
      ∑ p ∈ residualFaces n, SUtwo.price (faceValue U p) := by
  classical
  have hinj := priv_inj (coordinateForest hn).T (rankedLinks n) privateFace privatePosition level
    (fun _ he => ranked_not_tree hn he)
    (fun _ he => privateFace_contains (Finset.mem_filter.mp he).2)
    (fun _ he => privateFace_ranked hn (Finset.mem_filter.mp he).2)
  let P := (rankedLinks n).image privateFace
  have h := Finset.sum_sdiff (Finset.subset_univ P)
    (f := fun p => SUtwo.price (faceValue U p))
  unfold energy residualFaces
  rw [← h, add_comm]
  congr 1
  exact Finset.sum_image hinj

/-- The physical torus has a ranked plaquette certificate with at most four end
coordinates. The construction works at every side length at least two. -/
theorem ranked_energy_torus (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 1 ≤ β) :
    ∫ U : Config SUtwo n, energy U ∂wmeas β ≤
      2 / β * ((rankedLinks n).card * Real.log 128 +
        16 * (Fintype.card (Face (Per n)) : ℝ) +
        4 * Real.log (8 * Real.pi * β * Real.sqrt β)) := by
  open MeasureTheory in
  have h := energy_mean_ranked_with_ends hn hβ (coordinateForest hn) (chordLinks hn)
    (rankedLinks n) (fun e => by simp [chordLinks])
    (fun e he => Finset.mem_sdiff.mpr ⟨mem_univ _, ranked_not_tree hn he⟩)
    privateFace privatePosition level
    (fun e he => privateFace_contains (Finset.mem_filter.mp he).2)
    (fun e he => privateFace_ranked hn (Finset.mem_filter.mp he).2)
  simpa only [end_card hn, Nat.cast_ofNat] using h

end

end Foundations.Substitutions.WilsonTick.Orient.TorusPlaquetteOrder
