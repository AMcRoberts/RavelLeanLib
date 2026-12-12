import Foundations.Substitutions.WilsonTick.BridgeCellCover

/-! Constructing a paired return of a Wilson bridge by exchanging its
endpoint records on a set of cells. Both endpoints are read in the
middle frame before they are exchanged. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open scoped Quaternion BigOperators

noncomputable section

variable {n : Side} {a : Axis}

/-- Exchange a set of spatial links between the outer leaves in their
common middle frame, then restore the original endpoint frames. -/
def exchangeBridgeEnds (B : Finset (Tile a n)) (X Z : Leaf SUtwo a n)
    (u v : Thread SUtwo a n) : Leaf SUtwo a n × Leaf SUtwo a n :=
  let L := repaint a X u⁻¹
  let R := repaint a Z v
  (repaint a (joinAt B R L) u, repaint a (joinAt B L R) v⁻¹)

private theorem repaint_undo (Y : Leaf SUtwo a n) (g : Thread SUtwo a n) :
    repaint a (repaint a Y g) g⁻¹ = Y := by
  funext e
  simp only [repaint, Pi.inv_apply]
  group

private theorem repaint_undo_inv (Y : Leaf SUtwo a n) (g : Thread SUtwo a n) :
    repaint a (repaint a Y g⁻¹) g = Y := by
  simp

theorem exchange_bridge_ends_involutive (B : Finset (Tile a n)) (X Z : Leaf SUtwo a n)
    (u v : Thread SUtwo a n) :
    let E := exchangeBridgeEnds B X Z u v
    exchangeBridgeEnds B E.1 E.2 u v = (X,Z) := by
  have swap_twice (L R : Leaf SUtwo a n) : joinAt B (joinAt B L R) (joinAt B R L) = L := by
    funext e
    by_cases h : e ∈ B <;> simp [joinAt, h]
  simp only [exchangeBridgeEnds, repaint_undo, repaint_undo_inv, swap_twice]

/-- The comparison is a valid change of variables in the endpoint
integrals. In middle-frame coordinates it swaps Haar factors. -/
theorem exchange_bridge_ends_preserving (B : Finset (Tile a n)) (u v : Thread SUtwo a n) :
    let μ := (trans n SUtwo a).prod (trans n SUtwo a)
    MeasurePreserving (fun p => exchangeBridgeEnds B p.1 p.2 u v) μ μ := by
  classical
  intro μ
  let pre := Prod.map (fun X => repaint a X u⁻¹) (fun Z => repaint a Z v)
  let post := Prod.map (fun X => repaint a X u) (fun Z => repaint a Z v⁻¹)
  let D := (Finset.univ : Finset (Tile a n)) \ B
  have hpre : MeasurePreserving pre μ μ :=
    (leafGauge_preserving (a := a) u⁻¹).prod (leafGauge_preserving (a := a) v)
  have hpost : MeasurePreserving post μ μ :=
    (leafGauge_preserving (a := a) u).prod (leafGauge_preserving (a := a) v⁻¹)
  have heq : (fun p => exchangeBridgeEnds B p.1 p.2 u v) = post ∘ Replica.exch D ∘ pre := by
    funext p
    apply Prod.ext
    · apply congrArg (fun Y => repaint a Y u)
      funext e
      by_cases he : e ∈ B <;> simp [pre, D, joinAt, he]
    · apply congrArg (fun Y => repaint a Y v⁻¹)
      funext e
      by_cases he : e ∈ B <;> simp [pre, D, joinAt, he]
  rw [heq]
  exact hpost.comp ((Replica.exch_preserving SUtwo.probHaar D).comp hpre)

/-- The operation constructs a second history with precisely the same
middle signal. This holds linkwise for an arbitrary selection of cells. -/
theorem exchange_bridge_ends_signal (B : Finset (Tile a n)) (X Z : Leaf SUtwo a n)
    (u v : Thread SUtwo a n) :
    let E := exchangeBridgeEnds B X Z u v
    endSignal E.1 E.2 u v = endSignal X Z u v := by
  funext e
  simp only [exchangeBridgeEnds, endSignal, repaint_undo, repaint_undo_inv]
  by_cases h : e ∈ B <;> simp [joinAt, h, add_comm]

/-- A paired return constructed by the exchange has the exact same
two-slab conditional middle law. -/
theorem exchange_bridge_ends_middle (β : ℝ) (B : Finset (Tile a n)) (X Z : Leaf SUtwo a n)
    (u v : Thread SUtwo a n) :
    let E := exchangeBridgeEnds B X Z u v
    threadedMiddle β E.1 E.2 u v = threadedMiddle β X Z u v :=
  same_end_signal_match β _ _ X Z u v u v (exchange_bridge_ends_signal B X Z u v)

private def endFacePrice (X Z : Leaf SUtwo a n) (f : SmallFace a n) : ℝ :=
  SUtwo.price (smallLoop a X f) + SUtwo.price (smallLoop a Z f)

/-- A face is charged when it sees links on both sides of the cut. -/
def bridgeCollarFaces (B : Finset (Tile a n)) : Finset (SmallFace a n) := by
  classical
  exact Finset.univ.filter (fun f => touches a B f ∧ touches a (Finset.univ \ B) f)

/-- The only spatial action that can change when the transported ends
are exchanged is on faces that cross the cell frontier. -/
theorem exchange_bridge_ends_collar (B : Finset (Tile a n)) (X Z : Leaf SUtwo a n)
    (u v : Thread SUtwo a n) :
    let E := exchangeBridgeEnds B X Z u v
    let L := repaint a X u⁻¹
    let R := repaint a Z v
    potential a E.1 + potential a E.2 - (potential a X + potential a Z) =
      ∑ f ∈ bridgeCollarFaces B,
        (endFacePrice (joinAt B R L) (joinAt B L R) f - endFacePrice L R f) := by
  classical
  intro E L R
  have hL : potential a L = potential a X := cost_same a X u⁻¹
  have hR : potential a R = potential a Z := cost_same a Z v
  have hE₁ : potential a E.1 = potential a (joinAt B R L) := cost_same a _ _
  have hE₂ : potential a E.2 = potential a (joinAt B L R) := cost_same a _ _
  rw [hE₁, hE₂, ← hL, ← hR]
  unfold potential endFacePrice bridgeCollarFaces
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro f _ hf
  have notBoth : ¬ (touches a B f ∧ touches a (Finset.univ \ B) f) :=
    fun h => hf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  by_cases hB : touches a B f
  · have hD : ¬ touches a (Finset.univ \ B) f := fun h => notBoth ⟨hB,h⟩
    have left : smallLoop a (joinAt B R L) f = smallLoop a R f :=
      smallLoop_agree (fun e he => by
        have hb : e ∈ B := by simpa using he
        simp [joinAt, hb]) f hD
    have right : smallLoop a (joinAt B L R) f = smallLoop a L f :=
      smallLoop_agree (fun e he => by
        have hb : e ∈ B := by simpa using he
        simp [joinAt, hb]) f hD
    rw [left, right]
    ring
  · have left : smallLoop a (joinAt B R L) f = smallLoop a L f :=
      smallLoop_agree (fun e he => by simp [joinAt, he]) f hB
    have right : smallLoop a (joinAt B L R) f = smallLoop a R f :=
      smallLoop_agree (fun e he => by simp [joinAt, he]) f hB
    rw [left, right, sub_self]

private theorem small_loop_agree_on_reads {A D : Leaf SUtwo a n} (f : SmallFace a n)
    (eq : ∀ e, touches a ({e} : Finset (Tile a n)) f → A e = D e) :
    smallLoop a A f = smallLoop a D f := by
  have e₁ := eq (f.1, f.2.val.1) (by simp [touches])
  have e₂ := eq (forward a f.1 f.2.val.1, f.2.val.2) (by simp [touches])
  have e₃ := eq (forward a f.1 f.2.val.2, f.2.val.1) (by simp [touches])
  have e₄ := eq (f.1, f.2.val.2) (by simp [touches])
  simp only [smallLoop, e₁, e₂, e₃, e₄]

/-- Linkwise agreement on either side of each frontier face closes the
return exactly. The choice of the agreeing side can vary by face. -/
theorem exchange_bridge_ends_closed (B : Finset (Tile a n)) (X Z : Leaf SUtwo a n)
    (u v : Thread SUtwo a n)
    (agree : ∀ f ∈ bridgeCollarFaces B,
      (∀ e ∈ B, touches a ({e} : Finset (Tile a n)) f → repaint a X u⁻¹ e = repaint a Z v e) ∨
      (∀ e ∉ B, touches a ({e} : Finset (Tile a n)) f → repaint a X u⁻¹ e = repaint a Z v e)) :
    let E := exchangeBridgeEnds B X Z u v
    potential a E.1 + potential a E.2 = potential a X + potential a Z := by
  intro E
  apply sub_eq_zero.mp
  rw [exchange_bridge_ends_collar]
  apply Finset.sum_eq_zero
  intro f hf
  rcases agree f hf with hl | hr
  · have e₁ : smallLoop a (joinAt B (repaint a Z v) (repaint a X u⁻¹)) f =
        smallLoop a (repaint a X u⁻¹) f := by
      apply small_loop_agree_on_reads
      intro e he
      by_cases h : e ∈ B
      · simp [joinAt, h, hl e h he]
      · simp [joinAt, h]
    have e₂ : smallLoop a (joinAt B (repaint a X u⁻¹) (repaint a Z v)) f =
        smallLoop a (repaint a Z v) f := by
      apply small_loop_agree_on_reads
      intro e he
      by_cases h : e ∈ B
      · simp [joinAt, h, hl e h he]
      · simp [joinAt, h]
    simp [endFacePrice, e₁, e₂]
  · have e₁ : smallLoop a (joinAt B (repaint a Z v) (repaint a X u⁻¹)) f =
        smallLoop a (repaint a Z v) f := by
      apply small_loop_agree_on_reads
      intro e he
      by_cases h : e ∈ B
      · simp [joinAt, h]
      · simp [joinAt, h, hr e h he]
    have e₂ : smallLoop a (joinAt B (repaint a X u⁻¹) (repaint a Z v)) f =
        smallLoop a (repaint a X u⁻¹) f := by
      apply small_loop_agree_on_reads
      intro e he
      by_cases h : e ∈ B
      · simp [joinAt, h]
      · simp [joinAt, h, hr e h he]
    simp [endFacePrice, e₁, e₂, add_comm]

/-- Adjacent distinctions are the pairs of differing links read by a
common spatial plaquette of the transported endpoints. -/
def bridgeMismatchAdj (L R : Leaf SUtwo a n) (e d : Tile a n) : Prop :=
  L e ≠ R e ∧ L d ≠ R d ∧ ∃ f : SmallFace a n,
    touches a ({e} : Finset (Tile a n)) f ∧ touches a ({d} : Finset (Tile a n)) f

/-- The component generated by a marked distinction. Local partner
choices propagate only along the shared plaquettes. -/
def bridgeMismatchComponent (L R : Leaf SUtwo a n) (seed : Tile a n) :
    Finset (Tile a n) := by
  classical
  exact Finset.univ.filter fun e => Relation.ReflTransGen (bridgeMismatchAdj L R) seed e

/-- The component construction supplies a closed cut from every pair
of actual threaded endpoints, with the specified link exchanged. -/
theorem bridge_mismatch_component_closed (X Z : Leaf SUtwo a n)
    (u v : Thread SUtwo a n) (seed : Tile a n) :
    let L := repaint a X u⁻¹
    let R := repaint a Z v
    let B := bridgeMismatchComponent L R seed
    let E := exchangeBridgeEnds B X Z u v
    seed ∈ B ∧ potential a E.1 + potential a E.2 = potential a X + potential a Z := by
  classical
  intro L R B E
  have seed_mem : seed ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
  refine ⟨seed_mem, exchange_bridge_ends_closed B X Z u v ?_⟩
  intro f _
  by_cases h : ∀ e ∈ B, touches a ({e} : Finset (Tile a n)) f → L e = R e
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨e, he, hfe, hne⟩ := h
    intro d hd hfd
    by_contra hdiff
    have reach : Relation.ReflTransGen (bridgeMismatchAdj L R) seed e :=
      (Finset.mem_filter.mp he).2
    have reach' := reach.tail (show bridgeMismatchAdj L R e d from ⟨hne, hdiff, f, hfe, hfd⟩)
    exact hd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, reach'⟩)

/-- For the actual two-slab weight the common middle contribution
cancels, with the normalization-independent collar cost in the ends. -/
theorem exchange_bridge_ends_weight (β : ℝ) (B : Finset (Tile a n))
    (X Y Z : Leaf SUtwo a n) (u v : Thread SUtwo a n) :
    let E := exchangeBridgeEnds B X Z u v
    Slice.weight a β E.1 Y u * Slice.weight a β Y E.2 v =
      Real.exp (-β * ((potential a E.1 + potential a E.2) -
        (potential a X + potential a Z)) / 2) *
      (Slice.weight a β X Y u * Slice.weight a β Y Z v) := by
  intro E
  rw [threaded_middle_factor, threaded_middle_factor,
    show endSignal E.1 E.2 u v = endSignal X Z u v from exchange_bridge_ends_signal B X Z u v]
  unfold evenPart
  simp only [← mul_assoc, ← Real.exp_add]
  congr 1
  ring


/-- The matched fraction of a constructed return depends exactly on
the positive part of its collar action. -/
theorem exchange_bridge_common_fraction (β : ℝ) (B : Finset (Tile a n))
    (X Y Z : Leaf SUtwo a n) (u v : Thread SUtwo a n) :
    let E := exchangeBridgeEnds B X Z u v
    let P := Slice.weight a β X Y u * Slice.weight a β Y Z v
    let Q := Slice.weight a β E.1 Y u * Slice.weight a β Y E.2 v
    let c := β * ((potential a E.1 + potential a E.2) - (potential a X + potential a Z)) / 2
    min P Q = Real.exp (-(max 0 c)) * P := by
  intro E P Q c
  have h : Q = Real.exp (-c) * P := by
    dsimp only [Q]
    change _ = Real.exp (-c) * (Slice.weight a β X Y u * Slice.weight a β Y Z v)
    rw [exchange_bridge_ends_weight β B X Y Z u v]
    have he : -β * ((potential a E.1 + potential a E.2) -
        (potential a X + potential a Z)) / 2 = -c := by
      dsimp only [c]
      ring
    rw [he]
  have hp : 0 ≤ P := mul_nonneg (weight_pos a β _ _ _).le (weight_pos a β _ _ _).le
  rw [h]
  rcases le_total 0 c with hc | hc
  · rw [max_eq_right hc, min_eq_right]
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc)) hp).trans_eq
      (one_mul _)
  · rw [max_eq_left hc, neg_zero, Real.exp_zero, one_mul, min_eq_left]
    exact (one_mul P).symm.le.trans
      (mul_le_mul_of_nonneg_right (Real.one_le_exp_iff.mpr (neg_nonneg.mpr hc)) hp)

/-- An actual marked return exchanges the specified link, preserves the
complete child law, and preserves the original two-slab density. -/
theorem bridge_mismatch_component_return (β : ℝ) (X Y Z : Leaf SUtwo a n)
    (u v : Thread SUtwo a n) (seed : Tile a n) :
    let B := bridgeMismatchComponent (repaint a X u⁻¹) (repaint a Z v) seed
    let E := exchangeBridgeEnds B X Z u v
    repaint a E.1 u⁻¹ seed = repaint a Z v seed ∧
      repaint a E.2 v seed = repaint a X u⁻¹ seed ∧
      threadedMiddle β E.1 E.2 u v = threadedMiddle β X Z u v ∧
      Slice.weight a β E.1 Y u * Slice.weight a β Y E.2 v =
        Slice.weight a β X Y u * Slice.weight a β Y Z v := by
  intro B E
  obtain ⟨hB, hclose⟩ := bridge_mismatch_component_closed X Z u v seed
  have hs : seed ∈ B := hB
  refine ⟨?_, ?_, exchange_bridge_ends_middle β B X Z u v, ?_⟩
  · change repaint a (exchangeBridgeEnds B X Z u v).1 u⁻¹ seed = _
    simp [exchangeBridgeEnds, joinAt, hs]
  · change repaint a (exchangeBridgeEnds B X Z u v).2 v seed = _
    simp [exchangeBridgeEnds, joinAt, hs]
  · rw [exchange_bridge_ends_weight β B X Y Z u v]
    rw [show potential a E.1 + potential a E.2 = potential a X + potential a Z from hclose]
    simp

private theorem involutive_common_cancel {A : Type*} [MeasurableSpace A] {μ : Measure A}
    (T : A → A) (preserve : MeasurePreserving T μ μ) (invol : Function.Involutive T)
    (P F : A → ℝ)
    (odd : ∀ p, F (T p) = -F p) :
    ∫ p, min (P p) (P (T p)) * F p ∂μ = 0 := by
  let R := fun p => min (P p) (P (T p)) * F p
  let equiv := MeasurableEquiv.ofInvolutive T invol preserve.measurable
  have preserveE : MeasurePreserving equiv μ μ := preserve
  have he (p : A) : R (T p) = -R p := by
    change min (P (T p)) (P (T (T p))) * F (T p) = -(min (P p) (P (T p)) * F p)
    rw [invol p, odd p, min_comm (P (T p)), mul_neg]
  have h := preserveE.integral_comp' R
  change (∫ p, R (T p) ∂μ) = ∫ p, R p ∂μ at h
  simp_rw [he, integral_neg] at h
  change (∫ p, R p ∂μ) = 0
  linarith only [h]

/-- Every endpoint read which reverses under the constructed return
cancels against the common part of the actual two-slab weight. -/
theorem exchange_bridge_common_cancel (β : ℝ) (B : Finset (Tile a n))
    (Y : Leaf SUtwo a n) (u v : Thread SUtwo a n)
    (F : Leaf SUtwo a n × Leaf SUtwo a n → ℝ)
    (odd : ∀ p, F (exchangeBridgeEnds B p.1 p.2 u v) = -F p) :
    let μ := (trans n SUtwo a).prod (trans n SUtwo a)
    let P := fun p : Leaf SUtwo a n × Leaf SUtwo a n =>
      Slice.weight a β p.1 Y u * Slice.weight a β Y p.2 v
    ∫ p, min (P p) (P (exchangeBridgeEnds B p.1 p.2 u v)) * F p ∂μ = 0 := by
  intro μ P
  let T := fun p : Leaf SUtwo a n × Leaf SUtwo a n => exchangeBridgeEnds B p.1 p.2 u v
  have ht : MeasurePreserving T μ μ := exchange_bridge_ends_preserving B u v
  have invol : Function.Involutive T := fun p =>
    exchange_bridge_ends_involutive B p.1 p.2 u v
  exact involutive_common_cancel T ht invol P F odd

end

end Foundations.Substitutions.WilsonTick
