import Foundations.Substitutions.WilsonTick.FieldContinuumReferenceRecut

/-! The cancellation of two windows of the same physical Wilson support. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators Quaternion symmDiff ENNReal

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

/-- Take an interval of a completed address set in its original
chart. Complete the address set before taking either interval. -/
def pinnedAddressWindow (C : Finset (PinnedLink N a n)) (s t : ℕ) :
    Finset (PinnedLink N a n) :=
  C.filter fun v => s < v.1.val ∧ v.1.val ≤ t

private theorem mem_pinned_address_window {C : Finset (PinnedLink N a n)} {s t : ℕ}
    {v : PinnedLink N a n} :
    v ∈ pinnedAddressWindow C s t ↔ v ∈ C ∧ s < v.1.val ∧ v.1.val ≤ t :=
  Finset.mem_filter

/-- The lower and upper strips are taken from one completed support.
Their shared interior has the same ownership, including addresses
outside the chart of the observed routes. -/
theorem pinned_address_window_symmDiff (C : Finset (PinnedLink N a n))
    {s u t v : ℕ} (su : s ≤ u) (ut : u ≤ t) (tv : t ≤ v) :
    pinnedAddressWindow C s t ∆ pinnedAddressWindow C u v =
      pinnedAddressWindow C s u ∆ pinnedAddressWindow C t v := by
  ext x
  simp only [Finset.mem_symmDiff, mem_pinned_address_window]
  by_cases hx : x ∈ C
  · simp only [hx,true_and]
    omega
  · simp [hx]

/-- Every native factor disjoint from the two end bands has exactly
the same two-sheet likelihood charge in both windows. This test is
on the full physical support of the factor. -/
theorem pinned_address_windows_charge_eq_off_ends (β : ℝ)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (C : Finset (PinnedLink N a n)) {s u t v : ℕ} (su : s ≤ u) (tv : t ≤ v)
    (i : PinnedInteraction N a n)
    (off : Disjoint (pinnedInteractionSupport i)
      (pinnedAddressWindow C s u ∪ pinnedAddressWindow C t v)) :
    pinnedInteractionLogCharge β p q (pinnedAddressWindow C s t) i =
      pinnedInteractionLogCharge β p q (pinnedAddressWindow C u v) i := by
  classical
  refine pinned_interaction_log_charge_eq_of_unmatched_colors β
    (H := (∅ : Finset (PinnedLink N a n))) i (by simp) (Or.inl ?_)
  intro x hx
  have support : x ∈ pinnedInteractionSupport i := (Finset.mem_sdiff.mp hx).1
  have noL : x ∉ pinnedAddressWindow C s u :=
    fun h => Finset.disjoint_left.mp off support (Finset.mem_union_left _ h)
  have noR : x ∉ pinnedAddressWindow C t v :=
    fun h => Finset.disjoint_left.mp off support (Finset.mem_union_right _ h)
  by_cases h : x ∈ C
  · simp only [mem_pinned_address_window, h,true_and] at noL noR ⊢
    omega
  · simp [mem_pinned_address_window,h]

/-- Transport the same two completed windows under the actual
framed exchange. The relative action is the sum of the two full
end actions when a plaquette cannot meet both ends. -/
theorem held_framed_address_window_action_difference {β : ℝ} (β0 : 0 ≤ β)
    (H C : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (free : Disjoint C H) {s u t v : ℕ} (su : s ≤ u) (ut : u < t) (tv : t ≤ v)
    (z : PairedHistory N a n) :
    let A := heldFramedMaskAction β H U
    let B := pinnedAddressWindow C u v
    let w := exchangeHeldFramedLinks H U B z
    A (pinnedAddressWindow C s t) z - A B z =
      A (pinnedAddressWindow C s u) w + A (pinnedAddressWindow C t v) w := by
  intro A B w
  let E := pinnedAddressWindow C s t
  let L := pinnedAddressWindow C s u
  let R := pinnedAddressWindow C t v
  have dis (lo hi : ℕ) : Disjoint (pinnedAddressWindow C lo hi) H :=
    free.mono_left (Finset.filter_subset _ _)
  have noParent (lo hi : ℕ) (e : Tile a n) : (0,e) ∉ pinnedAddressWindow C lo hi := by
    simp [mem_pinned_address_window]
  let D := E ∆ B
  have dH : Disjoint D H :=
    (Finset.disjoint_union_left.mpr ⟨dis s t,dis u v⟩).mono_left Finset.symmDiff_subset_union
  have dP (e : Tile a n) : (0,e) ∉ D := fun h =>
    (Finset.mem_symmDiff.mp h).elim (fun h => noParent s t e h.1) (fun h => noParent u v e h.1)
  have timeApart (x) (hx : x ∈ L) (y) (hy : y ∈ R) : x.1.val+1 < y.1.val := by
    have a := (mem_pinned_address_window.mp hx).2.2
    have b := (mem_pinned_address_window.mp hy).2.1
    omega
  have cancel := held_framed_mask_action_symmDiff β0 H D B U dH (dis u v) dP (noParent u v) z
  rw [show D ∆ B = E by simp [D]] at cancel
  have cap := held_framed_mask_action_symmDiff β0 H L R U
    (dis s u) (dis t v) (noParent s u) (noParent t v) w
  change A (L ∆ R) w = A L (exchangeHeldFramedLinks H U R w) + A R w at cap
  have same := held_framed_mask_action_fixed_by_separated_end β H L R U (dis t v) (noParent t v)
    (fun x hx y hy => Or.inl (timeApart x hx y hy)) w
  change A L (exchangeHeldFramedLinks H U R w) = A L w at same
  rw [same] at cap
  have strips : D = L ∆ R := pinned_address_window_symmDiff C su ut.le tv
  change A E z = A D w + A B z at cancel
  rw [strips,cap] at cancel
  exact sub_eq_iff_eq_add.mpr cancel

private theorem native_charge_eq_of_same_colors (β : ℝ)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (P R : Finset (PinnedLink N a n)) (i : PinnedInteraction N a n)
    (same : ∀ x ∈ pinnedInteractionSupport i, x ∈ P ↔ x ∈ R) :
    pinnedInteractionLogCharge β p q P i = pinnedInteractionLogCharge β p q R i := by
  simpa only [eq_comm] using
    (pinned_interaction_log_charge_eq_of_unmatched_colors β (H := ∅) (R := P) (P := R)
      i (by simp) (Or.inl (fun x hx => (same x (Finset.mem_sdiff.mp hx).1).symm)))

private theorem native_charge_zero_of_constant_colors (β : ℝ)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (P : Finset (PinnedLink N a n)) (i : PinnedInteraction N a n)
    (mono : ∀ x ∈ pinnedInteractionSupport i, ∀ y ∈ pinnedInteractionSupport i, x ∈ P ↔ y ∈ P) :
    pinnedInteractionLogCharge β p q P i = 0 := by
  classical
  have eq : pinnedInteractionLogCharge β p q P i = pinnedInteractionLogCharge β p q ∅ i := by
    apply pinned_interaction_log_charge_eq_of_unmatched_colors β (H := ∅) i (by simp)
    by_cases some : ∃ x ∈ pinnedInteractionSupport i, x ∈ P
    · obtain ⟨x,hx,on⟩ := some
      exact Or.inr fun y hy => by
        have mem := (mono x hx y (Finset.mem_sdiff.mp hy).1).mp on
        simp [mem]
    · exact Or.inl fun y hy => by
        have off : y ∉ P := fun h => some ⟨y,(Finset.mem_sdiff.mp hy).1,h⟩
        simp [off]
  rw [eq]
  have none : Foundations.Spectral.ReplicaCluster.flip (∅ : Finset (PinnedLink N a n))
      (fun _ => false) = fun _ => false := by
    funext x
    simp [Foundations.Spectral.ReplicaCluster.flip]
  rw [pinnedInteractionLogCharge,none,sub_self]

private theorem native_charge_zero_off_cut (β : ℝ)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (P : Finset (PinnedLink N a n)) (i : PinnedInteraction N a n)
    (off : i ∉ pinnedCutInteractions P) :
    pinnedInteractionLogCharge β p q P i = 0 := by
  classical
  apply native_charge_zero_of_constant_colors β p q P i
  intro x hx y hy
  constructor
  · intro on
    by_contra outside
    exact off (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨x,hx,on⟩,⟨y,hy,outside⟩⟩)
  · intro on
    by_contra outside
    exact off (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨y,hy,on⟩,⟨x,hx,outside⟩⟩)

private theorem temporal_charge_eq_crossing_indicator (β : ℝ)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (P : Finset (PinnedLink N a n)) (j : Fin N) (e : Tile a n) :
    pinnedInteractionLogCharge β p q P (.inr (j,.inl e)) =
      if ¬ ((j.castSucc,e) ∈ P ↔ (j.succ,e) ∈ P) then
        β*pinnedPlaquetteCrossing p q j e else 0 := by
  classical
  by_cases cross : ¬ ((j.castSucc,e) ∈ P ↔ (j.succ,e) ∈ P)
  · rw [if_pos cross]
    exact pinned_temporal_log_charge_of_crossing β p q P j e (by tauto)
  · rw [if_neg cross]
    have same := Classical.not_not.mp cross
    apply native_charge_zero_of_constant_colors β p q P (.inr (j,.inl e))
    intro x hx y hy
    simp only [pinnedInteractionSupport,Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · rfl
    · exact same
    · exact same.symm
    · rfl

/-- On the original history, each plaquette's absolute charge
difference is exactly the absolute charge of the relative ownership.
Spatial faces read only one date and temporal faces read two links.
The terminal vacuum is read in the same colors in both windows. -/
theorem pinned_address_windows_charge_abs_eq_relative (β : ℝ)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (C : Finset (PinnedLink N a n)) (s u t v : ℕ)
    (i : PinnedInteraction N a n) :
    let E := pinnedAddressWindow C s t
    let B := pinnedAddressWindow C u v
    |pinnedInteractionLogCharge β p q E i-pinnedInteractionLogCharge β p q B i| =
      |pinnedInteractionLogCharge β p q (E ∆ B) i| := by
  classical
  intro E B
  let D := E ∆ B
  have date (i : PinnedInteraction N a n) (k : ℕ)
      (here : ∀ x ∈ pinnedInteractionSupport i, x.1.val = k) :
      |pinnedInteractionLogCharge β p q E i-pinnedInteractionLogCharge β p q B i| =
        |pinnedInteractionLogCharge β p q D i| := by
    have e (x) (hx : x ∈ pinnedInteractionSupport i) :
        x ∈ E ↔ x ∈ C ∧ s < k ∧ k ≤ t := by
      change x ∈ pinnedAddressWindow C s t ↔ _
      rw [mem_pinned_address_window, here x hx]
    have b (x) (hx : x ∈ pinnedInteractionSupport i) :
        x ∈ B ↔ x ∈ C ∧ u < k ∧ k ≤ v := by
      change x ∈ pinnedAddressWindow C u v ↔ _
      rw [mem_pinned_address_window, here x hx]
    by_cases he : s < k ∧ k ≤ t <;> by_cases hb : u < k ∧ k ≤ v
    · have same : ∀ x ∈ pinnedInteractionSupport i, x ∈ E ↔ x ∈ B := by
        intro x hx
        simp only [e x hx,b x hx,he,hb,and_true]
      rw [native_charge_eq_of_same_colors β p q E B i same,sub_self,abs_zero]
      rw [native_charge_zero_of_constant_colors β p q D i (by
        intro x hx y hy
        have x' := same x hx
        have y' := same y hy
        simp only [D,Finset.mem_symmDiff]
        tauto),abs_zero]
    · have emptyB : ∀ x ∈ pinnedInteractionSupport i, x ∉ B := fun x hx h => hb ((b x hx).mp h).2
      have same : ∀ x ∈ pinnedInteractionSupport i, x ∈ D ↔ x ∈ E := by
        intro x hx
        simp [D,Finset.mem_symmDiff,emptyB x hx]
      rw [native_charge_eq_of_same_colors β p q D E i same,
        native_charge_zero_of_constant_colors β p q B i (by
          intro x hx y hy
          simp [emptyB x hx,emptyB y hy]),sub_zero]
    · have emptyE : ∀ x ∈ pinnedInteractionSupport i, x ∉ E := fun x hx h => he ((e x hx).mp h).2
      have same : ∀ x ∈ pinnedInteractionSupport i, x ∈ D ↔ x ∈ B := by
        intro x hx
        simp [D,Finset.mem_symmDiff,emptyE x hx]
      rw [native_charge_eq_of_same_colors β p q D B i same,
        native_charge_zero_of_constant_colors β p q E i (by
          intro x hx y hy
          simp [emptyE x hx,emptyE y hy]),zero_sub,abs_neg]
    · have emptyE : ∀ x ∈ pinnedInteractionSupport i, x ∉ E := fun x hx h => he ((e x hx).mp h).2
      have emptyB : ∀ x ∈ pinnedInteractionSupport i, x ∉ B := fun x hx h => hb ((b x hx).mp h).2
      rw [native_charge_zero_of_constant_colors β p q E i (by
          intro x hx y hy
          simp [emptyE x hx,emptyE y hy]),
        native_charge_zero_of_constant_colors β p q B i (by
          intro x hx y hy
          simp [emptyB x hx,emptyB y hy]),
        native_charge_zero_of_constant_colors β p q D i (by
          intro x hx y hy
          simp [D,Finset.mem_symmDiff,emptyE x hx,emptyE y hy,emptyB x hx,emptyB y hy]),sub_self]
  rcases i with i | ⟨j,e|f|f⟩
  · cases i
    apply date _ N
    intro x hx
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hx
    simp
  · change |pinnedInteractionLogCharge β p q E (.inr (j,.inl e)) -
      pinnedInteractionLogCharge β p q B (.inr (j,.inl e))| =
      |pinnedInteractionLogCharge β p q D (.inr (j,.inl e))|
    simp only [temporal_charge_eq_crossing_indicator,D,Finset.mem_symmDiff]
    by_cases e₀ : (j.castSucc,e) ∈ E <;> by_cases e₁ : (j.succ,e) ∈ E <;>
      by_cases b₀ : (j.castSucc,e) ∈ B <;> by_cases b₁ : (j.succ,e) ∈ B <;>
      simp [e₀,e₁,b₀,b₁]
  · apply date _ j.val
    intro x hx
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hx
    rfl
  · apply date _ (j.val+1)
    intro x hx
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hx
    rfl

private theorem pinned_native_contour_full_sum (β : ℝ) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (P : Finset (PinnedLink N a n)) :
    pinnedContourLogAction β p q P =
      ∑ i : PinnedInteraction N a n, pinnedInteractionLogCharge β p q P i := by
  classical
  unfold pinnedContourLogAction
  exact Finset.sum_subset (Finset.subset_univ _) (fun i _ off => native_charge_zero_off_cut β p q P i off)

/-- Take the signed full difference first. On the original history
its absolute value is paid entirely by the interactions straddling
the relative end mask, including every plaquette incident from
outside the chart. -/
theorem pinned_address_windows_difference_le_end_charges (β : ℝ)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (C : Finset (PinnedLink N a n)) {s u t v : ℕ}
    (su : s ≤ u) (ut : u ≤ t) (tv : t ≤ v) :
    let E := pinnedAddressWindow C s t
    let B := pinnedAddressWindow C u v
    let D := pinnedAddressWindow C s u ∆ pinnedAddressWindow C t v
    |pinnedContourLogAction β p q E - pinnedContourLogAction β p q B| ≤
      ∑ i ∈ pinnedCutInteractions D, |pinnedInteractionLogCharge β p q D i| := by
  classical
  intro E B D
  rw [pinned_native_contour_full_sum β p q E,pinned_native_contour_full_sum β p q B,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  have eq : E ∆ B = D := pinned_address_window_symmDiff C su ut tv
  have modulus (i : PinnedInteraction N a n) :
      |pinnedInteractionLogCharge β p q E i-pinnedInteractionLogCharge β p q B i| =
        |pinnedInteractionLogCharge β p q D i| := by
    rw [← eq]
    exact pinned_address_windows_charge_abs_eq_relative β p q C s u t v i
  simp_rw [modulus]
  symm
  exact Finset.sum_subset (Finset.subset_univ _)
    (fun i _ off => by rw [native_charge_zero_off_cut β p q D i off,abs_zero])

/-- Put the two end bands on the paid chart and let the common
interior keep its full completion. Both windows use this source. -/
def pinnedSharedWindowSource (Chart H fill : Finset (PinnedLink N a n))
    (s u t v : ℕ) : Finset (PinnedLink N a n) :=
  pinnedAddressWindow (Chart \ H) s u ∪
    pinnedAddressWindow (fill \ H) u t ∪
      pinnedAddressWindow (Chart \ H) t v

private theorem pinned_shared_window_relative_mask (Chart H fill : Finset (PinnedLink N a n))
    {s u t v : ℕ} (su : s ≤ u) (ut : u ≤ t) (tv : t ≤ v) :
    let C := pinnedSharedWindowSource Chart H fill s u t v
    pinnedAddressWindow C u v ∆ pinnedAddressWindow C s t =
      pinnedAddressWindow (Chart \ H) s u ∆ pinnedAddressWindow (Chart \ H) t v := by
  intro C
  rw [symmDiff_comm, pinned_address_window_symmDiff C su ut tv]
  have left : pinnedAddressWindow C s u = pinnedAddressWindow (Chart \ H) s u := by
    ext x
    constructor
    · intro hx
      obtain ⟨hc,sx,xu⟩ := mem_pinned_address_window.mp hx
      rcases (Finset.mem_union.mp hc) with h|h
      · rcases Finset.mem_union.mp h with h|h
        · exact h
        · have ux := (mem_pinned_address_window.mp h).2.1
          omega
      · have tx := (mem_pinned_address_window.mp h).2.1
        omega
    · intro hx
      obtain ⟨_,sx,xu⟩ := mem_pinned_address_window.mp hx
      exact mem_pinned_address_window.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hx),sx,xu⟩
  have right : pinnedAddressWindow C t v = pinnedAddressWindow (Chart \ H) t v := by
    ext x
    constructor
    · intro hx
      obtain ⟨hc,tx,xv⟩ := mem_pinned_address_window.mp hx
      rcases (Finset.mem_union.mp hc) with h|h
      · rcases Finset.mem_union.mp h with h|h
        · have xu := (mem_pinned_address_window.mp h).2.2
          omega
        · have xt := (mem_pinned_address_window.mp h).2.2
          omega
      · exact h
    · intro hx
      obtain ⟨_,tx,xv⟩ := mem_pinned_address_window.mp hx
      exact mem_pinned_address_window.mpr ⟨Finset.mem_union_right _ hx,tx,xv⟩
  rw [left,right]

private theorem held_framed_weighted_common_recut_le_relative {β : ℝ} (β0 : 0 ≤ β)
    (H P Q : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (pd : Disjoint P H) (qd : Disjoint Q H)
    (p0 : ∀ e : Tile a n, (0,e) ∉ P) (q0 : ∀ e : Tile a n, (0,e) ∉ Q)
    (W : PairedHistory N a n → ℝ) (Wb : BM W) (W1 : ∀ z, W z ≤ 1) :
    let A := heldFramedMaskAction β H U
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    (∫ z,W z*min 1 (Real.exp (-A P z))*|A Q z-A P z| ∂μ) ≤ ∫ z,|A (P ∆ Q) z| ∂μ := by
  intro A μ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  let p (z : PairedHistory N a n) := min 1 (Real.exp (-A P z))
  let T := exchangeHeldFramedLinks H U P
  let D := P ∆ Q
  have move := held_framed_recut_on_weighted_common β0 H P Q U Um pd qd p0 q0 W Wb.1
    abs continuous_abs.measurable
  change (∫ z,W z*p z*|A Q z-A P z| ∂μ) = ∫ z,W (T z)*p z*|A D z| ∂μ at move
  obtain ⟨K,cap⟩ := (held_framed_mask_action_bm β0 H U Um D).2
  have ab : BM (fun z => |A D z|) :=
    ⟨(held_framed_mask_action_bm β0 H U Um D).1.abs,K,fun z => by simpa only [abs_abs] using cap z⟩
  have pnon (z : PairedHistory N a n) : 0 ≤ p z := le_min zero_le_one (Real.exp_nonneg _)
  have pB : BM p := ⟨measurable_const.min (held_framed_mask_action_bm β0 H U Um P).1.neg.exp,
    1,fun z => (abs_of_nonneg (pnon z)).trans_le (min_le_left _ _)⟩
  have tB := Replica.bm_comp Wb (exchange_held_framed_links_preserving β0 H U Um P).measurable
  have bound (z : PairedHistory N a n) : W (T z)*p z*|A D z| ≤ |A D z| := by
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    exact (mul_le_of_le_one_left (pnon z) (W1 _)).trans (min_le_left _ _)
  rw [move]
  exact integral_mono ((tB.mul pB).mul ab).int ab.int bound

open PisotSpec.Subst in
/-- Pay a family of complete paired windows on the original Wilson
law. The end addresses are placed on the refined chart, and each
address is paid at most once. The common interiors keep arbitrary
exterior completions and the original survivor weights. -/
theorem pisot_paid_shared_windows_recut (σ : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly σ.mat.charpoly lambda)
    (irr : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : σ.LengthVec lambda ell) (a : Axis) (E : Finset (Edge Cover)) :
    ∀ ε : ℝ, 0 < ε → ∃ depth, ∀ m ≥ depth,
      ∃ (o : Cover) (limit : ℕ), ∀ (n : Side) (N : ℕ),
        2 ≤ n.val → limit ≤ N → N < n.val →
        let Chart := nativeRailAddresses a n N o (pisotRefinedCoverEdges σ m E)
        ∃ (B : Finset (PinnedLink N a n)) (F : HeldShellForest B),
          ∀ (M : ℕ) (fill : ℕ → Finset (PinnedLink N a n)) (s u t v : ℕ → ℕ),
            (∀ k < M, s k ≤ u k ∧ u k ≤ t k ∧ t k ≤ v k) →
            let H := F.frameSupport
            let U := F.onFrameSupport.frame
            let D k := pinnedAddressWindow (Chart \ H) (s k) (u k) ∆
              pinnedAddressWindow (Chart \ H) (t k) (v k)
            (∀ j < M, ∀ k < M, j ≠ k → Disjoint (D j) (D k)) →
            ∀ {β : ℝ}, 1 ≤ β →
              let C k := pinnedSharedWindowSource Chart H (fill k) (s k) (u k) (t k) (v k)
              let P k := pinnedAddressWindow (C k) (u k) (v k)
              let Q k := pinnedAddressWindow (C k) (s k) (t k)
              let A := heldFramedMaskAction β H U
              let p (k : ℕ) (z : PairedHistory N a n) := min 1 (Real.exp (-A (P k) z))
              ∀ (W : ℕ → PairedHistory N a n → ℝ), (∀ k < M, BM (W k)) → (∀ k z, W k z ≤ 1) →
                (∑ k ∈ Finset.range M,∫ z,W k z*p k z*|A (Q k) z-A (P k) z|
                  ∂wilsonStationaryPairPathLaw β N) ≤ ε*lambda^m := by
  classical
  intro ε ε0
  obtain ⟨depth,placed⟩ := pisot_refined_chart_sparse_disjoint_action σ pisot irr lengths a E ε ε0
  refine ⟨depth,fun m hm => ?_⟩
  obtain ⟨o,limit,native⟩ := placed m hm
  refine ⟨o,limit,fun n N hn wide record => ?_⟩
  intro Chart
  obtain ⟨B,F,_bounds,pay⟩ := native n N hn wide record
  refine ⟨B,F,fun M fill s u t v order => ?_⟩
  intro H U D apart β hβ C P Q A p W Wb W1
  have inChart (k : ℕ) : D k ⊆ Chart \ H := by
    apply Finset.symmDiff_subset_union.trans
    exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have dis (k : ℕ) : Disjoint (D k) H :=
    Finset.disjoint_left.mpr fun _ hx hh => (Finset.mem_sdiff.mp (inChart k hx)).2 hh
  have bill := pay D M (fun k _ => (inChart k).trans Finset.sdiff_subset) (fun k _ => dis k) apart hβ
  refine (Finset.sum_le_sum (fun k hk => ?_)).trans bill
  have hk' := Finset.mem_range.mp hk
  have free : Disjoint (C k) H := by
    apply Finset.disjoint_left.mpr
    intro x hx hh
    rcases (Finset.mem_union.mp hx) with h|h
    · rcases Finset.mem_union.mp h with h|h
      · exact (Finset.mem_sdiff.mp (mem_pinned_address_window.mp h).1).2 hh
      · exact (Finset.mem_sdiff.mp (mem_pinned_address_window.mp h).1).2 hh
    · exact (Finset.mem_sdiff.mp (mem_pinned_address_window.mp h).1).2 hh
  have pd : Disjoint (P k) H := free.mono_left (Finset.filter_subset _ _)
  have qd : Disjoint (Q k) H := free.mono_left (Finset.filter_subset _ _)
  have p0 (e : Tile a n) : (0,e) ∉ P k := by simp [P,mem_pinned_address_window]
  have q0 (e : Tile a n) : (0,e) ∉ Q k := by simp [Q,mem_pinned_address_window]
  have rel : P k ∆ Q k = D k := pinned_shared_window_relative_mask Chart H (fill k)
    (order k hk').1 (order k hk').2.1 (order k hk').2.2
  have step := held_framed_weighted_common_recut_le_relative (zero_le_one.trans hβ) H (P k) (Q k) U
    F.onFrameSupport.continuous_frame.measurable pd qd p0 q0 (W k) (Wb k hk') (W1 k)
  simpa only [rel] using step

end
end Foundations.Substitutions.WilsonTick
