import Foundations.Substitutions.WilsonTick.FieldContinuumCutRepaint

/-! The relative action of fully placed Wilson cuts in the original
stationary path law. Carry the survivor through the original exchange,
cancel equal ordered reads, and charge the neighborhoods of the
remaining physical addresses. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped ENNReal BigOperators symmDiff

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

/-- On the previously accepted part, transport a relative action
through the original exchange. The weight is carried by the same
exchange, even if it depends on all earlier outcomes. -/
theorem held_framed_recut_on_weighted_common {β : ℝ} (hβ : 0 ≤ β)
    (H E F : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (eH : Disjoint E H) (fH : Disjoint F H)
    (ef : ∀ e : Tile a n, (0,e) ∉ E) (ff : ∀ e : Tile a n, (0,e) ∉ F)
    (W : PairedHistory N a n → ℝ) (Wm : Measurable W) (φ : ℝ → ℝ) (φm : Measurable φ) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let A := heldFramedMaskAction β H U
    let p (z : PairedHistory N a n) := min 1 (Real.exp (-A E z))
    let T := exchangeHeldFramedLinks H U E
    (∫ z,W z*p z*φ (A F z-A E z) ∂μ) =
      ∫ z,W (T z)*p z*φ (A (E ∆ F) z) ∂μ := by
  intro μ A p T
  let D := E ∆ F
  have dH : Disjoint D H :=
    (Finset.disjoint_union_left.mpr ⟨eH,fH⟩).mono_left Finset.symmDiff_subset_union
  have df (e : Tile a n) : (0,e) ∉ D := fun h =>
    (Finset.mem_symmDiff.mp h).elim (fun h => ef e h.1) (fun h => ff e h.1)
  have edit (z : PairedHistory N a n) : A F z-A E z = A D (T z) := by
    have h := held_framed_mask_action_symmDiff hβ H D E U dH eH df ef z
    rw [show D ∆ E = F by simp [D,symmDiff_symmDiff_self']] at h
    change A F z = A D (T z)+A E z at h
    linarith only [h]
  have reverse (z : PairedHistory N a n) : A E (T z) = -A E z := by
    have h := held_framed_mask_action_symmDiff hβ H E E U eH eH ef ef z
    change A (E ∆ E) z = A E (T z)+A E z at h
    have zero : A ⊥ z = 0 := by
      simp [A,heldFramedMaskAction,pinnedContourLogAction,pinnedCutInteractions]
    rw [symmDiff_self,zero] at h
    linarith only [h]
  have invWeight (z : PairedHistory N a n) : Real.exp (-A E z)*p (T z) = p z := by
    change Real.exp (-A E z)*min 1 (Real.exp (-A E (T z))) = p z
    rw [reverse,neg_neg,mul_min_of_nonneg _ _ (Real.exp_nonneg _),mul_one,← Real.exp_add,
      neg_add_cancel,Real.exp_zero,min_comm]
  have pres := exchange_held_framed_links_preserving hβ H U Um E
  have invol := exchange_held_framed_links_involutive H U E eH
  have tilt := stationary_involution_exchange_map hβ T (A E) pres invol
    (fun z => held_framed_mask_density hβ H U E eH ef z)
  have AE := (held_framed_mask_action_bm hβ H U Um E).1
  have AD := (held_framed_mask_action_bm hβ H U Um D).1
  have pm : Measurable p := measurable_const.min AE.neg.exp
  let G := fun z : PairedHistory N a n => W (T z)*p (T z)*φ (A D z)
  have Gm : Measurable G := ((Wm.comp pres.measurable).mul (pm.comp pres.measurable)).mul (φm.comp AD)
  have move := integral_map (μ := μ) pres.measurable.aemeasurable (f := G) Gm.aestronglyMeasurable
  have rm : Measurable (fun z => ENNReal.ofReal (Real.exp (-A E z))) := AE.neg.exp.ennreal_ofReal
  rw [tilt] at move
  change (∫ z,G z ∂μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-A E z)))) =
    ∫ z,G (T z) ∂μ at move
  rw [integral_withDensity_eq_integral_toReal_smul rm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) G] at move
  have left (z : PairedHistory N a n) :
      (ENNReal.ofReal (Real.exp (-A E z))).toReal • G z = W (T z)*p z*φ (A D z) := by
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    change Real.exp (-A E z)*(W (T z)*p (T z)*φ (A D z)) = _
    rw [show Real.exp (-A E z)*(W (T z)*p (T z)*φ (A D z)) =
      W (T z)*(Real.exp (-A E z)*p (T z))*φ (A D z) by ring, invWeight]
  have right (z : PairedHistory N a n) : G (T z) = W z*p z*φ (A F z-A E z) := by
    change W (T (T z))*p (T (T z))*φ (A D (T z)) = _
    rw [show T (T z) = z from invol z,edit]
  simp_rw [left,right] at move
  exact move.symm

/-- Relative changes are charged after the common parent cut has been
accepted. Only increases in the action can lower that acceptance. -/
theorem held_framed_recut_weighted_common_floor {β : ℝ} (hβ : 0 ≤ β)
    (H E F : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (eH : Disjoint E H) (fH : Disjoint F H)
    (ef : ∀ e : Tile a n, (0,e) ∉ E) (ff : ∀ e : Tile a n, (0,e) ∉ F)
    (W : PairedHistory N a n → ℝ) (wb : BM W) (w0 : ∀ z, 0 ≤ W z) {C : ℝ} :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let A := heldFramedMaskAction β H U
    let p (R : Finset (PinnedLink N a n)) (z : PairedHistory N a n) := min 1 (Real.exp (-A R z))
    let T := exchangeHeldFramedLinks H U E
    (∫ z,W (T z)*p E z*max (A (E ∆ F) z) 0 ∂μ) ≤ C*(∫ z,W z*p E z ∂μ) →
      Real.exp (-C)*(∫ z,W z*p E z ∂μ) ≤ ∫ z,W z*p F z ∂μ := by
  intro μ A p T budget
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  let b (z : PairedHistory N a n) := max (A F z-A E z) 0
  let weight (z : PairedHistory N a n) := W z*p E z
  have aB (R) := held_framed_mask_action_bm hβ H U Um R
  have p0 (R) (z) : 0 ≤ p R z := le_min zero_le_one (Real.exp_nonneg _)
  have pB (R) : BM (p R) :=
    ⟨measurable_const.min (aB R).1.neg.exp, 1, fun z => by
      rw [abs_of_nonneg (p0 R z)]
      exact min_le_left _ _⟩
  have weight0 (z) : 0 ≤ weight z := mul_nonneg (w0 z) (p0 E z)
  have weightB : BM weight := wb.mul (pB E)
  have b0 (z) : 0 ≤ b z := le_max_right _ _
  have bB : BM b := by
    obtain ⟨K,cap⟩ := ((aB F).sub (aB E)).2
    refine ⟨((aB F).1.sub (aB E).1).max measurable_const, K, fun z => ?_⟩
    rw [abs_of_nonneg (b0 z)]
    change max (A F z-A E z) 0 ≤ K
    exact max_le ((le_abs_self _).trans (cap z)) ((abs_nonneg _).trans (cap z))
  have exp1 (z) : Real.exp (-b z) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (b0 z))
  have expB : BM (fun z => Real.exp (-b z)) :=
    ⟨bB.1.neg.exp, 1, fun z => (abs_of_nonneg (Real.exp_nonneg _)).trans_le (exp1 z)⟩
  have compare (z) : p E z*Real.exp (-b z) ≤ p F z := by
    apply le_min
    · exact (mul_le_of_le_one_left (Real.exp_nonneg _) (min_le_left _ _)).trans (exp1 z)
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_nonneg _)).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [le_max_left (A F z-A E z) 0])
  have same := held_framed_recut_on_weighted_common hβ H E F U Um eH fH ef ff W wb.1
    (fun x => max x 0) (measurable_id.max measurable_const)
  have signedMean : (∫ z,weight z*b z ∂μ) ≤ C*(∫ z,weight z ∂μ) := same.trans_le budget
  have paid := contour_paid_mass_from_mean weightB bB weight0 signedMean
  exact paid.trans (integral_mono (weightB.mul expB).int (wb.mul (pB F)).int
    (fun z => by
      rw [show weight z*Real.exp (-b z) = W z*(p E z*Real.exp (-b z)) by unfold weight; ring]
      exact mul_le_mul_of_nonneg_left (compare z) (w0 z)))

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped ENNReal BigOperators symmDiff

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

private theorem pinned_off_match_crossing (H R : Finset (PinnedLink N a n))
    (i : PinnedInteraction N a n) :
    i ∈ pinnedCutInteractionsOffMatches H R ↔
      ∃ x ∈ pinnedUnmatchedSupport H i, ∃ y ∈ pinnedUnmatchedSupport H i, ¬ (x ∈ R ↔ y ∈ R) := by
  classical
  constructor
  · intro hi
    obtain ⟨_,⟨x,hx,on⟩,y,hy,off⟩ := Finset.mem_filter.mp hi
    exact ⟨x,hx,y,hy,fun h => off (h.mp on)⟩
  · rintro ⟨x,hx,y,hy,ne⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    by_cases p : x ∈ R
    · exact ⟨⟨x,hx,p⟩,y,hy,fun q => ne (iff_of_true p q)⟩
    · exact ⟨⟨y,hy,by_contra fun q => ne (iff_of_false p q)⟩,x,hx,p⟩

private theorem pinned_shifted_contains_touched_interaction
    (S : Finset (PinnedLink N a n)) {L : ℕ} (L0 : 0 < L) (i : PinnedInteraction N a n)
    {x : PinnedLink N a n} (hx : x ∈ pinnedInteractionSupport i) (on : x ∈ S) :
    pinnedInteractionSupport i ⊆ pinnedContourLayers S L := by
  classical
  intro y hy
  apply pinned_contour_layers_mono S (show 1 ≤ L from L0)
  change y ∈ pinnedContourGrow S
  exact Finset.mem_union_right _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hy,x,hx,on⟩)

private theorem pinned_shifted_boundary_disjoint
    (H S : Finset (PinnedLink N a n)) {L : ℕ} (L0 : 0 < L) :
    Disjoint (pinnedCutInteractionsOffMatches H S)
      (pinnedCutInteractionsOffMatches H (pinnedContourLayers S L)) := by
  classical
  refine Finset.disjoint_left.mpr fun i hi ho => ?_
  obtain ⟨_,⟨x,hx,on⟩,_,_,_⟩ := Finset.mem_filter.mp hi
  obtain ⟨_,_,y,hy,off⟩ := Finset.mem_filter.mp ho
  exact off (pinned_shifted_contains_touched_interaction S L0 i
    (Finset.mem_sdiff.mp hx).1 on (Finset.mem_sdiff.mp hy).1)

open Classical in
/-- Growing the cut through entire interaction supports leaves two
disjoint signed boundaries in the relative mask. An interaction meeting
the original source belongs wholly to the shifted region. -/
theorem pinned_shifted_cut_relative_straddlers
    (H S : Finset (PinnedLink N a n)) {L : ℕ} (L0 : 0 < L) :
    pinnedCutInteractionsOffMatches H (S ∆ pinnedContourLayers S L) =
      pinnedCutInteractionsOffMatches H S ∪
        pinnedCutInteractionsOffMatches H (pinnedContourLayers S L) := by
  classical
  let F := pinnedContourLayers S L
  ext i
  rw [pinned_off_match_crossing,Finset.mem_union]
  constructor
  · rintro ⟨x,hx,y,hy,ne⟩
    by_cases same : x ∈ S ↔ y ∈ S
    · apply Or.inr
      apply (pinned_off_match_crossing H F i).mpr
      refine ⟨x,hx,y,hy,fun sameF => ne ?_⟩
      simp only [Finset.mem_symmDiff,same,F] at sameF ⊢
      tauto
    · exact Or.inl ((pinned_off_match_crossing H S i).mpr ⟨x,hx,y,hy,same⟩)
  · rintro (old|outer)
    · obtain ⟨_,⟨x,hx,yes⟩,y,hy,no⟩ := Finset.mem_filter.mp old
      have all := pinned_shifted_contains_touched_interaction S L0 i (Finset.mem_sdiff.mp hx).1 yes
      have outX : x ∉ S ∆ F := by
        simp [F,Finset.mem_symmDiff,yes,all (Finset.mem_sdiff.mp hx).1]
      have inY : y ∈ S ∆ F :=
        Finset.mem_symmDiff.mpr (Or.inr ⟨all (Finset.mem_sdiff.mp hy).1,no⟩)
      exact ⟨x,hx,y,hy,fun h => outX (h.mpr inY)⟩
    · obtain ⟨_,⟨x,hx,yes⟩,y,hy,no⟩ := Finset.mem_filter.mp outer
      have outside (v : PinnedLink N a n) (hv : v ∈ pinnedInteractionSupport i) : v ∉ S :=
        fun on => no (pinned_shifted_contains_touched_interaction S L0 i hv on (Finset.mem_sdiff.mp hy).1)
      have inX : x ∈ S ∆ F :=
        Finset.mem_symmDiff.mpr (Or.inr ⟨yes,outside x (Finset.mem_sdiff.mp hx).1⟩)
      have outY : y ∉ S ∆ F := by
        simp [F,Finset.mem_symmDiff,outside y (Finset.mem_sdiff.mp hy).1,no]
      exact ⟨x,hx,y,hy,fun h => outY (h.mp inX)⟩

/-- The relative action of the complete shifted cut is exactly the sum
of its two boundary actions on the same held history. Contributions
strictly between the two boundaries cancel before taking any means. -/
theorem pinned_shifted_cut_relative_action (β : ℝ)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (H S : Finset (PinnedLink N a n)) {L : ℕ} (L0 : 0 < L)
    (matched : ∀ v ∈ H, (pinnedHistoryLink p q v).1 = (pinnedHistoryLink p q v).2) :
    pinnedContourLogAction β p q (S ∆ pinnedContourLayers S L) =
      pinnedContourLogAction β p q S + pinnedContourLogAction β p q (pinnedContourLayers S L) := by
  classical
  let F := pinnedContourLayers S L
  let D := S ∆ F
  rw [pinned_contour_log_action_eq_off_match_sum β p q H D matched,
    pinned_contour_log_action_eq_off_match_sum β p q H S matched,
    pinned_contour_log_action_eq_off_match_sum β p q H F matched,
    pinned_shifted_cut_relative_straddlers H S L0,Finset.sum_union (pinned_shifted_boundary_disjoint H S L0)]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨_,⟨x,hx,on⟩,_,_,_⟩ := Finset.mem_filter.mp hi
    have all := pinned_shifted_contains_touched_interaction S L0 i (Finset.mem_sdiff.mp hx).1 on
    apply pinned_interaction_log_charge_eq_of_unmatched_colors β i matched
    right
    intro v hv
    simp [D,F,Finset.mem_symmDiff,all (Finset.mem_sdiff.mp hv).1]
  · apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨_,_,y,hy,off⟩ := Finset.mem_filter.mp hi
    have outside (v : PinnedLink N a n) (hv : v ∈ pinnedInteractionSupport i) : v ∉ S :=
      fun on => off (pinned_shifted_contains_touched_interaction S L0 i hv on (Finset.mem_sdiff.mp hy).1)
    apply pinned_interaction_log_charge_eq_of_unmatched_colors β i matched
    left
    intro v hv
    simp [D,F,Finset.mem_symmDiff,outside _ (Finset.mem_sdiff.mp hv).1]

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open scoped BigOperators symmDiff

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

private theorem mem_growing_cut_iff
    (S : Finset (PinnedLink N a n)) (L : ℕ) (v : PinnedLink N a n) :
    v ∈ pinnedContourLayers S L ↔ ∃ x ∈ S, v ∈ pinnedContourLayers {x} L := by
  classical
  induction L generalizing v with
  | zero => simpa only [pinnedContourLayers,Finset.mem_singleton] using
      (show v ∈ S ↔ ∃ x ∈ S, v = x from ⟨fun h => ⟨v,h,rfl⟩,fun ⟨_,hx,eq⟩ => eq ▸ hx⟩)
  | succ L ih =>
    change v ∈ pinnedContourGrow (pinnedContourLayers S L) ↔
      ∃ x ∈ S, v ∈ pinnedContourGrow (pinnedContourLayers {x} L)
    constructor
    · intro hv
      rcases Finset.mem_union.mp hv with old|fresh
      · obtain ⟨x,hx,hv⟩ := (ih v).mp old
        exact ⟨x,hx,Finset.mem_union_left _ hv⟩
      · obtain ⟨_,i,vi,u,ui,on⟩ := Finset.mem_filter.mp fresh
        obtain ⟨x,hx,ux⟩ := (ih u).mp on
        exact ⟨x,hx,Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,vi,u,ui,ux⟩)⟩
    · rintro ⟨x,hx,hv⟩
      rcases Finset.mem_union.mp hv with old|fresh
      · exact Finset.mem_union_left _ ((ih v).mpr ⟨x,hx,old⟩)
      · obtain ⟨_,i,vi,u,ui,ux⟩ := Finset.mem_filter.mp fresh
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,vi,u,ui,(ih u).mpr ⟨x,hx,ux⟩⟩)

/-- Every different fine slot has a different initial occurrence.
A slot reached from a common seed contributes no relative cut. -/
theorem pinned_grown_cut_diff_owned
    (S T : Finset (PinnedLink N a n)) (L : ℕ) :
    pinnedContourLayers S L ∆ pinnedContourLayers T L ⊆ pinnedContourLayers (S ∆ T) L := by
  classical
  intro v hv
  rcases Finset.mem_symmDiff.mp hv with ⟨on,off⟩|⟨on,off⟩
  · obtain ⟨x,hx,reach⟩ := (mem_growing_cut_iff S L v).mp on
    have h : x ∉ T := fun ht => off ((mem_growing_cut_iff T L v).mpr ⟨x,ht,reach⟩)
    exact (mem_growing_cut_iff (S ∆ T) L v).mpr ⟨x,Finset.mem_symmDiff.mpr (Or.inl ⟨hx,h⟩),reach⟩
  · obtain ⟨x,hx,reach⟩ := (mem_growing_cut_iff T L v).mp on
    have h : x ∉ S := fun ht => off ((mem_growing_cut_iff S L v).mpr ⟨x,ht,reach⟩)
    exact (mem_growing_cut_iff (S ∆ T) L v).mpr ⟨x,Finset.mem_symmDiff.mpr (Or.inr ⟨hx,h⟩),reach⟩

private theorem pinned_single_seed_collar_card_le
    (x : PinnedLink N a n) (L : ℕ) (buffer : x.1.val+L ≤ N) :
    (pinnedContourLayers {x} L).card ≤ 3*(2*L+1)^4 := by
  classical
  let I := Fin (2*L+1)
  let Key := I × (Flat a → I) × Flat a
  let place (c : Key) : PinnedLink N a n :=
    (⟨(x.1.val+c.1.val-L) % (N+1),Nat.mod_lt _ (Nat.succ_pos N)⟩,
      x.2.1+fun i => ((c.2.1 i).val:Per n)-(L:Per n),c.2.2)
  have cover : pinnedContourLayers {x} L ⊆ Finset.univ.image place := by
    intro y hy
    obtain ⟨v,hv,before,after⟩ := pinned_contour_layers_time_witness {x} L y hy
    rw [Finset.mem_singleton] at hv
    subst v
    have start : ∀ v ∈ ({x}:Finset (PinnedLink N a n)), WilsonRowBox x.2.1 0 v.2.1 := by
      intro v hv
      rw [Finset.mem_singleton] at hv
      subst v
      exact ⟨0,by simp,by funext i; simp⟩
    obtain ⟨d,hd,rep⟩ := pinned_contour_layers_spatial_box {x} x.2.1 0 x.1.val start
      (by simp) L buffer y hy
    let tick : I := ⟨y.1.val+L-x.1.val,by omega⟩
    let shift (i : Flat a) : I := ⟨(d i+(L:ℤ)).toNat,by
      have h := abs_le.mp (hd i)
      simp only [Nat.zero_add] at h
      omega⟩
    refine Finset.mem_image.mpr ⟨(tick,shift,y.2.2),Finset.mem_univ _,?_⟩
    apply Prod.ext
    · apply Fin.ext
      change (x.1.val+tick.val-L)%(N+1) = y.1.val
      rw [show x.1.val+tick.val-L = y.1.val by dsimp [tick]; omega]
      exact Nat.mod_eq_of_lt y.1.isLt
    · apply Prod.ext
      · change x.2.1+(fun i => ((shift i).val:Per n)-(L:Per n)) = y.2.1
        rw [rep]
        apply congrArg (x.2.1 + ·)
        funext i
        have h := (abs_le.mp (hd i)).1
        simp only [Nat.zero_add] at h
        have int : ((shift i).val:ℤ) = d i+L := Int.toNat_of_nonneg (by omega)
        have cast := congrArg (fun k : ℤ => (k:Per n)) int
        simp only [Int.cast_natCast,Int.cast_add] at cast
        rw [cast,add_sub_cancel_right]
      · rfl
  have size : Fintype.card Key = 3*(2*L+1)^4 := by
    simp only [Key,I,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,card_flat]
    ring
  exact (Finset.card_le_card cover).trans
    (Finset.card_image_le.trans (Finset.card_univ.trans size).le)

/-- Fixed local shifts inflate the relative roster only polynomially
in collar width, independent of the fine torus and history sizes. -/
theorem pinned_grown_cut_diff_card_le
    (S T : Finset (PinnedLink N a n)) (L : ℕ)
    (buffer : ∀ x ∈ S ∆ T, x.1.val+L ≤ N) :
    (pinnedContourLayers S L ∆ pinnedContourLayers T L).card ≤
      (S ∆ T).card*(3*(2*L+1)^4) := by
  classical
  have eq : pinnedContourLayers (S ∆ T) L =
      (S ∆ T).biUnion (fun x => pinnedContourLayers {x} L) := by
    ext v
    rw [mem_growing_cut_iff,Finset.mem_biUnion]
  refine (Finset.card_le_card (pinned_grown_cut_diff_owned S T L)).trans ?_
  rw [eq]
  exact Finset.card_biUnion_le_card_mul _ _ _ fun x hx =>
    pinned_single_seed_collar_card_le x L (buffer x hx)

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped ENNReal BigOperators symmDiff

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

private theorem native_cut_acceptance_debit_le (x y : ℝ) :
    max (min 1 (Real.exp (-x)) - min 1 (Real.exp (-y))) 0 ≤
      min 1 (Real.exp (-x))*max (y-x) 0 := by
  let p := min 1 (Real.exp (-x))
  let q := min 1 (Real.exp (-y))
  let d := max (y-x) 0
  have p0 : 0 ≤ p := le_min zero_le_one (Real.exp_nonneg _)
  have d0 : 0 ≤ d := le_max_right _ _
  have exp1 : Real.exp (-d) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr d0)
  have le : p*Real.exp (-d) ≤ q := by
    apply le_min
    · exact (mul_le_of_le_one_left (Real.exp_nonneg _) (min_le_left _ _)).trans exp1
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_nonneg _)).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [le_max_left (y-x) 0])
  change max (p-q) 0 ≤ p*d
  have step := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-d)) p0
  exact max_le (by linarith only [le,step]) (mul_nonneg p0 d0)

/-- The fast/slow Pisot count pays the loss of common mass between
the two complete cuts against any bounded survivor. Shared portions
cancel first. Both likelihoods still include every exterior face. -/
theorem pisot_refined_complete_exterior_survivor_debit
    (sigma : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (a : Axis) (E : Finset (Edge Cover)) :
    ∀ ε : ℝ, 0 < ε → ∃ depth, ∀ m ≥ depth,
      ∃ (t : Cover) (limit : ℕ), ∀ (n : Side) (N : ℕ),
        2 ≤ n.val → limit ≤ N → N < n.val →
        let Chart := nativeRailAddresses a n N t (pisotRefinedCoverEdges sigma m E)
        ∃ (B : Finset (PinnedLink N a n)) (F : HeldShellForest B),
          ∀ (seed : Finset (PinnedLink N a n)) (M : ℕ),
            (∀ e : Tile a n, (0,e) ∉ pinnedContourLayers seed M) →
            ∀ {β : ℝ}, 1 ≤ β →
              let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
              let H := F.frameSupport
              let U := F.onFrameSupport.frame
              let L k := nativeFreeLayerCut H seed k
              let R k := (pinnedContourLayers seed k ∪ (pinnedContourLayers seed (k+1) ∩ Chart)) \ H
              let A (S : Finset (PinnedLink N a n)) := selectedShellLogAction β (H ∪ S)
                (extendHeldShellFrame Finset.subset_union_left U)
              let p (S : Finset (PinnedLink N a n)) (z : PairedHistory N a n) :=
                min 1 (Real.exp (-A S z))
              ∀ W : ℕ → PairedHistory N a n → ℝ,
                (∀ k < M, BM (W k)) → (∀ k z, 0 ≤ W k z) → (∀ k z, W k z ≤ 1) →
                (∑ k ∈ Finset.range M, ∫ z,W k z*max (p (L k) z-p (R k) z) 0 ∂μ) ≤ ε*lambda^m := by
  intro ε ε0
  obtain ⟨depth,place⟩ := pisot_refined_complete_exterior_recut_cost sigma pisot irreducible lengths a E ε ε0
  refine ⟨depth,fun m hm => ?_⟩
  obtain ⟨t,limit,atScale⟩ := place m hm
  refine ⟨t,limit,fun n N hn large inside => ?_⟩
  obtain ⟨B,F,bill⟩ := atScale n N hn large inside
  intro Chart
  refine ⟨B,F,fun seed M safe β hβ => ?_⟩
  intro μ H U L R A p W wb w0 w1
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability (zero_le_one.trans hβ) N
  have aB (S) : BM (A S) :=
    bm_of_selected_shell_frame _ _
      (extend_held_shell_frame_measurable _ _ F.onFrameSupport.continuous_frame.measurable)
      _ (pinned_contour_joint_log_action_continuous (zero_le_one.trans hβ) _)
  have pB (S) : BM (p S) :=
    ⟨measurable_const.min (aB S).1.neg.exp,1,fun z =>
      (abs_of_nonneg (le_min zero_le_one (Real.exp_nonneg _))).trans_le (min_le_left _ _)⟩
  have absCost (k : ℕ) : BM (fun z => |A (R k) z-A (L k) z|) := by
    obtain ⟨D,cap⟩ := ((aB (R k)).sub (aB (L k))).2
    exact ⟨((aB (R k)).1.sub (aB (L k)).1).abs,D,fun z => by
      simpa only [abs_abs] using cap z⟩
  have debit (k : ℕ) : BM (fun z => max (p (L k) z-p (R k) z) 0) := by
    obtain ⟨D,cap⟩ := ((pB (L k)).sub (pB (R k))).2
    refine ⟨((pB (L k)).1.sub (pB (R k)).1).max measurable_const,D,fun z => ?_⟩
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (cap z)) ((abs_nonneg _).trans (cap z))
  have term (k : ℕ) (hk : k ∈ Finset.range M) :
      (∫ z,W k z*max (p (L k) z-p (R k) z) 0 ∂μ) ≤
        ∫ z,p (L k) z*|A (R k) z-A (L k) z| ∂μ := by
    apply integral_mono ((wb k (Finset.mem_range.mp hk)).mul (debit k)).int
      ((pB (L k)).mul (absCost k)).int
    intro z
    exact (mul_le_of_le_one_left (le_max_right _ _) (w1 k z)).trans
      ((native_cut_acceptance_debit_le (A (L k) z) (A (R k) z)).trans
        (mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _))
          (le_min zero_le_one (Real.exp_nonneg _))))
  exact (Finset.sum_le_sum term).trans (bill seed M safe hβ)

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open PisotSpec.Subst PisotSpec.OrderedResidueSupport PisotSpec.LevelBalance
open scoped BigOperators Quaternion

noncomputable section

private theorem positive_cover_receipt_reads (b : Cover) (w : List Axis) :
    coverReturnReadLinks b (positiveWalk w) =
      List.ofFn (fun i : Fin w.length => ((exchangeOccurrence b w i).2,(exchangeOccurrence b w i).1)) := by
  induction w generalizing b with
  | nil => simp [positiveWalk,coverReturnReadLinks]
  | cons a w ih =>
    simp only [positiveWalk,List.map_cons,coverReturnReadLinks,List.ofFn_succ,Step.vec_pos]
    change (b,a) :: coverReturnReadLinks (b+step a) (positiveWalk w) = _
    rw [ih]
    congr 1
    · simp [exchangeOccurrence,cut,ab_nil,List.getD]
    · apply congrArg List.ofFn
      funext i
      simp [exchangeOccurrence,cut,List.take_succ_cons,ab_cons,List.getD,add_assoc]
      funext j
      simp [step_apply,Pi.single_apply]

private theorem positive_cover_receipt_product (U : CoverConfig SUtwo) (b : Cover) (w : List Axis) :
    travel U b (positiveWalk w) = ((coverReturnReadLinks b (positiveWalk w)).map U).prod := by
  induction w generalizing b with
  | nil => rfl
  | cons a w ih =>
    simp only [positiveWalk,List.map_cons,travel,
      coverReturnReadLinks,Step.used,posDir,Bool.false_eq_true,if_false,List.prod_cons]
    exact congrArg (U (b,a)*·) (ih (b+step a))

private theorem positive_cover_receipt_stop (b : Cover) (w : List Axis) :
    stop b (positiveWalk w) = b+ab w := by
  induction w generalizing b with
  | nil => simp [positiveWalk,stop,ab_nil]
  | cons a w ih =>
    change stop (b+step a) (positiveWalk w) = b+ab (a::w)
    rw [ih,ab_cons,add_assoc]
    congr 2

private theorem positive_receipt_index (b : Cover) (u v : List Axis)
    (i j : ℕ) (hi : i ≤ u.length) (hj : j ≤ v.length)
    (eq : (exchangeOccurrence b u i).2 = (exchangeOccurrence b v j).2) : i = j := by
  have cuts : cut u i = cut v j := add_left_cancel eq
  have cu := total_cut u i hi
  have cv := total_cut v j hj
  rw [cuts,cv] at cu
  exact_mod_cast cu.symm

private theorem positive_cover_receipt_reads_nodup (b : Cover) (w : List Axis) :
    (coverReturnReadLinks b (positiveWalk w)).Nodup := by
  rw [positive_cover_receipt_reads,List.nodup_ofFn]
  intro i j h
  exact Fin.ext (positive_receipt_index b w w i j i.isLt.le j.isLt.le (congrArg Prod.fst h))

private def receiptTestField (x : Edge Cover) : CoverConfig SUtwo := by
  classical
  exact fun e => if e = x then centralNegative else 1

private theorem receipt_test_absent (x : Edge Cover) (b : Cover) (w : Walk)
    (off : x ∉ coverReturnReadLinks b w) : travel (receiptTestField x) b w = 1 := by
  induction w generalizing b with
  | nil => rfl
  | cons s w ih =>
    have he : s.used b ≠ x := fun h => off (h ▸ List.mem_cons_self ..)
    have ht : x ∉ coverReturnReadLinks (b+s.vec) w := fun h => off (List.mem_cons_of_mem _ h)
    rw [travel,ih _ ht]
    simp [Step.read,receiptTestField,he]

private theorem receipt_test_once (x : Edge Cover) (L : List (Edge Cover))
    (unique : L.Nodup) (on : x ∈ L) : (L.map (receiptTestField x)).prod = centralNegative := by
  induction L with
  | nil => simp at on
  | cons d L ih =>
    rw [List.nodup_cons] at unique
    by_cases eq : d = x
    · subst d
      have rest : (L.map (receiptTestField x)).prod = 1 :=
        List.prod_eq_one (fun g hg => by
          obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
          simp [receiptTestField,show u ≠ x from fun e => unique.1 (e ▸ hu)])
      simp [receiptTestField,rest]
    · have tail : x ∈ L := (List.mem_cons.mp on).resolve_left (Ne.symm eq)
      simp [receiptTestField,eq,ih unique.2 tail]

/-- For a closed pair of positive routes, every unmatched ordered
occurrence must be read by one of the paying plaquettes. Detect it
by evaluating the Wilson inequality on the field supported at that
single address. The occurrence index is recovered from its position. -/
theorem ordered_defects_card_le_receipt_reads
    (b : Cover) (u v : List Axis)
    (close : stop b (positiveWalk u) = stop b (positiveWalk v))
    (cells : List (Cover × Axis × Axis))
    (pay : ∀ U : CoverConfig SUtwo,
      returnChord (travel U b (positiveWalk u ++ reverse (positiveWalk v))) 1 ≤
        (cells.map fun c => returnChord (travel U c.1 (square c.2.1 c.2.2)) 1).sum) :
    ((Finset.range u.length).filter fun i => exchangeOccurrence b u i ≠
      exchangeOccurrence b v i).card ≤ 4*cells.length := by
  classical
  let bad := (Finset.range u.length).filter fun i =>
    exchangeOccurrence b u i ≠ exchangeOccurrence b v i
  let address (i : ℕ) : Edge Cover :=
    ((exchangeOccurrence b u i).2,(exchangeOccurrence b u i).1)
  let read (c : Cover × Axis × Axis) := coverReturnReadLinks c.1 (square c.2.1 c.2.2)
  let roster := cells.toFinset.biUnion fun c => (read c).toFinset
  have image : bad.image address ⊆ roster := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    have li := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have ne := (Finset.mem_filter.mp hi).2
    have own : address i ∈ coverReturnReadLinks b (positiveWalk u) := by
      rw [positive_cover_receipt_reads,List.mem_ofFn']
      exact ⟨⟨i,li⟩,rfl⟩
    have off : address i ∉ coverReturnReadLinks b (positiveWalk v) := by
      rw [positive_cover_receipt_reads,List.mem_ofFn']
      rintro ⟨j,hj⟩
      have day : j.val = i :=
        positive_receipt_index b v u j i j.isLt.le li.le (congrArg Prod.fst hj)
      have eq : exchangeOccurrence b v j = exchangeOccurrence b u i :=
        Prod.ext (congrArg Prod.snd hj) (congrArg Prod.fst hj)
      apply ne
      rw [day] at eq
      exact eq.symm
    by_contra! none
    have live := pay (receiptTestField (address i))
    rw [travel_append,close,travel_reverse,receipt_test_absent _ _ _ off,inv_one,mul_one,
      positive_cover_receipt_product,receipt_test_once _ _ (positive_cover_receipt_reads_nodup b u) own] at live
    have absent (c : Cover × Axis × Axis) (hc : c ∈ cells) :
        address i ∉ read c := fun h =>
      none (Finset.mem_biUnion.mpr ⟨c,List.mem_toFinset.mpr hc,List.mem_toFinset.mpr h⟩)
    have zeros : (cells.map fun c => returnChord (travel (receiptTestField (address i)) c.1
        (square c.2.1 c.2.2)) 1).sum = 0 := by
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hz
      rw [receipt_test_absent _ _ _ (absent c hc)]
      simp [returnChord]
    rw [zeros,returnChord,lift_centralNegative,Orient.lift_one] at live
    have real : ((-1:ℍ[ℝ])-1).re = -2 := by simp; norm_num
    have norm := norm_eq_zero.mp (le_antisymm live (norm_nonneg _))
    rw [norm] at real
    norm_num at real
  have inj : Set.InjOn address (bad : Set ℕ) := by
    intro i hi j hj eq
    exact positive_receipt_index b u u i j
      (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).1).le
      (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).1).le (congrArg Prod.fst eq)
  have rosterSize : roster.card ≤ cells.toFinset.card*4 := by
    apply Finset.card_biUnion_le_card_mul
    intro c _
    exact (List.toFinset_card_le (read c)).trans (by rfl)
  calc
    _ = (bad.image address).card := (Finset.card_image_of_injOn inj).symm
    _ ≤ roster.card := Finset.card_le_card image
    _ ≤ cells.toFinset.card*4 := rosterSize
    _ ≤ _ := (Nat.mul_le_mul_right _ (List.toFinset_card_le cells)).trans_eq (Nat.mul_comm _ _)

private theorem refine_positive_receipt_word (σ : PisotSpec.Subst 4) (m : ℕ) (u : List Axis) :
    refineReturnWalk (substitutionReturnPath σ m) (positiveWalk u) =
      positiveWalk (u.flatMap (σ.iter m)) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change substitutionReturnPath σ m a ++ refineReturnWalk (substitutionReturnPath σ m) (positiveWalk u) = _
    rw [ih,List.flatMap_cons]
    exact List.map_append.symm

/-- The same block size as the Pisot return filling gives geometric
decay for the actual ordered defects of every balanced pair.
There is no conversion of holonomy size into a defect count of a
sampled field. The receipt inequality is tested on all fields. -/
theorem pisot_geometric_ordered_defects (σ : PisotSpec.Subst 4)
    {lambda : ℝ} {ell : Fin 4 → ℝ} (pisot : PisotSpec.IsPisotPoly σ.mat.charpoly lambda)
    (irr : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : σ.LengthVec lambda ell) :
    ∃ k : ℕ, 0 < k ∧ ∀ (b : Cover) (u v : List Axis), ab u = ab v →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
        let w := u.flatMap (σ.iter m)
        let z := v.flatMap (σ.iter m)
        let d := (σ.mat^m).mulVec b
        (((Finset.range w.length).filter fun i => exchangeOccurrence d w i ≠
          exchangeOccurrence d z i).card : ℝ)/lambda^m ≤ C*(1/2)^(m/k) := by
  classical
  obtain ⟨k,hk,cert⟩ := pisot_geometric_return_receipts σ pisot irr lengths
  refine ⟨k,hk,?_⟩
  intro b u v balanced
  have close : stop b (positiveWalk u) = stop b (positiveWalk v) := by
    rw [positive_cover_receipt_stop,positive_cover_receipt_stop,balanced]
  let route := positiveWalk u ++ reverse (positiveWalk v)
  have loop : stop b route = b := by
    rw [stop_append,close,reverse_stop]
  obtain ⟨C,all⟩ := cert b route loop
  refine ⟨4*(C:ℝ),by positivity,fun m => ?_⟩
  intro w z d
  obtain ⟨cells,cap,pay⟩ := all m
  have bal : ab w = ab z := by
    simp only [w,z,ab_flatMap_iter,balanced]
  have closes : stop d (positiveWalk w) = stop d (positiveWalk z) := by
    rw [positive_cover_receipt_stop,positive_cover_receipt_stop,bal]
  have order : refineReturnWalk (substitutionReturnPath σ m) route =
      positiveWalk w++reverse (positiveWalk z) := by
    simp only [route,refine_return_append,refine_return_reverse,refine_positive_receipt_word,w,z]
  simp_rw [order] at pay
  have count := ordered_defects_card_le_receipt_reads d w z closes cells pay
  have bound := div_le_div_of_nonneg_right (show
    (((Finset.range w.length).filter fun i => exchangeOccurrence d w i ≠
      exchangeOccurrence d z i).card : ℝ) ≤ 4*(cells.length:ℝ) by exact_mod_cast count)
    (pow_nonneg (zero_lt_one.trans pisot.2.1).le m)
  rw [mul_div_assoc] at bound
  exact bound.trans ((mul_le_mul_of_nonneg_left cap (by norm_num)).trans_eq (by ring))

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped ENNReal BigOperators symmDiff Quaternion

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

private theorem framed_relative_cut_bare_thermal
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (H R : Finset (PinnedLink N a n))
    (U : ShellInteriorField H → Thread SUtwo a n) (Um : Measurable U)
    (buffer : ∀ e : Tile a n, (Fin.last N,e) ∉ R) :
    (∫ z,|heldFramedMaskAction β H U R z| ∂wilsonStationaryPairPathLaw β N) ≤
      (R.card:ℝ)*(pinnedIncidentCapacity a:ℝ)*(128*β+8*wilsonVacuumLocalThermalConstant a) := by
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability (zero_le_one.trans hβ) N
  have one (v) (z : PairedHistory N a n) : (framedMaskChord H R U v z)^2 ≤ 4 := by
    classical
    unfold framedMaskChord
    split_ifs
    · let q := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
      change ‖(Orient.lift (pinnedHistoryLink q.1 q.2 v).2 : ℍ[ℝ]) -
        Orient.lift (pinnedHistoryLink q.1 q.2 v).1‖^2 ≤ 4
      have h : ‖(Orient.lift (pinnedHistoryLink q.1 q.2 v).2 : ℍ[ℝ]) -
          Orient.lift (pinnedHistoryLink q.1 q.2 v).1‖ ≤ 2 := by
        simpa only [Orient.lift_norm,one_add_one_eq_two] using
          norm_sub_le (Orient.lift ((pinnedHistoryLink q.1 q.2 v).2) : ℍ[ℝ])
            (Orient.lift ((pinnedHistoryLink q.1 q.2 v).1) : ℍ[ℝ])
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by norm_num)
    · norm_num
  have heat (v) : β*(∫ z,(framedMaskChord H R U v z)^2 ∂μ) ≤ 4*β := by
    have h := integral_mono (μ := μ) (framed_mask_chord_sq_bm H R U Um v).int
      (integrable_const (4:ℝ)) (one v)
    simp only [integral_const,probReal_univ,one_smul] at h
    exact (mul_le_mul_of_nonneg_left h (zero_le_one.trans hβ)).trans_eq (mul_comm _ _)
  have core := framed_mask_action_le_sparse_thermal hn hβ (by norm_num : (0:ℝ)<1)
    H R ∅ buffer U Um (fun v hv => (Finset.notMem_empty v hv).elim) (4*β) (by positivity)
    (fun v _ => heat v)
  simp only [Finset.sdiff_empty,inv_one] at core
  exact core.trans_eq (by ring)

/-- A pair of complete shifted cuts pays its relative action out of the
changed incoming occurrences. The budget includes every straddling
face of the resulting relative mask, with the original survivor and
common density. Its coefficient is independent of the ambient volume. -/
theorem paired_shift_recut_debit_le_seed_diff
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (H S T : Finset (PinnedLink N a n)) (L : ℕ)
    (U : ShellInteriorField H → Thread SUtwo a n) (Um : Measurable U)
    (past : ∀ x ∈ S ∪ T, L < x.1.val)
    (future : ∀ x ∈ S ∆ T, x.1.val+L < N)
    (W : PairedHistory N a n → ℝ) (wb : BM W)
    (_w0 : ∀ z, 0 ≤ W z) (w1 : ∀ z, W z ≤ 1) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let E := pinnedContourLayers S L \ H
    let F := pinnedContourLayers T L \ H
    let A := heldFramedMaskAction β H U
    let p (z : PairedHistory N a n) := min 1 (Real.exp (-A E z))
    (∫ z,W z*p z*max (A F z-A E z) 0 ∂μ) ≤
      ((S ∆ T).card:ℝ)*(3*(2*(L:ℝ)+1)^4)*(pinnedIncidentCapacity a:ℝ)*
        (128*β+8*wilsonVacuumLocalThermalConstant a) := by
  classical
  intro μ E F A p
  let D := E ∆ F
  let X := exchangeHeldFramedLinks H U E
  have β0 := zero_le_one.trans hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  have subset : D ⊆ pinnedContourLayers S L ∆ pinnedContourLayers T L := by
    intro v hv
    simp only [D,E,F,Finset.mem_symmDiff,Finset.mem_sdiff] at hv ⊢
    tauto
  have dtop (e : Tile a n) : (Fin.last N,e) ∉ D := by
    intro h
    have k := pinned_grown_cut_diff_owned S T L (subset h)
    obtain ⟨v,hv,t,_⟩ := pinned_contour_layers_time_witness (S ∆ T) L (Fin.last N,e) k
    have lt := future v hv
    simp only [Fin.val_last] at t
    omega
  have dleft (B : Finset (PinnedLink N a n)) (h : B ⊆ S∪T) (e : Tile a n) :
      (0,e) ∉ pinnedContourLayers B L \ H := by
    intro hit
    obtain ⟨v,hv,_,t⟩ := pinned_contour_layers_time_witness B L (0,e) (Finset.mem_sdiff.mp hit).1
    have lt := past v (h hv)
    simp only [Fin.val_zero,zero_add] at t
    omega
  have eH : Disjoint E H := Finset.disjoint_left.mpr fun _ hx hh => (Finset.mem_sdiff.mp hx).2 hh
  have fH : Disjoint F H := Finset.disjoint_left.mpr fun _ hx hh => (Finset.mem_sdiff.mp hx).2 hh
  have eq := held_framed_recut_on_weighted_common β0 H E F U Um eH fH
    (dleft S Finset.subset_union_left) (dleft T Finset.subset_union_right) W wb.1
    (fun x => max x 0) (measurable_id.max measurable_const)
  rw [eq]
  have dp (z) : 0 ≤ p z := le_min zero_le_one (Real.exp_nonneg _)
  have pB : BM p := ⟨measurable_const.min (held_framed_mask_action_bm β0 H U Um E).1.neg.exp,1,
    fun z => (abs_of_nonneg (dp z)).trans_le (min_le_left _ _)⟩
  have wB : BM (fun z => W (X z)) := Replica.bm_comp wb
    (exchange_held_framed_links_preserving β0 H U Um E).measurable
  have aB := held_framed_mask_action_bm β0 H U Um D
  obtain ⟨K,cap⟩ := aB.2
  have ab : BM (fun z => |A D z|) :=
    ⟨aB.1.abs,K,fun z => by rw [abs_abs]; exact cap z⟩
  have pb : BM (fun z => max (A D z) 0) := ⟨aB.1.max measurable_const,K,fun z => by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (cap z)) ((abs_nonneg _).trans (cap z))⟩
  have cost : (∫ z,W (X z)*p z*max (A D z) 0 ∂μ) ≤ ∫ z,|A D z| ∂μ := by
    apply integral_mono ((wB.mul pB).mul pb).int ab.int
    intro z
    have h : W (X z)*p z ≤ 1 :=
      (mul_le_of_le_one_left (dp z) (w1 _)).trans (min_le_left _ _)
    exact (mul_le_of_le_one_left (le_max_right _ _) h).trans
      (max_le (le_abs_self _) (abs_nonneg _))
  have count : (D.card:ℝ) ≤ ((S ∆ T).card:ℝ)*(3*(2*(L:ℝ)+1)^4) := by
    exact_mod_cast (Finset.card_le_card subset).trans
      (pinned_grown_cut_diff_card_le S T L (fun x hx => (future x hx).le))
  have heat0 : 0 ≤ wilsonVacuumLocalThermalConstant a := by
    unfold wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  calc
    _ ≤ ∫ z,|A D z| ∂μ := cost
    _ ≤ _ := (framed_relative_cut_bare_thermal hn hβ H D U Um dtop).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right count (by positivity)) (by positivity))

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open PisotSpec.Subst PisotSpec.OrderedResidueSupport PisotSpec.LevelBalance
open scoped BigOperators symmDiff ENNReal

noncomputable section

private theorem native_rail_symmetric_difference_subset
    (a : Axis) (n : Side) (N : ℕ) (t : Cover) (E F : Finset (Edge Cover)) :
    nativeRailAddresses a n N t E ∆ nativeRailAddresses a n N t F ⊆
      nativeRailAddresses a n N t (E ∆ F) := by
  classical
  intro v h
  unfold nativeRailAddresses at *
  rcases Finset.mem_symmDiff.mp h with ⟨on,off⟩|⟨on,off⟩
  · obtain ⟨e,he,whereMem⟩ := Finset.mem_biUnion.mp on
    exact Finset.mem_biUnion.mpr ⟨e,Finset.mem_symmDiff.mpr
      (Or.inl ⟨he,fun hf => off (Finset.mem_biUnion.mpr ⟨e,hf,whereMem⟩)⟩),whereMem⟩
  · obtain ⟨e,he,whereMem⟩ := Finset.mem_biUnion.mp on
    exact Finset.mem_biUnion.mpr ⟨e,Finset.mem_symmDiff.mpr
      (Or.inr ⟨he,fun hf => off (Finset.mem_biUnion.mpr ⟨e,hf,whereMem⟩)⟩),whereMem⟩

/-- Image the two words into the physical chart only after matching
their ordered reads. Projection can only reduce the defect count. -/
theorem native_rail_seed_diff_card_le_ordered_defects
    (a : Axis) (n : Side) (N : ℕ) (t b : Cover) (u v : List Axis) (same : u.length = v.length) :
    (nativeRailAddresses a n N t (railReferenceLinks a b u) ∆
      nativeRailAddresses a n N t (railReferenceLinks a b v)).card ≤
      2*((Finset.range u.length).filter fun i => exchangeOccurrence b u i ≠
        exchangeOccurrence b v i).card := by
  classical
  let D := (Finset.range u.length).filter fun i => exchangeOccurrence b u i ≠ exchangeOccurrence b v i
  have oneSide (w z : List Axis) (equal : w.length = z.length) :
      railReferenceLinks a b w \ railReferenceLinks a b z ⊆
        ((Finset.range w.length).filter fun i => exchangeOccurrence b w i ≠
          exchangeOccurrence b z i).image (railOccurrenceEdge b w) := by
    intro e he
    obtain ⟨inW,off⟩ := Finset.mem_sdiff.mp he
    obtain ⟨mem,spatial⟩ := Finset.mem_filter.mp inW
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mem
    refine Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt,?_⟩,rfl⟩
    intro eq
    apply off
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨⟨i.val,equal ▸ i.isLt⟩,Finset.mem_univ _,congrArg (fun q => (q.2,q.1)) eq.symm⟩,spatial⟩
  have rev : ((Finset.range v.length).filter fun i => exchangeOccurrence b v i ≠
      exchangeOccurrence b u i) = D := by
    simp only [D,← same,ne_comm]
  have subset : railReferenceLinks a b u ∆ railReferenceLinks a b v ⊆
      D.image (railOccurrenceEdge b u) ∪ D.image (railOccurrenceEdge b v) := by
    have right := oneSide v u same.symm
    rw [rev] at right
    intro e he
    exact (Finset.mem_symmDiff.mp he).elim
      (fun h => Finset.mem_union_left _ (oneSide u v same (Finset.mem_sdiff.mpr h)))
      (fun h => Finset.mem_union_right _ (right (Finset.mem_sdiff.mpr h)))
  refine (Finset.card_le_card (native_rail_symmetric_difference_subset a n N t _ _)).trans
    ((native_rail_addresses_card_le a n N t _).trans ((Finset.card_le_card subset).trans ?_))
  change (D.image (railOccurrenceEdge b u) ∪ D.image (railOccurrenceEdge b v)).card ≤ 2*D.card
  exact (Finset.card_union_le _ _).trans
    ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans_eq (by omega))

/-- The full relative Wilson debit of both shifted rail cuts obeys
the geometric Pisot rate. The coupling and the collar width occur
only in an explicit polynomial prefactor. The original survivor
weight stays in the integral. -/
theorem pisot_shifted_rail_recut_debit_geometric
    (sigma : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) :
    ∃ k : ℕ, 0 < k ∧ ∀ (b : Cover) (u v : List Axis), ab u = ab v →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ m L : ℕ, ∀ (a : Axis) (n : Side) (N : ℕ) (t : Cover),
        let w := u.flatMap (sigma.iter m)
        let z := v.flatMap (sigma.iter m)
        let d := (sigma.mat^m).mulVec b
        let S := nativeRailAddresses a n N t (railReferenceLinks a d w)
        let T := nativeRailAddresses a n N t (railReferenceLinks a d z)
        ∀ (_hn : 2 ≤ n.val) {β : ℝ} (_hβ : 1 ≤ β)
          (H : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n),
          Measurable U →
          (∀ x ∈ S ∪ T, L < x.1.val) →
          (∀ x ∈ S ∆ T, x.1.val+L < N) →
          ∀ W : PairedHistory N a n → ℝ, BM W → (∀ x, 0 ≤ W x) → (∀ x, W x ≤ 1) →
            let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
            let E := pinnedContourLayers S L \ H
            let F := pinnedContourLayers T L \ H
            let A := heldFramedMaskAction β H U
            let p (x : PairedHistory N a n) := min 1 (Real.exp (-A E x))
            (∫ x,W x*p x*max (A F x-A E x) 0 ∂μ)/lambda^m ≤
              C*(1/2)^(m/k)*(3*(2*(L:ℝ)+1)^4)*(pinnedIncidentCapacity a:ℝ)*
                (128*β+8*wilsonVacuumLocalThermalConstant a) := by
  classical
  obtain ⟨k,k0,cert⟩ := pisot_geometric_ordered_defects sigma pisot irr lengths
  refine ⟨k,k0,?_⟩
  intro b u v bal
  obtain ⟨C,C0,pay⟩ := cert b u v bal
  refine ⟨2*C,by positivity,?_⟩
  intro m L a n N t w z d S T hn β hβ H U Um past future W wb w0 w1 μ E F A p
  have hb := zero_lt_one.trans pisot.2.1
  have wlen : w.length = z.length := by
    have h := total_cut w w.length le_rfl
    have h' := total_cut z z.length le_rfl
    have equal : ab w = ab z := by simp only [w,z,ab_flatMap_iter,bal]
    simp only [cut,List.take_length] at h h'
    rw [equal,h'] at h
    exact_mod_cast h.symm
  have slots := native_rail_seed_diff_card_le_ordered_defects a n N t d w z wlen
  have count : ((S ∆ T).card:ℝ)/lambda^m ≤ 2*C*(1/2)^(m/k) := by
    refine (div_le_div_of_nonneg_right (show ((S ∆ T).card:ℝ) ≤
      2*(((Finset.range w.length).filter fun i => exchangeOccurrence d w i ≠
        exchangeOccurrence d z i).card:ℝ) by exact_mod_cast slots) (pow_pos hb _).le).trans ?_
    rw [mul_div_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (pay m) (by norm_num)
  have floor := paired_shift_recut_debit_le_seed_diff hn hβ H S T L U Um past future W wb w0 w1
  have heat0 : 0 ≤ wilsonVacuumLocalThermalConstant a := by
    unfold wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  have factor (r : ℝ) :
      r*(3*(2*(L:ℝ)+1)^4)*(pinnedIncidentCapacity a:ℝ)*
        (128*β+8*wilsonVacuumLocalThermalConstant a)/lambda^m =
      (r/lambda^m)*(3*(2*(L:ℝ)+1)^4)*(pinnedIncidentCapacity a:ℝ)*
        (128*β+8*wilsonVacuumLocalThermalConstant a) := by ring
  refine (div_le_div_of_nonneg_right floor (pow_pos hb _).le).trans ?_
  rw [factor]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right count (by positivity)) (by positivity)) (by positivity)

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open Filter
open scoped Topology

/-- A geometric receipt rate beats any polynomial even when the
contracting block is only applied every k refinements. -/
theorem polynomial_mul_pisot_block_decay (k p : ℕ) (k0 : 0 < k) :
    Tendsto (fun m : ℕ => ((m:ℝ)+1)^p*(1/2:ℝ)^(m/k)) atTop (𝓝 0) := by
  have base := (tendsto_pow_const_mul_const_pow_of_lt_one p (by norm_num : 0 ≤ (1/2:ℝ))
      (by norm_num : (1/2:ℝ) < 1)).comp (tendsto_add_atTop_nat 1)
  have step : Tendsto (fun m : ℕ => ((m:ℝ)+1)^p*(1/2:ℝ)^m) atTop (𝓝 0) := by
    suffices (fun m : ℕ => ((m:ℝ)+1)^p*(1/2:ℝ)^m) =
        fun m : ℕ => (2:ℝ)*(((m+1:ℕ):ℝ)^p*(1/2:ℝ)^(m+1)) by
      rw [this]
      simpa only [mul_zero,Function.comp_apply] using base.const_mul (2:ℝ)
    funext m
    rw [Nat.cast_add,Nat.cast_one,pow_succ]
    ring
  have bound (m : ℕ) : ((m:ℝ)+1)^p*(1/2:ℝ)^(m/k) ≤
      (k:ℝ)^p*(((m/k:ℕ):ℝ)+1)^p*(1/2:ℝ)^(m/k) := by
    have h : m+1 ≤ k*(m/k+1) := by
      have euclid := Nat.mod_add_div m k
      have small := Nat.mod_lt m k0
      rw [Nat.mul_add,Nat.mul_one]
      omega
    have h' : (m:ℝ)+1 ≤ (k:ℝ)*(((m/k:ℕ):ℝ)+1) := by exact_mod_cast h
    rw [← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h' p) (by positivity)
  have cap := (step.comp (Nat.tendsto_div_const_atTop k0.ne')).const_mul ((k:ℝ)^p)
  have upper : Tendsto (fun m : ℕ => (k:ℝ)^p*(((m/k:ℕ):ℝ)+1)^p*(1/2:ℝ)^(m/k))
      atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply,mul_assoc] using cap
  exact squeeze_zero (fun _ => by positivity) bound upper

/-- The polynomial loss of thickening the two comparison cuts can be
included in the Perron-normalized debit without weakening its limit. -/
theorem shifted_cut_polynomial_debit_tendsto_zero
    (k d : ℕ) (k0 : 0 < k) (C B K : ℝ) (C0 : 0 ≤ C) (B0 : 0 ≤ B) (K0 : 0 ≤ K)
    (L : ℕ → ℕ) (β D : ℕ → ℝ)
    (Lbound : ∀ m, (L m:ℝ) ≤ B*((m:ℝ)+1)^d)
    (βbound : ∀ m, β m ≤ B*((m:ℝ)+1))
    (β0 : ∀ m, 0 ≤ β m)
    (D0 : ∀ m, 0 ≤ D m)
    (bill : ∀ m, D m ≤ C*(1/2)^(m/k)*(2*(L m:ℝ)+1)^4*(β m+K)) :
    Tendsto D atTop (𝓝 0) := by
  let A := C*(2*B+1)^4*(B+K)
  let power := d*4+1
  have cap (m : ℕ) : D m ≤ A*((m:ℝ)+1)^power*(1/2)^(m/k) := by
    let x := (m:ℝ)+1
    have x1 : 1 ≤ x := by unfold x; linarith only [Nat.cast_nonneg (α := ℝ) m]
    have x0 := zero_le_one.trans x1
    have L' : 2*(L m:ℝ)+1 ≤ (2*B+1)*x^d := by
      have h := mul_le_mul_of_nonneg_left (Lbound m) (show 0 ≤ (2:ℝ) by norm_num)
      have hx := one_le_pow₀ x1 (n := d)
      change 2*(L m:ℝ) ≤ 2*(B*x^d) at h
      linarith only [h,hx]
    have β' : β m+K ≤ (B+K)*x := by
      have h := mul_le_mul_of_nonneg_left x1 K0
      have b : β m ≤ B*x := βbound m
      nlinarith only [b,h]
    calc
      _ ≤ _ := bill m
      _ ≤ C*(1/2)^(m/k)*((2*B+1)*x^d)^4*((B+K)*x) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) L' 4) (by positivity))
          β' (add_nonneg (β0 m) K0) (by positivity)
      _ = _ := by dsimp only [A,x,power]; rw [pow_add,pow_one,mul_pow,← pow_mul ((m:ℝ)+1) d 4]; ring
  have zero := (polynomial_mul_pisot_block_decay k power k0).const_mul A
  have upper : Tendsto (fun m : ℕ => A*((m:ℝ)+1)^power*(1/2:ℝ)^(m/k)) atTop (𝓝 0) := by
    simpa only [mul_zero,mul_assoc] using zero
  exact squeeze_zero D0 cap upper

end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators Quaternion symmDiff

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

private theorem nonvacuum_support_card_le_four (i : PinnedInteraction N a n)
    (hi : i ≠ .inl ()) : (pinnedInteractionSupport i).card ≤ 4 := by
  have pair (t u : PinnedLink N a n) : ({t,u} : Finset (PinnedLink N a n)).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have face (f : SmallFace a n) :
      ({(f.1, f.2.val.1), (forward a f.1 f.2.val.1, f.2.val.2),
        (forward a f.1 f.2.val.2, f.2.val.1), (f.1, f.2.val.2)} : Finset (Tile a n)).card ≤ 4 := by
    have h := Finset.card_insert_le (f.1,f.2.val.1)
      ({(forward a f.1 f.2.val.1, f.2.val.2),
        (forward a f.1 f.2.val.2, f.2.val.1), (f.1,f.2.val.2)} : Finset (Tile a n))
    have k := Finset.card_insert_le (forward a f.1 f.2.val.1, f.2.val.2)
      ({(forward a f.1 f.2.val.2, f.2.val.1), (f.1,f.2.val.2)} : Finset (Tile a n))
    have l := Finset.card_insert_le (forward a f.1 f.2.val.2, f.2.val.1)
      ({(f.1,f.2.val.2)} : Finset (Tile a n))
    rw [Finset.card_singleton] at l
    omega
  rcases i with i | ⟨j,e|f|f⟩
  · cases i
    exact (hi rfl).elim
  · exact (pair _ _).trans (by decide)
  · exact Finset.card_image_le.trans (face f)
  · exact Finset.card_image_le.trans (face f)

private theorem vacuum_free_signed_cut_bound (hn : 2 ≤ n.val) {β : ℝ} (β0 : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (R : Finset (PinnedLink N a n))
    (vac : (.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractions R) :
    pinnedContourLogAction β p q R ≤ 24*β*(R.card:ℝ)*(pinnedIncidentCapacity a:ℝ) := by
  classical
  let S := pinnedCutInteractionsOffMatches ∅ R
  have roster : S ⊆ (pinnedCutInteractions R).filter
      (fun i => ∃ v ∈ pinnedInteractionSupport i, v ∈ R) := by
    intro i hi
    have hit := pinned_cut_off_matches_subset (∅ : Finset (PinnedLink N a n)) R hi
    exact Finset.mem_filter.mpr ⟨hit,(Finset.mem_filter.mp hit).2.1⟩
  have count : (S.card:ℝ) ≤ (R.card:ℝ)*(pinnedIncidentCapacity a:ℝ) := by
    exact_mod_cast (Finset.card_le_card roster).trans (pinned_incident_interactions_card R R vac)
  have each (i) (hi : i ∈ S) : pinnedOffMatchesPairCharge β p q ∅ i ≤ 24*β := by
    have live : i ≠ .inl () := fun h =>
      vac (h ▸ pinned_cut_off_matches_subset (∅ : Finset (PinnedLink N a n)) R hi)
    have support : ((pinnedInteractionSupport i).card:ℝ) ≤ 4 := by
      exact_mod_cast nonvacuum_support_card_le_four i live
    have chord (v : PinnedLink N a n) : pinnedOffMatchesChord p q ∅ v ^ 2 ≤ 4 := by
      have le : pinnedExchangeChord p q v ≤ 2 := by
        unfold pinnedExchangeChord
        simpa only [Orient.lift_norm,one_add_one_eq_two] using
          norm_sub_le (Orient.lift (pinnedHistoryLink p q v).2 : ℍ[ℝ])
            (Orient.lift (pinnedHistoryLink p q v).1 : ℍ[ℝ])
      have sq := pow_le_pow_left₀ (norm_nonneg _) le 2
      simpa [pinnedOffMatchesChord,pinnedExchangeChord, show (2:ℝ)^2 = 4 by norm_num] using sq
    have sum : (∑ v ∈ pinnedInteractionSupport i,pinnedOffMatchesChord p q ∅ v ^ 2) ≤ 16 := by
      calc
        _ ≤ ∑ _ ∈ pinnedInteractionSupport i, (4:ℝ) := Finset.sum_le_sum (fun v _ => chord v)
        _ = ((pinnedInteractionSupport i).card:ℝ)*4 := by rw [Finset.sum_const,nsmul_eq_mul]
        _ ≤ 16 := by linarith
    exact (pinned_off_matches_pair_charge_le_squared_members β0 hn p q ∅ i).trans
      ((mul_le_mul_of_nonneg_left sum (by positivity : 0 ≤ 3*β/2)).trans_eq (by ring))
  have off : (.inl () : PinnedInteraction N a n) ∉ S :=
    fun h => vac (pinned_cut_off_matches_subset ∅ R h)
  calc
    _ ≤ ∑ i ∈ S,pinnedOffMatchesPairCharge β p q ∅ i :=
      pinned_contour_action_le_off_matches_pairs β0 p q ∅ R (by simp) off
    _ ≤ ∑ _ ∈ S,24*β := Finset.sum_le_sum each
    _ = 24*β*(S.card:ℝ) := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ _ := (mul_le_mul_of_nonneg_left count (by positivity : 0 ≤ 24*β)).trans_eq (by ring)

/-- Compare the signed complete actions on the same history. Only
addresses changed by the recut are charged, prior to taking absolute
values or changing the stationary measure. -/
theorem held_framed_signed_recut_le_changed_addresses
    (hn : 2 ≤ n.val) {β : ℝ} (β0 : 0 ≤ β)
    (H A B : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (aH : Disjoint A H) (bH : Disjoint B H)
    (a0 : ∀ e : Tile a n, (0,e) ∉ A) (b0 : ∀ e : Tile a n, (0,e) ∉ B)
    (terminal : ∀ e : Tile a n, (Fin.last N,e) ∉ A ∆ B) (z : PairedHistory N a n) :
    heldFramedMaskAction β H U B z ≤ heldFramedMaskAction β H U A z +
      24*β*((A ∆ B).card:ℝ)*(pinnedIncidentCapacity a:ℝ) := by
  classical
  let D := A ∆ B
  have dH : Disjoint D H :=
    (Finset.disjoint_union_left.mpr ⟨aH,bH⟩).mono_left Finset.symmDiff_subset_union
  have d0 (e : Tile a n) : (0,e) ∉ D := fun h =>
    (Finset.mem_symmDiff.mp h).elim (fun h => a0 e h.1) (fun h => b0 e h.1)
  have vac : (.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractions D := by
    intro h
    obtain ⟨_,⟨v,hv,on⟩,_⟩ := Finset.mem_filter.mp h
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hv
    exact terminal e on
  let w := exchangeHeldFramedLinks H U A z
  let v := repaintPairedHistory (U ((joinStationaryShell H).symm w).1)⁻¹ w
  have cap : heldFramedMaskAction β H U D w ≤
      24*β*(D.card:ℝ)*(pinnedIncidentCapacity a:ℝ) :=
    vacuum_free_signed_cut_bound hn β0 v.1 v.2 D vac
  have eq := held_framed_mask_action_symmDiff β0 H D A U dH aH d0 a0 z
  rw [show D ∆ A = B by simp [D,symmDiff_symmDiff_self']] at eq
  change heldFramedMaskAction β H U B z =
    heldFramedMaskAction β H U D w+heldFramedMaskAction β H U A z at eq
  linarith only [eq,cap]

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open PisotSpec.Subst PisotSpec.OrderedResidueSupport PisotSpec.LevelBalance
open scoped BigOperators symmDiff Quaternion

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

/-- Signed comparison of the two complete physical cuts obtained from
balanced rails. This is a bound on the original likelihood actions,
pointwise in the stored history and before taking common mass. -/
theorem pisot_shifted_rail_signed_recut_geometric
    (σ : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly σ.mat.charpoly lambda)
    (irr : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : σ.LengthVec lambda ell) :
    ∃ k : ℕ, 0 < k ∧ ∀ (b : Cover) (u v : List Axis), ab u = ab v →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ m L : ℕ, ∀ (a : Axis) (n : Side) (N : ℕ) (t : Cover),
        let w := u.flatMap (σ.iter m)
        let z := v.flatMap (σ.iter m)
        let d := (σ.mat^m).mulVec b
        let S := nativeRailAddresses a n N t (railReferenceLinks a d w)
        let T := nativeRailAddresses a n N t (railReferenceLinks a d z)
        ∀ (_hn : 2 ≤ n.val) {β : ℝ} (_β0 : 0 ≤ β)
          (H : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n),
          (∀ x ∈ S ∪ T, L < x.1.val) →
          (∀ x ∈ S ∆ T, x.1.val+L < N) →
          ∀ x : PairedHistory N a n,
            let E := pinnedContourLayers S L \ H
            let F := pinnedContourLayers T L \ H
            let A := heldFramedMaskAction β H U
            (A F x-A E x)/lambda^m ≤
              C*(1/2)^(m/k)*(3*(2*(L:ℝ)+1)^4)*(pinnedIncidentCapacity a:ℝ)*(24*β) := by
  classical
  obtain ⟨k,k0,cert⟩ := pisot_geometric_ordered_defects σ pisot irr lengths
  refine ⟨k,k0,?_⟩
  intro b u v bal
  obtain ⟨C,C0,pay⟩ := cert b u v bal
  refine ⟨2*C,by positivity,?_⟩
  intro m L a n N t w z d S T hn β β0 H U past future x E F A
  have pos := pow_pos (zero_lt_one.trans pisot.2.1) m
  have wlen : w.length = z.length := by
    have h := total_cut w w.length le_rfl
    have h' := total_cut z z.length le_rfl
    have equal : ab w = ab z := by simp only [w,z,ab_flatMap_iter,bal]
    simp only [cut,List.take_length] at h h'
    rw [equal,h'] at h
    exact_mod_cast h.symm
  have slots := native_rail_seed_diff_card_le_ordered_defects a n N t d w z wlen
  have count : ((S ∆ T).card:ℝ)/lambda^m ≤ 2*C*(1/2)^(m/k) := by
    refine (div_le_div_of_nonneg_right (show ((S ∆ T).card:ℝ) ≤
      2*(((Finset.range w.length).filter fun i => exchangeOccurrence d w i ≠
        exchangeOccurrence d z i).card:ℝ) by exact_mod_cast slots) pos.le).trans ?_
    rw [mul_div_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (pay m) (by norm_num)
  have subset : E ∆ F ⊆ pinnedContourLayers S L ∆ pinnedContourLayers T L := by
    intro v hv
    simp only [E,F,Finset.mem_symmDiff,Finset.mem_sdiff] at hv ⊢
    tauto
  have card : ((E ∆ F).card:ℝ) ≤ ((S ∆ T).card:ℝ)*(3*(2*(L:ℝ)+1)^4) := by
    exact_mod_cast (Finset.card_le_card subset).trans
      (pinned_grown_cut_diff_card_le S T L (fun x hx => (future x hx).le))
  have noParent (Q : Finset (PinnedLink N a n)) (qST : Q ⊆ S ∪ T)
      (e : Tile a n) : (0,e) ∉ pinnedContourLayers Q L \ H := by
    intro hit
    obtain ⟨v,hv,_,time⟩ :=
      pinned_contour_layers_time_witness Q L (0,e) (Finset.mem_sdiff.mp hit).1
    have lt := past v (qST hv)
    simp only [Fin.val_zero,zero_add] at time
    omega
  have terminal (e : Tile a n) : (Fin.last N,e) ∉ E ∆ F := by
    intro hit
    have own := pinned_grown_cut_diff_owned S T L (subset hit)
    obtain ⟨v,hv,time,_⟩ :=
      pinned_contour_layers_time_witness (S ∆ T) L (Fin.last N,e) own
    have lt := future v hv
    simp only [Fin.val_last] at time
    omega
  have eH : Disjoint E H := Finset.disjoint_left.mpr fun _ hx hh => (Finset.mem_sdiff.mp hx).2 hh
  have fH : Disjoint F H := Finset.disjoint_left.mpr fun _ hx hh => (Finset.mem_sdiff.mp hx).2 hh
  have step := held_framed_signed_recut_le_changed_addresses hn β0 H E F U eH fH
    (noParent S Finset.subset_union_left) (noParent T Finset.subset_union_right) terminal x
  have subsetCost : 24*β*((E ∆ F).card:ℝ)*(pinnedIncidentCapacity a:ℝ) ≤
      24*β*(((S ∆ T).card:ℝ)*(3*(2*(L:ℝ)+1)^4))*(pinnedIncidentCapacity a:ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left card (by positivity)) (by positivity)
  calc
    _ ≤ (24*β*((E ∆ F).card:ℝ)*(pinnedIncidentCapacity a:ℝ))/lambda^m := by
      apply div_le_div_of_nonneg_right _ pos.le
      exact sub_le_iff_le_add.mpr (step.trans_eq (add_comm _ _))
    _ ≤ (24*β*(((S ∆ T).card:ℝ)*(3*(2*(L:ℝ)+1)^4))*(pinnedIncidentCapacity a:ℝ))/lambda^m :=
      div_le_div_of_nonneg_right subsetCost pos.le
    _ = (((S ∆ T).card:ℝ)/lambda^m)*(3*(2*(L:ℝ)+1)^4)*(pinnedIncidentCapacity a:ℝ)*(24*β) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right count (by positivity)) (by positivity))
      (by positivity)

end
end Foundations.Substitutions.WilsonTick
