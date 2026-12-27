import Foundations.Substitutions.WilsonTick.FieldContinuumSharedWindows

/-! Place the ordered physical sweep and its first reference cut
using the same buffered Pisot rail. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators ENNReal symmDiff

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

private theorem held_framed_first_common_of_mean {β : ℝ} (β0 : 0 ≤ β)
    (H R : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) {K : ℝ} :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let A := heldFramedMaskAction β H U R
    (∫ z, |A z| ∂μ) ≤ K →
      Real.exp (-K) ≤ ∫ z,min 1 (Real.exp (-A z)) ∂μ := by
  intro μ A mean
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  have bm := held_framed_mask_action_bm β0 H U Um R
  obtain ⟨B,cap⟩ := bm.2
  have ab : BM (fun z => |A z|) :=
    ⟨bm.1.abs,B,fun z => by simpa only [abs_abs] using cap z⟩
  have eb : BM (fun z => Real.exp (-|A z|)) :=
    ⟨ab.1.neg.exp,1,fun z => by
      rw [abs_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))⟩
  have pb : BM (fun z => min 1 (Real.exp (-A z))) :=
    ⟨measurable_const.min bm.1.neg.exp,1,fun z => by
      rw [abs_of_nonneg (le_min zero_le_one (Real.exp_nonneg _))]
      exact min_le_left _ _⟩
  have pay := contour_paid_mass_from_mean (μ := μ) (BM.const 1) ab
    (fun _ => zero_le_one) (C := K) (by simpa only [one_mul,integral_const,probReal_univ,one_smul,mul_one] using mean)
  have compare := integral_mono (μ := μ) eb.int pb.int fun z =>
    le_min (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))
      (Real.exp_le_exp.mpr (neg_le_neg (le_abs_self _)))
  exact (by simpa only [one_mul,integral_const,probReal_univ,one_smul,mul_one] using pay :
    Real.exp (-K) ≤ ∫ z,Real.exp (-|A z|) ∂μ).trans compare

/-- The first common submeasure is removed from the actual sweep.
Later native cuts can only decrease what survives. -/
theorem native_sweep_survivor_le_after_first_common {β : ℝ} (β0 : 0 ≤ β)
    (H B : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (noParent : ∀ e : Tile a n, (0,e) ∉ B)
    (M : ℕ) (M0 : 0 < M) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let R := nativeFreeLayerCut H B 0
    let A := heldFramedMaskAction β H U R
    (∫ z,nativeRepairSurvivor β H B U (fun _ => 1) M z ∂μ) ≤
      1-(∫ z,min 1 (Real.exp (-A z)) ∂μ) := by
  intro μ R A
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  have dis : Disjoint R H := Finset.disjoint_left.mpr fun _ hx hH =>
    (Finset.mem_sdiff.mp hx).2 hH
  have safe (e : Tile a n) : (0,e) ∉ R := fun h => noParent e (Finset.mem_sdiff.mp h).1
  let T := exchangeHeldFramedLinks H U R
  have Am := (held_framed_mask_action_bm β0 H U Um R).1
  have first := stationary_ordered_survivor_partition β0 1 (fun _ => A) (fun _ => T)
    (fun _ _ => Am)
    (fun _ _ => exchange_held_framed_links_preserving β0 H U Um R)
    (fun _ _ => exchange_held_framed_links_involutive H U R dis)
    (fun _ _ z => held_framed_mask_density β0 H U R dis safe z)
    (by intro i k before hk; omega) (fun _ => ()) measurable_const (fun _ _ _ => rfl)
  have mass := first.2.2
  simp only [Finset.sum_range_one,Finset.range_zero,Finset.prod_empty,one_mul,
    Finset.prod_range_one] at mass
  let q (k : ℕ) (x : PairedHistory N a n) :=
    |contourOdds (heldFramedMaskAction β H U (nativeFreeLayerCut H B k) x)|
  have point (x : PairedHistory N a n) : (∏ k ∈ Finset.range M,q k x) ≤ q 0 x := by
    have sub : Finset.range 1 ⊆ Finset.range M := Finset.range_mono M0
    have bound := Finset.prod_le_prod_of_subset_of_le_one sub
      (fun k _ => abs_nonneg (contourOdds (heldFramedMaskAction β H U (nativeFreeLayerCut H B k) x)))
      (fun k _ _ => (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _)))
    simpa only [Finset.prod_range_one] using bound
  have qb (k : ℕ) : BM (q k) :=
    ⟨(continuous_contourOdds.measurable.comp (held_framed_mask_action_bm
        β0 H U Um (nativeFreeLayerCut H B k)).1).abs,1,fun z => by
      rw [abs_abs]
      exact (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _))⟩
  have prodB : BM (fun z => ∏ k ∈ Finset.range M,q k z) := by
    refine ⟨Finset.measurable_prod _ (fun k _ => (qb k).1),1,fun z => ?_⟩
    have zero (k : ℕ) : 0 ≤ q k z := abs_nonneg _
    rw [abs_of_nonneg (Finset.prod_nonneg fun k _ => zero k)]
    exact Finset.prod_le_one (fun k _ => zero k)
      (fun k _ => (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _)))
  have step := integral_mono (μ := μ) prodB.int (qb 0).int point
  change _ ≤ ∫ z,|contourOdds (A z)| ∂μ at step
  simp only [nativeRepairSurvivor,one_mul]
  exact step.trans (le_of_eq (by linarith only [mass]))

private theorem core_spatial_support_in_placed_chart (σ : PisotSpec.Subst 4) (m : ℕ) (o : Cover)
    (b : Row a n) (nf : Side) (Nf : ℕ) (i : Fin (N+1)) (S : Finset (Tile a n))
    (V : Finset (PinnedLink N a n)) (covered : ∀ e ∈ S, (i,e) ∈ V) :
    refinedWilsonSliceCoreSupport σ m o b nf Nf i S ⊆
      nativeRailAddresses a nf Nf o (pisotRefinedCoverEdges σ m (wilsonRefinedChartEdges b V)) := by
  intro x hx
  obtain ⟨e,he,read⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨l,hl,sp,dt,rfl⟩ := (Finset.mem_filter.mp read).2
  obtain ⟨k,_,chart,eq⟩ := refined_wilson_core_read_cover σ m o b nf V (i,e) (covered e he) l hl
  refine Finset.mem_biUnion.mpr ⟨k,chart,?_⟩
  subst l
  simpa only [dif_pos sp,dif_pos dt] using Finset.mem_singleton_self (wilsonFineHistoryAddress _ sp dt)

open PisotSpec.Subst PisotSpec.OrderedResidueSupport in
private theorem positive_cover_occurrence_list (b : Cover) (w : List Axis) :
    coverReturnReadLinks b (positiveWalk w) =
      List.ofFn (fun i : Fin w.length => railOccurrenceEdge b w i) := by
  induction w generalizing b with
  | nil => simp [positiveWalk,coverReturnReadLinks]
  | cons a w ih =>
    simp only [positiveWalk,List.map_cons,coverReturnReadLinks,List.ofFn_succ,Step.vec_pos]
    change (b,a) :: coverReturnReadLinks (b+step a) (positiveWalk w) = _
    rw [ih]
    congr 1
    · simp [railOccurrenceEdge,exchangeOccurrence,cut,ab_nil,List.getD]
    · apply congrArg List.ofFn
      funext i
      simp [railOccurrenceEdge,exchangeOccurrence,cut,List.take_succ_cons,ab_cons,List.getD,add_assoc]
      funext j
      simp [step_apply,Pi.single_apply]

open PisotSpec.Subst PisotSpec.OrderedResidueSupport in
/-- The actual spatial read of each coarse letter uses a uniformly
bounded number of addresses at any one date. -/
private theorem placed_refined_core_date_card (σ : PisotSpec.Subst 4) (m : ℕ) (o : Cover)
    (b : Row a n) (nf : Side) (Nf : ℕ) (u : Fin (N+1)) (D : Finset (Tile a n))
    (V : Finset (PinnedLink N a n)) (covered : ∀ e ∈ D, (u,e) ∈ V)
    (clock : ∀ x ∈ coverChartVertices (pisotRefinedCoverEdges σ m (wilsonRefinedChartEdges b V)),
      ∀ d : Axis, ((exchangeTorusSite nf (o+x) d).val:ℤ) = (o+x) d)
    (K : ℕ) (count : ∀ (d : Axis) (p : Cover) (day : ℤ),
      let w := σ.iter m d
      ((Finset.univ : Finset (Fin w.length)).filter (fun (i : Fin w.length) => (p+cut w i) a = day)).card ≤ K)
    (day : ℕ) :
    ((refinedWilsonSliceCoreSupport σ m o b nf Nf u D).filter (fun x => x.1.val = day)).card ≤ D.card*K := by
  classical
  let A := pisotRefinedCoverEdges σ m (wilsonRefinedChartEdges b V)
  let core (e : Tile a n) := refinedWilsonCoreRoute σ m o b nf (u,e)
  let atDate (e : Tile a n) :=
    (wilsonFineRouteSupport Nf a (core e).1 (core e).2).filter (fun x => x.1.val = day)
  have decomposition : (refinedWilsonSliceCoreSupport σ m o b nf Nf u D).filter (fun x => x.1.val = day) =
      D.biUnion atDate := by
    ext x
    simp only [refinedWilsonSliceCoreSupport, atDate, core,Finset.mem_biUnion,Finset.mem_filter]
    constructor
    · rintro ⟨⟨d,hd,h⟩,date⟩
      exact ⟨d,hd,h,date⟩
    · rintro ⟨d,hd,h,date⟩
      exact ⟨⟨d,hd,h⟩,date⟩
  rw [decomposition]
  apply Finset.card_biUnion_le_card_mul
  intro e he
  let w := σ.iter m e.2.val
  let p := refinedWilsonCoreCoverStart σ m b (u,e)
  let I := (Finset.univ : Finset (Fin w.length)).filter (fun (i : Fin w.length) => (p+cut w i) a = (day:ℤ)-o a)
  let address (i : Fin w.length) : Edge (Site nf) :=
    (exchangeTorusSite nf (o+(railOccurrenceEdge p w i).1),(railOccurrenceEdge p w i).2)
  let project (i : Fin w.length) : Finset (PinnedLink Nf a nf) :=
    if sp : (address i).2 ≠ a then
      if dt : ((address i).1 a).val < Nf+1 then {wilsonFineHistoryAddress (address i) sp dt} else ∅
    else ∅
  have sub : atDate e ⊆ I.biUnion project := by
    intro x hx
    obtain ⟨read,date⟩ := Finset.mem_filter.mp hx
    obtain ⟨l,hl,sp,dt,rfl⟩ := (Finset.mem_filter.mp read).2
    obtain ⟨k,hk,hA,lk⟩ := refined_wilson_core_read_cover σ m o b nf V (u,e) (covered e he) l hl
    change k ∈ coverReturnReadLinks p (positiveWalk w) at hk
    rw [positive_cover_occurrence_list,List.mem_ofFn] at hk
    obtain ⟨i,rfl⟩ := hk
    have vertex : (railOccurrenceEdge p w i).1 ∈ coverChartVertices A :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hA)
    have physically : ((l.1 a).val:ℤ) = (o+(railOccurrenceEdge p w i).1) a := by
      rw [lk]
      exact clock _ vertex a
    change (l.1 a).val = day at date
    rw [date] at physically
    have on : i ∈ I := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      simp only [railOccurrenceEdge,exchangeOccurrence,Pi.add_apply] at physically ⊢
      omega
    refine Finset.mem_biUnion.mpr ⟨i,on,?_⟩
    subst l
    simpa only [project,address,dif_pos sp,dif_pos dt] using
      Finset.mem_singleton_self (wilsonFineHistoryAddress _ sp dt)
  have cap (i : Fin w.length) (_hi : i ∈ I) : (project i).card ≤ 1 := by
    unfold project
    split_ifs <;> simp
  exact (Finset.card_le_card sub).trans ((Finset.card_biUnion_le_card_mul I project 1 cap).trans
    (by simpa only [Nat.mul_one] using count e.2.val p ((day:ℤ)-o a)))

/-- Choose both occupied end dates from the same native source.
The relative mask of the two windows is confined to those dates. -/
private theorem pinned_end_reference_windows (R : Finset (PinnedLink N a n))
    (past : ∀ x ∈ R, 0 < x.1.val) (K : ℕ)
    (cap : ∀ d : ℕ, (R.filter (fun x => x.1.val = d)).card ≤ K) :
    ∃ s u t v : ℕ, s ≤ u ∧ u ≤ t ∧ t ≤ v ∧
      let Ref := pinnedAddressWindow R s t ∆ pinnedAddressWindow R u v
      Ref ⊆ R ∧ Ref.card ≤ 2*K ∧ (Ref.Nonempty ↔ R.Nonempty) := by
  classical
  by_cases nonempty : R.Nonempty
  · let D := R.image (fun x => x.1.val)
    have ne : D.Nonempty := nonempty.image _
    let i := D.min' ne
    let j := D.max' ne
    have ilo : i ∈ D := D.min'_mem ne
    have jhi : j ∈ D := D.max'_mem ne
    have le : i ≤ j := D.min'_le j jhi
    have pos : 0 < i := by
      obtain ⟨x,hx,h⟩ := Finset.mem_image.mp ilo
      exact h ▸ past x hx
    let s := i-1
    let t := max i (j-1)
    refine ⟨s,i,t,j,by dsimp [s]; omega,le_max_left _ _,max_le le (Nat.sub_le _ _),?_⟩
    rw [pinned_address_window_symmDiff R (Nat.sub_le _ _) (le_max_left _ _) (max_le le (Nat.sub_le _ _))]
    have left : pinnedAddressWindow R s i = R.filter (fun x => x.1.val = i) := by
      ext x
      have clock : (s < x.1.val ∧ x.1.val ≤ i) ↔ x.1.val = i := by
        change (i-1 < x.1.val ∧ x.1.val ≤ i) ↔ x.1.val = i
        omega
      simp only [pinnedAddressWindow,Finset.mem_filter,clock]
    have right : pinnedAddressWindow R t j ⊆ R.filter (fun x => x.1.val = j) := by
      intro x hx
      obtain ⟨mem,lt,upper⟩ := Finset.mem_filter.mp hx
      have low := le_max_right i (j-1)
      change t < x.1.val at lt
      exact Finset.mem_filter.mpr ⟨mem,by omega⟩
    have all : pinnedAddressWindow R s i ∆ pinnedAddressWindow R t j ⊆ R :=
      Finset.symmDiff_subset_union.trans (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))
    refine ⟨all,?_,⟨fun h => h.mono all,fun _ => ?_⟩⟩
    · have sum := (Finset.card_le_card
        (Finset.symmDiff_subset_union (s := pinnedAddressWindow R s i)
          (t := pinnedAddressWindow R t j))).trans (Finset.card_union_le _ _)
      have low := cap i
      rw [← left] at low
      have high := (Finset.card_le_card right).trans (cap j)
      change (pinnedAddressWindow R s i ∆ pinnedAddressWindow R t j).card ≤ 2*K
      omega
    · obtain ⟨x,hx,xTime⟩ := Finset.mem_image.mp ilo
      refine ⟨x,Finset.mem_symmDiff.mpr (Or.inl ⟨?_,?_⟩)⟩
      · rw [left]
        exact Finset.mem_filter.mpr ⟨hx,xTime⟩
      · intro h
        have tooLate := (Finset.mem_filter.mp h).2.1
        change t < x.1.val at tooLate
        have early : i ≤ t := le_max_left _ _
        omega
  · have empty := Finset.not_nonempty_iff_eq_empty.mp nonempty
    subst R
    refine ⟨0,0,0,0,le_rfl,le_rfl,le_rfl,?_⟩
    simp [pinnedAddressWindow]

end
end Foundations.Substitutions.WilsonTick
