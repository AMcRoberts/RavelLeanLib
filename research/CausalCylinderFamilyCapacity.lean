import research.CausalCylinderLevelJoint

namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.Horizon
open UV.Recut UV.Recut.SpectralBalance Bands.Wordwise
open MeasureTheory _root_.YangMills Filter
open scoped Classical
noncomputable section

variable {ν : History.Law} {i d D : ℕ} {J : Set ℕ}

/-- The row records a cut and a birth. The column selects a starting level
by its distance from that cut. All levels use the native saturation sets. -/
def flag (ν : History.Law) (i : ℕ) (u : ℕ × ℕ) (r : ℕ) : ℚ :=
  if r ≤ u.1 ∧ u.2 ∈ (ATG.geometry ν i (u.1-r)).sat r then 1 else 0

theorem flag_eq (ν : History.Law) (i d b r : ℕ) :
    flag ν i (d,b) r = if b ∈ free ν i d ∧ b+r ≤ d then 1 else 0 := by
  unfold flag
  apply if_congr _ rfl rfl
  change (r ≤ d ∧ b ∈ (ATG.geometry ν i (d-r)).sat r) ↔ _
  rw [ATG.surviving,free_iff]
  by_cases le : r ≤ d
  · rw [Nat.sub_add_cancel le]
    exact ⟨fun h => ⟨⟨by omega,h.2.2⟩,by omega⟩,fun h => ⟨le,by omega,h.1.2⟩⟩
  omega

/-- Both factors are shared by the entire set of cuts. -/
def Common (ν : History.Law) (i : ℕ) (J : Set ℕ) (D : ℕ) : Prop :=
  ∃ U : Matrix (ℕ × ℕ) (Fin D) ℚ, ∃ V : Matrix (Fin D) ℕ ℚ,
    ∀ d ∈ J, ∀ b r, (U * V) (d,b) r = flag ν i (d,b) r

theorem forced_dimension (common : Common ν i J D) (hd : d ∈ J) :
    (free ν i d).card ≤ D := by
  obtain ⟨U,V,read⟩ := common
  let I := ↥(free ν i d)
  let X := U.submatrix (fun j : I => (d,j.val)) id
  let Y := V.submatrix id (fun j : I => d-j.val) -
    V.submatrix id (fun j : I => d-j.val+1)
  have eq : X * Y = 1 := by
    unfold X Y
    rw [Matrix.mul_sub]
    ext a b
    change (U * V) (d,a.val) (d-b.val) - (U * V) (d,a.val) (d-b.val+1) = _
    rw [read d hd,read d hd,flag_eq,flag_eq,Matrix.one_apply]
    have le := (free_iff.mp b.property).1
    simp only [a.property,true_and]
    by_cases h : a = b
    · subst a
      rw [if_pos (by omega),if_neg (by omega),if_pos rfl,sub_zero]
    rw [if_neg h]
    have ne : a.val ≠ b.val := fun e => h (Subtype.ext e)
    by_cases c : a.val + (d-b.val) ≤ d
    · rw [if_pos c,if_pos (by omega),sub_self]
    rw [if_neg c,if_neg (by omega),sub_self]
  have le := (Matrix.rank_mul_le_left X Y).trans (Matrix.rank_le_card_width X)
  rw [eq,Matrix.rank_one,Fintype.card_fin] at le
  exact (Fintype.card_coe _).symm.trans_le le

#print axioms forced_dimension

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  (C : Record A W S row base rows) (hs : 0 < slope) (fit : radius i ≤ traceRadius)

theorem root_card (ν : History.Law) (i d : ℕ) :
    ((ATG.geometry ν i d).sat 0).card = (free ν i d).card := by
  have eq : (ATG.geometry ν i d).sat 0 = free ν i d := by
    ext b
    rw [ATG.surviving,free_iff,Nat.add_zero]
  rw [eq]

theorem age_cut (ν : History.Law) (i d r : ℕ) (le : r ≤ d) :
    ((ATG.geometry ν i (d-r)).capacity r).det = 0 ↔ r < (free ν i d).card := by
  obtain ⟨a,ad,eq,_,_⟩ := ReturnPair.age_columns ν i d
  rw [(ATG.geometry ν i (d-r)).det_capacity_eq_zero_iff,eq,Nat.card_Icc]
  constructor
  · rintro ⟨j,live⟩
    obtain ⟨old,no⟩ := (ATG.surviving ν i (d-r) r j).mp live
    rw [Nat.sub_add_cancel le] at no
    have h : j ∈ free ν i d := free_iff.mpr ⟨by omega,no⟩
    rw [eq,Finset.mem_Icc] at h
    omega
  intro short
  have live : a ∈ free ν i d := by rw [eq,Finset.mem_Icc]; exact ⟨le_rfl,ad⟩
  refine ⟨a,(ATG.surviving ν i (d-r) r a).mpr ⟨by omega,?_⟩⟩
  rw [Nat.sub_add_cancel le]
  exact (free_iff.mp live).2

#print axioms age_cut

theorem common_iff : Common ν i J D ↔ ∀ d ∈ J, (free ν i d).card ≤ D := by
  refine ⟨fun common _ hd => forced_dimension common hd,fun cap => ?_⟩
  refine ⟨Matrix.of fun u j => flag ν i u j.val,
    Matrix.of fun j r => if j.val = r then 1 else 0,?_⟩
  intro d hd b r
  rw [Matrix.mul_apply]
  by_cases h : r < D
  · rw [Finset.sum_eq_single (⟨r,h⟩ : Fin D)]
    · simp
    · intro j _ ne
      have n : j.val ≠ r := fun e => ne (Fin.ext e)
      simp [n]
    exact fun no => False.elim (no (Finset.mem_univ _))
  have miss : ¬ (r ≤ d ∧ b ∈ (ATG.geometry ν i (d-r)).sat r) := by
    rintro ⟨le,live⟩
    have lt := (age_cut ν i d r le).mp
      (((ATG.geometry ν i (d-r)).det_capacity_eq_zero_iff _).mpr ⟨b,live⟩)
    exact h (lt.trans_le (cap d hd))
  change _ = if r ≤ d ∧ b ∈ (ATG.geometry ν i (d-r)).sat r then 1 else 0
  rw [if_neg miss]
  refine Finset.sum_eq_zero fun j _ => ?_
  have n : j.val ≠ r := fun e => h (e ▸ j.isLt)
  simp [n]

theorem joint_cutoff : Common ν i J D ↔
    ∀ d ∈ J, D ≤ d → ((ATG.geometry ν i (d-D)).capacity D).det ≠ 0 := by
  rw [common_iff]
  constructor
  · intro cap d hd le zero
    have lt := (age_cut ν i d D le).mp zero
    exact lt.not_ge (cap d hd)
  intro ok d hd
  by_cases le : D ≤ d
  · apply le_of_not_gt
    intro high
    exact ok d hd le ((age_cut ν i d D le).mpr high)
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans
    ((Finset.card_range _).trans_le (Nat.succ_le_of_lt (lt_of_not_ge le)))

/-- A family can be sampled at earlier cuts. Only later births can add
dimensions between a sampled cut and the current one. -/
theorem between_cuts (common : Common ν i J D) {a : ℕ} (ha : a ∈ J) (le : a ≤ d) :
    count ν i d ≤ (D : ℝ) + ↑(d-a) := by
  have high := (fresh ν i a (d-a)).trans
    (add_le_add_left (inherited_bound ν i a (d-a)) _)
  rw [Nat.add_sub_of_le le,population ν i a] at high
  exact high.trans (add_le_add_left (Nat.cast_le.mpr (forced_dimension common ha)) _)

theorem sampled_payment {L : ℕ}
    (frequent : ∀ d, ∃ a ∈ J, a ≤ d ∧ d-a ≤ L)
    (common : Common ν i J D) :
    ∀ K, ATG.price ν i K ≤ radius i * ((D : ℝ) + (L : ℝ)) := by
  rw [ReturnPair.price_exact]
  refine pay_of_count _ _ (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
  intro d
  obtain ⟨a,ha,le,gap⟩ := frequent d
  exact (between_cuts common ha le).trans (add_le_add_right (Nat.cast_le.mpr gap) _)

theorem no_permanent_mark {L : ℕ}
    (frequent : ∀ d, ∃ a ∈ J, a ≤ d ∧ d-a ≤ L)
    (common : Common ν i J D) :
    ∀ b, ((ATG.geometry ν i b).capacity (D+L)).det ≠ 0 := by
  have whole : Common ν i Set.univ (D+L) := by
    apply (common_iff).mpr
    intro d _
    obtain ⟨a,ha,le,gap⟩ := frequent d
    have bound := (between_cuts common ha le).trans (add_le_add_right (Nat.cast_le.mpr gap) _)
    rw [population,← Nat.cast_add,Nat.cast_le] at bound
    exact bound
  intro b
  have h := (joint_cutoff).mp whole (b+(D+L)) (Set.mem_univ _) (Nat.le_add_left _ _)
  rwa [Nat.add_sub_cancel] at h

#print axioms common_iff
#print axioms joint_cutoff
#print axioms sampled_payment
#print axioms no_permanent_mark

/-- Cuts with the same allocation share both matrices, regardless of
their separation or the changing labels in their populations. -/
def Allocation (ν : History.Law) (i : ℕ) (slots : ℕ → ℕ) : Prop :=
  ∀ n, Common ν i {d | slots d = n} n

theorem native_allocation (ν : History.Law) (i : ℕ) :
    Allocation ν i (ATG.census ν i) := by
  intro n
  apply (common_iff).mpr
  intro d hd
  change ATG.census ν i d = n at hd
  have width := ReturnPair.census_count ν i d
  rw [population,Nat.cast_inj] at width
  rw [width] at hd
  exact hd.le

theorem joint_price (ν : History.Law) (i : ℕ) :
    BddAbove (Set.range (ATG.price ν i)) ↔
      ∃ slots : ℕ → ℕ, Allocation ν i slots ∧
        ∃ sample : ℕ → ℕ, (∀ d, sample d ≤ d) ∧
          Summable (fun d => tick (i+d) * ((slots (sample d) : ℝ) + ↑(d-sample d))) := by
  rw [ReturnPair.price_count]
  constructor
  · intro paid
    refine ⟨_,native_allocation ν i,id,fun _ => le_rfl,paid.congr ?_⟩
    intro d
    simp only [id_eq,Nat.sub_self,Nat.cast_zero,add_zero,ReturnPair.census_count]
  rintro ⟨slots,share,sample,le,finite⟩
  apply Summable.of_nonneg_of_le _ _ finite
  · intro d
    rw [population]
    exact mul_nonneg (tick_pos _).le (Nat.cast_nonneg _)
  intro d
  exact mul_le_mul_of_nonneg_left
    (between_cuts (share (slots (sample d))) (a := sample d) rfl (le d)) (tick_pos _).le

open NativePisotInterface.Singular.Past.Wilson

include hs in
theorem family_trace (hg : g.IsSimple) (slots sample : ℕ → ℕ)
    (share : Allocation C.law i slots) (le : ∀ d, sample d ≤ d)
    (finite : Summable (fun d => tick (i+d) * ((slots (sample d) : ℝ) + ↑(d-sample d)))) :
    PaidSheets C.law ∧ (∃! c, S.Calibrated c) ∧
      ∃ μ, UV.LimitMeasure S.timeRead μ ∧ μ ≠ 0 ∧
        (∀ η, UV.LimitMeasure S.timeRead η → η = μ) ∧
        Tendsto (diagonal C.law) atTop (nhds (energyRead μ 1)) := by
  have budget := (joint_price C.law i).mpr ⟨slots,share,sample,le,finite⟩
  obtain ⟨j,small⟩ := (radius_small.eventually (gt_mem_nhds radius_pos)).exists
  have fit := small.le
  have paid := (price_start C hs j).mp ((price_start C hs i).mpr budget)
  have sheets := (joint_sheet_price C.law j).mp paid
  refine ⟨⟨j,fit,sheets⟩,?_⟩
  rcases group_alternatives C hg hs fit with ⟨⟨T,single⟩,_⟩|yes|⟨_,fail⟩
  · obtain ⟨t,hit⟩ := all_exits (Survivor.swap C.law j |>.mp ((ReturnPair.price_count C.law j).mp paid)) T
    exact (singleton_iff.mp (single T le_rfl) ⟨t,hit⟩).elim
  · exact yes.2
  · exact (fail sheets).elim

#print axioms native_allocation
#print axioms joint_price
#print axioms family_trace

/-- With the same births at every cut, translate the level columns by
the elapsed time and take successive differences. -/
def window (ν : History.Law) (i a s n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun j l => flag ν i (a+s,a-j.val) (s+l.val) -
    flag ν i (a+s,a-j.val) (s+l.val+1)

include fit in
theorem shared_obstruction (bad : ¬ Funded ν) (T L n : ℕ) :
    ∃ a ≥ T+n, ∀ s ≤ L, window ν i a s n = 1 := by
  let R := T+n+L
  have late : ∃ b, ¬ caught ν i b (b+(R+1)) := by
    by_contra! all
    apply bad
    refine ⟨i,fit,radius i*((R:ℝ)+1),?_⟩
    rintro _ ⟨k,rfl⟩
    apply pay_of_count _ _ (add_nonneg (Nat.cast_nonneg _) zero_le_one) _ k
    apply depth_count
    apply depth_iff.mpr
    intro b
    rw [Nat.add_assoc]
    exact all b
  obtain ⟨b,miss⟩ := late
  let a := b+(T+n)
  have terminal : b+(R+1) = a+L+1 := by unfold R a; omega
  rw [terminal] at miss
  obtain ⟨q,_,interval,_,_⟩ := ReturnPair.age_columns ν i (a+L+1)
  have small : b ∈ free ν i (a+L+1) := free_iff.mpr ⟨by omega,miss⟩
  rw [interval,Finset.mem_Icc] at small
  refine ⟨a,Nat.le_add_left _ _,?_⟩
  intro s le
  ext j l
  have born : b ≤ a-j.val := by unfold a; omega
  have live : a-j.val ∈ free ν i (a+s) := by
    apply free_iff.mpr
    refine ⟨by omega,fun hit => ?_⟩
    have later := ReCut.carry (show a+s ≤ a+L+1 by omega) hit
    have mem : a-j.val ∈ free ν i (a+L+1) := by
      rw [interval,Finset.mem_Icc]
      exact ⟨small.1.trans born,by omega⟩
    exact (free_iff.mp mem).2 later
  have ja : j.val ≤ a := by unfold a; omega
  rw [window,Matrix.of_apply,flag_eq,flag_eq,Matrix.one_apply]
  simp only [live,true_and]
  rcases lt_trichotomy j.val l.val with lt|eq|gt
  · rw [if_neg (by omega),if_neg (by omega),if_neg (fun h => lt.ne (congrArg Fin.val h)),sub_self]
  · rw [if_pos (by omega),if_neg (by omega),if_pos (Fin.ext eq),sub_zero]
  · rw [if_pos (by omega),if_pos (by omega),if_neg (fun h => gt.ne (congrArg Fin.val h.symm)),sub_self]

#print axioms shared_obstruction
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.Horizon
