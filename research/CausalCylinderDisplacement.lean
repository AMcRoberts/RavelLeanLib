import research.CausalCylinderBalance
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair
open UV.Recut UV.Recut.SpectralBalance
open PisotSpec
open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance RareJointZero ResetBranching ForkPersistence ForkItinerary TileChains SlowSpan
open UnmatchedDecay RecurrentLoops LongLoops

open PisotSpec.NoRealTrap
noncomputable section
variable {n : ℕ} {sigma : PisotSpec.Subst n} {beta : ℝ} {ell : Fin n → ℝ}

variable (len : sigma.LengthVec beta ell) (ex : 1 < beta) (x y : Fin n)
  (ν : History.Law) (i : ℕ)

open MeasureTheory Filter Topology _root_.YangMills
open scoped Classical
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  (C : Record A W S row base rows)

open PisotSpec.AdelicSadic SadicGeomContext
variable [NeZero n] (E : PisotSpec.AdelicSadic.Family n)
local notation "ctx" => canonicalCtx E

/-- Antisymmetric part of the measured endpoint under interchange of
the birth and clock axes. Both addresses have the same index sum. -/
def offset (x y : Fin n) (k p : ℕ) :=
  site x y (k+1) p - site x y p (k+1)

omit [NeZero n] in
theorem offset_rank (k p : ℕ) : indexSum (offset x y k p) = 0 := by
  simp [offset,site,indexSum,Pi.sub_apply,Pi.add_apply,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,Pi.single_apply,add_comm]

def liftGap (fit : radius i ≤ traceRadius) (k : ℕ) :=
  (ctx).liftAddress (offset x y k (frontier ν i fit k))

theorem gap_in_lattice (fit : radius i ≤ traceRadius) (k : ℕ) :
    liftGap x y ν i E fit k ∈ (ctx).lattice :=
  ⟨_,offset_rank x y k _,rfl⟩

theorem projected_gap (fit : radius i ≤ traceRadius) (k : ℕ) :
    (ctx).project (liftGap x y ν i E fit k) = 0 := by
  rw [liftGap,(ctx).project_lift _ x,offset_rank,zero_smul ℤ ((ctx).project ((ctx).tick x))]

theorem lifted_count (ne : x ≠ y) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) (k : ℕ) :
    count C.law i (k+1) = max 0 ((ctx).straighten (liftGap x y C.law i E fit k) x) + 1 := by
  rw [actual_count i C hs fit,liftGap,(ctx).straighten_lift _ (offset_rank x y k _)]
  let p := frontier C.law i fit k
  have e : offset x y k p x = ((k+1:ℕ):ℤ) - p := by simp [offset,site,ne]
  dsimp only
  rw [e,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  rcases le_total p (k+1) with le|le
  · rw [Nat.cast_sub le,max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr le))]
  rw [Nat.sub_eq_zero_of_le le,Nat.cast_zero,max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr le))]

theorem compact_payment (ne : x ≠ y) (hs : 0 < slope) (fit : radius i ≤ traceRadius)
    {U : Set (Ambient E.mat)} (cp : IsCompact U)
    (inside : ∀ k, liftGap x y C.law i E fit k ∈ U) :
    BddAbove (Set.range (ATG.price C.law i)) := by
  have cont : Continuous fun z => (ctx).straighten z x := by
    unfold SadicGeomContext.straighten
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  obtain ⟨B,upper⟩ := (cp.image cont).bddAbove
  have cap (k : ℕ) : count C.law i k ≤ max 0 B + 1 := by
    cases k with
    | zero =>
      apply (elementary C.law i 0).trans
      rw [Nat.cast_zero]
      exact add_le_add (le_max_left _ _) le_rfl
    | succ k =>
      rw [lifted_count x y i C E ne hs fit]
      exact add_le_add (max_le_max le_rfl (upper ⟨_,inside k,rfl⟩)) le_rfl
  rw [ATG.price_eq C hs fit]
  refine ⟨UV.Recut.radius i * (max 0 B + 1),?_⟩
  rintro _ ⟨H,rfl⟩
  exact pay_of_count C.law i (add_nonneg (le_max_left _ _) zero_le_one) cap H



/-- Common ambient point, with the original two addresses retained.
Both the directive and the tile label may change across the comparison. -/
def Meets (k p : ℕ) : Prop :=
  ∃ (s t : ℕ → E.ι) (z : Ambient E.mat) (a b : Fin n),
    (ctx).placed s z (site x y (k+1) p) a ∧
    (ctx).placed t z (site x y p (k+1)) b

theorem shared_window :
    ∃ U : Set (Ambient E.mat), IsCompact U ∧ ∀ k p, Meets x y E k p →
      (ctx).liftAddress (offset x y k p) ∈ U := by
  have := compact_internal E.mat E.nonsingular
  obtain ⟨c,cp,le⟩ := (ctx).hnorm_coercive
  let U := Metric.closedBall (0 : Fin n → ℝ) (c*(ctx).radius) ×ˢ
    (Set.univ : Set (Internal E.mat))
  have compact : IsCompact U := (isCompact_closedBall _ _).prod isCompact_univ
  have inside (s : ℕ → E.ι) (z : Ambient E.mat) (a : Fin n) (h : z ∈ (ctx).subtile s a) :
      z ∈ U := by
    refine ⟨?_,Set.mem_univ _⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (le _).trans (mul_le_mul_of_nonneg_left ((ctx).subtile_bound s a h).1 cp)
  let diff := fun q : Ambient E.mat × Ambient E.mat => q.2 - q.1
  refine ⟨diff '' (U ×ˢ U),(compact.prod compact).image
    (continuous_snd.sub continuous_fst),?_⟩
  rintro k p ⟨s,t,z,a,b,hit,other⟩
  refine ⟨(z - (ctx).liftAddress (site x y (k+1) p),
    z - (ctx).liftAddress (site x y p (k+1))),⟨inside s _ a hit,inside t _ b other⟩,?_⟩
  rw [offset,(ctx).lift_sub]
  unfold diff
  dsimp only
  abel

theorem regular_meeting (ne : x ≠ y) (k p : ℕ) (s : ℕ → E.ι)
    (z : Ambient E.mat) (reg : (ctx).regular s z) (a b : Fin n)
    (left : (ctx).placed s z (site x y (k+1) p) a)
    (right : (ctx).placed s z (site x y p (k+1)) b) : k+1 = p ∧ a = b := by
  have eq := offset_rank x y k p
  rw [offset,indexSum,Pi.sub_def,Finset.sum_sub_distrib,sub_eq_zero] at eq
  have both := (ctx).rank_unique s reg left right eq
  have coord := congrArg (fun e => e.1 x) both
  simp only [site,Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne ne,add_zero] at coord
  exact ⟨Int.ofNat_inj.mp coord,congrArg Prod.snd both⟩

theorem meeting_bound (ne : x ≠ y) :
    ∃ M : ℕ, ∀ k p, Meets x y E k p → k+1-p ≤ M := by
  obtain ⟨U,cp,inside⟩ := shared_window x y E
  have cont : Continuous fun z => (ctx).straighten z x := by
    unfold SadicGeomContext.straighten
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  obtain ⟨B,upper⟩ := (cp.image cont).bddAbove
  obtain ⟨M,large⟩ := exists_nat_gt B
  refine ⟨M,fun k p hit => ?_⟩
  have b : (ctx).straighten ((ctx).liftAddress (offset x y k p)) x ≤ B :=
    upper ⟨_,inside k p hit,rfl⟩
  rw [(ctx).straighten_lift _ (offset_rank x y k p)] at b
  have low := b.trans large.le
  have coord : offset x y k p x = ((k+1:ℕ):ℤ) - p := by simp [offset,site,ne]
  change ((offset x y k p x : ℤ) : ℝ) ≤ (M:ℝ) at low
  rw [coord,Int.cast_sub,Int.cast_natCast,Int.cast_natCast] at low
  have le : k+1 ≤ M+p := by exact_mod_cast sub_le_iff_le_add.mp low
  exact Nat.sub_le_iff_le_add.mpr le


/-- The reference staircase advances y first, then x. At rank k+1+p
its horizontal count is floor ((k+1+p)/2). -/
def clockSite (x y : Fin n) (k p : ℕ) :=
  let r := k+1+p
  site x y (r/2) (r-r/2)

def boundarySite (x y : Fin n) (k p : ℕ) :=
  site x y (k+1) p - clockSite x y k p

omit [NeZero n] in
theorem equal_rank (k p : ℕ) : indexSum (boundarySite x y k p) = 0 := by
  simp only [boundarySite,clockSite,site,indexSum,Pi.sub_apply,Pi.add_apply,
    Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp [Pi.single_apply]
  omega

def JointCut (k p : ℕ) : Prop :=
  ∃ (s t : ℕ → E.ι) (z : Ambient E.mat) (a b : Fin n),
    (ctx).placed s z (site x y (k+1) p) a ∧
    (ctx).placed t z (clockSite x y k p) b

theorem joint_bound (ne : x ≠ y) :
    ∃ M : ℕ, ∀ k p, JointCut x y E k p → k+1-p ≤ M := by
  obtain ⟨c,cp,le⟩ := (ctx).hnorm_coercive
  let U := Metric.closedBall (0 : Fin n → ℝ) (c*(ctx).radius) ×ˢ
    (Set.univ : Set (Internal E.mat))
  have := compact_internal E.mat E.nonsingular
  have compact : IsCompact U := (isCompact_closedBall _ _).prod isCompact_univ
  have inside (s : ℕ → E.ι) (z : Ambient E.mat) (a : Fin n) (h : z ∈ (ctx).subtile s a) :
      z ∈ U := by
    refine ⟨?_,Set.mem_univ _⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (le _).trans (mul_le_mul_of_nonneg_left ((ctx).subtile_bound s a h).1 cp)
  have cont : Continuous fun z : Ambient E.mat × Ambient E.mat =>
      (ctx).straighten (z.2-z.1) x := by
    unfold SadicGeomContext.straighten
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  obtain ⟨B,upper⟩ := ((compact.prod compact).image cont).bddAbove
  obtain ⟨M,large⟩ := exists_nat_gt B
  refine ⟨2*M,?_⟩
  rintro k p ⟨s,t,z,a,b,h,g⟩
  have u : (ctx).straighten ((ctx).liftAddress (boundarySite x y k p)) x ≤ B := by
    apply upper
    refine ⟨(z - (ctx).liftAddress (site x y (k+1) p),
      z - (ctx).liftAddress (clockSite x y k p)),⟨inside s _ a h,inside t _ b g⟩,?_⟩
    rw [boundarySite,(ctx).lift_sub]
    exact congrArg (fun v => (ctx).straighten v x) (by dsimp; abel)
  rw [(ctx).straighten_lift _ (equal_rank x y k p)] at u
  have diff : boundarySite x y k p x = ((k+1:ℕ):ℤ) - (((k+1+p)/2:ℕ):ℤ) := by
    simp [boundarySite,clockSite,site,ne]
  have low : (boundarySite x y k p x : ℝ) ≤ M := u.trans large.le
  rw [diff,Int.cast_sub,Int.cast_natCast,Int.cast_natCast] at low
  have hM : k+1 ≤ M+(k+1+p)/2 := by exact_mod_cast sub_le_iff_le_add.mp low
  omega

theorem joint_cutoff (ne : x ≠ y) (hs : 0 < slope) (fit : radius i ≤ traceRadius)
    (L : ℕ) (hit : ∀ a, ∃ k, a ≤ k ∧ k ≤ a+L ∧
      (k+1 ≤ frontier C.law i fit k ∨ JointCut x y E k (frontier C.law i fit k))) :
    ∃ D : ℕ, ∀ b, ((ATG.geometry C.law i b).capacity (D+1)).det ≠ 0 := by
  obtain ⟨M,cap⟩ := joint_bound x y E ne
  refine ⟨M+L,fun b singular => ?_⟩
  obtain ⟨j,mem⟩ := ((ATG.geometry C.law i b).det_capacity_eq_zero_iff _).mp singular
  obtain ⟨jb,miss⟩ := (ATG.surviving C.law i b _ j).mp mem
  obtain ⟨k,lo,hi,ok⟩ := hit (b+M)
  have gap : k+1-frontier C.law i fit k ≤ M :=
    ok.elim (fun le => by omega) (cap k _)
  exact miss (ReCut.carry (show k+1 ≤ b+(M+L+1) by omega)
    ((frontier_matches i C hs fit k j).mpr ⟨by omega,by omega⟩))


theorem phase_agreement (k p : ℕ) :
    (ctx).project ((ctx).liftAddress (site x y (k+1) p)) =
      (ctx).project ((ctx).liftAddress (clockSite x y k p)) := by
  have h := (ctx).project_lift (boundarySite x y k p) x
  rw [equal_rank,zero_smul ℤ ((ctx).project ((ctx).tick x)),boundarySite,(ctx).lift_sub,
    map_sub,sub_eq_zero] at h
  exact h

theorem joint_calibration (ne : x ≠ y) (hg : g.IsSimple) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) (L : ℕ) (hit : ∀ a, ∃ k, a ≤ k ∧ k ≤ a+L ∧
      (k+1 ≤ frontier C.law i fit k ∨ JointCut x y E k (frontier C.law i fit k))) :
    ∃! c, S.Calibrated c := by
  obtain ⟨D,good⟩ := joint_cutoff x y i C E ne hs fit L hit
  have fund : Funded C.law := by
    refine ⟨i,fit,UV.Recut.radius i*((D:ℝ)+1),?_⟩
    rintro _ ⟨H,rfl⟩
    exact ATG.regular_depth C.law i good H
  obtain ⟨_,small,_,finite⟩ := original_bound C fund
  obtain ⟨b,h,lo,hi⟩ := Passage.positive hg hs S.pair.axial S.pair.spectral small finite
  have eq := NativePisotInterface.Singular.Past.Wilson.record_calibration C hg hs
    (lo.trans_le hi) ((NativePisotInterface.Singular.Past.Wilson.diagonal_law C hg hs b).mpr h)
  exact ⟨_,(eq _).mpr rfl,fun c hc => (eq c).mp hc⟩

theorem escape_windows (ne : x ≠ y) (hg : g.IsSimple) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) (bad : ¬ ∃! c, S.Calibrated c) (L : ℕ) :
    ∃ᶠ a in atTop, ∀ k, a ≤ k → k ≤ a+L →
      (ctx).project ((ctx).liftAddress (site x y (k+1) (frontier C.law i fit k))) =
        (ctx).project ((ctx).liftAddress (clockSite x y k (frontier C.law i fit k))) ∧
      frontier C.law i fit k < k+1 ∧ ¬ JointCut x y E k (frontier C.law i fit k) := by
  rw [frequently_atTop]
  intro N
  by_contra! no
  apply bad
  apply joint_calibration x y i C E ne hg hs fit (N+L)
  intro a
  obtain ⟨k,l,h,t⟩ := no (a+N) (Nat.le_add_left _ _)
  refine ⟨k,(Nat.le_add_right _ _).trans l,by omega,?_⟩
  by_cases ge : k+1 ≤ frontier C.law i fit k
  · exact Or.inl ge
  exact Or.inr (t (phase_agreement x y E _ _) (lt_of_not_ge ge))

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.offset_rank
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.projected_gap
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.lifted_count
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.compact_payment
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.regular_meeting
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.meeting_bound
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.equal_rank
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.joint_bound
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.joint_cutoff
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.phase_agreement
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.joint_calibration
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.escape_windows
