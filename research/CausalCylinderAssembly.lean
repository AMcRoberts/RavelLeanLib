import research.CausalCylinderWilson
import Foundations.Substitutions.WilsonTick.RavelCloverNativeATGRecord

/-! Spatial translations, word coordinates and the short-distance
coefficient on the record used for the direct fourth moment. -/
namespace NativePisotInterface.Singular.Past.Wilson
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint
open scoped Classical InnerProductSpace
noncomputable section

/- Free integral combinations let each rational displacement be placed
once per mesh. Sum the placements before taking the torus quotient. -/
abbrev RationalPoint := SpaceAxis → ℚ
abbrev Moves := RationalPoint →₀ ℤ

def move (x : RationalPoint) : Moves := Finsupp.single x 1

def steps (N : ℕ) (x : ℝ) : ℤ :=
  (⌊max x 0 * ((N:ℝ)+2)⌋₊ : ℤ) - (⌊max (-x) 0 * ((N:ℝ)+2)⌋₊ : ℤ)

def ticksAt (N : ℕ) (i : SpaceAxis) : Moves →+ ℤ :=
  Finsupp.liftAddHom (fun x : RationalPoint =>
    { toFun := fun n : ℤ => n * steps N (x i)
      map_zero' := zero_mul _
      map_add' := fun _ _ => add_mul _ _ _ })

def displacement (i : SpaceAxis) : Moves →+ ℝ :=
  Finsupp.liftAddHom (fun x : RationalPoint =>
    { toFun := fun n : ℤ => (n:ℝ) * (x i : ℝ)
      map_zero' := by rw [Int.cast_zero,zero_mul]
      map_add' := fun _ _ => by rw [Int.cast_add,add_mul] })

theorem step_limit (x : ℝ) :
    Tendsto (fun N : ℕ => (steps N x : ℝ) / ((N:ℝ)+2)) atTop (𝓝 x) := by
  have up : Tendsto (fun N : ℕ => (N:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have lim := ((tendsto_nat_floor_mul_div_atTop (le_max_right x 0)).comp up).sub
    ((tendsto_nat_floor_mul_div_atTop (le_max_right (-x) 0)).comp up)
  have sign : max x 0 - max (-x) 0 = x := by
    rcases le_total 0 x with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
  rw [sign] at lim
  apply lim.congr
  intro N
  simp only [Function.comp_apply,steps,Int.cast_sub,Int.cast_natCast,sub_div]

theorem displacement_limit (i : SpaceAxis) (a : Moves) :
    Tendsto (fun N : ℕ => (ticksAt N i a : ℝ) / ((N:ℝ)+2)) atTop
      (𝓝 (displacement i a)) := by
  induction a using Finsupp.induction with
  | zero => simp
  | single_add x n f _ _ ih =>
    rw [map_add]
    have e : Tendsto (fun N : ℕ => (ticksAt N i (Finsupp.single x n) : ℝ) / ((N:ℝ)+2))
        atTop (𝓝 (displacement i (Finsupp.single x n))) := by
      simp only [ticksAt,displacement,Finsupp.liftAddHom_apply_single,
        AddMonoidHom.coe_mk,ZeroHom.coe_mk,Int.cast_mul,mul_div_assoc]
      exact (step_limit (x i)).const_mul (n:ℝ)
    exact (e.add ih).congr fun N => by rw [map_add,Int.cast_add,add_div]

theorem dense_displacements : DenseRange (fun a : Moves => fun i => displacement i a) := by
  intro x
  choose q _ _ hq using fun i => Real.exists_seq_rat_strictMono_tendsto (x i)
  refine mem_closure_of_tendsto (f := fun n => fun i => displacement i (move fun j => q j n)) (b := atTop) ?_ ?_
  · apply tendsto_pi_nhds.mpr
    intro i
    apply (hq i).congr
    intro n
    simp [move,displacement]
  · exact Eventually.of_forall fun n => ⟨move (fun j => q j n),rfl⟩

def grid (g : GaugeGroup) (slope : ℝ) : Charts g slope Moves where
  index := Classical.choice nonempty_equiv_of_countable
  frame a :=
    { site := fun N p => Fin.snoc (α := fun _ => ZMod (ravelLattice g slope N p).val) (fun i => (ticksAt N i a : ZMod (ravelLattice g slope N p).val)) 0
      spatial := fun _ _ => Fin.snoc_last _ _ }
  add a b N p := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp only [Pi.add_apply,Fin.snoc_last,Fin.snoc_castSucc,map_add,Int.cast_add,add_zero]

theorem grid_lift (g : GaugeGroup) (slope : ℝ) (a : Moves) (N p : ℕ) (i : SpaceAxis) :
    ((grid g slope).frame a).site N p i.castSucc = (ticksAt N i a : ZMod (ravelLattice g slope N p).val) := by
  exact Fin.snoc_castSucc (α := fun _ => ZMod (ravelLattice g slope N p).val) 0 (fun j => (ticksAt N j a : ZMod (ravelLattice g slope N p).val)) i


variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  (P : Record A W S row base rows)

def coordinateProduct {n : ℕ} (a : Fin n → ℕ) (ν : History.Law) :=
  ∫ x, ∏ i, History.readout ν (a i) x ∂(ν : Measure History.Cube)

theorem coordinate_factor {n : ℕ} (a : Fin n → ℕ) (ν : History.Law) :
    coordinateProduct a ν =
      (∫ x, ∏ i, (x (a i)).val ∂(ν : Measure History.Cube)) /
        (∏ i, Real.sqrt (History.slack ν (a i))) := by
  simp only [coordinateProduct,History.readout,Finset.prod_div_distrib,integral_div]

theorem coordinate_limit {ι : Type*} {L : Filter ι} {ν : History.Law} {laws : ι → History.Law}
    (lim : Tendsto laws L (𝓝 ν)) {n : ℕ} (a : Fin n → ℕ)
    (live : ∀ i, 0 < History.slack ν (a i)) :
    Tendsto (fun z => coordinateProduct a (laws z)) L (𝓝 (coordinateProduct a ν)) := by
  let f : C(History.Cube,ℝ) := ⟨fun x => ∏ i, (x (a i)).val,
    continuous_finsetProd _ fun i _ => continuous_subtype_val.comp (continuous_apply _)⟩
  have num := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp lim
    (BoundedContinuousFunction.mkOfCompact f)
  have den : Tendsto (fun z => ∏ i, Real.sqrt (History.slack (laws z) (a i))) L
      (𝓝 (∏ i, Real.sqrt (History.slack ν (a i)))) :=
    tendsto_finsetProd _ fun i _ => (History.slack_limit lim (a i)).sqrt
  simp_rw [coordinate_factor]
  exact num.div den (Finset.prod_ne_zero_iff.mpr fun i _ => (Real.sqrt_pos.mpr (live i)).ne')

def sourceWords (A : History.Family g slope) :=
  Assembly.mixed probes (Assembly.mixed integers A)

/-- Products on the original recorded measure, including its singular
part. Repeated coordinates retain their occurrence multiplicity. -/
theorem axial_moments {n : ℕ} (a : Fin n → ℕ) :
    Tendsto (fun z : ℕ × ℕ => coordinateProduct (fun i => 2 * a i + 1)
      (History.wilson (History.source (sourceWords A)) (m z.2) (o z.1)))
      CloverSplit.nested (𝓝 (coordinateProduct (fun i => 2 * a i + 1) P.law)) :=
  coordinate_limit P.built.recorded.limit _ fun i => live_slot P (a i)

theorem placed_moments {n : ℕ} (a : Fin n → ℕ) (singles : ∀ i, (A (a i)).arity = 1) :
    Tendsto (fun z : ℕ × ℕ => coordinateProduct (fun i => Repoint.slot (a i) + 1)
      (History.wilson (History.source (sourceWords A)) (m z.2) (o z.1)))
      CloverSplit.nested (𝓝 (coordinateProduct (fun i => Repoint.slot (a i) + 1) P.law)) := by
  refine coordinate_limit P.built.recorded.limit _ fun i => P.built.singles _ ?_
  rw [Repoint.slot,Assembly.odd,Assembly.odd]
  exact singles i


open CrossTime
local notation "D" => grid g slope
local notation "Orbit" => allWords D A
variable (K : Record (allWords (grid g slope) A) W S row base rows)

/-- Place a source word before taking either limit. -/
def address (g : GaugeGroup) (slope : ℝ) (a : Moves) (i : ℕ) :=
  rebase (grid g slope) a (root (grid g slope) (2*i+1))

theorem placed_track (a : Moves) (i : ℕ) :
    Orbit (address g slope a i) = shift ((D).frame a) (A i) := by
  unfold allWords address
  rw [orbit_rebase,original_at,Assembly.odd]

theorem placed_cross (a b : Moves) (i j N p : ℕ) :
    History.readWord (sourceWords Orbit) N p
      (Repoint.slot (address g slope a i)) (Repoint.slot (address g slope b j)) =
    Repoint.cross (shift ((D).frame a) (A i)) (shift ((D).frame b) (A j)) N p := by
  unfold sourceWords
  rw [Repoint.slot,Repoint.slot,occurrence]
  unfold History.readWord
  rw [placed_track,placed_track]
  rfl

def liveWord (i : ℕ) :=
  0 < History.slack K.law (Repoint.slot (root D (2*i+1))+1)

theorem live_shift (hs : 0 < slope) (i : ℕ) (a : Moves) :
    0 < History.slack K.law (Repoint.slot (address g slope a i)+1) ↔ liveWord K i :=
  slack_invariant D (Assembly.mixed times A) K hs a _

theorem placed_word_limit (hs : 0 < slope) (i j : ℕ)
    (hi : liveWord K i) (hj : liveWord K j) (a b : Moves) :
    Tendsto (fun z : ℕ × ℕ =>
      Repoint.cross (shift ((D).frame a) (A i)) (shift ((D).frame b) (A j))
        (m z.2) (o z.1)) CloverSplit.nested
      (𝓝 (History.decode K.law (Repoint.slot (address g slope a i)+1)
        (Repoint.slot (address g slope b j)+1) : ℂ)) := by
  have lim := K.built.recoverable _ _ ((live_shift K hs i a).mpr hi)
    ((live_shift K hs j b).mpr hj)
  rw [← History.decode_eq] at lim
  exact lim.congr fun z => placed_cross (A := A) a b i j (m z.2) (o z.1)

/-- A failure of the raw Gram limit is detected by one diagonal word
at every spatial origin, even if the origin moves with the mesh. -/
theorem word_alternative (hs : 0 < slope) (i : ℕ) :
    liveWord K i ∨ ((A i).arity ≠ 1 ∧ ∀ a : ℕ × ℕ → Moves,
      Tendsto (fun z : ℕ × ℕ =>
        (Repoint.cross (shift ((D).frame (a z)) (A i))
          (shift ((D).frame (a z)) (A i)) (m z.2) (o z.1)).re)
        CloverSplit.nested atTop) := by
  let k := Repoint.slot (root D (2*i+1))
  rcases K.built.alternative k with ok | ⟨zero,bad⟩
  · exact .inl ok
  right
  constructor
  · intro single
    apply (K.built.singles k _).ne' zero
    unfold k Repoint.slot
    rw [Assembly.odd,Assembly.odd]
    unfold allWords
    rw [original_at,Assembly.odd,single]
  · intro a
    apply bad.congr
    intro z
    rw [Repoint.cross_shift hs]
    exact congrArg Complex.re (preserved D A _ _ i i)

theorem translated_fourth (B : Action D A K) (Q : Translation B)
    (a : Moves) (time : ℝ) (c : ℝ) {r : ℝ} (rp : 0 < r) (fit : r < 1) :
    Tendsto (fun z : ℕ × ℕ =>
      moment g slope c (m z.2) (o z.1) (oddAddress (m z.2) r)) CloverSplit.nested
      (𝓝 (c^2 * ‖Q.op a time (includeAt B 0 (traceState B.E.cut (half_pos rp)))‖^2)) := by
  rw [(Q.op a time).norm_map,(includeAt B 0).norm_map]
  have h := sector_fourth K B.E c rp fit
  rw [B.E.U.norm_map] at h
  exact h


open UV.Recut (radius radius_positive radius_small)
open Waiting

/-- Keep the full fourth moment under joint time evolution and a moving
choice of spatial origin. No re-selection of the Wilson mesh occurs. -/
theorem translated_diagonal (B : Action D A K) (Q : Translation B)
    (a : Moves) (time : ℝ) (i : ℕ) :
    zoomWeight (radius i) * ‖Q.op a time
      (includeAt B 0 (traceState B.E.cut (half_pos (radius_positive i))))‖^2 =
      diagonal K.law i := by
  rw [exact_diagonal K,(Q.op a time).norm_map,(includeAt B 0).norm_map]
  have e := B.E.gram _ _ (half_pos (radius_positive i)) (half_pos (radius_positive i))
  rw [inner_self_eq_norm_sq_to_K,B.E.U.norm_map,add_halves] at e
  apply congrArg (zoomWeight (radius i) * ·)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact e

def reserveRatio (ν : History.Law) (i : ℕ) :=
  History.slack ν (2*i+1) / History.budget (2*i+1)

theorem fourth_balance (i : ℕ) :
    reserveRatio K.law i * (zoomWeight (radius i) + diagonal K.law i) =
      zoomWeight (radius i) := by
  rw [exact_diagonal K,← sample_time K,← mul_one_add,reserveRatio,
    mul_left_comm,div_mul_eq_mul_div,sample_budget K,div_self (History.budget_pos _).ne',mul_one]

/-- Conditional mass of the unused part of the sample budget, in units
of the physical clock. -/
def relativeReserve (ν : History.Law) (i : ℕ) :=
  reserveRatio ν i / zoomWeight (radius i)

theorem reciprocal (i : ℕ) (fit : radius i ≤ traceRadius) :
    relativeReserve K.law i = (zoomWeight (radius i) + diagonal K.law i)⁻¹ := by
  have h := zoomWeight_pos (radius_positive i) (fit.trans_lt radius_lt)
  apply eq_inv_of_mul_eq_one_left
  rw [relativeReserve,div_mul_eq_mul_div,fourth_balance K,div_self h.ne']

theorem clock_limit {b : ℝ} (bp : 0 < b) :
    Tendsto (diagonal K.law) atTop (𝓝 b) ↔
      Tendsto (relativeReserve K.law) atTop (𝓝 b⁻¹) := by
  have z : Tendsto (fun i => zoomWeight (radius i)) atTop (𝓝 0) :=
    weight_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨radius_small,Eventually.of_forall radius_positive⟩)
  have fit := radius_small.eventually (gt_mem_nhds radius_pos)
  constructor
  · intro h
    have lim := z.add h
    rw [zero_add] at lim
    apply (lim.inv₀ bp.ne').congr'
    filter_upwards [fit] with i hi
    exact (reciprocal K i hi.le).symm
  · intro h
    have lim := (h.inv₀ (inv_ne_zero bp.ne')).sub z
    rw [inv_inv,sub_zero] at lim
    apply lim.congr'
    filter_upwards [fit] with i hi
    rw [reciprocal K i hi.le,inv_inv,add_sub_cancel_left]

/-- The fourth-moment limits, actions and the alternatives for raw
words use exactly the record selected before the volume refinement. -/
theorem translated_selection (hg : g.IsSimple) (hs : 0 < slope)
    (A : History.Family g slope) (W : Recut.Tables) :
    ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ F : ℕ → ℝ → ℝ,
      ∃ row base : ℕ → History.Law, ∃ rows : Bands.Rows,
      WilsonRegularity (model g slope m hm) ∧ Mesh g slope m F ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ S : Row g slope m (p ∘ q) hm F,
        ∃ K : Record (allWords (grid g slope) A) W S row base rows,
        ∃ B : Action (grid g slope) A K, ∃ Q : Translation B,
          (∀ a time c r, ∀ rp : 0 < r, r < 1 →
            Tendsto (fun z : ℕ × ℕ =>
              moment g slope c (m z.2) (p (q z.1)) (oddAddress (m z.2) r)) CloverSplit.nested
              (𝓝 (c^2 * ‖Q.op a time (includeAt B 0 (traceState B.E.cut (half_pos rp)))‖^2))) ∧
          (∀ i j, liveWord K i → liveWord K j → ∀ a b,
            Tendsto (fun z : ℕ × ℕ =>
              Repoint.cross (shift ((grid g slope).frame a) (A i))
                (shift ((grid g slope).frame b) (A j)) (m z.2) (p (q z.1))) CloverSplit.nested
              (𝓝 (History.decode K.law (Repoint.slot (address g slope a i)+1)
                (Repoint.slot (address g slope b j)+1) : ℂ))) := by
  obtain ⟨m,hm,F,row,base,rows,reg,mesh,_,pick⟩ :=
    full_selection hg hs (allWords (grid g slope) A) W
  refine ⟨m,hm,F,row,base,rows,reg,mesh,?_⟩
  intro p hp
  obtain ⟨q,hq,S,K,_,_⟩ := pick p hp
  obtain ⟨B,Q,_,_⟩ := record_sector hg hs K
  exact ⟨q,hq,S,K,B,Q,fun a time c _ rp fit => translated_fourth K B Q a time c rp fit,
    placed_word_limit K hs⟩


theorem clock_zero :
    Tendsto (diagonal K.law) atTop (𝓝 0) ↔ Tendsto (relativeReserve K.law) atTop atTop := by
  have fit := radius_small.eventually (gt_mem_nhds radius_pos)
  have z : Tendsto (fun i => zoomWeight (radius i)) atTop (𝓝 0) :=
    weight_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨radius_small,Eventually.of_forall radius_positive⟩)
  have pos : ∀ᶠ i in atTop, 0 < zoomWeight (radius i) + diagonal K.law i := by
    filter_upwards [fit] with i hi
    have h := zoomWeight_pos (radius_positive i) (hi.trans radius_lt)
    have e := fourth_balance K i
    have live := div_pos (live_slot K i) (History.budget_pos (2*i+1))
    exact pos_of_mul_pos_right (e.symm ▸ h) (show 0 ≤ reserveRatio K.law i from live.le)
  constructor
  · intro h
    have lim := z.add h
    rw [add_zero] at lim
    have right := tendsto_nhdsWithin_iff.mpr ⟨lim,pos⟩
    apply (tendsto_inv_nhdsGT_zero.comp right).congr'
    filter_upwards [fit] with i hi
    exact (reciprocal K i hi.le).symm
  · intro h
    have lim := h.inv_tendsto_atTop.sub z
    rw [sub_zero] at lim
    apply lim.congr'
    filter_upwards [fit] with i hi
    rw [Pi.inv_apply,reciprocal K i hi.le,inv_inv,add_sub_cancel_left]

/-- The ATG accounting test written in terms of the measured fourth
moment at the births. It retains the whole waiting interval. -/
theorem charge_test (hg : g.IsSimple) (hs : 0 < slope) {i : ℕ}
    (fit : radius i ≤ traceRadius) :
    BddAbove (Set.range (ATG.price K.law i)) ↔
      (¬ Tendsto (relativeReserve K.law) atTop atTop) ∧
      Summable (Survivor.waitingBefore K.law i) := by
  rw [ATG.raw_payment K hg hs fit,← clock_zero K,diagonal_law K hg hs]

/-- The coefficient controls all translated vectors at once, even when
the origin and real time are chosen anew at each resolution. -/
theorem positive_from_record (hg : g.IsSimple) (hs : 0 < slope)
    (B : Action D A K) (Q : Translation B) {i : ℕ} (fit : radius i ≤ traceRadius)
    (live : ¬ Tendsto (relativeReserve K.law) atTop atTop)
    (delay : Summable (Survivor.waitingBefore K.law i)) :
    ∃ b : ℝ, 0 < b ∧ Tendsto (relativeReserve K.law) atTop (𝓝 b⁻¹) ∧
      S.Calibrated (Real.sqrt (target g / b)) ∧
      ∀ (a : ℕ → Moves) (t : ℕ → ℝ),
        Tendsto (fun j => zoomWeight (radius j) *
          ‖Q.op (a j) (t j) (includeAt B 0
            (traceState B.E.cut (half_pos (radius_positive j))))‖^2) atTop (𝓝 b) := by
  have pay := (charge_test K hg hs fit).mpr ⟨live,delay⟩
  obtain ⟨bound,finite⟩ := (ATG.grid_iff K hs fit).mp pay
  obtain ⟨b,law,lo,hi⟩ := Passage.positive hg hs S.pair.axial S.pair.spectral fit finite
  have bp := lo.trans_le hi
  have e := (diagonal_law K hg hs b).mpr law
  refine ⟨b,bp,(clock_limit K bp).mp e,(record_calibration K hg hs bp e _).mpr rfl,?_⟩
  intro a t
  exact e.congr fun j => (translated_diagonal K B Q (a j) (t j) j).symm


/-- This lower endpoint comes from the actual axial envelope. -/
theorem reserve_floor (hg : g.IsSimple) (hs : 0 < slope) {r : ℝ}
    (settled : Tendsto (relativeReserve K.law) atTop (𝓝 r)) : 1 ≤ r := by
  have z : Tendsto (fun i => zoomWeight (radius i)) atTop (𝓝 0) :=
    weight_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨radius_small,Eventually.of_forall radius_positive⟩)
  have upper := settled.mul (z.add_const 1)
  rw [zero_add,mul_one] at upper
  apply ge_of_tendsto upper
  filter_upwards [radius_small.eventually (gt_mem_nhds radius_pos)] with i fit
  have h := zoomWeight_pos (radius_positive i) (fit.trans radius_lt)
  have e : relativeReserve K.law i * (zoomWeight (radius i) + diagonal K.law i) = 1 := by
    rw [relativeReserve,div_mul_eq_mul_div,fourth_balance K,div_self h.ne']
  have nn : 0 ≤ relativeReserve K.law i :=
    (div_pos (div_pos (live_slot K i) (History.budget_pos _)) h).le
  have cap : diagonal K.law i ≤ 1 := by
    rw [exact_diagonal K]
    exact limit_cap S.pair.axial (radius_positive i) fit.le hg hs
  exact e.symm.trans_le (mul_le_mul_of_nonneg_left (add_le_add_right cap _) nn)

theorem finite_reserve (hg : g.IsSimple) (hs : 0 < slope)
    (stable : CauchySeq (relativeReserve K.law)) :
    ∃ r ≥ (1:ℝ), Tendsto (relativeReserve K.law) atTop (𝓝 r) ∧
      Tendsto (diagonal K.law) atTop (𝓝 r⁻¹) ∧
      S.Calibrated (Real.sqrt (target g * r)) := by
  obtain ⟨r,lim⟩ := cauchySeq_tendsto_of_complete stable
  have floor := reserve_floor K hg hs lim
  have pos := inv_pos.mpr (zero_lt_one.trans_le floor)
  have h := (clock_limit K pos).mpr (by rwa [inv_inv])
  refine ⟨r,floor,lim,h,(record_calibration K hg hs pos h _).mpr ?_⟩
  rw [div_inv_eq_mul]

/-- The conditional assembly uses the measured record for calibration.
Nothing here assumes a coefficient or a hierarchy with Properties. -/
theorem joint_on_selected_record
    (data : ∀ g : GaugeGroup, g.IsSimple → ∃ slope : ℝ, 0 < slope ∧
      ∃ A : History.Family g slope, ∃ W : Recut.Tables,
      ∀ {m o : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
        {S : Row g slope m o hm F} {row base : ℕ → History.Law} {rows : Bands.Rows}
        (K : Record (allWords (grid g slope) A) W S row base rows)
        (B : Action (grid g slope) A K) (_ : Translation B),
        (Bands.Wordwise.MobileFailure g slope m o → WordBudget.BandControl g slope m o) ∧
        (S.Wilson → CauchySeq (relativeReserve K.law)) ∧
        (S.Wilson → ∀ r ≥ (1:ℝ), Tendsto (relativeReserve K.law) atTop (𝓝 r) →
          K.Realization (Real.sqrt (target g * r)))) : JointExistence := by
  intro g hg
  obtain ⟨s,hs,A,W,inputs⟩ := data g hg
  obtain ⟨m,hm,F,row,base,rows,reg,_,pick⟩ := translated_selection hg hs A W
  refine ⟨_,reg,?_⟩
  intro p hp
  obtain ⟨q,hq,S,K,B,Q,_⟩ := pick p hp
  obtain ⟨tails,stable,build⟩ := inputs K B Q
  have words : S.Wilson := S.words.elim id fun h => WordBudget.words hg hs S (tails h)
  obtain ⟨r,floor,lim,_,cal⟩ := finite_reserve K hg hs (stable words)
  exact ⟨q,hq,S.finish hg words cal (K.realize (build words r floor lim))⟩


section Products
open History

/-- All encoded observations use the same normalizing density. -/
theorem history_support {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    (f : ℕ → C(Z,ℝ)) (N : ℕ) (x : Z) (i : ℕ) :
    (History.coord μ f N 0 x)^2 + (History.coord μ f N (i+1) x)^2 ≤ 1 := by
  by_cases hi : i+1 < N
  · have hz := Nat.zero_lt_of_lt hi
    have h := density_pos μ f N x
    rw [History.coord,if_pos hz,History.coord,if_pos hi,div_pow,div_pow,← add_div,Real.sq_sqrt h.le,
      div_le_iff₀ h,one_mul]
    let a (j : ℕ) := (amp μ f j * f j x)^2
    have sub : ({0,i+1} : Finset ℕ) ⊆ Finset.range N := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,Finset.mem_range]
      exact ⟨hz,hi⟩
    have e := Finset.sum_le_sum_of_subset_of_nonneg (f := a) sub (fun _ _ _ => sq_nonneg _)
    rw [Finset.sum_pair (Nat.succ_ne_zero i).symm] at e
    exact e.trans (le_add_of_nonneg_left
      ((half_pos (zero_lt_one : (0:ℝ) < 1)).le.trans (reserve_lower μ f N)))
  · have h := coord_le μ f N 0 x
    rw [show History.coord μ f N (i+1) x = 0 by rw [History.coord,if_neg hi],zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,
      ← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) h

def fitsVacuum (x : Cube) := ∀ i : ℕ, (x 0).val^2 + (x (i+1)).val^2 ≤ 1

theorem finite_support (T : History.Family g slope) (N p : ℕ) :
    ∀ᵐ x ∂(wilson (source T) N p : Measure Cube), fitsVacuum x := by
  let V := ravelWilsonFamily g slope
  have : IsProbabilityMeasure V.haar := V.probability
  let μ := prior V.haar (ravelLattice g slope N p) ((p+1)*(N+2))
  let f := fun i => History.amplitude V.haar ((p+1)*(N+2)) (V.beta N p) (source T N p i)
  change ∀ᵐ x ∂(observation μ f N : Measure Cube), fitsVacuum x
  have hs : MeasurableSet {x | fitsVacuum x} := by
    unfold fitsVacuum
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_le (by fun_prop) measurable_const
  unfold observation
  rw [ProbabilityMeasure.toMeasure_map,ae_map_iff (encode_cont μ f N).measurable.aemeasurable hs]
  exact Eventually.of_forall fun x i => history_support μ f N x i

def rawProduct {n : ℕ} (a : Fin n → ℕ) (x : Cube) :=
  ∏ i, (x (a i + 1)).val

theorem raw_cont {n : ℕ} (a : Fin n → ℕ) : Continuous (rawProduct a) :=
  continuous_finsetProd _ fun _ _ => continuous_subtype_val.comp (continuous_apply _)

theorem remaining (x : Cube) (h : fitsVacuum x) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ vacuum x = 8 * (1 - q^2) ∧
      ∀ i : ℕ, |(x (i+1)).val| ≤ q := by
  have hn : 0 ≤ 1 - (x 0).val^2 :=
    sub_nonneg.mpr ((le_add_of_nonneg_right (sq_nonneg _)).trans (h 0))
  refine ⟨Real.sqrt (1 - (x 0).val^2),Real.sqrt_nonneg _,
    Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _)),?_,?_⟩
  · rw [Real.sq_sqrt hn,vacuum,History.budget]
    ring
  · intro i
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs,le_sub_iff_add_le,add_comm]
    exact h i

theorem length_decay (q : ℝ) (hp : 0 ≤ q) (hu : q ≤ 1) (n : ℕ) :
    ((n:ℝ)+1) * ((1-q)*q^n) ≤ 1 - q^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    have le := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp hu (Nat.le_succ n)) (sub_nonneg.mpr hu))
      (add_nonneg (Nat.cast_nonneg n) zero_le_one)
    exact (add_le_add_left (le.trans ih) _).trans_eq (by rw [pow_succ q (n+1)]; ring)

theorem product_control {n : ℕ} (a : Fin n → ℕ) {x : Cube} (h : fitsVacuum x) :
    ‖vacuum x * rawProduct a x‖ ≤ 16 / ((n:ℝ)+1) := by
  obtain ⟨q,hp,hu,eq,all⟩ := remaining x h
  have bd : |rawProduct a x| ≤ q^n := by
    rw [rawProduct,Finset.abs_prod]
    simpa using Finset.prod_le_prod (s := Finset.univ)
      (fun i _ => abs_nonneg (x (a i + 1)).val) (fun i _ => all (a i))
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (vacuum_nn x)]
  refine (mul_le_mul_of_nonneg_left bd (vacuum_nn x)).trans ?_
  have hv : vacuum x ≤ 16 * (1-q) := by
    rw [eq,show 8 * (1-q^2) = 8 * (1+q) * (1-q) by ring]
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hu)
    exact (mul_le_mul_of_nonneg_left (add_le_add_right hu 1) (by norm_num : (0:ℝ) ≤ 8)).trans
      (by norm_num)
  refine (mul_le_mul_of_nonneg_right hv (pow_nonneg hp n)).trans ?_
  rw [le_div_iff₀ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)]
  have z := (length_decay q hp hu n).trans (sub_le_self _ (pow_nonneg hp _))
  exact (show 16 * (1-q) * q^n * ((n:ℝ)+1) = 16 * (((n:ℝ)+1) * ((1-q)*q^n)) by ring).trans_le
    (mul_le_of_le_one_right (by norm_num) z)


def physicalWord {n : ℕ} (a : Fin n → ℕ) (ν : Law) :=
  ∫ x, rawProduct a x ∂(ν : Measure Cube)

theorem actual_word {n : ℕ} (a : Fin n → ℕ) (T : History.Family g slope) {N : ℕ}
    (hn : 0 < N) (p : ℕ) :
    physicalWord a (History.actual T N p) =
      ∫ x, vacuum x * rawProduct a x ∂(wilson (source T) N p : Measure Cube) :=
  actual_integral T hn p ⟨rawProduct a,raw_cont a⟩

theorem word_length {n : ℕ} (a : Fin n → ℕ) (T : History.Family g slope) {N : ℕ}
    (hn : 0 < N) (p : ℕ) :
    ‖physicalWord a (History.actual T N p)‖ ≤ 16 / ((n:ℝ)+1) := by
  rw [actual_word a T hn p]
  have cap := norm_integral_le_of_norm_le_const
    ((finite_support T N p).mono fun _ hx => product_control a hx)
  rwa [probReal_univ,mul_one] at cap

theorem finite_entry (T : History.Family g slope) (N p i : ℕ) :
    History.entry (wilson (source T) N p) i i ≤ History.budget i := by
  by_cases h : i < N
  · exact sub_nonneg.mp ((records_wilson (source T) N p).finite i h).le
  let V := ravelWilsonFamily g slope
  have : IsProbabilityMeasure V.haar := V.probability
  let μ := prior V.haar (ravelLattice g slope N p) ((p+1)*(N+2))
  let f := fun k => History.amplitude V.haar ((p+1)*(N+2)) (V.beta N p) (source T N p k)
  change History.entry (observation μ f N) i i ≤ _
  rw [History.entry,observation,ProbabilityMeasure.toMeasure_map,integral_map
    (encode_cont μ f N).measurable.aemeasurable (product i i).continuous.aestronglyMeasurable]
  change (∫ x, History.coord μ f N i x * History.coord μ f N i x
    ∂(weighted μ f N : Measure (Plane g slope N p))) ≤ _
  simp only [History.coord,if_neg h,mul_zero,integral_zero]
  exact (budget_pos _).le

theorem index_control {n : ℕ} (a : Fin n → ℕ) (j : Fin n) {x : Cube} (h : fitsVacuum x)
    {δ : ℝ} (dp : 0 < δ) :
    ‖vacuum x * rawProduct a x‖ ≤ 8 * (δ + (x (a j + 1)).val ^ 2 / δ) := by
  have bound : |rawProduct a x| ≤ |(x (a j + 1)).val| := by
    rw [rawProduct,Finset.abs_prod]
    exact (Finset.prod_le_prod_of_subset_of_le_one
      (Finset.singleton_subset_iff.mpr (Finset.mem_univ j))
      (fun _ _ => abs_nonneg _) (fun i _ _ => abs_le.mpr (x (a i + 1)).property)).trans_eq
        (Finset.prod_singleton _ _)
  have v : vacuum x ≤ 8 := by
    obtain ⟨q,_,_,eq,_⟩ := remaining x h
    rw [eq]
    exact mul_le_of_le_one_right (by norm_num) (sub_le_self _ (sq_nonneg _))
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (vacuum_nn x)]
  refine mul_le_mul v (bound.trans ?_) (abs_nonneg _) (by norm_num)
  let b := |(x (a j + 1)).val|
  rcases le_total b δ with le|le
  · exact le.trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) dp.le))
  · apply le_add_of_nonneg_of_le dp.le
    rw [le_div_iff₀ dp,← sq_abs,sq]
    exact mul_le_mul_of_nonneg_left le (abs_nonneg _)

theorem word_index {n : ℕ} (a : Fin n → ℕ) (j : Fin n) (T : History.Family g slope)
    {N : ℕ} (hn : 0 < N) (p : ℕ) {δ : ℝ} (dp : 0 < δ) :
    ‖physicalWord a (History.actual T N p)‖ ≤ 8 * (δ + History.budget (a j + 1) / δ) := by
  let ν := wilson (source T) N p
  let i := a j + 1
  have hi : Integrable (fun x => (x i).val ^ 2) (ν : Measure Cube) :=
    (((continuous_subtype_val.comp (continuous_apply i)).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  rw [actual_word a T hn p]
  refine (norm_integral_le_of_norm_le (((integrable_const δ).add (hi.div_const δ)).const_mul 8)
    ((finite_support T N p).mono fun _ hx => index_control a j hx dp)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add (integrable_const δ) (hi.div_const δ),integral_div,
    integral_const,probReal_univ,one_smul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ dp.le
  simp only [sq]
  exact finite_entry T N p i


def onGrid (T : History.Family g slope) (m o : ℕ → ℕ) (z : ℕ × ℕ) :=
  History.actual (sourceWords T) (m z.2) (o z.1)

theorem physical_limit_word {n : ℕ} (a : Fin n → ℕ) :
    Tendsto (fun z => physicalWord a (onGrid A m o z)) CloverSplit.nested
      (𝓝 (physicalWord a P.physical)) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp P.built.original.limit
    (BoundedContinuousFunction.mkOfCompact (⟨rawProduct a,raw_cont a⟩ : C(Cube,ℝ)))

theorem short_list {ε : ℝ} (ep : 0 < ε) :
    ∃ k M : ℕ, ∀ n : ℕ, ∀ a : Fin n → ℕ, ¬ (n < k ∧ ∀ i, a i < M) →
      ∀ {g : GaugeGroup} {slope : ℝ} (T : History.Family g slope) {N : ℕ},
        0 < N → ∀ p, ‖physicalWord a (History.actual T N p)‖ < ε := by
  have len : Tendsto (fun n : ℕ => 16 / ((n : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  obtain ⟨k,large⟩ := eventually_atTop.1 (len.eventually (gt_mem_nhds ep))
  let δ := ε / 16
  have dp : 0 < δ := div_pos ep (by norm_num)
  have small : Tendsto History.budget atTop (𝓝 0) := by
    have q := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num)).div_const 4
    rw [zero_div] at q
    exact q
  have idx := ((small.div_const δ).const_add δ).const_mul 8
  rw [zero_div,add_zero] at idx
  have fit : 8 * δ < ε := by
    rw [show 8 * δ = ε/2 by unfold δ; ring]
    exact half_lt_self ep
  obtain ⟨M,far⟩ := eventually_atTop.1 (idx.eventually (gt_mem_nhds fit))
  refine ⟨k,M,?_⟩
  intro n a outside g slope T N hn p
  by_cases h : n < k
  · have missed : ¬ ∀ i, a i < M := fun yes => outside ⟨h,yes⟩
    obtain ⟨j,hj⟩ := not_forall.mp missed
    exact (word_index a j T hn p dp).trans_lt
      (far _ ((le_of_not_gt hj).trans (Nat.le_succ _)))
  · exact (word_length a T hn p).trans_lt (large n (le_of_not_gt h))

/-- The finite exceptional list depends only on the required precision.
All lengths and all index sequences, including repetitions, use the
same ordered refinement and the original physical probability. -/
theorem uniform_physical_words (ε : ℝ) (ep : 0 < ε) :
    ∀ᶠ z in CloverSplit.nested, ∀ n : ℕ, ∀ a : Fin n → ℕ,
      dist (physicalWord a (onGrid A m o z)) (physicalWord a P.physical) < ε := by
  obtain ⟨k,M,tail⟩ := short_list (half_pos ep)
  have fixed : ∀ᶠ z in CloverSplit.nested, ∀ n ∈ Finset.range k,
      ∀ a : Fin n → Fin M, dist (physicalWord (fun i => (a i).val) (onGrid A m o z))
        (physicalWord (fun i => (a i).val) P.physical) < ε := by
    apply (eventually_all_finset _).mpr
    intro n _
    apply eventually_all.mpr
    exact fun a => (physical_limit_word P (fun i => (a i).val)).eventually (Metric.ball_mem_nhds _ ep)
  have grow := (hm.tendsto_atTop.comp CloverSplit.nested_mesh).eventually_gt_atTop 0
  filter_upwards [fixed,grow] with z h large
  intro n a
  by_cases small : n < k ∧ ∀ i, a i < M
  · exact h n (Finset.mem_range.mpr small.1) (fun i => ⟨a i,small.2 i⟩)
  · have first := tail n a small (sourceWords A) large (o z.1)
    have last : ‖physicalWord a P.physical‖ ≤ ε/2 := by
      apply le_of_tendsto (physical_limit_word P a).norm
      filter_upwards [grow] with w hw
      exact (tail n a small (sourceWords A) hw (o w.1)).le
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans_lt ((add_lt_add_of_lt_of_le first last).trans_eq (add_halves ε))


/-- The recorded probability includes the vacuum-zero boundary.
These are the actual compressed Gram entries, prior to dividing by slack. -/
def rawCoordinate (ν : Law) (i : ℕ) : Lp ℝ 2 (ν : Measure Cube) :=
  ((continuous_subtype_val.comp (continuous_apply i) :
    Continuous (fun x : Cube => (x i).val)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) (μ := (ν : Measure Cube)) (p := 2)).toLp _

theorem raw_inner (ν : Law) (i j : ℕ) :
    inner ℝ (rawCoordinate ν i) (rawCoordinate ν j) = History.entry ν i j := by
  rw [L2.inner_def,History.entry]
  apply integral_congr_ae
  unfold rawCoordinate
  filter_upwards [MemLp.coeFn_toLp (f := fun x : Cube => (x i).val) (p := 2)
      (μ := (ν : Measure Cube)) ((continuous_subtype_val.comp (continuous_apply i)).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)),
    MemLp.coeFn_toLp (f := fun x : Cube => (x j).val) (p := 2)
      (μ := (ν : Measure Cube)) ((continuous_subtype_val.comp (continuous_apply j)).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))] with x a b
  exact (congrArg₂ (inner ℝ) a b).trans (Real.inner_apply _ _)

def rootBudget (i : ℕ) := Real.sqrt (History.budget i)

theorem root_summable : Summable rootBudget := by
  have hp : (0:ℝ) ≤ 1/2 := by norm_num
  have small : Real.sqrt ((1:ℝ)/2) < 1 := by
    exact (Real.sqrt_lt_sqrt hp (by norm_num : (1:ℝ)/2 < 1)).trans_eq Real.sqrt_one
  have h := summable_geometric_of_lt_one (Real.sqrt_nonneg ((1:ℝ)/2)) small
  apply (h.div_const (Real.sqrt 4)).congr
  intro i
  unfold rootBudget History.budget
  rw [Real.sqrt_div (pow_nonneg hp i)]
  have e : Real.sqrt (((1:ℝ)/2)^i) = Real.sqrt (1/2) ^ i := by
    conv_lhs => rw [← Real.sq_sqrt hp,← pow_mul,mul_comm,pow_mul,Real.sqrt_sq
      (pow_nonneg (Real.sqrt_nonneg _) i)]
  rw [e]

theorem gram_cap (ν : Law) (h : ∀ i, History.entry ν i i ≤ History.budget i) (i j : ℕ) :
    ‖History.entry ν i j‖ ≤ rootBudget i * rootBudget j := by
  have single (k : ℕ) : ‖rawCoordinate ν k‖ ≤ rootBudget k := by
    apply Real.le_sqrt_of_sq_le
    rw [← real_inner_self_eq_norm_sq,raw_inner]
    exact h k
  rw [← raw_inner]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul (single i) (single j)
    (norm_nonneg _) (Real.sqrt_nonneg _))

def gramRow (A : History.Family g slope) (m o : ℕ → ℕ) (z : ℕ × ℕ) :=
  wilson (source (sourceWords A)) (m z.2) (o z.1)

theorem entry_cap (i : ℕ) : History.entry P.law i i ≤ History.budget i :=
  le_of_tendsto (entry_limit P.built.recorded.limit i i)
    (Eventually.of_forall fun z => finite_entry (sourceWords A) (m z.2) (o z.1) i)

/- Absolute convergence of the discrepancy over the entire countable
Gram matrix. The sum runs over all arities on the same history. -/
theorem gram_convergence {ι : Type*} {F : Filter ι} {μ : ι → Law} {ν : Law}
    (lim : Tendsto μ F (𝓝 ν))
    (bound : ∀ z i, History.entry (μ z) i i ≤ History.budget i)
    (endCap : ∀ i, History.entry ν i i ≤ History.budget i) :
    Tendsto (fun z => ∑' ij : ℕ × ℕ,
      ‖History.entry (μ z) ij.1 ij.2 - History.entry ν ij.1 ij.2‖) F (𝓝 0) := by
  let d (z : ι) (p : ℕ × ℕ) := ‖History.entry (μ z) p.1 p.2 - History.entry ν p.1 p.2‖
  let B (p : ℕ × ℕ) := 2 * (rootBudget p.1 * rootBudget p.2)
  have nn : 0 ≤ rootBudget := fun _ => Real.sqrt_nonneg _
  have dom : Summable B := (root_summable.mul_of_nonneg root_summable nn nn).mul_left 2
  have each (p : ℕ × ℕ) : Tendsto (fun z => d z p) F (𝓝 0) := by
    have h := ((entry_limit lim p.1 p.2).sub_const (History.entry ν p.1 p.2)).norm
    rw [sub_self,norm_zero] at h
    exact h
  have major (z : ι) (p : ℕ × ℕ) : ‖d z p‖ ≤ B p := by
    unfold d B
    rw [norm_norm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (gram_cap (μ z) (bound z) p.1 p.2)
      (gram_cap ν endCap p.1 p.2))
  have h := tendsto_tsum_of_dominated_convergence (f := d) (g := fun _ => (0:ℝ))
    dom each (Eventually.of_forall major)
  simp only [tsum_zero] at h
  exact h

theorem full_gram :
    Tendsto (fun z => ∑' ij : ℕ × ℕ,
      ‖History.entry (gramRow A m o z) ij.1 ij.2 - History.entry P.law ij.1 ij.2‖)
      CloverSplit.nested (𝓝 0) :=
  gram_convergence (μ := gramRow A m o) P.built.recorded.limit
    (fun z => finite_entry (sourceWords A) (m z.2) (o z.1)) (entry_cap P)

include S in
theorem wilson_entries (hg : g.IsSimple) (hs : 0 < slope) (i j : ℕ) :
    ∀ᶠ z in CloverSplit.nested,
      History.entry (gramRow A m o z) (i+1) (j+1) =
        Real.sqrt (History.slack (gramRow A m o z) (i+1)) *
        Real.sqrt (History.slack (gramRow A m o z) (j+1)) *
        (History.readWord (sourceWords A) (m z.2) (o z.1) i j).re := by
  have up := hm.tendsto_atTop.comp CloverSplit.nested_mesh
  filter_upwards [word_entry hg hs S.pair.axial (sourceWords A) i j,
    up.eventually_gt_atTop (i+1),up.eventually_gt_atTop (j+1)] with z h hi hj
  have info := records_wilson (source (sourceWords A)) (m z.2) (o z.1)
  rw [h,Complex.ofReal_re]
  change _ = _ * History.kernel (source (sourceWords A)) (m z.2) (o z.1) (i+1) (j+1)
  rw [← info.read _ hi _ hj,History.decode]
  exact (mul_div_cancel₀ _ (mul_pos (Real.sqrt_pos.mpr (info.finite _ hi))
    (Real.sqrt_pos.mpr (info.finite _ hj))).ne').symm

end Products

section Recovery
open History CloverSplit
local notation "rowsAt" => gramRow A m o
local notation "raw" => readWord (sourceWords A)

def factorAt (ν : Law) (i j : ℕ) :=
  Real.sqrt (slack ν (i+1)) * Real.sqrt (slack ν (j+1))

include S in
theorem all_finite_amplitudes (hg : g.IsSimple) (hs : 0 < slope) (A : History.Family g slope)
    (I : Finset ℕ) :
    ∀ᶠ z in CloverSplit.nested, ∀ i ∈ I, ∀ j ∈ I,
      0 < factorAt (gramRow A m o z) i j ∧
      readWord (sourceWords A) (m z.2) (o z.1) i j =
        (History.decode (gramRow A m o z) (i+1) (j+1) : ℂ) := by
  have grow := hm.tendsto_atTop.comp nested_mesh
  apply (eventually_all_finset _).mpr
  intro i _
  apply (eventually_all_finset _).mpr
  intro j _
  filter_upwards [grow.eventually_gt_atTop (i+1),grow.eventually_gt_atTop (j+1),
    word_entry hg hs S.pair.axial (sourceWords A) i j] with z hi hj eq
  have info := records_wilson (source (sourceWords A)) (m z.2) (o z.1)
  refine ⟨mul_pos (Real.sqrt_pos.mpr (info.finite _ hi))
    (Real.sqrt_pos.mpr (info.finite _ hj)),eq.trans ?_⟩
  exact congrArg Complex.ofReal (info.read _ hi _ hj).symm

theorem factor_limit (i j : ℕ) :
    Tendsto (fun z => factorAt (rowsAt z) i j) CloverSplit.nested (𝓝 (factorAt P.law i j)) :=
  ((slack_limit P.built.recorded.limit (i+1)).sqrt).mul
    (slack_limit P.built.recorded.limit (j+1)).sqrt

theorem singular_mixed (hg : g.IsSimple) (hs : 0 < slope) (i j : ℕ)
    (zero : slack P.law (i+1) = 0 ∨ slack P.law (j+1) = 0)
    (nz : History.entry P.law (i+1) (j+1) ≠ 0) :
    Tendsto (fun z : ℕ × ℕ => ‖raw (m z.2) (o z.1) i j‖) CloverSplit.nested atTop := by
  have h := factor_limit P i j
  have e : factorAt P.law i j = 0 := by
    rcases zero with hi | hj
    · rw [factorAt,hi,Real.sqrt_zero,zero_mul]
    · rw [factorAt,hj,Real.sqrt_zero,mul_zero]
  rw [e] at h
  have lim := (entry_limit P.built.recorded.limit (i+1) (j+1)).norm
  apply tendsto_atTop.mpr
  intro b
  have small := h.mul_const b
  rw [zero_mul] at small
  filter_upwards [small.eventually_lt lim (norm_pos_iff.mpr nz),
    all_finite_amplitudes (S := S) hg hs A {i,j}] with z hz live
  obtain ⟨pos,eq⟩ := live i (by simp) j (by simp)
  unfold factorAt at pos
  rw [eq,Complex.norm_real,History.decode,norm_div,Real.norm_of_nonneg pos.le]
  exact (le_div_iff₀ pos).mpr ((mul_comm _ _).trans_le hz.le)

theorem singular_diagonal (i : ℕ) (zero : slack P.law (i+1) = 0) :
    Tendsto (fun z : ℕ × ℕ => (raw (m z.2) (o z.1) i i).re) CloverSplit.nested atTop ∧
    Tendsto (fun z : ℕ × ℕ =>
      (History.entry P.law (i+1) (i+1) - History.entry (rowsAt z) (i+1) (i+1))) CloverSplit.nested (𝓝 0) := by
  have esc := ((P.built.alternative i).resolve_left (not_lt.mpr zero.le)).2
  refine ⟨esc,?_⟩
  have lim := (entry_limit P.built.recorded.limit (i+1) (i+1)).const_sub
    (History.entry P.law (i+1) (i+1))
  rw [sub_self] at lim
  exact lim


/-- When the margin closes, use the diagonal increment from this grid to
the limiting Gram matrix. Its size is exactly the unreleased scale. -/
def distanceToLimit (ν μ : Law) (i : ℕ) :=
  History.entry ν (i+1) (i+1) - History.entry μ (i+1) (i+1)

theorem lost_scale {ν : Law} (i : ℕ) (zero : slack ν (i+1) = 0) (μ : Law) :
    distanceToLimit ν μ i = slack μ (i+1) := by
  unfold slack at zero
  rw [distanceToLimit,← sub_eq_zero.mp zero,slack]

theorem singular_read (hg : g.IsSimple) (hs : 0 < slope) (i j : ℕ)
    (hi : slack P.law (i+1) = 0) (hj : slack P.law (j+1) = 0) :
    ∀ᶠ z in CloverSplit.nested,
      0 < distanceToLimit P.law (rowsAt z) i ∧
      0 < distanceToLimit P.law (rowsAt z) j ∧
      raw (m z.2) (o z.1) i j = Complex.ofReal
        (History.entry (rowsAt z) (i+1) (j+1) /
          (Real.sqrt (distanceToLimit P.law (rowsAt z) i) *
           Real.sqrt (distanceToLimit P.law (rowsAt z) j))) := by
  filter_upwards [all_finite_amplitudes (S := S) hg hs A {i,j}] with z h
  have h1 := (h i (by simp) i (by simp)).1
  have h2 := (h j (by simp) j (by simp)).1
  have pos (a : ℕ) (ha : 0 < factorAt (rowsAt z) a a) : 0 < slack (rowsAt z) (a+1) := by
    apply Real.sqrt_pos.mp
    exact lt_of_le_of_ne (Real.sqrt_nonneg _) (fun e => by
      rw [factorAt,← e,zero_mul] at ha
      exact (lt_irrefl _ ha))
  rw [lost_scale i hi,lost_scale j hj]
  exact ⟨pos i h1,pos j h2,(h i (by simp) j (by simp)).2⟩

theorem singular_speed (hg : g.IsSimple) (hs : 0 < slope) (i : ℕ)
    (hi : slack P.law (i+1) = 0) :
    Tendsto (fun z : ℕ × ℕ => distanceToLimit P.law (rowsAt z) i *
      (raw (m z.2) (o z.1) i i).re) CloverSplit.nested (𝓝 (History.budget (i+1))) := by
  have mass : History.entry P.law (i+1) (i+1) = History.budget (i+1) :=
    (sub_eq_zero.mp hi).symm
  rw [← mass]
  apply (entry_limit P.built.recorded.limit (i+1) (i+1)).congr'
  filter_upwards [singular_read P hg hs i i hi hi] with z h
  rw [h.2.2,Complex.ofReal_re,← sq,Real.sq_sqrt h.1.le,mul_div_cancel₀ _ h.1.ne']
  rfl


def blockOK (ν : Law) (A : History.Family g slope) (m o : ℕ → ℕ)
    (z : ℕ × ℕ) (n : ℕ) : Prop :=
  ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n,
    0 < factorAt (gramRow A m o z) i j ∧
    readWord (sourceWords A) (m z.2) (o z.1) i j =
      (History.decode (gramRow A m o z) (i+1) (j+1) : ℂ) ∧
    (0 < slack ν (i+1) → 0 < slack ν (j+1) →
      dist (readWord (sourceWords A) (m z.2) (o z.1) i j)
        (History.decode ν (i+1) (j+1) : ℂ) < radius n) ∧
    (slack ν (i+1) = 0 → (n:ℝ) < (readWord (sourceWords A) (m z.2) (o z.1) i i).re)

theorem finite_block (hg : g.IsSimple) (hs : 0 < slope) (n : ℕ) :
    ∀ᶠ z in CloverSplit.nested, blockOK P.law A m o z n := by
  unfold blockOK
  apply (eventually_all_finset _).mpr
  intro i hi
  apply (eventually_all_finset _).mpr
  intro j hj
  have good : ∀ᶠ z in CloverSplit.nested, 0 < slack P.law (i+1) → 0 < slack P.law (j+1) →
      dist (raw (m z.2) (o z.1) i j) (History.decode P.law (i+1) (j+1) : ℂ) < radius n := by
    by_cases a : 0 < slack P.law (i+1)
    · by_cases b : 0 < slack P.law (j+1)
      · have lim := P.built.recoverable i j a b
        rw [← decode_eq] at lim
        exact (Metric.tendsto_nhds.mp lim _ (radius_positive n)).mono fun _ e _ _ => e
      · exact Eventually.of_forall fun _ _ h => (b h).elim
    · exact Eventually.of_forall fun _ h => (a h).elim
  have big : ∀ᶠ z in CloverSplit.nested, slack P.law (i+1) = 0 →
      (n:ℝ) < (raw (m z.2) (o z.1) i i).re := by
    by_cases h : slack P.law (i+1) = 0
    · exact ((singular_diagonal P i h).1.eventually_gt_atTop (n:ℝ)).mono fun _ e _ => e
    · exact Eventually.of_forall fun _ e => (h e).elim
  filter_upwards [all_finite_amplitudes (S := S) hg hs A (Finset.range n),good,big]
    with z read near high
  exact ⟨(read i hi j hj).1,(read i hi j hj).2,near,high⟩

/-- No new subsequence. Retain the largest certified block up to the
current mesh index, measuring all decoded entries at the same precision. -/
theorem growing_blocks (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ depth : ℕ × ℕ → ℕ, Tendsto depth CloverSplit.nested atTop ∧
      ∀ z, blockOK P.law A m o z (depth z) := by
  let cuts (z : ℕ × ℕ) := (Finset.range (z.2+1)).filter (blockOK P.law A m o z)
  have ne (z) : (cuts z).Nonempty := by
    refine ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),?_⟩⟩
    intro i hi
    exact False.elim ((Nat.not_lt_zero i) (Finset.mem_range.mp hi))
  refine ⟨fun z => (cuts z).max' (ne z),tendsto_atTop.mpr ?_,
    fun z => (Finset.mem_filter.mp (Finset.max'_mem (cuts z) (ne z))).2⟩
  intro n
  filter_upwards [nested_mesh.eventually_ge_atTop n,finite_block P hg hs n] with z ge ok
  exact Finset.le_max' _ n (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ge),ok⟩)

theorem moving_axial (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ depth : ℕ × ℕ → ℕ, Tendsto depth CloverSplit.nested atTop ∧
      ∀ i j : ℕ × ℕ → ℕ, (∀ᶠ z in CloverSplit.nested, 2*i z < depth z ∧ 2*j z < depth z) →
        Tendsto (fun z => raw (m z.2) (o z.1) (2*i z) (2*j z) -
          (recorded P.law (i z) (j z) : ℂ)) CloverSplit.nested (𝓝 0) := by
  obtain ⟨d,grows,ok⟩ := growing_blocks P hg hs
  refine ⟨d,grows,?_⟩
  intro i j inside
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (radius_small.comp grows) (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [inside] with z hz
  have e := (ok z _ (Finset.mem_range.mpr hz.1) _ (Finset.mem_range.mpr hz.2)).2.2.1
    (live_slot P _) (live_slot P _)
  rw [← dist_eq_norm,recorded,← decode_eq]
  exact e.le

end Recovery
end
end NativePisotInterface.Singular.Past.Wilson
#print axioms NativePisotInterface.Singular.Past.Wilson.all_finite_amplitudes
#print axioms NativePisotInterface.Singular.Past.Wilson.singular_mixed
#print axioms NativePisotInterface.Singular.Past.Wilson.singular_diagonal
#print axioms NativePisotInterface.Singular.Past.Wilson.singular_read
#print axioms NativePisotInterface.Singular.Past.Wilson.singular_speed
#print axioms NativePisotInterface.Singular.Past.Wilson.growing_blocks
#print axioms NativePisotInterface.Singular.Past.Wilson.moving_axial
#print axioms NativePisotInterface.Singular.Past.Wilson.grid_lift
#print axioms NativePisotInterface.Singular.Past.Wilson.dense_displacements
#print axioms NativePisotInterface.Singular.Past.Wilson.displacement_limit
#print axioms NativePisotInterface.Singular.Past.Wilson.axial_moments
#print axioms NativePisotInterface.Singular.Past.Wilson.translated_fourth
#print axioms NativePisotInterface.Singular.Past.Wilson.word_alternative
#print axioms NativePisotInterface.Singular.Past.Wilson.placed_word_limit
#print axioms NativePisotInterface.Singular.Past.Wilson.translated_diagonal
#print axioms NativePisotInterface.Singular.Past.Wilson.fourth_balance
#print axioms NativePisotInterface.Singular.Past.Wilson.translated_selection
#print axioms NativePisotInterface.Singular.Past.Wilson.clock_limit
#print axioms NativePisotInterface.Singular.Past.Wilson.positive_from_record
#print axioms NativePisotInterface.Singular.Past.Wilson.charge_test
#print axioms NativePisotInterface.Singular.Past.Wilson.clock_zero
#print axioms NativePisotInterface.Singular.Past.Wilson.reserve_floor
#print axioms NativePisotInterface.Singular.Past.Wilson.finite_reserve
#print axioms NativePisotInterface.Singular.Past.Wilson.joint_on_selected_record
#print axioms NativePisotInterface.Singular.Past.Wilson.history_support
#print axioms NativePisotInterface.Singular.Past.Wilson.product_control
#print axioms NativePisotInterface.Singular.Past.Wilson.word_length
#print axioms NativePisotInterface.Singular.Past.Wilson.word_index
#print axioms NativePisotInterface.Singular.Past.Wilson.uniform_physical_words
#print axioms NativePisotInterface.Singular.Past.Wilson.full_gram
#print axioms NativePisotInterface.Singular.Past.Wilson.wilson_entries
#print axioms NativePisotInterface.Singular.Past.Wilson.placed_moments
