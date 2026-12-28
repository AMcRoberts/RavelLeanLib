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

end
end NativePisotInterface.Singular.Past.Wilson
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
