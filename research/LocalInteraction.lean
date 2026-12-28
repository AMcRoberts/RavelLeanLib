import research.TransitionSpectrum

/-! The paired incidence observer. Both sheets must be present to
register an interaction. We keep the ordered child occurrences, so
two visits to one overlap state are two different clock intervals. -/
namespace NativePisotInterface.Singular.JointSpectral.Observer
open PisotSpec PisotSpec.Subst StaggeredReturnFamily
open Foundations.Substitutions.YangMills Foundations.Substitutions.Model
open Foundations.Substitutions.Model.PisotMassGap PairedOccurrenceEnumeration
open MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ} {T : Finset (Overlap n)}
    (R : ReturnPair σ β ℓ T)

def openAt (h : ℕ → Bool) (k : ℕ) :=
  let u := walk R h k
  max (duration ℓ (counts σ false u))
    (β^u.length * R.root.2.2 + duration ℓ (counts σ true u))

def closeAt (h : ℕ → Bool) (k : ℕ) :=
  let u := walk R h k
  min (duration ℓ (counts σ false u) + ℓ R.root.1)
    (β^u.length * R.root.2.2 + duration ℓ (counts σ true u) + ℓ R.root.2.1)

theorem local_endpoints (len : σ.LengthVec β ℓ) (h : ℕ → Bool) (k : ℕ) :
    let u := walk R h k
    let p := duration ℓ (counts σ false u)
    let q := β^u.length * R.root.2.2 + duration ℓ (counts σ true u)
    openAt R h k - p = max 0 R.root.2.2 ∧
    openAt R h k - q = max 0 (-R.root.2.2) ∧
    closeAt R h k - openAt R h k = ovLen ℓ R.root := by
  intro u p q
  have off : q - p = R.root.2.2 := by
    change β^u.length * R.root.2.2 + duration ℓ (counts σ true u) -
      duration ℓ (counts σ false u) = _
    rw [add_sub_assoc,paired_clock len u _ (legal_walk R h k),add_sub_cancel]
  have a : openAt R h k - p = max 0 R.root.2.2 := by
    change max p q - p = _
    rw [← max_sub_sub_right,sub_self,off]
  have b : openAt R h k - q = max 0 (-R.root.2.2) := by
    change max p q - q = _
    rw [max_comm,← max_sub_sub_right,sub_self,← neg_sub q p,off]
  refine ⟨a,b,?_⟩
  change min (p + ℓ R.root.1) (q + ℓ R.root.2.1) - openAt R h k = _
  rw [← sub_sub_sub_cancel_right _ _ p,a,← min_sub_sub_right,add_sub_cancel_left,
    add_sub_right_comm,off,ovLen]

def population (σ : Subst n) (β : ℝ) (ℓ : Fin n → ℝ) (o : Overlap n) (k : ℕ) :=
  wordIter (σ.trapSub β ℓ) k o

def clock (ℓ : Fin n → ℝ) (w : List (Overlap n)) (j : ℕ) :=
  ((w.take j).map (ovLen ℓ)).sum

theorem increment (w : List (Overlap n)) (i : ℕ) (hi : i < w.length) :
    clock ℓ w (i+1) = clock ℓ w i + ovLen ℓ w[i] := by
  rw [clock,clock,List.take_succ_eq_append_getElem hi,List.map_append,List.sum_append,
    List.map_singleton,List.sum_singleton]

theorem population_mem (len : σ.LengthVec β ℓ) (ex : 1 < β)
    (tr : σ.IsTrapSet β ℓ T) {o : Overlap n} (ho : o ∈ T) (k : ℕ) :
    ∀ q ∈ population σ β ℓ o k, q ∈ T := by
  induction k with
  | zero => simpa [population,wordIter] using ho
  | succ k ih =>
    intro q hq
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hq
    exact tr.closed a (ih a ha) q (σ.trapSub_mem len (zero_lt_one.trans ex)
      (tr.overlap a (ih a ha)) h)

theorem exposure (len : σ.LengthVec β ℓ) (ex : 1 < β)
    (tr : σ.IsTrapSet β ℓ T) {o : Overlap n} (ho : o ∈ T) (k : ℕ) :
    ((population σ β ℓ o k).map (ovLen ℓ)).sum = β^k * ovLen ℓ o := by
  have w := ATGConclusions.full_width len (zero_lt_one.trans ex) tr ho k
  rw [← w,OverlapCoincidence.unmatchedWidth]
  apply congrArg List.sum
  exact List.map_congr_left fun q h =>
    (show OverlapCoincidence.unmatchedWeight ℓ q = ovLen ℓ q from
      if_neg (tr.noncoin q (population_mem len ex tr ho k q h))).symm

theorem clock_refine (len : σ.LengthVec β ℓ) (ex : 1 < β)
    (tr : σ.IsTrapSet β ℓ T) (w : List (Overlap n)) (hw : ∀ o ∈ w, o ∈ T)
    (s : ℕ) :
    ((w.flatMap (fun o => population σ β ℓ o s)).map (ovLen ℓ)).sum =
      β^s * (w.map (ovLen ℓ)).sum := by
  induction w with
  | nil => simp
  | cons o w ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,
      exposure len ex tr (hw o List.mem_cons_self) s,
      ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)),List.map_cons,List.sum_cons,mul_add]


theorem prefix_refine (len : σ.LengthVec β ℓ) (ex : 1 < β)
    (tr : σ.IsTrapSet β ℓ T) (k s j : ℕ) :
    let w := population σ β ℓ R.root k
    let v := (w.take j).flatMap (fun o => population σ β ℓ o s)
    clock ℓ (population σ β ℓ R.root (k+s)) v.length / β^(k+s) =
      clock ℓ w j / β^k := by
  intro w v
  have split : population σ β ℓ R.root (k+s) =
      v ++ (w.drop j).flatMap (fun o => population σ β ℓ o s) := by
    rw [show population σ β ℓ R.root (k+s) =
      w.flatMap (fun o => population σ β ℓ o s) from wordIter_add _ _ _ _]
    unfold v
    rw [← List.flatMap_append,List.take_append_drop]
  have mem : ∀ o ∈ w.take j, o ∈ T := fun o ho =>
    population_mem len ex tr R.mem k o (List.mem_of_mem_take ho)
  rw [split,clock,List.take_left,show (v.map (ovLen ℓ)).sum =
    β^s * ((w.take j).map (ovLen ℓ)).sum from clock_refine len ex tr _ mem s,
    pow_add,mul_comm (β^k),mul_div_mul_left _ _ (pow_ne_zero s (zero_lt_one.trans ex).ne')]
  rfl

section Detector
variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
  (D : CompletePacket L V ℝ) [Nonempty D.NC]

theorem channel_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : unitary (Matrix ι ι ℝ)) (A : Matrix ι ι ℝ) (p : ι → ℝ) (pos : ∀ i, 0 ≤ p i) :
    let B := Matrix.diagonal (fun i => Real.sqrt (p i)) * A *
      Matrix.diagonal (fun i => Real.sqrt (p i))
    let M := B * star (U : Matrix ι ι ℝ)
    (∑ a, ∑ i, M i a ^ 2) = ∑ j, ∑ i, A i j ^ 2 * p i * p j := by
  intro B M
  have gram (X : Matrix ι ι ℝ) :
      (Xᴴ * X).trace = ∑ a, ∑ i, X i a ^ 2 := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.diag_apply,Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.conjTranspose_apply,star_trivial,sq]
  have back : M * Mᴴ = B * Bᴴ := by
    change (B * star (U : Matrix ι ι ℝ)) *
      (B * star (U : Matrix ι ι ℝ))ᴴ = _
    rw [Matrix.conjTranspose_mul,show (star (U : Matrix ι ι ℝ))ᴴ =
      (U : Matrix ι ι ℝ) from star_star _,← Matrix.mul_assoc,
      Matrix.mul_assoc B,Unitary.coe_star_mul_self,Matrix.mul_one]
  rw [← gram M,Matrix.trace_mul_comm,back,Matrix.trace_mul_comm,gram B]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  unfold B
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,mul_pow,mul_pow,Real.sq_sqrt (pos i),
    Real.sq_sqrt (pos j),mul_comm (p i)]

/-- Resolve the input in the actual occurrence basis. The spectral
components of that input interfere before taking a squared modulus. -/
def legs (p : D.NC → ℝ) : Matrix D.NC D.NC ℝ :=
  Matrix.diagonal (fun i => Real.sqrt (p i)) * modes D (velocity D) *
    Matrix.diagonal (fun i => Real.sqrt (p i))

def detector (p : D.NC → ℝ) : Matrix D.NC D.NC ℝ :=
  legs D p * star ((herm D).eigenvectorUnitary : Matrix D.NC D.NC ℝ)

def localPower (p : D.NC → ℝ) (a : D.NC) : ℝ :=
  ∑ i, detector D p i a ^ 2

omit [Nonempty D.NC] in
theorem power_nonneg (p : D.NC → ℝ) (a : D.NC) : 0 ≤ localPower D p a :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

omit [Nonempty D.NC] in
theorem total_power (p : D.NC → ℝ) (pos : ∀ i, 0 ≤ p i) :
    ∑ a, localPower D p a = interactionTrace D p p := by
  rw [trace_expansion]
  exact channel_sum (herm D).eigenvectorUnitary (modes D (velocity D)) p pos

def shellFactors (r : ℝ) (i : D.NC) := propagation (masses D i) r

theorem distribution (h : ℕ → Bool) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    (∑ a, jointWeight R h k * localPower D (shellFactors D r) a) = fullTrace D R h k r := by
  have pos (i : D.NC) : 0 ≤ shellFactors D r i := by
    unfold shellFactors propagation
    split
    · exact (radial_real (by assumption) hr).2.le
    · exact zero_le_one
  rw [← Finset.mul_sum,total_power D _ pos]
  rfl
end Detector


open SourceMassBudget.Native
variable (len : σ.LengthVec β ℓ) (ex : 1 < β) (tr : σ.IsTrapSet β ℓ T)
local notation "C" => packet σ β ℓ ex.le len T tr.closed

def vertex (o : Overlap n) (ho : o ∈ T) : (C).NC :=
  let v : proper ℓ T := ⟨o,Finset.mem_filter.mpr ⟨ho,tr.overlap o ho⟩⟩
  ⟨v,(packet_coin σ β ℓ ex.le len T tr.closed v).mpr (tr.noncoin o ho)⟩

local notation "events" => population σ β ℓ R.root
variable (k : ℕ)

def record (j : Fin (events k).length) : (C).NC :=
  vertex len ex tr ((events k).get j)
    (population_mem len ex tr R.mem k _ (List.get_mem _ _))

def elapsed (R : ReturnPair σ β ℓ T) (k j : ℕ) :=
  clock ℓ (population σ β ℓ R.root k) j / β^k

def lag (j : Fin (events k).length) := elapsed R k (j.val + 1) - elapsed R k j.val

theorem lag_exact (j : Fin (events k).length) :
    lag R k j = ovLen ℓ ((events k).get j) / β^k := by
  rw [lag,elapsed,elapsed,← sub_div,increment _ _ j.isLt,add_sub_cancel_left]
  rfl

include len ex tr in
theorem lag_pos (j : Fin (events k).length) : 0 < lag R k j := by
  rw [lag_exact]
  exact div_pos (ovLen_pos len.1 (tr.overlap _ (population_mem len ex tr R.mem k _
    (List.get_mem _ _)))) (pow_pos (zero_lt_one.trans ex) _)

include len ex tr in
theorem clock_total : (∑ j, lag R k j) = ovLen ℓ R.root := by
  simp_rw [lag_exact]
  rw [← Finset.sum_div,← Fin.sum_ofFn]
  change (List.ofFn (ovLen ℓ ∘ (events k).get)).sum / β^k = _
  rw [← List.map_ofFn,List.ofFn_get,
    exposure len ex tr R.mem k,mul_div_cancel_left₀ _ (pow_ne_zero k (zero_lt_one.trans ex).ne')]


/-- Each recorded interval sets its own probe separation. The source
column is determined by the indexed occurrence that was actually met. -/
def intensity (h : ℕ → Bool) (j : Fin (events k).length) :=
  jointWeight R h k * localPower C (@shellFactors _ _ _ _ _ C ⟨record R len ex tr k j⟩ (lag R k j)) (record R len ex tr k j)

theorem intensity_nonneg (h : ℕ → Bool) (j : Fin (events k).length) :
    0 ≤ intensity R len ex tr k h j :=
  mul_nonneg (weight_pos R len ex h k).le (power_nonneg _ _ _)

/-- The measure of detector time is accumulated only while both inputs
are live. Its total is left unnormalized so a silent record has zero mass. -/
def observation (h : ℕ → Bool) : Measure ℝ :=
  ∑ j : Fin (events k).length, ENNReal.ofReal (intensity R len ex tr k h j) •
    (volume.restrict (Set.Ico (elapsed R k j.val) (elapsed R k (j.val+1))))

def observedTrace (h : ℕ → Bool) :=
  ∑ j : Fin (events k).length, intensity R len ex tr k h j * lag R k j

theorem measure_total (h : ℕ → Bool) :
    observation R len ex tr k h Set.univ =
      ENNReal.ofReal (observedTrace R len ex tr k h) := by
  rw [observation,Measure.finsetSum_apply,observedTrace,ENNReal.ofReal_sum_of_nonneg
    (fun j _ => mul_nonneg (intensity_nonneg R len ex tr k h j) (lag_pos R len ex tr k j).le)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,
    Real.volume_Ico,ENNReal.ofReal_mul (intensity_nonneg R len ex tr k h j)]
  rfl

theorem active_iff (h : ℕ → Bool) :
    0 < observedTrace R len ex tr k h ↔
      ∃ (j : Fin (events k).length) (i : (C).NC),
        detector C (@shellFactors _ _ _ _ _ C ⟨record R len ex tr k j⟩ (lag R k j)) i (record R len ex tr k j) ≠ 0 := by
  have nn (j : Fin (events k).length) := mul_nonneg (intensity_nonneg R len ex tr k h j)
    (lag_pos R len ex tr k j).le
  unfold observedTrace
  rw [Finset.sum_pos_iff_of_nonneg (fun j _ => nn j)]
  simp only [Finset.mem_univ,true_and]
  apply exists_congr
  intro j
  rw [mul_pos_iff_of_pos_right (lag_pos R len ex tr k j),intensity,
    mul_pos_iff_of_pos_left (weight_pos R len ex h k),localPower,
    Finset.sum_pos_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [Finset.mem_univ,true_and,sq_pos_iff]


theorem segment (h : ℕ → Bool) (a b : ℝ) :
    observation R len ex tr k h (Set.Ico a b) =
      ∑ j : Fin (events k).length, ENNReal.ofReal (intensity R len ex tr k h j *
        (min b (elapsed R k (j.val+1)) - max a (elapsed R k j.val))) := by
  rw [observation,Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply measurableSet_Ico,
    Set.Ico_inter_Ico,Real.volume_Ico,ENNReal.ofReal_mul (intensity_nonneg R len ex tr k h j)]

def start (h : ℕ → Bool) (k : ℕ) :=
  openAt R h k / β^(walk R h k).length - max 0 R.root.2.2

def finish (h : ℕ → Bool) (k : ℕ) :=
  closeAt R h k / β^(walk R h k).length - max 0 R.root.2.2

include len in
theorem span_time (h : ℕ → Bool) (m : ℕ) :
    finish R h m - start R h m = ovLen ℓ R.root / β^(walk R h m).length := by
  rw [finish,start,sub_sub_sub_cancel_right,← sub_div,(local_endpoints R len h m).2.2]

/-- A reading confined to the exact two-sheet return interval. Its
resolution is the number of edges in the combined return walk. -/
def localReading (h : ℕ → Bool) (m : ℕ) :=
  observation R len ex tr (walk R h m).length h (Set.Ico (start R h m) (finish R h m))

theorem local_read (h : ℕ → Bool) (m : ℕ) :
    let d := (walk R h m).length
    localReading R len ex tr h m =
      ∑ j : Fin (events d).length, ENNReal.ofReal (intensity R len ex tr d h j *
        (min (finish R h m) (elapsed R d (j.val+1)) - max (start R h m) (elapsed R d j.val))) :=
  segment R len ex tr _ h _ _


open Filter Foundations.Substitutions.YangMills.Spectral
open scoped Topology

/- A shrinking event does not retain a constant external probe separation. -/
include len ex tr in
theorem lag_shrinks (j : ∀ m, Fin (events m).length) :
    Tendsto (fun m => lag R m (j m)) atTop (𝓝[>] (0:ℝ)) := by
  let M := T.sup' ⟨R.root,R.mem⟩ (ovLen ℓ)
  have small : Tendsto (fun m : ℕ => M / β^m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt ex)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun m => lag_pos R len ex tr m _⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds small
    (fun m => (lag_pos R len ex tr m _).le)
  intro m
  change lag R m (j m) ≤ M / β^m
  rw [lag_exact]
  exact div_le_div_of_nonneg_right (Finset.le_sup' _ (population_mem len ex tr R.mem m _
    (List.get_mem _ _))) (pow_pos (zero_lt_one.trans ex) m).le

def halfScale (r : ℝ) := r^4 * Real.log r⁻¹
def scale (r : ℝ) := r^8 * (Real.log r⁻¹)^2

theorem scale_eq (r : ℝ) : scale r = halfScale r ^ 2 := by
  rw [halfScale,mul_pow,← pow_mul]
  rfl

theorem shell_scale (a : ℝ) :
    Tendsto (fun r => halfScale r * propagation a r) (𝓝[>] 0) (𝓝 0) := by
  have first : Tendsto (fun r : ℝ => -(r * Real.log r)) (𝓝[>] 0) (𝓝 0) := by
    simpa using! Real.continuous_mul_log.neg.continuousAt
      (x := (0:ℝ)) |>.continuousWithinAt (s := Set.Ioi (0:ℝ)) |>.tendsto
  have eq (r : ℝ) : halfScale r = -(r * Real.log r) * r^3 := by
    rw [halfScale,Real.log_inv,mul_neg,neg_mul,mul_comm _ (r^3),← mul_assoc,← pow_succ]
  by_cases ha : 0 < a
  · let f (p : Spatial) := 1 / (2*a) * Real.exp (-1 * ‖p‖)
    have bound {r : ℝ} (hr : 0 < r) :
        ‖r^3 * propagation a r‖ ≤ ∫ p, f p := by
      rw [propagation,if_pos ha,norm_mul,Real.norm_of_nonneg (pow_pos hr _).le]
      have cmp : ‖(radial a (r : ℂ)).re‖ ≤ ‖radial a (r : ℂ)‖ :=
        Complex.abs_re_le_norm _
      apply le_trans (mul_le_mul_of_nonneg_left cmp (pow_pos hr _).le)
      have dim : Module.finrank ℝ Spatial = 3 := by simp [Spatial]
      have transform := Measure.integral_comp_inv_smul_of_nonneg volume (mode a (r : ℂ)) hr.le
      rw [dim] at transform
      rw [← Real.norm_of_nonneg (pow_pos hr 3).le,← norm_smul,radial,← transform]
      apply norm_integral_le_of_norm_le ((decay one_pos).const_mul (1 / (2*a)))
      refine Eventually.of_forall fun p => ?_
      have read := mode_le ha hr (z := (r : ℂ)) le_rfl (r⁻¹ • p)
      rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,← mul_assoc,neg_mul,
        mul_inv_cancel₀ hr.ne'] at read
      exact read
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have upper := first.norm.mul (tendsto_const_nhds (x := ∫ p, f p))
    rw [norm_zero,zero_mul] at upper
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [eq,mul_assoc,norm_mul]
    exact mul_le_mul_of_nonneg_left (bound hr) (norm_nonneg _)
  · have p : Tendsto (fun r : ℝ => r^3) (𝓝[>] 0) (𝓝 0) := by
      simpa using! (continuous_id.pow 3).continuousAt (x := (0:ℝ)) |>.continuousWithinAt
        (s := Set.Ioi (0:ℝ)) |>.tendsto
    simp only [eq,propagation,if_neg ha,mul_one]
    simpa using first.mul p


section Response
variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
  (D : CompletePacket L V ℝ) [Nonempty D.NC]

theorem full_limit (h : ℕ → Bool) (l : ℕ) :
    Tendsto (fun r => scale r * fullTrace D R h l r) (𝓝[>] 0) (𝓝 0) := by
  let f (j i : D.NC) (r : ℝ) :=
    strength D R h l i j * ((halfScale r * propagation (masses D i) r) *
      (halfScale r * propagation (masses D j) r))
  have one (j i : D.NC) : Tendsto (f j i) (𝓝[>] 0) (𝓝 0) := by
    have e := ((shell_scale (masses D i)).mul (shell_scale (masses D j))).const_mul
      (strength D R h l i j)
    rw [zero_mul,mul_zero] at e
    exact e
  have two (j : D.NC) : Tendsto (fun r => ∑ i, f j i r) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => one j i)
  have all : Tendsto (fun r => ∑ j, ∑ i, f j i r) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun j _ => two j)
  apply all.congr
  intro r
  rw [fullTrace_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [scale_eq,sq]
  unfold f
  ac_rfl

theorem column_le (len : σ.LengthVec β ℓ) (ex : 1 < β)
    (h : ℕ → Bool) (l : ℕ) (a : D.NC) {r : ℝ} (hr : 0 < r) :
    jointWeight R h l * localPower D (shellFactors D r) a ≤ fullTrace D R h 0 r := by
  rw [← distribution R D h 0 hr,weight_exact R len ex h l,weight_exact R len ex h 0]
  exact Finset.single_le_sum (f := fun b => gain R false false ^ 2 *
    localPower D (shellFactors D r) b)
    (fun b _ => mul_nonneg (sq_nonneg _) (power_nonneg _ _ b)) (Finset.mem_univ a)

end Response


theorem local_uniform (h : ℕ → Bool) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ j : Fin (events m).length,
      scale (lag R m j) * intensity R len ex tr m h j < ε := by
  let : Nonempty (C).NC := ⟨vertex len ex tr R.root R.mem⟩
  have lim := full_limit R C h 0
  obtain ⟨δ,d,small⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (lim.eventually (gt_mem_nhds pos))
  let M := T.sup' ⟨R.root,R.mem⟩ (ovLen ℓ)
  have clockLim : Tendsto (fun m : ℕ => M / β^m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt ex)
  filter_upwards [clockLim.eventually (gt_mem_nhds d)] with m bound
  intro j
  have lp := lag_pos R len ex tr m j
  have less : lag R m j < δ := by
    rw [lag_exact]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (Finset.le_sup' _ (population_mem len ex tr R.mem m _ (List.get_mem _ _)))
      (pow_pos (zero_lt_one.trans ex) m).le) bound
  have scaled : 0 ≤ scale (lag R m j) := (scale_eq _).symm ▸ sq_nonneg _
  have col : intensity R len ex tr m h j ≤ fullTrace C R h 0 (lag R m j) :=
    column_le R C len ex h m (record R len ex tr m j) lp
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left col scaled) (small ⟨lp,less⟩)

/-- The event weight is the detector power times the part of its interval
inside the observer's actual return. -/
def seen (h : ℕ → Bool) (m : ℕ) (j : Fin (events (walk R h m).length).length) :=
  let d := (walk R h m).length
  intensity R len ex tr d h j * max 0
    (min (finish R h m) (elapsed R d (j.val+1)) - max (start R h m) (elapsed R d j.val))

def count (h : ℕ → Bool) (m : ℕ) := ∑ j, seen R len ex tr h m j

theorem seen_nonneg (h : ℕ → Bool) (m : ℕ) (j : Fin (events (walk R h m).length).length) :
    0 ≤ seen R len ex tr h m j :=
  mul_nonneg (intensity_nonneg R len ex tr _ h _) (le_max_left _ _)

theorem count_eq (h : ℕ → Bool) (m : ℕ) :
    localReading R len ex tr h m = ENNReal.ofReal (count R len ex tr h m) := by
  rw [local_read,count,ENNReal.ofReal_sum_of_nonneg (fun j _ => seen_nonneg R len ex tr h m j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [seen, ENNReal.ofReal_mul (intensity_nonneg R len ex tr _ h _),
    ENNReal.ofReal_max,ENNReal.ofReal_zero]
  rw [max_eq_right (show (0:ℝ≥0∞) ≤ _ from bot_le)]

def sampled (h : ℕ → Bool) (m : ℕ) :=
  let d := (walk R h m).length
  (∑ j : Fin (events d).length, seen R len ex tr h m j *
    (scale (lag R d j) * intensity R len ex tr d h j)) / count R len ex tr h m

theorem sampled_limit (h : ℕ → Bool) : Tendsto (sampled R len ex tr h) atTop (𝓝 0) := by
  have nn (m : ℕ) : 0 ≤ count R len ex tr h m :=
    Finset.sum_nonneg fun j _ => seen_nonneg R len ex tr h m j
  apply tendsto_order.mpr
  constructor
  · intro b hb
    refine Eventually.of_forall fun m => lt_of_lt_of_le hb (div_nonneg ?_ (nn m))
    refine Finset.sum_nonneg fun j _ => mul_nonneg (seen_nonneg R len ex tr h m j)
      (mul_nonneg ?_ (intensity_nonneg R len ex tr _ h _))
    rw [scale_eq]
    exact sq_nonneg _
  · intro b hb
    have grows : Tendsto (fun m => (walk R h m).length) atTop atTop :=
      tendsto_atTop_mono (walk_depth R h) tendsto_id
    filter_upwards [grows.eventually (local_uniform R len ex tr h (half_pos hb))] with m small
    unfold sampled
    dsimp only
    rcases (nn m).eq_or_lt with zero | live
    · rw [← zero,div_zero]
      exact hb
    · apply lt_of_le_of_lt _ (half_lt_self hb)
      apply (div_le_iff₀ live).mpr
      rw [count,Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_comm (b/2)]
      exact mul_le_mul_of_nonneg_left (small j).le (seen_nonneg R len ex tr h m j)


theorem event_trace_test (h : ℕ → Bool) {g : YangMills.GaugeGroup}
    {Y : YangMills.WilsonFamily g} (P : YangMills.Hierarchy Y) (order : ℕ → ℕ) :
    P.Properties order → ∀ᶠ d : ℕ in atTop, ∀ j : Fin (events d).length,
      P.traceTwo (lag R d j) ≠ (intensity R len ex tr d h j : ℂ) := by
  intro props
  let a := 3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4
  have pos : 0 < a := props.nonfree.amplitudePositive
  have lim : Tendsto (fun r => (scale r • P.traceTwo r).re) (𝓝[>] (0:ℝ)) (𝓝 a) :=
    Complex.continuous_re.continuousAt.tendsto.comp props.nonfree.shortDistance
  obtain ⟨δ,dp,lower⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (lim.eventually (lt_mem_nhds (half_lt_self pos)))
  let M := T.sup' ⟨R.root,R.mem⟩ (ovLen ℓ)
  have small : Tendsto (fun m : ℕ => M / β^m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt ex)
  filter_upwards [small.eventually (gt_mem_nhds dp),local_uniform R len ex tr h (half_pos pos)]
    with d hd up
  intro j same
  have lt : lag R d j < δ := by
    rw [lag_exact]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (Finset.le_sup' _ (population_mem len ex tr R.mem d _ (List.get_mem _ _)))
      (pow_pos (zero_lt_one.trans ex) d).le) hd
  have high : a/2 < (scale (lag R d j) • P.traceTwo (lag R d j)).re :=
    lower ⟨lag_pos R len ex tr d j,lt⟩
  rw [same,Complex.real_smul,← Complex.ofReal_mul,Complex.ofReal_re] at high
  exact (up j).not_ge high.le

/-- Coordinates in units of the interval measured at each encounter.
The same occurrence calibrates both test points in either order. -/
def observerPair (h : ℕ → Bool) (m : ℕ) (x y u : Momentum) :=
  letI : Nonempty (C).NC := ⟨vertex len ex tr R.root R.mem⟩
  let d := (walk R h m).length
  ∑ j : Fin (events d).length, (seen R len ex tr h m j : ℂ) *
    orderedTrace C R h d (lag R d j • (x-y)) u

theorem observer_exchange (h : ℕ → Bool) (m : ℕ) (x y : Momentum) (sp : square (x-y) < 0) :
    Tendsto (fun u => observerPair R len ex tr h m x y u -
        observerPair R len ex tr h m y x u) (𝓝 0) (𝓝 0) := by
  let d := (walk R h m).length
  let : Nonempty (C).NC := ⟨vertex len ex tr R.root R.mem⟩
  have neg (j : Fin (events d).length) : square (lag R d j • (x-y)) < 0 := by
    let r := lag R d j
    change (r * energy (x-y))^2 - ‖r • space (x-y)‖^2 < 0
    rw [norm_smul,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,← mul_sub]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos (lag_pos R len ex tr d j)) sp
  have each (j : Fin (events d).length) :=
    (ordered_exchange C R len ex h h d d _ (neg j)).const_mul (seen R len ex tr h m j : ℂ)
  have sum := tendsto_finsetSum Finset.univ (fun j _ => each j)
  simp only [← smul_neg,neg_sub,mul_sub,mul_zero,Finset.sum_sub_distrib,Finset.sum_const_zero] at sum
  exact sum


include len ex in
theorem timestamp (h : ℕ → Bool) (m : ℕ) (x : ℝ)
    (hx : OpenOverlapInterval ℓ R.root x) :
    let u := walk R h m
    let t := u.foldr (σ.overlapPullback β ℓ) x - max 0 R.root.2.2
    OpenOverlapInterval ℓ R.root (t + max 0 R.root.2.2) ∧
    t - start R h m = (x - max 0 R.root.2.2) / β^u.length ∧
    t ∈ Set.Ioo (start R h m) (finish R h m) := by
  intro u t
  let a := max 0 R.root.2.2
  have b := zero_lt_one.trans ex
  have e := σ.overlapPullback_foldr_mul b.ne' ℓ u x
  have c := counts_read len false u
  simp only [Bool.false_eq_true,if_false] at c
  rw [← c] at e
  have rate := pow_pos b u.length
  have fromStart : t - start R h m = (x - a) / β^u.length := by
    change (u.foldr (σ.overlapPullback β ℓ) x - a) -
      (openAt R h m / β^u.length - a) = _
    have opening : openAt R h m - duration ℓ (counts σ false u) = a :=
      (local_endpoints R len h m).1
    rw [sub_sub_sub_cancel_right,eq_div_iff rate.ne',sub_mul,div_mul_cancel₀ _ rate.ne',
      mul_comm _ (β^u.length),e,sub_eq_iff_eq_add.mp opening]
    rw [add_comm a,add_sub_add_left_eq_sub]
  have low : a < x := max_lt hx.1 hx.2.2.1
  have high : x < min (ℓ R.root.1) (R.root.2.2 + ℓ R.root.2.1) :=
    lt_min hx.2.1 hx.2.2.2
  refine ⟨?_,fromStart,sub_pos.mp (fromStart.symm ▸ div_pos (sub_pos.mpr low) rate),?_⟩
  · unfold t
    rw [sub_add_cancel]
    exact (legal_walk R h m).pullback_valid σ b len hx
  · apply (sub_lt_sub_iff_right (start R h m)).mp
    rw [fromStart,span_time R len,ovLen]
    exact div_lt_div_of_pos_right ((sub_lt_sub_iff_right a).mpr high) rate

theorem observer_frame (h : ℕ → Bool) (m : ℕ) (g : Motion) (x y u : Momentum) :
    let M := g.frame.val.val
    observerPair R len ex tr h m (M x + g.shift) (M y + g.shift) (M u) =
      observerPair R len ex tr h m x y u := by
  intro M
  let : Nonempty (C).NC := ⟨vertex len ex tr R.root R.mem⟩
  unfold observerPair
  dsimp only
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_sub_add_right_eq_sub,← map_sub,← map_smul]
  have e := ordered_frame C R h (walk R h m).length g
    (lag R (walk R h m).length j • (x-y)) 0 u
  simp only [map_zero,zero_add,add_sub_cancel_right,sub_zero] at e
  exact congrArg (_ * ·) e

/-- The same observers, with encounter weights, applied to another
candidate two-point profile. -/
def sampleProfile (h : ℕ → Bool) (m : ℕ) (F : ℝ → ℂ) :=
  let d := (walk R h m).length
  (∑ j : Fin (events d).length, seen R len ex tr h m j *
    (scale (lag R d j) • F (lag R d j)).re) / count R len ex tr h m

theorem hierarchy_check (h : ℕ → Bool) {g : YangMills.GaugeGroup}
    {Y : YangMills.WilsonFamily g} (P : YangMills.Hierarchy Y) (order : ℕ → ℕ) :
    P.Properties order → ∀ᶠ m : ℕ in atTop,
      0 < localReading R len ex tr h m →
      sampled R len ex tr h m < sampleProfile R len ex tr h m P.traceTwo := by
  intro props
  let a := 3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4
  have pos : 0 < a := props.nonfree.amplitudePositive
  have lim : Tendsto (fun r => (scale r • P.traceTwo r).re) (𝓝[>] (0:ℝ)) (𝓝 a) :=
    Complex.continuous_re.continuousAt.tendsto.comp props.nonfree.shortDistance
  obtain ⟨δ,dp,lower⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (lim.eventually (lt_mem_nhds (half_lt_self pos)))
  let M := T.sup' ⟨R.root,R.mem⟩ (ovLen ℓ)
  have small : Tendsto (fun m : ℕ => M / β^m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt ex)
  have grows : Tendsto (fun m => (walk R h m).length) atTop atTop :=
    tendsto_atTop_mono (walk_depth R h) tendsto_id
  filter_upwards [grows.eventually (small.eventually (gt_mem_nhds dp)),
    (sampled_limit R len ex tr h).eventually (gt_mem_nhds (half_pos pos))] with m hd up
  intro live
  rw [count_eq,ENNReal.ofReal_pos] at live
  apply lt_of_lt_of_le up
  unfold sampleProfile
  dsimp only
  apply (le_div_iff₀ live).mpr
  rw [count,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_comm (a/2)]
  apply mul_le_mul_of_nonneg_left _ (seen_nonneg R len ex tr h m j)
  let d := (walk R h m).length
  have lt : lag R d j < δ := by
    rw [lag_exact]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (Finset.le_sup' _ (population_mem len ex tr R.mem d _ (List.get_mem _ _)))
      (pow_pos (zero_lt_one.trans ex) d).le) hd
  exact (show a/2 < (scale (lag R d j) • P.traceTwo (lag R d j)).re from
    lower ⟨lag_pos R len ex tr d j,lt⟩).le


/-- Local time, event power and the finite-coordinate read use the
same realized trap, with the complete descendant population at each cut. -/
theorem observer_packet (singular : ATGConclusions.SingularPacket len ex) :
    ∃ (S : Finset (Overlap n)) (cl : σ.IsTrapSet β ℓ S) (paths : ReturnPair σ β ℓ S),
      (∀ o ∈ S, σ.RealOverlap β ℓ o) ∧
      (let D := packet σ β ℓ ex.le len S cl.closed
       ∃ _ : Nonempty D.NC, massGap D = 0 ∧ GroundSpectrum D) ∧
      ∀ h : ℕ → Bool,
      Tendsto (sampled paths len ex cl h) atTop (𝓝 0) ∧
      ∀ m : ℕ,
        (∀ side j, m ≤ j → AdelicSadic.residue σ.mat m (counts σ side (walk paths h j)) =
          AdelicSadic.read σ.mat m (address paths h side)) ∧
        (∑ j, lag paths m j) = ovLen ℓ paths.root ∧
        finish paths h m - start paths h m = ovLen ℓ paths.root / β^(walk paths h m).length ∧
        localReading paths len ex cl h m = ENNReal.ofReal (count paths len ex cl h m) ∧
        (∀ x y, square (x-y) < 0 → Tendsto (fun u =>
          observerPair paths len ex cl h m x y u - observerPair paths len ex cl h m y x u)
          (𝓝 0) (𝓝 0)) := by
  obtain ⟨S,cl,paths,real,ne,zero,gs,read⟩ := operator_packet len ex singular
  exact ⟨S,cl,paths,real,⟨ne,zero,gs⟩,fun h =>
    ⟨sampled_limit paths len ex cl h,fun m =>
      ⟨(read h m).1,clock_total paths len ex cl m,span_time paths len h m,
        count_eq paths len ex cl h m,observer_exchange paths len ex cl h m⟩⟩⟩

end
end NativePisotInterface.Singular.JointSpectral.Observer
#print axioms NativePisotInterface.Singular.JointSpectral.Observer.observer_packet
#print axioms NativePisotInterface.Singular.JointSpectral.Observer.timestamp
#print axioms NativePisotInterface.Singular.JointSpectral.Observer.distribution
#print axioms NativePisotInterface.Singular.JointSpectral.Observer.prefix_refine
#print axioms NativePisotInterface.Singular.JointSpectral.Observer.active_iff
#print axioms NativePisotInterface.Singular.JointSpectral.Observer.observer_frame
#print axioms NativePisotInterface.Singular.JointSpectral.Observer.hierarchy_check
