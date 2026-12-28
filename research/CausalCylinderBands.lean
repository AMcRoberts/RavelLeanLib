import research.CausalCylinderEvolution

/-! Energy bands on the translated Wilson sector of the common record. -/
namespace NativePisotInterface.Singular.Past.Wilson
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open scoped Classical InnerProductSpace NNReal
noncomputable section

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {Γ : Type} [AddGroup Γ] {D : Charts g slope Γ}
  {K : Record (allWords D A) W S row base rows} (B : Action D A K)
  {s : Set ℝ}

open Foundations.Substitutions.YangMills.Spectral (projection)
local notation "cut" => projection S.spectrum s

theorem band_probe (hs : 0 < slope) (ht : MeasurableSet s) (a b : Γ) (i j : ℕ) :
    ⟪atOrigin B a ((cut) (CrossTime.probe B.E.cut i)),atOrigin B b (CrossTime.probe B.E.cut j)⟫_ℂ =
      ⟪atOrigin B a (CrossTime.probe B.E.cut i),atOrigin B b ((cut) (CrossTime.probe B.E.cut j))⟫_ℂ := by
  rw [← transfer_right,← transfer_left B a b (CrossTime.probe B.E.cut i)
    ((cut) (CrossTime.probe B.E.cut j)),L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [frequency hs B a b i j,Foundations.Substitutions.YangMills.Spectral.read S.spectrum ht (CrossTime.probe B.E.cut i),
    Foundations.Substitutions.YangMills.Spectral.read S.spectrum ht (CrossTime.probe B.E.cut j),traceState_ae B.E.cut
      (show 0 < (i:ℝ)+1+1 from add_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos) one_pos),
    traceState_ae B.E.cut
      (show 0 < (j:ℝ)+1+1 from add_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos) one_pos)]
    with E hz hi hj ri rj
  have real (n : ℕ) (h : CrossTime.probe B.E.cut n E = timeFactor ((n:ℝ)+1+1) E) :
      (starRingEnd ℂ) (CrossTime.probe B.E.cut n E) = CrossTime.probe B.E.cut n E := by
    rw [h]
    exact Complex.conj_ofReal _
  rw [hi,hj]
  by_cases e : E ∈ s
  · rw [Set.indicator_of_mem e,Set.indicator_of_mem e,RCLike.inner_apply,RCLike.inner_apply,real i ri]
    rw [map_mul,real j rj] at hz
    exact (mul_comm _ _).trans hz
  rw [Set.indicator_of_notMem e,Set.indicator_of_notMem e,inner_zero_left,inner_zero_right]

private theorem lift_inner {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x y z w : H} (h : ⟪x,y⟫_ℂ = ⟪z,w⟫_ℂ) (a b : ℂ) :
    ⟪a • x,b • y⟫_ℂ = ⟪a • z,b • w⟫_ℂ := by
  rw [inner_smul_left,inner_smul_right,inner_smul_left,inner_smul_right,h]

theorem band_pair (hs : 0 < slope) (ht : MeasurableSet s) (a b : Γ) (x y : TraceSpace S.spectrum) :
    ⟪includeAt B a ((cut) x),includeAt B b y⟫_ℂ =
      ⟪includeAt B a x,includeAt B b ((cut) y)⟫_ℂ := by
  let E := (cut)
  let L := includeAt B a
  let R := includeAt B b
  have d := integer_dense B.E.hn B.E.cut
  refine d.induction_on (p := fun z => ⟪L (E z),R y⟫_ℂ = ⟪L z,R (E y)⟫_ℂ) x
    (isClosed_eq ((L.continuous.comp E.continuous).inner continuous_const)
      (L.continuous.inner continuous_const)) ?_
  intro f
  let z := Finsupp.linearCombination ℂ (CrossTime.probe B.E.cut) f
  refine d.induction_on (p := fun w => ⟪L (E z),R w⟫_ℂ = ⟪L z,R (E w)⟫_ℂ) y
    (isClosed_eq (continuous_const.inner R.continuous)
      (continuous_const.inner (R.continuous.comp E.continuous))) ?_
  intro h
  have pair (i j) : ⟪L (E (CrossTime.probe B.E.cut i)),R (CrossTime.probe B.E.cut j)⟫_ℂ =
      ⟪L (CrossTime.probe B.E.cut i),R (E (CrossTime.probe B.E.cut j))⟫_ℂ := band_probe B hs ht a b i j
  simp only [z,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,
    sum_inner,inner_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  exact lift_inner (pair i j) (f i) (h j)


/-- A vector belongs to a band if it is orthogonal to the discarded
part of every chart. This defines the cut on the entire closed sector. -/
def discarded (U : Set ℝ) : Submodule ℂ (CrossTime.sectorSpace B) :=
  Submodule.span ℂ (Set.range fun z : Γ × TraceSpace S.spectrum =>
    includeAt B z.1 (z.2 - projection S.spectrum U z.2))

local instance complementProjection (U : Set ℝ) : (discarded B U)ᗮ.HasOrthogonalProjection := by
  let : CompleteSpace ↥((discarded B U)ᗮ) := (discarded B U).isClosed_orthogonal.completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace (discarded B U)ᗮ

def band (U : Set ℝ) := (discarded B U)ᗮ.starProjection

theorem band_at (hs : 0 < slope) (hm : MeasurableSet s) (a : Γ) (x : TraceSpace S.spectrum) :
    band B s (includeAt B a x) = includeAt B a (cut x) := by
  have idem (u : TraceSpace S.spectrum) : cut (cut u) = cut u := by
    have h := Foundations.Substitutions.YangMills.Spectral.inter S.spectrum hm hm
    rw [Set.inter_self] at h
    exact DFunLike.congr_fun h u
  refine Submodule.eq_starProjection_of_mem_orthogonal (K := (discarded B s)ᗮ) ?_ ?_
  · rw [Submodule.mem_orthogonal']
    intro z hz
    unfold discarded at hz
    induction hz using Submodule.span_induction with
    | mem u h =>
      obtain ⟨⟨b,v⟩,rfl⟩ := h
      change ⟪includeAt B a (cut x),includeAt B b (v - cut v)⟫_ℂ = 0
      rw [band_pair B hs hm,map_sub,idem,sub_self,map_zero,inner_zero_right]
    | zero => exact inner_zero_right _
    | add _ _ _ _ e f => rw [inner_add_right,e,f,add_zero]
    | smul c _ _ e => rw [inner_smul_right,e,mul_zero]
  · rw [← map_sub]
    exact (discarded B s).le_orthogonal_orthogonal (Submodule.subset_span ⟨(a,x),rfl⟩)


theorem sector_ext {U V : CrossTime.sectorSpace B →L[ℂ] CrossTime.sectorSpace B}
    (h : ∀ a x, U (includeAt B a x) = V (includeAt B a x)) : U = V := by
  apply ContinuousLinearMap.ext
  intro x
  refine (points_dense B).induction_on (p := fun y => U y = V y) x
    (isClosed_eq U.continuous V.continuous) ?_
  intro f
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,points,h]

theorem band_inter (hs : 0 < slope) {u : Set ℝ} (h : MeasurableSet s) (k : MeasurableSet u) :
    (band B s).comp (band B u) = band B (s ∩ u) := by
  apply sector_ext B
  intro a x
  rw [ContinuousLinearMap.comp_apply,band_at B hs k,band_at B hs h,band_at B hs (h.inter k)]
  exact congrArg (includeAt B a)
    (DFunLike.congr_fun (Foundations.Substitutions.YangMills.Spectral.inter S.spectrum h k) x)

theorem band_zero (hs : 0 < slope) (h : MeasurableSet s) :
    band B s = 0 ↔ S.spectrum s = 0 := by
  constructor
  · intro zero
    let x := traceState B.E.cut (show (0:ℝ) < 1 from zero_lt_one)
    have empty : cut x = 0 := by
      apply (includeAt B 0).injective
      rw [← band_at B hs h,zero,zero_apply,map_zero]
    have off : ∀ᵐ E ∂S.spectrum, E ∉ s := by
      filter_upwards [Foundations.Substitutions.YangMills.Spectral.read S.spectrum h x,
        traceState_ae B.E.cut (show (0:ℝ) < 1 from zero_lt_one),Lp.coeFn_zero ℂ 2 S.spectrum]
        with E a b c mem
      rw [empty,c,Set.indicator_of_mem mem] at a
      have nz : x E ≠ 0 := by
        unfold x
        rw [b,timeFactor]
        exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
      exact nz a.symm
    simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using off
  · intro zero
    have off : ∀ᵐ E ∂S.spectrum, E ∉ s := by
      simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using zero
    apply sector_ext B
    intro a x
    have vanish : cut x = 0 := by
      apply Lp.ext
      filter_upwards [off,Foundations.Substitutions.YangMills.Spectral.read S.spectrum h x,
        Lp.coeFn_zero ℂ 2 S.spectrum] with E no read z
      rw [read,Set.indicator_of_notMem no,z,Pi.zero_apply]
    rw [band_at B hs h,vanish,map_zero,zero_apply]

theorem band_commutes (hs : 0 < slope) (Q : Translation B) (h : MeasurableSet s)
    (a : Γ) (time : ℝ) (x : CrossTime.sectorSpace B) :
    Q.op a time (band B s x) = band B s (Q.op a time x) := by
  have each (y : TraceSpace S.spectrum) :
      RealTime.act time (cut y) = cut (RealTime.act time y) := by
    apply Lp.ext
    filter_upwards [RealTime.act_ae time (cut y),RealTime.act_ae time y,
      Foundations.Substitutions.YangMills.Spectral.read S.spectrum h y,
      Foundations.Substitutions.YangMills.Spectral.read S.spectrum h (RealTime.act time y)]
      with E a b c d
    rw [a,c,d]
    by_cases mem : E ∈ s
    · rw [Set.indicator_of_mem mem,Set.indicator_of_mem mem,b]
    rw [Set.indicator_of_notMem mem,Set.indicator_of_notMem mem,mul_zero]
  refine (points_dense B).induction_on
    (p := fun y => Q.op a time (band B s y) = band B s (Q.op a time y)) x
    (isClosed_eq ((Q.op a time).continuous.comp (band B s).continuous)
      ((band B s).continuous.comp (Q.op a time).continuous)) ?_
  intro f
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,points,
    band_at B hs h,Q.placed,each]


section Packet
open Foundations.Substitutions.Model Foundations.Substitutions.Model.PisotMassGap
open Foundations.Substitutions.YangMills
variable {n : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (T : CompletePacket (Fin n) V ℝ) (Q : Translation B)

def realShift (u : ℝ) : CrossTime.sectorSpace B →L[ℂ] CrossTime.sectorSpace B :=
  (Q.op 0 u).toLinearIsometry.toContinuousLinearMap

theorem shift_norm (u : ℝ) (x : CrossTime.sectorSpace B) : ‖realShift B Q u x‖ = ‖x‖ :=
  (Q.op 0 u).norm_map x

theorem shift_add (u v : ℝ) (x : CrossTime.sectorSpace B) :
    realShift B Q u (realShift B Q v x) = realShift B Q (v+u) x := by
  change Q.op 0 u (Q.op 0 v x) = Q.op 0 (v+u) x
  rw [Q.add,zero_add]

/-- Every occupied energy band supports a nonzero equality witness
for each packet mode. Time shifts in the lift preserve that band. -/
theorem band_packet_mode (hs : 0 < slope) (h : MeasurableSet s) (live : S.spectrum s ≠ 0)
    {e : ℝ} (mode : e ∈ spectrum ℝ T.neutralH) :
    ∃ f : T.NC → CrossTime.sectorSpace B, (∀ i, band B s (f i) = f i) ∧
      0 < (∑ i, ‖f i‖^2) ∧
      (∑ i, ‖f i - taggedTransfer T.ncKernel (edge (realShift B Q) T) () f i‖^2) =
        e * ∑ i, ‖f i‖^2 := by
  have ne : band B s ≠ 0 := mt (band_zero B hs h).mp live
  obtain ⟨x,hx⟩ : ∃ x, band B s x ≠ 0 := by
    by_contra! all
    exact ne (ContinuousLinearMap.ext all)
  let z := band B s x
  have hz : band B s z = z := by
    have eq := band_inter B hs h h
    rw [Set.inter_self] at eq
    exact DFunLike.congr_fun eq x
  obtain ⟨v,unit,energy⟩ := packet_mode T mode
  let U := realShift B Q
  refine ⟨lifted U T z v,?_,?_,?_⟩
  · intro i
    rw [lifted,map_smul]
    exact congrArg ((v i : ℂ) • ·) ((band_commutes B hs Q h 0 (offset T i) z).symm.trans
      (congrArg (Q.op 0 (offset T i)) hz))
  · rw [lifted_norm U (shift_norm B Q),unit,one_mul]
    exact pow_pos (norm_pos_iff.mpr hx) 2
  · change (∑ i, ‖(lifted U T z v - taggedTransfer T.ncKernel (edge U T) ()
      (lifted U T z v)) i‖^2) = _
    rw [lifted_residual U (shift_add B Q),lifted_norm U (shift_norm B Q),
      lifted_norm U (shift_norm B Q),energy,unit,one_mul]

end Packet


open Function
theorem band_finite (hs : 0 < slope) (U : ℕ → Set ℝ) (h : ∀ i, MeasurableSet (U i))
    (dis : Pairwise (Disjoint on U)) (I : Finset ℕ) :
    (∑ i ∈ I, band B (U i)) = band B (⋃ i ∈ I, U i) := by
  have hm : MeasurableSet (⋃ i ∈ I, U i) := MeasurableSet.biUnion (Finset.countable_toSet I) (fun i _ => h i)
  apply sector_ext B
  intro a x
  rw [sum_apply,band_at B hs hm]
  have eq : (∑ i ∈ I, projection S.spectrum (U i) x) =
      projection S.spectrum (⋃ i ∈ I, U i) x := by
    apply Lp.ext
    have all := ae_all_iff.mpr (fun i => Foundations.Substitutions.YangMills.Spectral.read
      S.spectrum (h i) x)
    filter_upwards [all,Lp.coeFn_finsetSum I (fun i => projection S.spectrum (U i) x),
      Foundations.Substitutions.YangMills.Spectral.read S.spectrum hm x] with E ha he hb
    rw [he,Finset.sum_apply,hb,Finset.indicator_biUnion_apply I U
      (fun _ _ _ _ ne => dis ne)]
    exact Finset.sum_congr rfl fun i _ => ha i
  rw [← eq,map_sum]
  exact Finset.sum_congr rfl fun i _ => band_at B hs (h i) a x

theorem band_additive (hs : 0 < slope) (U : ℕ → Set ℝ) (h : ∀ i, MeasurableSet (U i))
    (dis : Pairwise (Disjoint on U)) (x : CrossTime.sectorSpace B) :
    HasSum (fun i => band B (U i) x) (band B (⋃ i, U i) x) := by
  let L := fun I : Finset ℕ => band B (⋃ i ∈ I, U i)
  let F := band B (⋃ i, U i)
  have sum (I : Finset ℕ) (z : CrossTime.sectorSpace B) :
      ∑ i ∈ I, band B (U i) z = L I z := by
    rw [← sum_apply,band_finite B hs U h dis]
  have pt (j : ℕ) : Tendsto (fun I => L I (points B j)) atTop (𝓝 (F (points B j))) := by
    let a := (D.index j).1
    let y := CrossTime.probe B.E.cut (D.index j).2
    have lim := Foundations.Substitutions.YangMills.Spectral.additive S.spectrum U h dis y
    unfold F points
    rw [band_at B hs (MeasurableSet.iUnion h)]
    apply (((includeAt B a).continuous.tendsto _).comp lim).congr
    intro I
    rw [Function.comp_apply,← sum,map_sum]
    exact Finset.sum_congr rfl fun i _ => (band_at B hs (h i) a y).symm
  have finite (f : ℕ →₀ ℂ) : Tendsto
      (fun I => L I (Finsupp.linearCombination ℂ (points B) f)) atTop
      (𝓝 (F (Finsupp.linearCombination ℂ (points B) f))) := by
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]
    exact tendsto_finsetSum _ fun i _ => (pt i).const_smul (f i)
  have norm (V : Set ℝ) (y z : CrossTime.sectorSpace B) :
      dist (band B V y) (band B V z) ≤ dist y z := by
    rw [dist_eq_norm,← map_sub,dist_eq_norm]
    exact (discarded B V)ᗮ.norm_starProjection_apply_le _
  change Tendsto (fun I : Finset ℕ => ∑ i ∈ I, band B (U i) x) atTop (𝓝 (F x))
  simp_rw [sum]
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have p : 0 < ε / 3 := div_pos ep (by norm_num)
  obtain ⟨_,⟨f,rfl⟩,near⟩ := Metric.mem_closure_iff.mp (points_dense B x) (ε/3) p
  let z := Finsupp.linearCombination ℂ (points B) f
  filter_upwards [Metric.tendsto_nhds.mp (finite f) (ε/3) p] with I step
  have first : dist (L I x) (L I z) < ε/3 := (norm _ x z).trans_lt near
  have last : dist (F z) (F x) < ε/3 := (norm _ z x).trans_lt ((dist_comm z x).trans_lt near)
  exact (dist_triangle4 _ (L I z) (F z) _).trans_lt
    ((add_lt_add (add_lt_add first step) last).trans_eq (by ring))

open Foundations.Substitutions.Model Foundations.Substitutions.YangMills

/-- Sharpness of the ATG lower bound inside every occupied band. -/
theorem band_floor (hs : 0 < slope) (Q : Translation B) (h : MeasurableSet s)
    {n : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (T : CompletePacket (Fin n) V ℝ) [Nonempty T.NC] :
    S.spectrum s ≠ 0 ↔
      ∃ f : T.NC → CrossTime.sectorSpace B, (∀ i, band B s (f i) = f i) ∧
        0 < (∑ i, ‖f i‖^2) ∧
        (∑ i, ‖f i - taggedTransfer T.ncKernel (edge (realShift B Q) T) () f i‖^2) =
          T.neutralGroundEnergy * ∑ i, ‖f i‖^2 := by
  constructor
  · intro live
    exact band_packet_mode B T Q hs h live (ground_mem T)
  · rintro ⟨f,mem,pos,_⟩ zero
    have z := (band_zero B hs h).mpr zero
    have e (i) : f i = 0 := (mem i).symm.trans (by rw [z,zero_apply])
    simp [e] at pos


/-- The same measured insertion restricted to a spectral band.
The width r enters only through the positive-time trace vector. -/
theorem band_weight (hs : 0 < slope) (h : MeasurableSet s) (a : Γ)
    {r : ℝ} (rp : 0 < r) :
    ‖band B s (includeAt B a (traceState B.E.cut (half_pos rp)))‖^2 =
      ∫ E in s, Real.exp (-r * E) ∂S.spectrum := by
  rw [band_at B hs h,(includeAt B a).norm_map,
    Foundations.Substitutions.YangMills.Spectral.norm_square,← integral_indicator h]
  apply integral_congr_ae
  filter_upwards [Foundations.Substitutions.YangMills.Spectral.read S.spectrum h
    (traceState B.E.cut (half_pos rp)),traceState_ae B.E.cut (half_pos rp)] with E p q
  rw [p]
  by_cases mem : E ∈ s
  · rw [Set.indicator_of_mem mem,Set.indicator_of_mem mem,q,timeFactor,Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le,sq,← Real.exp_add]
    exact congrArg Real.exp (by ring)
  rw [Set.indicator_of_notMem mem,Set.indicator_of_notMem mem,norm_zero,
    zero_pow (by decide : (2:ℕ) ≠ 0)]

include B in
theorem band_split (hs : 0 < slope) (h : MeasurableSet s) (a b : Γ)
    {r : ℝ} (rp : 0 < r) :
    ‖band B s (includeAt B a (traceState B.E.cut (half_pos rp)))‖^2 +
    ‖band B sᶜ (includeAt B b (traceState B.E.cut (half_pos rp)))‖^2 = S.timeRead r := by
  obtain ⟨c,_,_,_,read,_⟩ := S.pair.spectral
  rw [band_weight B hs h a rp,band_weight B hs h.compl b rp,read r rp,energyRead,
    integral_add_compl h (energyRead_integrable c rp)]

def bandRead (U : Set ℝ) (a : Γ) (r : ℝ) :=
  if hp : 0 < r then ‖band B U (includeAt B a (traceState B.E.cut (half_pos hp)))‖^2 else 0

theorem finite_band (hs : 0 < slope) (h : MeasurableSet s) (fin : S.spectrum s ≠ ⊤)
    (a : ℝ → Γ) :
    UVRead (fun r => bandRead B s (a r) r) 0 := by
  have upper := weight_zero.mul_const (S.spectrum.real s)
  rw [zero_mul] at upper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    rw [bandRead,dif_pos (show 0 < r from hr)]
    exact mul_nonneg (mul_nonneg (pow_nonneg (show 0 < r from hr).le _) (sq_nonneg _))
      (sq_nonneg _)
  filter_upwards [self_mem_nhdsWithin] with r hr
  have rp : 0 < r := hr
  rw [bandRead,dif_pos rp,band_weight B hs h _ rp]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg rp.le _) (sq_nonneg _))
  have nn : ∀ᵐ E ∂S.spectrum, 0 ≤ E := by
    rw [ae_iff,show {E : ℝ | ¬ 0 ≤ E} = Set.Iio 0 by ext; exact not_le]
    exact B.E.hn
  have cap : ∀ᵐ E ∂S.spectrum, Real.exp (-r*E) ≤ (1:ℝ) :=
    nn.mono fun _ e => Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr rp.le) e)
  have one : IntegrableOn (fun _ : ℝ => (1:ℝ)) s S.spectrum :=
    integrableOn_const fin
  exact (integral_mono_ae (energyRead_integrable B.E.cut rp).integrableOn one
    (ae_restrict_of_ae cap)).trans_eq (by rw [setIntegral_const,smul_eq_mul,mul_one])


/-- Direct fourth moment, split on the same record before taking the
short-distance limit. Both origins can be chosen independently. -/
theorem fourth_split (hs : 0 < slope) (h : MeasurableSet s) (a b : Γ)
    (c : ℝ) {r : ℝ} (rp : 0 < r) (fit : r < 1) :
    Tendsto (fun z : ℕ × ℕ =>
      moment g slope c (m z.2) (o z.1) (oddAddress (m z.2) r)) CloverSplit.nested
      (𝓝 (c^2 * (bandRead B s a r + bandRead B sᶜ b r))) := by
  simp only [bandRead,dif_pos rp]
  rw [band_split B hs h a b rp]
  apply ((UV.fixed S.pair.axial rp fit).const_mul (c^2)).congr
  intro z
  exact (moment_read g slope c _ _ _).symm

theorem tail_preserves (hs : 0 < slope) (h : MeasurableSet s) (fin : S.spectrum s ≠ ⊤)
    (a : ℝ → Γ) (c : ℝ) :
    UVRead (fun r => bandRead B sᶜ (a r) r) c ↔ UVRead S.timeRead c := by
  have vanish := finite_band B hs h fin a
  unfold UVRead at *
  have balance (r : ℝ) (rp : 0 < r) :
      bandRead B s (a r) r + bandRead B sᶜ (a r) r = S.timeRead r := by
    simp only [bandRead,dif_pos rp]
    exact band_split B hs h _ _ rp
  constructor
  · intro lim
    have z := vanish.add lim
    rw [zero_add] at z
    apply z.congr'
    filter_upwards [self_mem_nhdsWithin] with r rp
    rw [← mul_add,balance r rp]
  · intro lim
    have z := lim.sub vanish
    rw [sub_zero] at z
    apply z.congr'
    filter_upwards [self_mem_nhdsWithin] with r rp
    rw [← mul_sub,← balance r rp,add_sub_cancel_left]

section Mass
open Foundations.Substitutions.Model.PisotMassGap
variable {n : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (T : CompletePacket (Fin n) V ℝ) (Q : Translation B)

/-- Use one common packet eigenvector for every energy band, origin and
width. The input to the offset transports is the projected trace vector. -/
theorem probe_packet (hs : 0 < slope) {e : ℝ} (ev : e ∈ spectrum ℝ T.neutralH) :
    ∃ v : T.NC → ℝ, (∑ j, v j ^ 2) = 1 ∧
      ∀ U : Set ℝ, MeasurableSet U → ∀ a : Γ, ∀ r : ℝ, ∀ rp : 0 < r,
        let z := band B U (includeAt B a (traceState B.E.cut (half_pos rp)))
        let f := lifted (realShift B Q) T z v
        (∀ j, band B U (f j) = f j) ∧
        (∑ j, ‖f j‖^2) = bandRead B U a r ∧
        (∑ j, ‖f j - taggedTransfer T.ncKernel (edge (realShift B Q) T) () f j‖^2) =
          e * bandRead B U a r := by
  obtain ⟨v,unit,energy⟩ := packet_mode T ev
  refine ⟨v,unit,?_⟩
  intro U h a r rp z f
  have hz : band B U z = z := by
    have eq := band_inter B hs h h
    rw [Set.inter_self] at eq
    exact DFunLike.congr_fun eq _
  have read : bandRead B U a r = ‖z‖^2 := dif_pos rp
  refine ⟨?_,?_,?_⟩
  · intro j
    unfold f
    rw [lifted,map_smul]
    exact congrArg ((v j : ℂ) • ·) ((band_commutes B hs Q h 0 (offset T j) z).symm.trans
      (congrArg (Q.op 0 (offset T j)) hz))
  · rw [read]
    unfold f
    rw [lifted_norm _ (shift_norm B Q),unit,one_mul]
  · change (∑ j, ‖(lifted (realShift B Q) T z v -
      taggedTransfer T.ncKernel (edge (realShift B Q) T) () f) j‖^2) = _
    unfold f
    rw [lifted_residual _ (shift_add B Q),lifted_norm _ (shift_norm B Q),energy,read]

theorem positive_band_mass [Nonempty T.NC] (hs : 0 < slope) (move : Ravel.History.offsetChange T) :
    ∃ m : ℝ, 0 < m ∧ m * speedSquared T ∈ spectrum ℝ T.neutralH ∧
      (∀ x : ℝ, x * speedSquared T ∈ spectrum ℝ T.neutralH → 0 < x → m ≤ x) ∧
      (m = massGap T ↔ ∀ j : T.NC, T.ReachesCoincidence j) ∧
      ∃ v : T.NC → ℝ, (∑ j, v j ^ 2) = 1 ∧
        ∀ U : Set ℝ, MeasurableSet U → ∀ a : Γ, ∀ r : ℝ, ∀ rp : 0 < r,
          let z := band B U (includeAt B a (traceState B.E.cut (half_pos rp)))
          let f := lifted (realShift B Q) T z v
          (∀ j, band B U (f j) = f j) ∧
          (∑ j, ‖f j‖^2) = bandRead B U a r ∧
          (∑ j, ‖f j - taggedTransfer T.ncKernel (edge (realShift B Q) T) () f j‖^2) =
            m * speedSquared T * bandRead B U a r := by
  obtain ⟨m,pos,mem,least,same,_⟩ := Ravel.History.first_mass T move
  exact ⟨m,pos,mem,least,same.trans (Ravel.History.escape T),probe_packet B T Q hs mem⟩

end Mass
end
end NativePisotInterface.Singular.Past.Wilson
#print axioms NativePisotInterface.Singular.Past.Wilson.band_at
#print axioms NativePisotInterface.Singular.Past.Wilson.band_zero
#print axioms NativePisotInterface.Singular.Past.Wilson.band_commutes
#print axioms NativePisotInterface.Singular.Past.Wilson.band_packet_mode
#print axioms NativePisotInterface.Singular.Past.Wilson.band_additive
#print axioms NativePisotInterface.Singular.Past.Wilson.band_floor
#print axioms NativePisotInterface.Singular.Past.Wilson.band_weight
#print axioms NativePisotInterface.Singular.Past.Wilson.band_split
#print axioms NativePisotInterface.Singular.Past.Wilson.finite_band
#print axioms NativePisotInterface.Singular.Past.Wilson.probe_packet
#print axioms NativePisotInterface.Singular.Past.Wilson.positive_band_mass
#print axioms NativePisotInterface.Singular.Past.Wilson.fourth_split
#print axioms NativePisotInterface.Singular.Past.Wilson.tail_preserves
