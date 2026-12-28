import research.CausalCylinderBands
import Foundations.Substitutions.WilsonTick.RavelEnergyCollar

/-! Signed Wilson crossings on the projected history at each ATG birth. -/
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

open UV.Recut UV.Recut.SpectralBalance Waiting

/-- The difference used by the actual strict crossing in `caught`. -/
def rayChange (d : ℝ) (n : ℕ) (E : ℝ) :=
  Real.exp (-radius (n+1)*E) -
    Real.exp (d * tick n) * Real.exp (-radius n*E)

theorem positive_ray (d : ℝ) (n : ℕ) (E : ℝ) :
    0 < rayChange d n E ↔ d < E := by
  rw [rayChange,sub_pos,← Real.exp_add,Real.exp_lt_exp,← lt_sub_iff_add_lt,
    show -radius (n+1)*E - -radius n*E = E * tick n by unfold tick; ring,
    mul_lt_mul_iff_left₀ (tick_pos n)]

theorem neutral_ray (d : ℝ) (n : ℕ) :
    rayChange d n d = 0 := by
  rw [rayChange,← Real.exp_add,sub_eq_zero]
  exact congrArg Real.exp (by unfold tick; ring)

def bandChange (a : Γ) (U : Set ℝ) (d : ℝ) (n : ℕ) :=
  bandRead B U a (radius (n+1)) -
    Real.exp (d * tick n) * bandRead B U a (radius n)

theorem band_integral (hs : 0 < slope) (a : Γ) (d : ℝ) (n : ℕ) (h : MeasurableSet s) :
    bandChange B a s d n = ∫ E in s, rayChange d n E ∂S.spectrum := by
  rw [bandChange,bandRead,bandRead,dif_pos (radius_positive _),dif_pos (radius_positive _),
    band_weight B hs h a (radius_positive (n+1)),band_weight B hs h a (radius_positive n),← integral_const_mul,← integral_sub
    (energyRead_integrable B.E.cut (radius_positive _)).integrableOn
    ((energyRead_integrable B.E.cut (radius_positive _)).integrableOn.const_mul _)]
  rfl

theorem below_nonpos (hs : 0 < slope) (a : Γ) (d : ℝ) (n : ℕ) :
    bandChange B a (Set.Iic d) d n ≤ 0 := by
  rw [band_integral B hs a d n measurableSet_Iic]
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Iic] with E he
  exact not_lt.mp (fun pos => (not_lt.mpr he) ((positive_ray d n E).mp pos))

theorem crossing_split (hs : 0 < slope) (a b : Γ) (d : ℝ) (n : ℕ) :
    bandChange B a (Set.Ioi d) d n + bandChange B b (Set.Iic d) d n =
      S.timeRead (radius (n+1)) - Real.exp (d * tick n) * S.timeRead (radius n) := by
  have eq (i : ℕ) : bandRead B (Set.Ioi d) a (radius i) +
      bandRead B (Set.Iic d) b (radius i) = S.timeRead (radius i) := by
    have h := band_split B hs (measurableSet_Ioi (a := d)) a b (radius_positive i)
    rw [Set.compl_Ioi] at h
    simp only [bandRead,dif_pos (radius_positive i)]
    exact h
  rw [← eq,← eq,mul_add,bandChange,bandChange]
  abel

/-- The comparison uses both signs at one cut. The two origins may be
moved independently and every contribution has the same spectral law. -/
def crosses (a b : Γ) (i j h : ℕ) :=
  radius h < recorded K.law (i+h) (i+h) ∧
  -bandChange B b (Set.Iic (threshold (i+j+1))) (threshold (i+j+1)) (i+h) <
    bandChange B a (Set.Ioi (threshold (i+j+1))) (threshold (i+j+1)) (i+h)

theorem observed_crossing (hs : 0 < slope) (a b : Γ) (i j k : ℕ) :
    caught K.law i j k ↔ ∃ h < k, j ≤ h ∧ crosses B a b i j h := by
  unfold caught crosses
  simp_rw [size_eq K,sample_time K,neg_lt_iff_pos_add,
    crossing_split B hs,sub_pos]

theorem capacity_crossing (hs : 0 < slope) (a b : Γ) (i k r : ℕ)
    (j : ↥((ATG.geometry K.law i k).X [])) :
    (ATG.geometry K.law i k).capacity r j j = 1 ↔
      ∃ h < k+r, j.val ≤ h ∧ crosses B a b i j.val h := by
  rw [ATG.capacity_formula,Matrix.diagonal_apply_eq,← observed_crossing B hs]
  split
  · exact iff_of_true rfl (by assumption)
  · exact iff_of_false zero_ne_one (by assumption)


theorem upper_active (hs : 0 < slope) (a : Γ) (d : ℝ) (n : ℕ) :
    0 < bandChange B a (Set.Ioi d) d n ↔ band B (Set.Ioi d) ≠ 0 := by
  have hi : Integrable (rayChange d n) S.spectrum :=
    (energyRead_integrable B.E.cut (radius_positive (n+1))).sub
      ((energyRead_integrable B.E.cut (radius_positive n)).const_mul _)
  have nn : 0 ≤ᵐ[S.spectrum.restrict (Set.Ioi d)] rayChange d n :=
    (ae_restrict_mem measurableSet_Ioi).mono fun E h => ((positive_ray d n E).mpr h).le
  have sup : Set.Ioi d ⊆ Function.support (rayChange d n) :=
    fun E h => ((positive_ray d n E).mpr h).ne'
  rw [band_integral B hs a d n measurableSet_Ioi,
    setIntegral_pos_iff_support_of_nonneg_ae nn hi.integrableOn,
    Set.inter_eq_right.mpr sup,ne_eq,band_zero B hs measurableSet_Ioi]
  exact pos_iff_ne_zero

theorem exit_needs_upper (hs : 0 < slope) (a b : Γ) (i j k : ℕ)
    (hit : caught K.law i j k) :
    band B (Set.Ioi (threshold (i+j+1))) ≠ 0 := by
  obtain ⟨n,_,_,_,pay⟩ := (observed_crossing B hs a b i j k).mp hit
  exact (upper_active B hs a _ (i+n)).mp
    (lt_of_le_of_lt (neg_nonneg.mpr (below_nonpos B hs b _ (i+n))) pay)


/-- Bands below a moving threshold disappear after trace scaling if
the threshold grows more slowly than the inverse observation width. -/
theorem low_vanish (hg : g.IsSimple) (hs : 0 < slope) (a : ℝ → Γ) (d : ℝ → ℝ)
    (slow : Tendsto (fun r => r * d r) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    UVRead (fun r => bandRead B (Set.Iic (d r)) (a r) r) 0 := by
  have shape := UV.trace_shape hg hs S.pair.axial S.pair.spectral
  obtain ⟨c,hn,_,_,read,_⟩ := S.pair.spectral
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have tiny : Tendsto (fun t : ℝ => 1 / t^8) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : (8:ℕ) ≠ 0))
  obtain ⟨t,tp,fit⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (tiny.eventually (gt_mem_nhds ep))).exists
  have lim := ((Real.continuous_exp.tendsto _).comp (slow.const_mul t)).mul (UV.zoom_ratio tp)
  rw [mul_zero,Real.exp_zero,one_mul] at lim
  filter_upwards [self_mem_nhdsWithin,UV.physical_bounds shape tp,lim.eventually
    (gt_mem_nhds fit)] with r rp bound small
  have pos : 0 < r := rp
  have nn : 0 ≤ zoomWeight r := mul_nonneg (pow_nonneg pos.le _) (sq_nonneg _)
  have val : bandRead B (Set.Iic (d r)) (a r) r = lowRead S.spectrum (d r) r := by
    rw [bandRead,dif_pos pos,band_weight B hs measurableSet_Iic _ pos]
    rfl
  rw [Real.dist_eq,sub_zero,val,abs_of_nonneg (mul_nonneg nn
    (show 0 ≤ lowRead S.spectrum (d r) r from integral_nonneg fun _ => (Real.exp_pos _).le))]
  have high := mul_le_mul_of_nonneg_left (low_read_price c hn (mul_pos tp pos) pos (d r)) nn
  rw [← read _ (mul_pos tp pos),mul_left_comm,mul_assoc t] at high
  exact high.trans_lt ((mul_le_mul_of_nonneg_left bound.2 (Real.exp_pos _).le).trans_lt small)

/-- The whole scaled fourth moment, up to a quantity tending to zero,
is carried by precisely the modes with positive change at this threshold. -/
theorem upper_carries (hg : g.IsSimple) (hs : 0 < slope) (a : ℝ → Γ) (d : ℝ → ℝ)
    (slow : Tendsto (fun r => r * d r) (𝓝[>] (0:ℝ)) (𝓝 0)) (k : ℝ → ℕ) :
    Tendsto (fun r => zoomWeight r * (S.timeRead r -
      bandRead B {E | 0 < rayChange (d r) (k r) E} (a r) r)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply (low_vanish B hg hs a d slow).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have pos : 0 < r := hr
  have split := band_split B hs (measurableSet_Iic (a := d r)) (a r) (a r) pos
  have e : {E | 0 < rayChange (d r) (k r) E} = Set.Ioi (d r) :=
    Set.ext fun E => positive_ray _ _ E
  rw [Set.compl_Iic] at split
  rw [e,bandRead,bandRead,dif_pos pos,dif_pos pos,← split,add_sub_cancel_right]


section Coincidence
open Foundations.Substitutions.Model Foundations.Substitutions.YangMills
variable {n : ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (T : CompletePacket (Fin n) V ℝ) (Q : Translation B)

/-- Apply the actual link on each edge. The initial section has the same
state in each node's own time frame. -/
def returnedState (x : CrossTime.sectorSpace B) (k : ℕ) :=
  (taggedTransfer T.ncKernel (edge (realShift B Q) T) ())^[k]
    (lifted (realShift B Q) T x (fun _ => 1))

theorem transfer_iterate (x : CrossTime.sectorSpace B) (k : ℕ) :
    returnedState B T Q x k =
      lifted (realShift B Q) T x (T.ncKernel.survival () k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold returnedState at ih ⊢
    rw [Function.iterate_succ_apply',ih,intertwine _ (shift_add B Q)]
    rfl

/-- Width r, energy band U, packet depth k and root j stay distinct. -/
def exitResponse (a : Γ) (U : Set ℝ) (k : ℕ) (j : T.NC) (r : ℝ) :=
  if rp : 0 < r then
    let x := band B U (includeAt B a (traceState B.E.cut (half_pos rp)))
    ‖returnedState B T Q x 0 j - returnedState B T Q x k j‖^2
  else 0

theorem exit_read (a : Γ) (U : Set ℝ) (k : ℕ) (j : T.NC) (r : ℝ) :
    exitResponse B T Q a U k j r =
      (1 - T.ncKernel.survival () k j)^2 * bandRead B U a r := by
  rw [exitResponse,bandRead]
  split
  · next rp =>
    let x := band B U (includeAt B a (traceState B.E.cut (half_pos rp)))
    change ‖returnedState B T Q x 0 j - returnedState B T Q x k j‖^2 = _
    rw [transfer_iterate,transfer_iterate,lifted,lifted,← sub_smul,← Complex.ofReal_sub,
      norm_smul,shift_norm,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    rfl
  · exact (mul_zero _).symm

theorem reaches (j : T.NC) :
    T.ReachesCoincidence j ↔ ∃ k, (1 - T.ncKernel.survival () k j)^2 ≠ 0 := by
  rw [← T.mem_escaping,← (not_not : ¬¬ j ∈ T.escaping ↔ j ∈ T.escaping),T.outside_iff_full,not_forall]
  exact exists_congr fun k => by rw [ne_eq,pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0),sub_eq_zero,eq_comm]

theorem occupied_read (hs : 0 < slope) (h : MeasurableSet s) (a : Γ) {r : ℝ} (rp : 0 < r) :
    0 < bandRead B s a r ↔ S.spectrum s ≠ 0 := by
  rw [bandRead,dif_pos rp,band_weight B hs h a rp]
  have nn : 0 ≤ᵐ[S.spectrum.restrict s] (fun E => Real.exp (-r*E)) :=
    Eventually.of_forall fun _ => (Real.exp_pos _).le
  have all : Function.support (fun E => Real.exp (-r*E)) = Set.univ :=
    Set.eq_univ_of_forall fun _ => Real.exp_ne_zero _
  rw [setIntegral_pos_iff_support_of_nonneg_ae nn
    (energyRead_integrable B.E.cut rp).integrableOn,all,Set.univ_inter]
  exact pos_iff_ne_zero

theorem coincidence_exact (hs : 0 < slope) (h : MeasurableSet s)
    (a : Γ) (j : T.NC) {r : ℝ} (rp : 0 < r) :
    (∃ k, 0 < exitResponse B T Q a s k j r) ↔
      T.ReachesCoincidence j ∧ S.spectrum s ≠ 0 := by
  rw [reaches,← occupied_read B hs h a rp]
  constructor
  · rintro ⟨k,hit⟩
    rw [exit_read] at hit
    exact ⟨⟨k,(mul_ne_zero_iff.mp hit.ne').1⟩,pos_of_mul_pos_right hit (sq_nonneg _)⟩
  · rintro ⟨⟨k,nz⟩,pos⟩
    exact ⟨k,(exit_read B T Q a s k j r).symm ▸
      mul_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm nz)) pos⟩

theorem coincidence_signal (hg : g.IsSimple) (hs : 0 < slope)
    (a : ℝ → Γ) (d : ℝ → ℝ) (slow : Tendsto (fun r => r * d r) (𝓝[>] (0:ℝ)) (𝓝 0))
    (j : T.NC) :
    (∃ k, ¬ UVRead (fun r => exitResponse B T Q (a r) (Set.Ioi (d r)) k j r) 0) ↔
      T.ReachesCoincidence j ∧ ¬ UVRead S.timeRead 0 := by
  let H := fun r => bandRead B (Set.Ioi (d r)) (a r) r
  have eq : UVRead H 0 ↔ UVRead S.timeRead 0 := by
    have loss := upper_carries B hg hs a d slow (fun _ => 0)
    have pos (r) : {E | 0 < rayChange (d r) 0 E} = Set.Ioi (d r) :=
      Set.ext fun _ => positive_ray _ _ _
    simp_rw [pos,mul_sub] at loss
    constructor
    · intro lim
      have e := loss.add lim
      rw [zero_add] at e
      exact e.congr fun r => sub_add_cancel _ _
    · intro lim
      have e := lim.sub loss
      rw [sub_zero] at e
      exact e.congr fun r => sub_sub_cancel _ _
  rw [reaches,← eq]
  constructor
  · rintro ⟨k,bad⟩
    refine ⟨⟨k,fun z => bad ?_⟩,fun lim => bad ?_⟩
    · unfold UVRead
      simp only [exit_read,z,zero_mul,mul_zero]
      exact tendsto_const_nhds
    · have e := lim.const_mul ((1 - T.ncKernel.survival () k j)^2)
      rw [mul_zero] at e
      exact e.congr fun r => by dsimp only [H]; rw [exit_read,mul_left_comm]
  · rintro ⟨⟨k,nz⟩,nonzero⟩
    refine ⟨k,fun lim => nonzero ?_⟩
    have e := lim.div_const ((1 - T.ncKernel.survival () k j)^2)
    rw [zero_div] at e
    apply e.congr
    intro r
    dsimp only [H]
    rw [exit_read,← mul_assoc,mul_comm (zoomWeight r),mul_assoc,mul_div_cancel_left₀ _ nz]


def retainedFraction (j : T.NC) := ⨅ k : ℕ, T.ncKernel.survival () k j

theorem retention_limit (j : T.NC) :
    Tendsto (fun k => T.ncKernel.survival () k j) atTop (𝓝 (retainedFraction T j)) := by
  apply tendsto_atTop_ciInf
  · exact antitone_nat_of_succ_le fun k => T.ncKernel.survival_antitone_step () k j
  · refine ⟨0,?_⟩
    rintro _ ⟨k,rfl⟩
    exact T.ncKernel.survival_nonneg () k j

theorem escape_positive (j : T.NC) :
    0 < (1 - retainedFraction T j)^2 ↔ T.ReachesCoincidence j := by
  constructor
  · intro h
    by_contra no
    have full := (T.outside_iff_full j).mp (fun mem => no ((T.mem_escaping _).mp mem))
    have eq : retainedFraction T j = 1 :=
      tendsto_nhds_unique (retention_limit T j) (tendsto_const_nhds.congr fun i => (full i).symm)
    rw [eq,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)] at h
    exact lt_irrefl _ h
  · intro hit
    obtain ⟨k,h⟩ := (reaches T j).mp hit
    have strict : T.ncKernel.survival () k j < 1 := by
      apply lt_of_le_of_ne (T.ncKernel.survival_le_one () k j)
      intro e
      exact h (by rw [e,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)])
    have le : retainedFraction T j ≤ T.ncKernel.survival () k j :=
      le_of_tendsto (retention_limit T j) ((eventually_ge_atTop k).mono fun l hl =>
        (antitone_nat_of_succ_le (f := fun w => T.ncKernel.survival () w j)
          (fun w => T.ncKernel.survival_antitone_step () w j)) hl)
    exact pow_pos (sub_pos.mpr (le.trans_lt strict)) 2

/-- Select the spectral limit once, before choosing any observer origin,
moving energy cut, packet root or rate of depth refinement. -/
theorem shared_tangent (hg : g.IsSimple) (hs : 0 < slope)
    (U : Ultrafilter ℝ) (fine : (U : Filter ℝ) ≤ 𝓝[>] (0:ℝ)) :
    ∃ ν : Measure ℝ, UV.Physical S.timeRead U ν ∧
    ∀ (a : ℝ → Γ) (d : ℝ → ℝ), Tendsto (fun r => r * d r) (𝓝[>] (0:ℝ)) (𝓝 0) →
    ∀ (k : ℝ → ℕ), Tendsto k (𝓝[>] (0:ℝ)) atTop → ∀ j : T.NC,
      Tendsto (fun r => zoomWeight r *
        exitResponse B T Q (a r) (Set.Ioi (d r)) (k r) j r) (U : Filter ℝ)
        (𝓝 ((1 - retainedFraction T j)^2 * energyRead ν 1)) ∧
      (0 < (1 - retainedFraction T j)^2 * energyRead ν 1 ↔
        T.ReachesCoincidence j ∧ ν ≠ 0) := by
  obtain ⟨ν,law⟩ := UV.physical_measure hg hs S.pair.axial S.pair.spectral fine
  refine ⟨ν,law,?_⟩
  intro a d slow k deep j
  have full : Tendsto (fun r => zoomWeight r * S.timeRead r) (U : Filter ℝ)
      (𝓝 (energyRead ν 1)) := by
    exact (law.2.2.2.2 1 one_pos).congr fun r => by rw [UV.blowup,one_mul]
  have diff := (upper_carries B hg hs a d slow k).mono_left fine
  have region (r : ℝ) : {E | 0 < rayChange (d r) (k r) E} = Set.Ioi (d r) :=
    Set.ext fun _ => positive_ray _ _ _
  simp_rw [region,mul_sub] at diff
  have upper := full.sub diff
  rw [sub_zero] at upper
  have share := ((retention_limit T j).comp (deep.mono_left fine)).const_sub 1
  constructor
  · apply ((share.pow 2).mul upper).congr
    intro r
    rw [exit_read,sub_sub_cancel,mul_left_comm]
    rfl
  · have nz : ν ≠ 0 ↔ 0 < energyRead ν 1 :=
      UV.limit_nonzero (G := S.timeRead) ⟨U,fine,law⟩
    rw [nz,← escape_positive]
    constructor
    · intro pos
      exact ⟨pos_of_mul_pos_left pos (integral_nonneg fun _ => (Real.exp_pos _).le),
        pos_of_mul_pos_right pos (sq_nonneg _)⟩
    exact fun h => mul_pos h.1 h.2


open PisotSpec PisotSpec.Subst
variable {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ} {L : Finset (Overlap n)}
    (R : ReturnPair σ β ℓ L) (len : σ.LengthVec β ℓ) (ex : 1 < β)
    (tr : σ.IsTrapSet β ℓ L)

def birthLevel (i : ℕ) (r : ℝ) := threshold (i + depthAt R r + 1)

include len ex tr in
theorem observer_threshold {i : ℕ} (fit : radius i ≤ traceRadius) :
    Tendsto (fun r => r * birthLevel R i r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have rate := probe_rate R len ex tr
  have bp := Real.log_pos (one_lt_pow₀ ex R.positive.ne')
  have small : Tendsto (fun r : ℝ => r * Real.log r⁻¹) (𝓝[>] 0) (𝓝 0) := by
    have z := (Real.continuous_mul_log.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [Real.log_inv,mul_neg,zero_mul,neg_zero] using z.neg
  have deep : Tendsto (fun r : ℝ => r * ((depthAt R r:ℝ)+1)) (𝓝[>] 0) (𝓝 0) := by
    have z := small.div rate bp.ne'
    rw [zero_div] at z
    apply z.congr'
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with r hr
    have nz := (Real.log_pos (one_lt_inv_iff₀.mpr hr)).ne'
    rw [Pi.div_apply,div_div_eq_mul_div,mul_right_comm,mul_div_cancel_right₀ _ nz]
  have z : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have up := (z.mul_const (threshold i)).add (deep.const_mul 10)
  rw [zero_mul,mul_zero,add_zero] at up
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have le : i ≤ i + depthAt R r + 1 := (Nat.le_add_right _ _).trans (Nat.le_succ _)
    exact mul_nonneg (show 0 < r from hr).le (threshold_positive ((radius_anti le).trans fit)).le
  filter_upwards [self_mem_nhdsWithin] with r hr
  have e := (threshold_span fit (show i ≤ i + depthAt R r + 1 from
    (Nat.le_add_right _ _).trans (Nat.le_succ _))).2
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,add_assoc (i:ℝ),add_sub_cancel_left] at e
  exact (mul_le_mul_of_nonneg_left e (show 0 < r from hr).le).trans_eq (by ring)

theorem all_access (access : ∀ j, T.ReachesCoincidence j) (j : T.NC) :
    retainedFraction T j = 0 := by
  have vanish := Foundations.Substitutions.Model.PisotAbsorption.surviving_tendsto_zero T access
  have small : Tendsto (fun k => T.ncKernel.survival () k j) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds vanish
      (fun k => T.ncKernel.survival_nonneg () k j)
      (fun k => PisotSpec.SourceMassBudget.le_peak _ j)
  exact tendsto_nhds_unique (retention_limit T j) small

open PisotSpec.SourceMassBudget.Native
local notation "ClosedPacket" => packet σ β ℓ ex.le len L tr.closed

theorem trap_fixed (x : CrossTime.sectorSpace B) (k : ℕ) :
    returnedState B (ClosedPacket) Q x k = returnedState B (ClosedPacket) Q x 0 := by
  have blocked (j : (ClosedPacket).NC) : ¬ (ClosedPacket).ReachesCoincidence j := by
    intro path
    induction path with
    | exit u e member coin =>
      let z := (ClosedPacket).target u.val e.1
      have zmem : z.val ∈ L := (Finset.mem_filter.mp z.property).1
      have no := (packet_coin σ β ℓ ex.le len L tr.closed z).mpr (tr.noncoin _ zmem)
      exact Bool.false_ne_true (no.symm.trans coin)
    | step _ _ _ _ _ _ ih => exact ih
  have full : (ClosedPacket).ncKernel.survival () k = (ClosedPacket).ncKernel.survival () 0 := by
    funext j
    exact ((ClosedPacket).outside_iff_full j).mp
      (fun mem => blocked j (((ClosedPacket).mem_escaping j).mp mem)) k
  rw [transfer_iterate,transfer_iterate,full]


include len ex tr in
theorem observer_crossing (hg : g.IsSimple) (hs : 0 < slope)
    (U : Ultrafilter ℝ) (fine : (U : Filter ℝ) ≤ 𝓝[>] (0:ℝ)) :
    ∃ ν : Measure ℝ, UV.Physical S.timeRead U ν ∧
      ∀ i, radius i ≤ traceRadius → ∀ a : ℝ → Γ, ∀ j : T.NC,
        Tendsto (fun r => zoomWeight r *
          exitResponse B T Q (a r) (Set.Ioi (birthLevel R i r)) (depthAt R r) j r)
          (U : Filter ℝ) (𝓝 ((1 - retainedFraction T j)^2 * energyRead ν 1)) ∧
        (0 < (1 - retainedFraction T j)^2 * energyRead ν 1 ↔
          T.ReachesCoincidence j ∧ ν ≠ 0) := by
  obtain ⟨ν,h,read⟩ := shared_tangent B T Q hg hs U fine
  exact ⟨ν,h,fun _ fit a => read a _ (observer_threshold R len ex tr fit) _
    (depth_limit R len ex tr)⟩

theorem trap_response (a : Γ) (U : Set ℝ) (k : ℕ) (j : (ClosedPacket).NC) (r : ℝ) :
    exitResponse B (ClosedPacket) Q a U k j r = 0 := by
  rw [exitResponse]
  split
  · dsimp only
    rw [trap_fixed B Q len ex tr _ k,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  · rfl


/- Although different scaling limits of the Wilson law could give
different coefficients, the same escape fraction works for all of them.
Subtracting before taking limits gives convergence on the full filter. -/
include len ex tr in
theorem exit_difference (hg : g.IsSimple) (hs : 0 < slope)
    {i : ℕ} (fit : radius i ≤ traceRadius) (a : ℝ → Γ) (j : T.NC) :
    Tendsto (fun r => zoomWeight r *
      (exitResponse B T Q (a r) (Set.Ioi (birthLevel R i r)) (depthAt R r) j r -
       (1 - retainedFraction T j)^2 * S.timeRead r)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro U fine
  obtain ⟨ν,law,obs⟩ := observer_crossing B T Q R len ex tr hg hs U fine
  have full : Tendsto (fun r => zoomWeight r * S.timeRead r) (U : Filter ℝ)
      (𝓝 (energyRead ν 1)) :=
    (law.2.2.2.2 1 one_pos).congr fun r => by rw [UV.blowup,one_mul]
  have e := (obs i fit a j).1.sub (full.const_mul ((1 - retainedFraction T j)^2))
  rw [sub_self] at e
  apply e.congr
  intro r
  rw [mul_sub (zoomWeight r),mul_left_comm ((1 - retainedFraction T j)^2)]

/- In the positive packet-gap branch, every root recovers the entire
scaled Wilson fourth moment in the original order of refinement. -/
include len ex tr in
theorem packet_gap_transfer [Nonempty T.NC] (hg : g.IsSimple) (hs : 0 < slope)
    {i : ℕ} (fit : radius i ≤ traceRadius)
    (positive : 0 < Foundations.Substitutions.Model.PisotMassGap.massGap T)
    (a : ℝ → Γ) (j : T.NC) :
    Tendsto (fun r => zoomWeight r *
      (exitResponse B T Q (a r) (Set.Ioi (birthLevel R i r)) (depthAt R r) j r -
       S.timeRead r)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have access := (Ravel.History.escape T).mp
    (((Ravel.History.mass_reduction T).2.1.mp positive).1)
  have e := exit_difference B T Q R len ex tr hg hs fit a j
  rw [all_access T access j] at e
  simpa only [sub_zero,one_pow,one_mul] using e

end Coincidence
end
end NativePisotInterface.Singular.Past.Wilson
#print axioms NativePisotInterface.Singular.Past.Wilson.positive_ray
#print axioms NativePisotInterface.Singular.Past.Wilson.capacity_crossing
#print axioms NativePisotInterface.Singular.Past.Wilson.upper_active
#print axioms NativePisotInterface.Singular.Past.Wilson.exit_needs_upper
#print axioms NativePisotInterface.Singular.Past.Wilson.low_vanish
#print axioms NativePisotInterface.Singular.Past.Wilson.upper_carries
#print axioms NativePisotInterface.Singular.Past.Wilson.transfer_iterate
#print axioms NativePisotInterface.Singular.Past.Wilson.coincidence_exact
#print axioms NativePisotInterface.Singular.Past.Wilson.coincidence_signal
#print axioms NativePisotInterface.Singular.Past.Wilson.escape_positive
#print axioms NativePisotInterface.Singular.Past.Wilson.shared_tangent
#print axioms NativePisotInterface.Singular.Past.Wilson.observer_threshold
#print axioms NativePisotInterface.Singular.Past.Wilson.all_access
#print axioms NativePisotInterface.Singular.Past.Wilson.trap_fixed
#print axioms NativePisotInterface.Singular.Past.Wilson.observer_crossing
#print axioms NativePisotInterface.Singular.Past.Wilson.trap_response
#print axioms NativePisotInterface.Singular.Past.Wilson.exit_difference
#print axioms NativePisotInterface.Singular.Past.Wilson.packet_gap_transfer
