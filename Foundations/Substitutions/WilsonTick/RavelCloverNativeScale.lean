import Foundations.Substitutions.WilsonTick.RavelCloverNativeActivation
import Foundations.Substitutions.WilsonTick.RavelCloverNativeCells
import Foundations.Substitutions.WilsonTick.RavelCloverLatticeBand
import Foundations.Substitutions.WilsonTick.RavelNestedSquare

/-! # Normalizing the retained observable before the choice of a volume order -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Set Topology YangMills
open CloverSplit
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

def raw (g : GaugeGroup) (slope : ℝ) (N p n : ℕ) :=
  let W := ravelWilsonFamily g slope
  cloverF (wilsonLaw g (ravelLattice g slope N p) (W.beta N p) W.haar) n

def levels (g : GaugeGroup) (slope : ℝ) (N p : ℕ) : Set ℝ :=
  {z | ∃ s : ℝ, 0 < s ∧ s ≤ traceRadius ∧ 1 ≤ oddScale s N ∧
    z = zoomWeight s * raw g slope N p (oddAddress N s)}

/-- The scale is chosen on the finite odd-address table at this grid. -/
def envelope (g : GaugeGroup) (slope : ℝ) (N p : ℕ) :=
  UVCells.peak N (raw g slope N p)

def scale (g : GaugeGroup) (slope : ℝ) (N p : ℕ) :=
  (Real.sqrt (envelope g slope N p))⁻¹

def read (g : GaugeGroup) (slope : ℝ) (N p n : ℕ) :=
  scale g slope N p ^ 2 * raw g slope N p n

def signal (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (r : ℝ) :=
  zoomWeight r * read g slope N p (oddAddress N r)

theorem level_le {N p : ℕ} {v : ℝ} (hv : v ∈ levels g slope N p) :
    v ≤ envelope g slope N p := by
  obtain ⟨r,rp,fit,idx,rfl⟩ := hv
  exact UVCells.ceiling _ rp fit idx

/-- Compatibility with the original continuum specification, including
unresolved meshes and negative input rows. -/
theorem envelope_eq_sSup (g : GaugeGroup) (slope : ℝ) (N p : ℕ) :
    envelope g slope N p = sSup (levels g slope N p) := by
  have bd : BddAbove (levels g slope N p) := ⟨_,fun _ hv => level_le hv⟩
  by_cases h : (UVCells.slots N).Nonempty
  · obtain ⟨j,hj⟩ := h
    have top := (Finset.mem_Icc.mp hj).1.trans (Finset.mem_Icc.mp hj).2
    have ne : (levels g slope N p).Nonempty := ⟨_,traceRadius,radius_pos,le_rfl,top,rfl⟩
    refine le_antisymm (le_of_not_gt fun lt => ?_) (csSup_le ne fun _ hv => level_le hv)
    obtain ⟨s,hp,fit,k,gt⟩ := UVCells.below ⟨j,hj⟩ (f := raw g slope N p) lt
    exact gt.not_ge (le_csSup bd ⟨s,hp,fit,k,rfl⟩)
  · have empty : levels g slope N p = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨s,_,fit,idx,rfl⟩
      exact h ⟨_,Finset.mem_Icc.mpr ⟨idx,Nat.floor_le_floor
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right fit (by positivity)) zero_le_two)⟩⟩
    have none : ¬ (UVCells.scores N (raw g slope N p)).Nonempty :=
      fun e => h (Finset.image_nonempty.mp e)
    rw [empty,Real.sSup_empty,envelope,UVCells.peak,dif_neg none]

/-- Exact signed normalization at every mesh and volume. The marker
retains the cell address even when it lies on an excluded upper edge. -/
def marked (g : GaugeGroup) (slope : ℝ) (N p k : ℕ) :=
  zoomWeight (UVCells.mark N (raw g slope N p) k) * read g slope N p (2*k+1)

theorem finite_scale (g : GaugeGroup) (slope : ℝ) (N p : ℕ) :
    (0 < envelope g slope N p ∧
      IsGreatest (marked g slope N p '' (↑(UVCells.slots N) : Set ℕ)) 1) ∨
    (scale g slope N p = 0 ∧ ∀ i, read g slope N p i = 0) := by
  rcases UVCells.saturation N (raw g slope N p) with ⟨h,top⟩ | ⟨h,_⟩
  · have eq : marked g slope N p = UVCells.normalized N (raw g slope N p) := by
      funext k
      rw [marked,read,mul_left_comm]
      rfl
    exact Or.inl ⟨h,eq.symm ▸ top⟩
  · have van : scale g slope N p = 0 := by
      rw [scale,envelope,Real.sqrt_eq_zero_of_nonpos h,inv_zero]
    exact Or.inr ⟨van,fun i => by rw [read,van,zero_pow (by decide : 2 ≠ 0),zero_mul]⟩

/-- Every strict cut at the chosen finite maximum has an actual
radius witness. No compactness or limiting sequence is used. -/
theorem scale_at {N p : ℕ} (pe : 0 < envelope g slope N p) :
    (∀ s, 0 < s → s ≤ traceRadius → 1 ≤ oddScale s N → signal g slope N p s ≤ 1) ∧
    (∀ r < (1:ℝ), ∃ s, 0 < s ∧ s ≤ traceRadius ∧ 1 ≤ oddScale s N ∧
      r < signal g slope N p s) := by
  have eq (s) : signal g slope N p s =
      (zoomWeight s * raw g slope N p (oddAddress N s)) / envelope g slope N p := by
    rw [signal,read,scale,inv_pow,Real.sq_sqrt pe.le,div_eq_mul_inv,mul_assoc,mul_comm
      (envelope g slope N p)⁻¹]
  constructor
  · intro s h0 h1 hj
    rw [eq,div_le_one pe]
    exact UVCells.ceiling _ h0 h1 hj
  · intro r hr
    obtain ⟨s,h0,h1,hj,hz⟩ := UVCells.below (f := raw g slope N p)
      (UVCells.nonempty pe) (mul_lt_of_lt_one_left pe hr)
    exact ⟨s,h0,h1,hj,by rw [eq,lt_div_iff₀ pe]; exact hz⟩

/-- A single reflected clover slot works at every volume. The activation
cut and address fit are both chosen before the volume order. -/
theorem active_slot (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ N₀, ∀ N ≥ N₀, ∀ p, 0 < raw g slope N p 3 ∧ 0 < envelope g slope N p := by
  obtain ⟨M,seed⟩ := Activation.first_odd hg hs
  refine ⟨max M ⌈2 / traceRadius⌉₊,fun N hn p => ?_⟩
  have fit : 2 / traceRadius ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
  have cell : 1 ∈ UVCells.slots N := by
    refine Finset.mem_Icc.mpr ⟨le_rfl,Nat.le_floor ?_⟩
    rw [Nat.cast_one,le_div_iff₀ zero_lt_two,one_mul]
    exact ((div_le_iff₀ radius_pos).mp fit).trans
      ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right zero_le_two) radius_pos.le))
  have pos : 0 < raw g slope N p 3 := seed N ((le_max_left _ _).trans hn) p
  exact ⟨pos,UVCells.positive_iff.mpr ⟨1,cell,pos⟩⟩

theorem active_grids (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ N₀, ∀ N ≥ N₀, ∀ p, 0 < envelope g slope N p := by
  obtain ⟨k,ok⟩ := active_slot hg hs
  exact ⟨k,fun N h p => (ok N h p).2⟩

theorem scale_exact (hg : g.IsSimple) (hs : 0 < slope) :
    ∀ᶠ N in atTop, ∀ p,
      (∀ s, 0 < s → s ≤ traceRadius → 1 ≤ oddScale s N → signal g slope N p s ≤ 1) ∧
      (∀ r < (1:ℝ), ∃ s, 0 < s ∧ s ≤ traceRadius ∧ 1 ≤ oddScale s N ∧
        r < signal g slope N p s) := by
  obtain ⟨N₀,h⟩ := active_grids hg hs
  exact eventually_atTop.mpr ⟨N₀,fun N hn p => scale_at (h N hn p)⟩

theorem dominated (hg : g.IsSimple) (hs : 0 < slope) :
    ∀ᶠ N in atTop, ∀ p, ∀ z ∈ levels g slope N p, z ≤ traceEnvelope g slope N := by
  obtain ⟨_,_,e⟩ := envelope_control hg hs
  filter_upwards [e] with N h p
  rintro _ ⟨s,h0,h1,hj,rfl⟩
  have a := address_fit (N := N) h0 h1
  have fit : oddScale s N+2 ≤ (p+1)*(N+2) := by
    unfold oddAddress at a
    have : N+2 ≤ (p+1)*(N+2) := le_mul_of_one_le_left (by omega) (by omega)
    omega
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  have nn := corr_nonneg false W.haar (ravel_lattice_even (g := g) slope N p)
    (ravel_h_ge N p) (ravel_beta_nonneg (g := g) hs.le N p) hj fit
  simp only [part,Bool.false_eq_true,if_false] at nn
  have le : raw g slope N p (oddAddress N s) ≤ ravelTwoPoint g slope N p (oddAddress N s) :=
    sub_nonneg.mp nn
  exact (mul_le_mul_of_nonneg_left le (zoomWeight_pos h0 (h1.trans_lt radius_lt)).le).trans
    (le_csSup h.1 (show _ ∈ traceLevels g slope N from ⟨p,s,h0,h1,hj,rfl⟩))

private theorem first_weight {D : ℝ} (hd : 9 ≤ D) :
    Real.log D ^ 2 ≤ D^8 * zoomWeight (3/D) := by
  have dp := lt_of_lt_of_le (by norm_num : (0:ℝ) < 9) hd
  have cmp : D ≤ (D/3)^2 := by
    rw [div_pow,le_div_iff₀ (by norm_num : (0:ℝ) < 3^2),sq D]
    exact mul_le_mul_of_nonneg_left ((by norm_num : (3:ℝ)^2 ≤ 9).trans hd) dp.le
  have logle := Real.log_le_log dp cmp
  rw [Real.log_pow,Nat.cast_ofNat] at logle
  have pos := Real.log_nonneg ((by norm_num : (1:ℝ) ≤ 9).trans hd)
  apply (pow_le_pow_left₀ pos logle 2).trans
  rw [mul_pow,zoomWeight,← mul_assoc,← mul_pow D (3/D),mul_div_cancel₀ _ dp.ne',inv_div]
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

theorem scale_bounds (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ K > 0, ∀ᶠ N : ℕ in atTop, ∀ p,
      BddAbove (levels g slope N p) ∧ 0 < envelope g slope N p ∧
      traceNormalization g slope N ≤ scale g slope N p ∧
      scale g slope N p ^ 2 ≤ K * ((N:ℝ)+2)^8 := by
  obtain ⟨_,_,b,hb,lo⟩ := lattice_bounds hg hs
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  have shrink : Tendsto (fun i : ℕ => 3/((i:ℝ)+2)) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine ⟨slope^2/b,by positivity,?_⟩
  filter_upwards [lo,env,dominated hg hs,shrink.eventually (gt_mem_nhds radius_pos),
    eventually_ge_atTop (7:ℕ)] with N low top dom small hn p
  let D := (N:ℝ)+2
  have dp : 0 < D := by unfold D; positivity
  have hd : 9 ≤ D := by unfold D; exact_mod_cast (show 9 ≤ N+2 by omega)
  have idx : oddScale (3/D) N = 1 := by
    change ⌊3/D * D / 2⌋₊ = 1
    rw [div_mul_cancel₀ _ dp.ne']
    norm_num
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  have fit : N+2 ≤ (p+1)*(N+2) := le_mul_of_one_le_left (by omega) (by omega)
  have mono : raw g slope N p 5 ≤ raw g slope N p 3 :=
    corr_antitone true W.haar (ravel_lattice_even (g := g) slope N p)
      (ravel_h_ge N p) (ravel_beta_nonneg (g := g) hs.le N p)
      (k := 1) (m := 2) le_rfl (by decide) (by omega)
  have seed : b ≤ (slope * Real.log D)^2 * raw g slope N p 5 := by
    simpa only [pow_zero,mul_one] using! ((low p).2 0 (by omega)).1
  have seed' := seed.trans (mul_le_mul_of_nonneg_left mono (sq_nonneg _))
  have pp := pos_of_mul_pos_right (hb.trans_le seed') (sq_nonneg _)
  have bd : BddAbove (levels g slope N p) := ⟨_,dom p⟩
  have mem : zoomWeight (3/D) * raw g slope N p 3 ∈ levels g slope N p :=
    ⟨3/D,by positivity,small.le,idx.ge,by rw [oddAddress,idx]⟩
  have le := level_le mem
  have ep := (mul_pos (zoomWeight_pos (by positivity) (small.trans radius_lt)) pp).trans_le le
  have cap : envelope g slope N p ≤ traceEnvelope g slope N := by
    rw [envelope_eq_sSup]
    exact csSup_le ⟨_,mem⟩ (dom p)
  refine ⟨bd,ep,inv_anti₀ (Real.sqrt_pos.mpr ep) (Real.sqrt_le_sqrt cap),?_⟩
  have w := mul_le_mul_of_nonneg_right (first_weight hd) pp.le
  have e := mul_le_mul_of_nonneg_left le (pow_nonneg dp.le 8)
  rw [mul_assoc] at w
  rw [mul_pow,mul_assoc] at seed'
  have paid := seed'.trans (mul_le_mul_of_nonneg_left (w.trans e) (sq_nonneg slope))
  rw [scale,inv_pow,Real.sq_sqrt ep.le,inv_le_iff_one_le_mul₀ ep,
    div_mul_eq_mul_div,div_mul_eq_mul_div,one_le_div hb,mul_assoc]
  exact paid


end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.scale_exact
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.finite_scale
