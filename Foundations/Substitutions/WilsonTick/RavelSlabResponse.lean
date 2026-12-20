import Foundations.Substitutions.WilsonTick.RavelTraceSusceptibility

/-! # Exact Wilson response on unit time slabs -/

namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
noncomputable section

variable {g : GaugeGroup} {l : ℕ+} {h : ℕ}

abbrev SpatialBase (l : ℕ+) := {x : Site l // x timeAxis = 0}

def slabSite (t : ZMod l.val) (x : SpatialBase l) : Site l :=
  x.val + Pi.single timeAxis t

theorem slabSite_time (t : ZMod l.val) (x : SpatialBase l) : siteTime (slabSite t x) = t.val := by
  simp [slabSite,siteTime,x.property]

theorem slabSite_add (t s : ZMod l.val) (x : SpatialBase l) :
    slabSite t x + Pi.single timeAxis s = slabSite (t+s) x := by
  simp [slabSite,add_assoc,Pi.single_add]

def slabEquiv (l : ℕ+) : ZMod l.val × SpatialBase l ≃ Site l where
  toFun a := slabSite a.1 a.2
  invFun y := (y timeAxis,⟨y - Pi.single timeAxis (y timeAxis),by simp⟩)
  left_inv := by
    rintro ⟨t,x⟩
    simp [slabSite,x.property]
  right_inv := by intro y; simp [slabSite]

section Weighted
variable (w : SpatialBase l → Directions → ℝ)

/-- Normal faces belong to one slab. Tangential faces are shared equally. -/
def weightedSlabEnergy (t : ZMod l.val) (U : Configuration g l) : ℝ :=
  ∑ x : SpatialBase l, ∑ d : Directions,
    w x d * (if d.val.2 = timeAxis then plaqEnergy (slabSite t x) d U
    else (plaqEnergy (slabSite t x) d U + plaqEnergy (slabSite (t+1) x) d U) / 2)

theorem weightedSlabEnergy_continuous (t : ZMod l.val) : Continuous (weightedSlabEnergy (g := g) w t) := by
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun d _ => ?_
  apply Continuous.const_mul
  split_ifs
  · exact plaqEnergy_continuous _ _
  · exact ((plaqEnergy_continuous _ _).add (plaqEnergy_continuous _ _)).div_const _

theorem weightedSlabEnergy_shift (t s : ZMod l.val) (U : Configuration g l) :
    weightedSlabEnergy w t (shiftConf (Pi.single timeAxis s) U) = weightedSlabEnergy w (t+s) U := by
  simp only [weightedSlabEnergy,plaqEnergy_shiftConf,slabSite_add,add_right_comm t 1 s]

def weightedSlabRead (μ : Measure (Configuration g l)) (t : ZMod l.val) (U : Configuration g l) : ℝ :=
  weightedSlabEnergy w t U - ∫ V, weightedSlabEnergy w 0 V ∂μ

def weightedSlabCorr (μ : Measure (Configuration g l)) (t : ZMod l.val) : ℝ :=
  ∫ U, weightedSlabRead w μ 0 U * weightedSlabRead w μ t U ∂μ

theorem weightedSlabRead_continuous (μ : Measure (Configuration g l)) (t : ZMod l.val) :
    Continuous (weightedSlabRead w μ t) := (weightedSlabEnergy_continuous w _).sub continuous_const

variable (haar : Measure g.image) [IsProbabilityMeasure haar] {β : ℝ}

theorem weightedSlabCorr_pair (t s : ZMod l.val) :
    let μ := wilsonLaw g l β haar
    (∫ U, weightedSlabRead w μ t U * weightedSlabRead w μ s U ∂μ) = weightedSlabCorr w μ (t-s) := by
  let μ := wilsonLaw g l β haar
  have eq := wilsonLaw_integral_shift (Pi.single timeAxis s) β haar
    (fun U => weightedSlabRead w μ 0 U * weightedSlabRead w μ (t-s) U)
  simp only [weightedSlabRead,weightedSlabEnergy_shift,zero_add,sub_add_cancel] at eq
  refine Eq.trans ?_ eq
  exact integral_congr_ae (Eventually.of_forall fun U => mul_comm _ _)


end Weighted

abbrev slabEnergy (t : ZMod l.val) (U : Configuration g l) :=
  weightedSlabEnergy (fun _ _ => 1) t U
abbrev slabRead (μ : Measure (Configuration g l)) := weightedSlabRead (fun _ _ => 1) μ
abbrev slabCorr (μ : Measure (Configuration g l)) := weightedSlabCorr (fun _ _ => 1) μ

theorem slabEnergy_continuous (t : ZMod l.val) : Continuous (slabEnergy (g := g) t) :=
  weightedSlabEnergy_continuous _ _
theorem slabRead_continuous (μ : Measure (Configuration g l)) (t : ZMod l.val) :
    Continuous (slabRead μ t) := weightedSlabRead_continuous _ _ _

theorem slabEnergy_total (U : Configuration g l) :
    ∑ t, slabEnergy t U = wilsonEnergy U := by
  rw [wilsonEnergy_eq_sum,Fintype.sum_prod_type,
    ← (slabEquiv l).sum_comp (fun y => ∑ d, plaqEnergy y d U),Fintype.sum_prod_type]
  simp only [slabEnergy, weightedSlabEnergy, one_mul]
  rw [Finset.sum_comm,Finset.sum_comm (f := fun t x => ∑ d, plaqEnergy (slabEquiv l (t,x)) d U)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm,Finset.sum_comm (f := fun t d => plaqEnergy (slabEquiv l (t,x)) d U)]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hd : d.val.2 = timeAxis
  · simp [hd,slabEquiv]
  · have eq : ∑ t, plaqEnergy (slabSite (t+1) x) d U = ∑ t, plaqEnergy (slabSite t x) d U :=
      Equiv.sum_comp (Equiv.addRight 1) (fun t => plaqEnergy (slabSite t x) d U)
    simp only [hd,if_false, ← Finset.sum_div,Finset.sum_add_distrib,eq,slabEquiv,Equiv.coe_fn_mk]
    ring

variable (haar : Measure g.image) [IsProbabilityMeasure haar] {β : ℝ}

theorem slabEnergy_shift (t s : ZMod l.val) (U : Configuration g l) :
    slabEnergy t (shiftConf (Pi.single timeAxis s) U) = slabEnergy (t+s) U :=
  weightedSlabEnergy_shift _ _ _ _

theorem slabCorr_pair (t s : ZMod l.val) :
    let μ := wilsonLaw g l β haar
    (∫ U, slabRead μ t U * slabRead μ s U ∂μ) = slabCorr μ (t-s) :=
  weightedSlabCorr_pair _ haar t s

theorem slabCorr_sum_rule (l : ℕ+) (β : ℝ) :
    wilsonSusceptibility haar l β = (l.val : ℝ) * ∑ t, slabCorr (wilsonLaw g l β haar) t := by
  let μ := wilsonLaw g l β haar
  have mean (t : ZMod l.val) : ∫ U, slabEnergy t U ∂μ = ∫ U, slabEnergy 0 U ∂μ := by
    have e := wilsonLaw_integral_shift (Pi.single timeAxis t) β haar (slabEnergy (0 : ZMod l.val))
    simp only [slabEnergy_shift,zero_add] at e
    exact e
  have m : wilsonAverage (l := l) haar wilsonEnergy β =
      ∑ _ : ZMod l.val, ∫ U, slabEnergy 0 U ∂μ := by
    change (∫ U, wilsonEnergy U ∂μ) = _
    simp_rw [← slabEnergy_total]
    rw [integral_finsetSum _ fun t _ =>
      (slabEnergy_continuous t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    exact Finset.sum_congr rfl fun t _ => mean t
  have total (U : Configuration g l) :
      (wilsonEnergy U - wilsonAverage (l := l) haar wilsonEnergy β)^2 =
        ∑ t, ∑ s, slabRead μ t U * slabRead μ s U := by
    rw [m, ← slabEnergy_total, ← Finset.sum_sub_distrib, pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rfl
  have hi (t s) : Integrable (fun U => slabRead μ t U * slabRead μ s U) μ :=
    ((slabRead_continuous μ t).mul (slabRead_continuous μ s)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have row (t : ZMod l.val) :
      ∑ s, (∫ U, slabRead μ t U * slabRead μ s U ∂μ) = ∑ s, slabCorr μ s := by
    refine (Finset.sum_congr rfl (fun s _ => slabCorr_pair (β := β) haar t s)).trans ?_
    exact Equiv.sum_comp (Equiv.subLeft t) (slabCorr μ)
  rw [wilsonSusceptibility_eq]
  simp_rw [total]
  rw [integral_finsetSum _ fun t _ => integrable_finsetSum _ fun s _ => hi t s]
  simp_rw [integral_finsetSum _ fun s _ => hi _ s]
  change (∑ t, ∑ s, ∫ U, slabRead μ t U * slabRead μ s U ∂μ) = _
  simp_rw [row]
  rw [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]


private theorem slabSite_reflS (t : ZMod l.val) (x : SpatialBase l) :
    reflS (slabSite t x) = slabSite (-t) x := by
  funext i
  by_cases hi : i = timeAxis
  · subst i; simp [reflS_time,slabSite,x.property]
  · simp [reflS_space _ hi, slabSite,hi]

private theorem slabSite_refl (t : ZMod l.val) (x : SpatialBase l) :
    reflSite (slabSite t x) = slabSite (-1-t) x := by
  funext i
  by_cases hi : i = timeAxis
  · subst i; simp [reflSite_time,slabSite,x.property]
  · simp [reflSite_space _ hi, slabSite,hi]

private theorem slabSite_back (t : ZMod l.val) (x : SpatialBase l) :
    slabSite t x - Pi.single timeAxis 1 = slabSite (t-1) x := by
  rw [sub_eq_iff_eq_add, slabSite_add, sub_add_cancel]

variable (hl : l.val = 2*h) (hh : 2 ≤ h)

section WeightedReflection
variable (w : SpatialBase l → Directions → ℝ)

include hl hh in
theorem slab_link_reads {t : ZMod l.val} (ht : t.val + 1 < h)
    (U : Configuration g l) :
    weightedSlabEnergy w t (recon (posPart (h := h) U) 1 1) = weightedSlabEnergy w t U ∧
    weightedSlabEnergy w t (recon (mirPart (h := h) U) 1 1) = weightedSlabEnergy w (-2-t) U := by
  have hnext : (t+1).val = t.val+1 := by
    rw [ZMod.val_add,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by omega : 1 < l.val),
      Nat.mod_eq_of_lt (by omega)]
  have hnow (x : SpatialBase l) (d : Directions) : plaqPos h (slabSite t x,d) := by
    by_cases hd : d.val.2 = timeAxis
    · exact .inr ⟨hd, by simp [slabSite_time,ht]⟩
    · exact .inl ⟨hd, by simp only [slabSite_time]; omega⟩
  have hthen (x : SpatialBase l) (d : Directions) (hd : d.val.2 ≠ timeAxis) :
      plaqPos h (slabSite (t+1) x,d) := .inl ⟨hd,by simp only [slabSite_time]; omega⟩
  constructor
  · apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro d _
    apply congrArg (w x d * ·)
    split_ifs with hd
    · exact plaqE_posPart hl (by omega) (hnow x d) U
    · exact congrArg (· / 2) (congrArg₂ (· + ·)
        (plaqE_posPart hl (by omega) (hnow x d) U)
        (plaqE_posPart hl (by omega) (hthen x d hd) U))
  · apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro d _
    apply congrArg (w x d * ·)
    have a := plaqE_mirPart hl (by omega) (hnow x d) U
    split_ifs with hd
    · simpa only [reflPlaq,hd,if_true,slabSite_refl,slabSite_back,
        show -1-t-1 = -2-t by ring] using a
    · have b := plaqE_mirPart hl (by omega) (hthen x d hd) U
      simp only [reflPlaq,hd,if_false,slabSite_refl,show -1-(t+1) = -2-t by ring] at a b
      rw [a,b,show -2-t+1 = -1-t by ring,add_comm]

include hl hh in
theorem slab_site_reads {t : ZMod l.val} (ht : t.val < h)
    (U : Configuration g l) :
    weightedSlabEnergy w t (reconS (posPartS (h := h) U) 1 (planePart U)) = weightedSlabEnergy w t U ∧
    weightedSlabEnergy w t (reflConf U) = weightedSlabEnergy w (-1-t) U := by
  have hnext : (t+1).val = t.val+1 := by
    rw [ZMod.val_add,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by omega : 1 < l.val),
      Nat.mod_eq_of_lt (by omega)]
  have each (p : Site l × Directions) (hp : plaqPosS h p ∨ plaqPlaneS h p) :
      plaqEnergy p.1 p.2 (reconS (posPartS (h := h) U) 1 (planePart U)) = plaqEnergy p.1 p.2 U ∧
      plaqEnergy p.1 p.2 (reflConf U) = plaqEnergy (reflPlaqS p).1 (reflPlaqS p).2 U := by
    rcases hp with pos | plane
    · have a := plaqEnergyS_pos hl (posPartS U) (mirPartS U) (planePart U) pos
      have b := plaqEnergyS_refl hl (by omega) (posPartS U) (mirPartS U) (planePart U) pos
      rw [reconS_coords hl (by omega) U] at a b
      rw [reflConf_eq_reconS hl (by omega),plaqEnergyS_pos hl (mirPartS U) (posPartS U) (planePart U) pos]
      exact ⟨a.symm,b.symm⟩
    · have a := plaqEnergyS_plane (posPartS U) (mirPartS U) (planePart U) plane
      rw [reconS_coords hl (by omega) U] at a
      rw [reflConf_eq_reconS hl (by omega),plaqEnergyS_plane (posPartS U) 1 (planePart U) plane,
        plaqEnergyS_plane (mirPartS U) (posPartS U) (planePart U) plane]
      have e : reflPlaqS p = p := by
        rw [reflPlaqS,if_neg plane.1,reflS_fixed hl plane.2]
      rw [e]
      exact ⟨a.symm,a.symm⟩
  have now (x : SpatialBase l) (d : Directions) :
      plaqPosS h (slabSite t x,d) ∨ plaqPlaneS h (slabSite t x,d) := by
    by_cases hd : d.val.2 = timeAxis
    · exact .inl (.inr ⟨hd,by simpa [slabSite_time]⟩)
    · by_cases z : t.val = 0
      · exact .inr ⟨hd,.inl (by simp [slabSite_time,z])⟩
      · exact .inl (.inl ⟨hd,by simp only [slabSite_time]; omega,by simpa [slabSite_time]⟩)
  have nextp (x : SpatialBase l) (d : Directions) (hd : d.val.2 ≠ timeAxis) :
      plaqPosS h (slabSite (t+1) x,d) ∨ plaqPlaneS h (slabSite (t+1) x,d) := by
    by_cases z : t.val+1 = h
    · exact .inr ⟨hd,.inr (by simp [slabSite_time,hnext,z])⟩
    · exact .inl (.inl ⟨hd,by simp only [slabSite_time]; omega,by simp only [slabSite_time]; omega⟩)
  constructor
  · apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro d _
    apply congrArg (w x d * ·)
    split_ifs with hd
    · exact (each _ (now x d)).1
    · exact congrArg (· / 2) (congrArg₂ (· + ·) (each _ (now x d)).1 (each _ (nextp x d hd)).1)
  · apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro d _
    apply congrArg (w x d * ·)
    have a := (each _ (now x d)).2
    split_ifs with hd
    · simpa only [reflPlaqS,hd,if_true,slabSite_reflS,slabSite_back,
        show -t-1 = -1-t by ring] using a
    · have b := (each _ (nextp x d hd)).2
      simp only [reflPlaqS,hd,if_false,slabSite_reflS,show -(t+1) = -1-t by ring] at a b
      rw [a,b,show -1-t+1 = -t by ring,add_comm]


variable [haar.IsHaarMeasure] (hβ : 0 ≤ β)

include hl hh hβ in
private theorem slab_even {t : ZMod l.val} (ht : t.val+1 < h) :
    0 ≤ weightedSlabCorr w (wilsonLaw g l β haar) (2*t+2) := by
  let μ := wilsonLaw g l β haar
  let F (X : PosLink (l := l) h → g.image) := weightedSlabRead w μ t (recon X 1 1)
  have hc : Continuous F := (weightedSlabRead_continuous w μ _).comp (recon_continuous.comp
    ((continuous_id.prodMk continuous_const).prodMk continuous_const))
  have hs := reflForm_self_nonneg hl hh hβ haar hc
  have a (U : Configuration g l) : F (posPart U) = weightedSlabRead w μ t U :=
    congrArg (· - ∫ V, weightedSlabEnergy w 0 V ∂μ) (slab_link_reads hl hh w ht U).1
  have b (U : Configuration g l) : F (mirPart U) = weightedSlabRead w μ (-2-t) U :=
    congrArg (· - ∫ V, weightedSlabEnergy w 0 V ∂μ) (slab_link_reads hl hh w ht U).2
  unfold reflForm at hs
  simp_rw [a,b] at hs
  have eq := weightedSlabCorr_pair w (β := β) haar t (-2-t)
  rw [show t-(-2-t) = 2*t+2 by ring] at eq
  exact hs.trans_eq eq

include hl hh hβ in
private theorem slab_odd {t : ZMod l.val} (ht : t.val < h) :
    0 ≤ weightedSlabCorr w (wilsonLaw g l β haar) (2*t+1) := by
  let μ := wilsonLaw g l β haar
  let F (U : Configuration g l) := (weightedSlabRead w μ t U : ℂ)
  have hc : Continuous F := Complex.continuous_ofReal.comp (weightedSlabRead_continuous w μ _)
  have loc : PZLocal h F := by
    intro U V same
    have a : posPartS (h := h) U = posPartS V :=
      funext fun e => same _ (Or.inl e.2)
    have b : planePart (h := h) U = planePart V :=
      funext fun e => same _ (Or.inr e.2)
    unfold F weightedSlabRead
    rw [← (slab_site_reads hl hh w ht U).1, ← (slab_site_reads hl hh w ht V).1, a,b]
  have hs := wilson_site_rp_conf hl (by omega) hβ haar hc loc
  have e (U : Configuration g l) : F U * starRingEnd ℂ (F (reflConf U)) =
      ((weightedSlabRead w μ t U * weightedSlabRead w μ (-1-t) U : ℝ) : ℂ) := by
    simp only [F,weightedSlabRead,(slab_site_reads hl hh w ht U).2,Complex.conj_ofReal,Complex.ofReal_mul]
  simp_rw [e,integral_complex_ofReal,Complex.ofReal_re] at hs
  have eq := weightedSlabCorr_pair w (β := β) haar t (-1-t)
  rw [show t-(-1-t) = 2*t+1 by ring] at eq
  exact hs.trans_eq eq

include hl hh hβ in
/-- Every cyclic offset, including zero, its two neighbors and the
antipodal slice, has nonnegative whole-slab correlation. -/
theorem weightedSlabCorr_nonneg (n : ZMod l.val) :
    0 ≤ weightedSlabCorr w (wilsonLaw g l β haar) n := by
  have hn := ZMod.val_lt n
  by_cases hz : n.val = 0
  · rw [(ZMod.val_eq_zero n).mp hz,weightedSlabCorr]
    exact integral_nonneg fun U => mul_self_nonneg _
  let j := (n.val-1)/2
  have hj : j < h := by unfold j; omega
  have ht : (j : ZMod l.val).val = j := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  by_cases he : 2*j+1 = n.val
  · have e : 2*(j : ZMod l.val)+1 = n := by
      simpa using congrArg (fun m : ℕ => (m : ZMod l.val)) he
    rw [← e]
    exact slab_odd haar hl hh w hβ (by omega)
  · have he' : 2*j+2 = n.val := by unfold j at *; omega
    have e : 2*(j : ZMod l.val)+2 = n := by
      simpa using congrArg (fun m : ℕ => (m : ZMod l.val)) he'
    rw [← e]
    exact slab_even haar hl hh w hβ (by omega)



include hl hh in
theorem weightedSlabRead_refl (μ : Measure (Configuration g l)) (t : ZMod l.val)
    (U : Configuration g l) :
    weightedSlabRead w μ t (reflConf U) = weightedSlabRead w μ (-1-t) U := by
  unfold weightedSlabRead
  congr 1
  by_cases ht : t.val < h
  · exact (slab_site_reads hl hh w ht U).2
  · have he : (-1-t).val < h := by rw [val_neg_one_sub]; omega
    have e := (slab_site_reads hl hh w he (reflConf U)).2
    rw [reflConf_reflConf,show -1-(-1-t) = t by abel] at e
    exact e.symm

end WeightedReflection
variable [haar.IsHaarMeasure] (hβ : 0 ≤ β)

include hl hh hβ in
theorem slabCorr_nonneg (n : ZMod l.val) :
    0 ≤ slabCorr (wilsonLaw g l β haar) n :=
  weightedSlabCorr_nonneg haar hl hh (fun _ _ => 1) hβ n

include hl hh hβ in
/-- No signs are discarded inside a slab. Any subset of the complete
time rows is paid for by the same susceptibility. -/
theorem slabCorr_subset_le (A : Finset (ZMod l.val)) :
    (l.val : ℝ) * ∑ t ∈ A, |slabCorr (wilsonLaw g l β haar) t| ≤
      wilsonSusceptibility haar l β := by
  rw [slabCorr_sum_rule]
  simp_rw [abs_of_nonneg (slabCorr_nonneg haar hl hh hβ _)]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      fun t _ _ => slabCorr_nonneg haar hl hh hβ t) (Nat.cast_nonneg _)


/-- With one coupling schedule for all time windows, the absolute sum of
the connected slab correlations is at most a constant times the spatial
volume divided by the incoming coupling. -/
theorem regular_slab_response (g : GaugeGroup) (hg : g.IsSimple)
    {slope : ℝ} (hs : 0 < slope) (Z : ℕ → ℝ) :
    ∃ schedule : ℕ → ℕ → ℝ, let C := responseFamily g slope Z schedule
    WilsonRegularity C ∧
      (∀ N p : ℕ, C.beta N p ∈ Set.Icc (slope * Real.log ((N : ℝ)+2))
        (slope * Real.log ((N : ℝ)+2)+1)) ∧
      ∃ K > 0, ∀ᶠ N : ℕ in atTop, ∀ p : ℕ,
        let L := C.period p * C.denominator N
        ∀ A : Finset (ZMod L.val), (slope * Real.log ((N : ℝ)+2)) *
          (∑ t ∈ A, |slabCorr (wilsonLaw g L (C.beta N p) C.haar) t|) ≤
            K * (L.val : ℝ)^3 := by
  obtain ⟨schedule,reg,_,_,window,K,hK,bound⟩ := exists_regular_response_family g hg hs Z
  let C := responseFamily g slope Z schedule
  have : IsProbabilityMeasure C.haar := C.probability
  have : C.haar.IsHaarMeasure := C.invariantHaar
  refine ⟨schedule,reg,window,K,hK,?_⟩
  filter_upwards [bound] with N hN
  intro p L A
  let b := slope * Real.log ((N : ℝ)+2)
  have hb : 0 ≤ b := mul_nonneg hs.le (Real.log_nonneg (by linarith [N.cast_nonneg (α := ℝ)]))
  have hc : 0 ≤ C.beta N p := hb.trans (window N p).1
  have he : L.val = 2 * ((p+1)*(N+2)) := ravel_lattice_even (g := g) slope N p
  have hlp : 0 < (L.val : ℝ) := by exact_mod_cast L.pos
  let μ := wilsonLaw g L (C.beta N p) C.haar
  have paid := slabCorr_subset_le C.haar he (ravel_h_ge N p) hc A
  rw [susceptibility_sum_rule] at paid
  apply le_of_mul_le_mul_left _ hlp
  calc
    _ = b * ((L.val : ℝ) * ∑ t ∈ A, |slabCorr μ t|) := by ring
    _ ≤ b * ((L.val : ℝ)^4 * ∑ x, sliceTwo μ 0 x) := mul_le_mul_of_nonneg_left paid hb
    _ = (L.val : ℝ)^4 * (b * ∑ x, sliceTwo μ 0 x) := by ring
    _ ≤ (L.val : ℝ)^4 * K := mul_le_mul_of_nonneg_left (hN p) (by positivity)
    _ = _ := by ring

end
end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.slabCorr_subset_le

#print axioms Foundations.Substitutions.WilsonTick.regular_slab_response

#print axioms Foundations.Substitutions.WilsonTick.weightedSlabCorr_nonneg
