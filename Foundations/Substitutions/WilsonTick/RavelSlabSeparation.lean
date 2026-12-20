import Foundations.Substitutions.WilsonTick.RavelCellInsertion

/-! # Paying for every placement of a separating reflection plane -/

namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
noncomputable section

variable {g : GaugeGroup} {l : ℕ+} {h : ℕ} {β : ℝ}
  (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
  (hl : l.val = 2*h) (hh : 2 ≤ h) (hβ : 0 ≤ β)

include hl hh in
private theorem slab_pz (w : SlabWeight l) (μ : Measure (Configuration g l))
    {t : ZMod l.val} (ht : t.val < h) (U V : Configuration g l)
    (same : ∀ e, PZ h e → U e = V e) :
    weightedSlabRead w μ t U = weightedSlabRead w μ t V := by
  have a : posPartS (h := h) U = posPartS V := funext fun e => same _ (Or.inl e.2)
  have b : planePart (h := h) U = planePart V := funext fun e => same _ (Or.inr e.2)
  unfold weightedSlabRead
  rw [← (slab_site_reads hl hh w ht U).1, ← (slab_site_reads hl hh w ht V).1,a,b]

include hl hh hβ in
theorem slab_midpoint (w : SlabWeight l) {t s : ZMod l.val} (ht : t.val < h) (hs : s.val < h) :
    let C := weightedSlabCorr w (wilsonLaw g l β haar)
    2 * C (t+s+1) ≤ C (2*t+1) + C (2*s+1) := by
  let μ := wilsonLaw g l β haar
  let R := weightedSlabRead w μ
  let F (U : Configuration g l) := R t U - R s U
  have hc (u) : Continuous (R u) := weightedSlabRead_continuous _ _ _
  have fc : Continuous F := (hc t).sub (hc s)
  have localF : PZLocal h (fun U => Complex.ofReal (F U)) := by
    intro U V same
    exact congrArg Complex.ofReal (congrArg₂ (· - ·)
      (slab_pz hl hh w μ ht U V same) (slab_pz hl hh w μ hs U V same))
  have pos := wilson_site_rp_conf hl (by omega) hβ haar
    (Complex.continuous_ofReal.comp fc) localF
  have e (U : Configuration g l) :
      (F U : ℂ) * starRingEnd ℂ (F (reflConf U)) =
        Complex.ofReal ((R t U - R s U) * (R (-1-t) U - R (-1-s) U)) := by
    simp only [F,R,weightedSlabRead_refl hl hh,Complex.conj_ofReal,Complex.ofReal_mul]
  have realPos : 0 ≤ ∫ U, (R t U - R s U) * (R (-1-t) U - R (-1-s) U) ∂μ := by
    simp only [Function.comp_apply,e,integral_complex_ofReal,Complex.ofReal_re] at pos
    exact pos
  have hi (i j) : Integrable (fun U => R i U * R (-1-j) U) μ :=
    ((hc i).mul (hc _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have split := integral_sub ((hi t t).sub (hi t s)) ((hi s t).sub (hi s s))
  simp only [Pi.sub_apply] at split
  have pair (i j) : (∫ U, R i U * R (-1-j) U ∂μ) = weightedSlabCorr w μ (i+j+1) := by
    have p := weightedSlabCorr_pair w (β := β) haar i (-1-j)
    rw [show i-(-1-j) = i+j+1 by abel] at p
    exact p
  simp only [sub_mul] at realPos
  simp only [mul_sub] at realPos
  rw [split,integral_sub (hi t t) (hi t s),integral_sub (hi s t) (hi s s),
    pair,pair,pair,pair,add_comm s t,← two_mul t,← two_mul s] at realPos
  dsimp only [μ] at *
  linarith

include hl hh hβ in
/-- The n choices of the cut give disjoint odd addresses in the period.
Each reflected autocorrelation pays once in the averaged estimate. -/
theorem slab_separation_gain (w : SlabWeight l) {n : ℕ} (hn : n ≤ h) :
    let C := weightedSlabCorr w (wilsonLaw g l β haar)
    (n : ℝ) * C (n : ZMod l.val) ≤ ∑ j, C j := by
  let C := weightedSlabCorr w (wilsonLaw g l β haar)
  let addr (i : Fin n) : ZMod l.val := 2 * (i.val : ZMod l.val) + 1
  have ha (i : Fin n) : (addr i).val = 2*i.val+1 := by
    have eq : addr i = ((2*i.val+1 : ℕ) : ZMod l.val) := by unfold addr; push_cast; rfl
    rw [eq,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have inj : Function.Injective addr := by
    intro i j hij
    have e := congrArg ZMod.val hij
    rw [ha,ha] at e
    exact Fin.ext (by omega)
  have paid : ∑ i, C (addr i) ≤ ∑ j, C j := by
    rw [← Finset.sum_image inj.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun j _ _ => weightedSlabCorr_nonneg haar hl hh w hβ j
  have each (i : Fin n) : 2 * C (n : ZMod l.val) ≤ C (addr i) + C (addr (Fin.rev i)) := by
    have bound (j : Fin n) : (j.val : ZMod l.val).val < h := by
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
      omega
    have p := slab_midpoint haar hl hh hβ w (bound i) (bound (Fin.rev i))
    have en : i.val + (Fin.rev i).val + 1 = n := by rw [Fin.val_rev]; omega
    have ee : (i.val : ZMod l.val) + (Fin.rev i).val + 1 = (n : ZMod l.val) := by
      exact_mod_cast congrArg (fun m : ℕ => (m : ZMod l.val)) en
    rw [ee] at p
    exact p
  have total := Finset.sum_le_sum (s := Finset.univ) fun i _ => each i
  have rev : ∑ i : Fin n, C (addr (Fin.rev i)) = ∑ i, C (addr i) :=
    Equiv.sum_comp Fin.revPerm (fun i => C (addr i))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Finset.sum_add_distrib,rev] at total
  change (n : ℝ) * C n ≤ ∑ j, C j
  linarith


def OnSlice (f : Site l → ℝ) (t : ZMod l.val) : Prop :=
  ∀ x, x timeAxis ≠ t → f x = 0

private theorem cellSlice_zero_of_ne {f : Site l → ℝ} {t s : ZMod l.val}
    (hf : OnSlice f t) (ne : s ≠ t) : cellSlice f s = 0 := by
  have hz : copySlice timeAxis s f = 0 := by
    funext x
    exact hf _ (by simp [ne])
  rw [← cellSlice_copy s s f,hz]
  funext x d
  simp [cellSlice]

private theorem slice_source {f : Site l → ℝ} {t : ZMod l.val}
    (hf : OnSlice f t) (U : Configuration g l) :
    cellSource f U = weightedSlabEnergy (cellSlice f t) t U := by
  rw [cellSource_slices, Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
  intro s _ ne
  rw [cellSlice_zero_of_ne hf ne]
  simp [weightedSlabEnergy]

private theorem slice_copy_mass {f : Site l → ℝ} {t : ZMod l.val} (hf : OnSlice f t) :
    ∑ x, copySlice timeAxis t f x ^ 2 = (l.val : ℝ) * ∑ x, f x ^ 2 := by
  rw [← sum_copy_squares timeAxis, Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
  intro s _ ne
  exact Finset.sum_eq_zero fun x _ => by
    rw [copySlice,hf _ (by simp [ne]),zero_pow (by decide : (2:ℕ) ≠ 0)]

omit [haar.IsHaarMeasure] in
theorem centered_slice_source {f : Site l → ℝ} {t : ZMod l.val}
    (hf : OnSlice f t) (U : Configuration g l) :
    let μ := wilsonLaw g l β haar
    ∑ x, f x * centeredCell μ x U = weightedSlabRead (cellSlice f t) μ t U := by
  let μ := wilsonLaw g l β haar
  have hi (x : Site l) : Integrable (cellEnergy x) (wilsonLaw g l β haar) :=
    (cellEnergy_continuous x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have eq := wilsonLaw_integral_shift (Pi.single timeAxis t) β haar
    (weightedSlabEnergy (cellSlice f t) 0)
  simp only [weightedSlabEnergy_shift,zero_add] at eq
  dsimp only [centeredCell,weightedSlabRead]
  rw [← eq]
  simp_rw [← slice_source hf,cellSource_local,integral_finsetSum _ fun x _ => (hi x).const_mul (f x),
    integral_const_mul,mul_sub,Finset.sum_sub_distrib]

omit [haar.IsHaarMeasure] in
theorem cellBilinear_slice {f r : Site l → ℝ} {t s : ZMod l.val}
    (hf : OnSlice f t) (hr : OnSlice r s) :
    let μ := wilsonLaw g l β haar
    cellBilinear μ f r = slabPair μ (cellSlice f t) (cellSlice r s) t s := by
  let μ := wilsonLaw g l β haar
  let F (x : Site l) (U : Configuration g l) := f x * centeredCell μ x U
  let G (x : Site l) (U : Configuration g l) := r x * centeredCell μ x U
  have hi (x y) : Integrable (fun U => F x U * G y U) μ :=
    (((centeredCell_continuous μ x).const_mul (f x)).mul
      ((centeredCell_continuous μ y).const_mul (r y))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  dsimp only [slabPair]
  simp_rw [← centered_slice_source haar hf,← centered_slice_source haar hr]
  change _ = ∫ U, (∑ x, F x U) * (∑ y, G y U) ∂μ
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
  simp_rw [integral_finsetSum _ fun y _ => hi _ y]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [cellPair,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  unfold F G
  ring

include hl hh hβ in
theorem slice_profile_bound {f : Site l → ℝ} {t : ZMod l.val} (hf : OnSlice f t)
    {K : ℝ} (cap : ∀ u, cellVariance (wilsonLaw g l β haar) u ≤ K * ∑ x, u x ^ 2)
    {n : ℕ} (hn : n ≤ h) :
    (n : ℝ) * weightedSlabCorr (cellSlice f t) (wilsonLaw g l β haar) n ≤ K * ∑ x, f x ^ 2 := by
  have c := cap (copySlice timeAxis t f)
  have e : cellSlice (copySlice timeAxis t f) = fun _ => cellSlice f t :=
    funext fun s => cellSlice_copy t s f
  rw [cellVariance_slices,e,slabVariance_const,slice_copy_mass hf,mul_left_comm K] at c
  have hp : 0 < (l.val : ℝ) := by exact_mod_cast l.pos
  exact (slab_separation_gain haar hl hh hβ (cellSlice f t) hn).trans
    (le_of_mul_le_mul_left c hp)

include hl hh hβ in
private theorem slice_bilinear_upper {f r : Site l → ℝ} {t s : ZMod l.val}
    (hf : OnSlice f t) (hr : OnSlice r s) {n : ℕ} (hn : n ≤ h)
    (sep : t-s = (n : ZMod l.val)) {K : ℝ}
    (cap : ∀ u, cellVariance (wilsonLaw g l β haar) u ≤ K * ∑ x, u x ^ 2) :
    2 * (n : ℝ) * cellBilinear (wilsonLaw g l β haar) f r ≤
      K * ((∑ x, f x ^ 2) + ∑ x, r x ^ 2) := by
  have e := slabPair_le_diagonal haar hl hh hβ (cellSlice f t) (cellSlice r s) t s
  have diag (w : SlabWeight l) : slabPair (wilsonLaw g l β haar) w w t s =
      weightedSlabCorr w (wilsonLaw g l β haar) n := by
    unfold slabPair
    rw [weightedSlabCorr_pair,sep]
  dsimp only at e
  rw [diag,diag,← cellBilinear_slice haar hf hr] at e
  rw [mul_comm 2,mul_assoc,mul_add]
  apply (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg n)).trans
  rw [mul_add]
  exact add_le_add (slice_profile_bound haar hl hh hβ hf cap hn)
    (slice_profile_bound haar hl hh hβ hr cap hn)

include hl hh hβ in
theorem slice_bilinear_bound {f r : Site l → ℝ} {t s : ZMod l.val}
    (hf : OnSlice f t) (hr : OnSlice r s) {n : ℕ} (hn : n ≤ h)
    (sep : t-s = (n : ZMod l.val)) {K : ℝ}
    (cap : ∀ u, cellVariance (wilsonLaw g l β haar) u ≤ K * ∑ x, u x ^ 2) :
    2 * (n : ℝ) * |cellBilinear (wilsonLaw g l β haar) f r| ≤
      K * ((∑ x, f x ^ 2) + ∑ x, r x ^ 2) := by
  have a := slice_bilinear_upper haar hl hh hβ hf hr hn sep cap
  have hneg : OnSlice (-f) t := fun x hx => by simp [hf x hx]
  have b := slice_bilinear_upper haar hl hh hβ hneg hr hn sep cap
  have e : cellBilinear (wilsonLaw g l β haar) (-f) r =
      -cellBilinear (wilsonLaw g l β haar) f r := by
    simp only [cellBilinear,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
  rw [e,mul_neg] at b
  simp only [Pi.neg_apply,neg_sq] at b
  rw [← abs_of_nonneg (by positivity : 0 ≤ 2 * (n : ℝ)),← abs_mul]
  exact abs_le.mpr ⟨neg_le.mp b,a⟩


include hl hh hβ in
theorem cellPair_separation (x y : Site l) (i : Axis) {n : ℕ} (hn : n ≤ h)
    (sep : x i - y i = (n : ZMod l.val)) {K : ℝ}
    (cap : ∀ u, cellVariance (wilsonLaw g l β haar) u ≤ K * ∑ z, u z ^ 2) :
    (n : ℝ) * |cellPair (wilsonLaw g l β haar) x y| ≤ K := by
  let μ := wilsonLaw g l β haar
  let f (z : Site l) (u : Site l) : ℝ := if u = z then 1 else 0
  let σ := Equiv.swap timeAxis i
  let P := permuteSite (l := l) σ
  have act (z : Site l) : OnSlice (f z ∘ P) (z i) := by
    intro u hu
    have e : P u i = u timeAxis := by change u (σ.symm i) = _; simp [σ]
    have ne : P u ≠ z := fun he => hu (e.symm.trans (congrFun he i))
    simp [f,ne]
  have mass (z : Site l) : ∑ u, (f z ∘ P) u ^ 2 = 1 := by
    have eq := P.sum_comp (fun a => f z a ^ 2)
    exact eq.trans (by simp [f])
  have rot : cellBilinear μ (f x ∘ P) (f y ∘ P) = cellBilinear μ (f x) (f y) := by
    apply mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0)
    rw [cellBilinear_polarize,cellBilinear_polarize]
    exact congrArg₂ (· - ·) (cellVariance_permute haar β σ (f x + f y))
      (cellVariance_permute haar β σ (f x - f y))
  have pair : cellBilinear μ (f x) (f y) = cellPair μ x y := by
    simp [cellBilinear,f,ite_mul]
  have b := slice_bilinear_bound haar hl hh hβ (act x) (act y) hn sep cap
  rw [mass,mass] at b
  change 2 * (n : ℝ) * |cellBilinear μ (f x ∘ P) (f y ∘ P)| ≤ _ at b
  rw [rot,pair] at b
  change (n : ℝ) * |cellPair μ x y| ≤ _
  linarith

/-- A single admissible schedule gives a pointwise separation gain on all
axes and for all cell pairs, including equal-time spatial pairs. -/
theorem regular_cell_separation (g : GaugeGroup) (hg : g.IsSimple)
    {slope : ℝ} (hs : 0 < slope) (Z : ℕ → ℝ) :
    ∃ schedule : ℕ → ℕ → ℝ, let C := responseFamily g slope Z schedule
    WilsonRegularity (cellFamily C Z) ∧
      ∃ K > 0, ∀ᶠ N : ℕ in atTop, ∀ p : ℕ,
        let L := C.period p * C.denominator N
        ∀ (x y : Site L) (i : Axis) (n : ℕ), n ≤ (p+1)*(N+2) → x i - y i = (n : ZMod L.val) →
          (slope * Real.log ((N : ℝ)+2)) * n *
            ‖(cellFamily C Z).finiteMoment N p (fun _ : Fin 2 => Sum.inr 1) ![x,y]‖ ≤
            Z N ^ 2 * K := by
  obtain ⟨schedule,reg,window,K,hK,bound⟩ := regular_cell_variance g hg hs Z
  let C := responseFamily g slope Z schedule
  have : IsProbabilityMeasure C.haar := C.probability
  have : C.haar.IsHaarMeasure := C.invariantHaar
  refine ⟨schedule,cellFamily_regular reg Z,K,hK,?_⟩
  filter_upwards [bound] with N hN p L x y i n hn sep
  let b := slope * Real.log ((N : ℝ)+2)
  have hb : 0 < b := mul_pos hs (Real.log_pos (by linarith [N.cast_nonneg (α := ℝ)]))
  have hc : 0 ≤ C.beta N p := hb.le.trans (window N p).1
  have he : L.val = 2 * ((p+1)*(N+2)) := ravel_lattice_even (g := g) slope N p
  let μ := wilsonLaw g L (C.beta N p) C.haar
  have cap (u : Site L → ℝ) : cellVariance μ u ≤ K/b * ∑ z, u z ^ 2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hb,mul_comm]
    exact hN p u
  have e := cellPair_separation C.haar he (ravel_h_ge N p) hc x y i hn sep cap
  have paid : b * ((n : ℝ) * |cellPair μ x y|) ≤ K := by
    rw [mul_comm]
    exact (le_div_iff₀ hb).mp e
  rw [cellMoment_pair C Z N p x y,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (sq_nonneg _)]
  calc
    _ = Z N ^ 2 * (b * ((n : ℝ) * |cellPair μ x y|)) := by dsimp only [b,μ,C]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left paid (sq_nonneg _)

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.slab_separation_gain

#print axioms Foundations.Substitutions.WilsonTick.slice_bilinear_bound

#print axioms Foundations.Substitutions.WilsonTick.regular_cell_separation
