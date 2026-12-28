import research.CausalCylinderExit
import Foundations.Substitutions.WilsonTick.RavelWilsonMomentLimit

/-! Arbitrary plaquette products tested against the common reflected Wilson record. -/
namespace NativePisotInterface.Singular.Past.Wilson
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative Bands Bands.Wordwise
open Recut (half cost)
open scoped ComplexConjugate
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {N p k : ℕ}
local notation "L" => ravelLattice g slope N p

def faceError (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (s : Fin k → Bool)
    (v : Fin k → Directions) (z : Sites g slope N p k) (X : halfField g slope N p) :=
  (∏ i, Wordwise.orient (s i) (faceRead g slope N p (v i) (z i) X)) - ((g.n+1:ℕ):ℂ)^k

theorem faceError_cont (s : Fin k → Bool) (v : Fin k → Directions) (z : Sites g slope N p k) :
    Continuous (faceError g slope N p s v z) := by
  apply Continuous.sub _ continuous_const
  apply continuous_finsetProd
  intro i _
  unfold Wordwise.orient
  split
  · exact continuous_star.comp (face_cont _ _ _ _ _ _)
  exact face_cont _ _ _ _ _ _

theorem faceError_cap (s : Fin k → Bool) (v : Fin k → Directions) (z : Sites g slope N p k)
    (X : halfField g slope N p) :
    ‖faceError g slope N p s v z X‖ ≤ 2 * ((g.n+1:ℕ):ℝ)^k := by
  unfold faceError
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow,Complex.norm_natCast,two_mul,norm_prod]
  simp_rw [orient_norm]
  refine add_le_add ?_ le_rfl
  have h := Finset.prod_le_prod (s := Finset.univ) (fun i _ => norm_nonneg _)
    (fun i _ => plaqTrace_norm_le (v i) (z i) (recon X 1 1))
  simpa only [faceRead,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Nat.cast_add,Nat.cast_one] using h

theorem faceError_integral (hs : 0 < slope) (g : GaugeGroup) (k : ℕ)
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ N in atTop, ∀ p (s : Fin k → Bool) (v : Fin k → Directions)
      (z : Sites g slope N p k), (∀ i, Interior (half N p) (z i)) →
      (∫ U : Configuration g (ravelLattice g slope N p),
        ‖faceError g slope N p s v z (posPart U)‖ ∂(CloverNative.law g slope N p)) ≤ ε := by
  let M : ℝ := ((g.n+1:ℕ):ℝ)
  have one : 1 ≤ M := by simp [M]
  have grow : Tendsto (fun N : ℕ => slope * Real.log ((N:ℝ)+2)) atTop atTop :=
    Tendsto.const_mul_atTop hs (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop))
  have small : Tendsto (fun N : ℕ => M^k * (k * Real.sqrt (2*M^2 *
      plaqBudget ((g.n:ℝ)+1) (slope*Real.log ((N:ℝ)+2))))) atTop (𝓝 0) := by
    have h := (plaqBudget_tendsto ((g.n:ℝ)+1)).comp grow
    simpa using (((h.const_mul (2*M^2)).sqrt).const_mul (k:ℝ)).const_mul (M^k)
  filter_upwards [small.eventually (gt_mem_nhds ep),grow.eventually
    (eventually_ge_atTop 1)] with N low large p s v z interior
  let μ := CloverNative.law g slope N p
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  have : IsProbabilityMeasure μ := law_prob g slope N p
  let b := ((g.n+1:ℕ):ℂ)
  let f := fun i (U : Configuration g (ravelLattice g slope N p)) => ‖plaqTrace (v i) (z i) U - b‖
  have fi (i) : Integrable (f i) μ :=
    ((plaqTrace_continuous (v i) (z i)).sub continuous_const).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine le_trans ?_ low.le
  refine le_trans (b := ∫ U, M^k * ∑ i, f i U ∂μ) ?_ ?_
  · refine integral_mono (((faceError_cont s v z).comp posPart_continuous).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ((integrable_finsetSum _ fun i _ => fi i).const_mul _) ?_
    intro U
    unfold faceError
    simp only [faceRead,← positive_face (ravel_lattice_even (g := g) slope N p) _ (interior _) U]
    refine (prod_sub_pow_le _ b one (Complex.norm_natCast _) fun i => ?_).trans ?_
    · rw [orient_norm]
      exact (plaqTrace_norm_le _ _ _).trans (by simp [M])
    exact le_of_eq (congrArg (M^k * ·) (Finset.sum_congr rfl fun i _ => by
      change ‖Wordwise.orient (s i) _ - b‖ = ‖_ - b‖
      cases s i
      · rfl
      · simpa [Wordwise.orient,b] using Complex.norm_conj (plaqTrace (v i) (z i) U - b)))
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => fi i)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (zero_le_one.trans one) _)
  rw [show ∀ r : ℝ, (k:ℝ)*r = ∑ _ : Fin k, r by intro r; simp]
  refine Finset.sum_le_sum fun i _ => ?_
  exact (plaqTrace_dev_expect_le (z i) (v i) (W.beta N p) W.haar).trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (plaqEnergy_within_budget (z i) (v i) large W.haar)
      (mul_nonneg zero_le_two (sq_nonneg M))))


theorem component_cost {X : halfField g slope N p → ℂ} (cx : Continuous X)
    {F : HalfRead g slope N p} (cf : Continuous F) (small : ∀ u, |F u| ≤ ‖X u‖)
    {B : ℝ} (bound : ∀ u, ‖X u‖ ≤ B) :
    cost g slope N p F ≤
      (∫ U : Configuration g L, ‖X (posPart U)‖ ∂CloverNative.law g slope N p) * B := by
  have := law_prob g slope N p
  rw [cost,pairing,reflForm,← integral_mul_const]
  refine integral_mono (reflForm_integrable _ cf cf)
    (((cx.comp posPart_continuous).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).mul_const B) ?_
  intro U
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (small _) ((small _).trans (bound _)) (abs_nonneg _) (norm_nonneg _)

theorem reflected_pair (hs : 0 ≤ slope)
    {X : halfField g slope N p → ℂ} {Y : HalfRead g slope N p}
    (cx : Continuous X) (cy : Continuous Y)
    {B : ℝ} (bound : ∀ U, ‖X U‖ ≤ B) :
    ‖∫ U : Configuration g L, X (posPart U) * (Y (mirPart U) : ℂ)
        ∂CloverNative.law g slope N p‖^2 ≤
      2 * ((∫ U : Configuration g L, ‖X (posPart U)‖ ∂CloverNative.law g slope N p) * B) *
        cost g slope N p Y := by
  have := law_prob g slope N p
  let f := fun U : Configuration g L => X (posPart U) * (Y (mirPart U) : ℂ)
  have cf : Continuous f := (cx.comp posPart_continuous).mul
    (Complex.continuous_ofReal.comp (cy.comp mirPart_continuous))
  have hi := cf.integrable_of_hasCompactSupport (μ := CloverNative.law g slope N p)
    (HasCompactSupport.of_compactSpace _)
  have re : (∫ U, f U ∂CloverNative.law g slope N p).re =
      pairing g slope N p (fun V => (X V).re) Y := by
    change RCLike.re (∫ U, f U ∂CloverNative.law g slope N p) = _
    rw [← integral_re hi]
    apply integral_congr_ae
    filter_upwards with U
    change (f U).re = _
    simp [f]
  have im : (∫ U, f U ∂CloverNative.law g slope N p).im =
      pairing g slope N p (fun V => (X V).im) Y := by
    change RCLike.im (∫ U, f U ∂CloverNative.law g slope N p) = _
    rw [← integral_im hi]
    apply integral_congr_ae
    filter_upwards with U
    change (f U).im = _
    simp [f]
  have component (F : HalfRead g slope N p) (c : Continuous F)
      (bd : ∀ u, |F u| ≤ ‖X u‖) :
      pairing g slope N p F Y ^ 2 ≤
        ((∫ U : Configuration g L, ‖X (posPart U)‖ ∂CloverNative.law g slope N p) * B) *
          cost g slope N p Y :=
    ((optimal_cost hs N p c).1.2 Y cy).trans
      (mul_le_mul_of_nonneg_right (component_cost cx c bd bound) (pairing_nonneg hs N p cy))
  change ‖∫ U, f U ∂CloverNative.law g slope N p‖ ^ 2 ≤ _
  rw [Complex.sq_norm,Complex.normSq_apply,re,im,← sq,← sq,two_mul,add_mul]
  exact add_le_add (component _ (Complex.continuous_re.comp cx) fun u => Complex.abs_re_le_norm _)
    (component _ (Complex.continuous_im.comp cx) fun u => Complex.abs_im_le_norm _)

theorem thermal_pair (hs : 0 < slope) (g : GaugeGroup) (k : ℕ)
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ N in atTop, ∀ p (s : Fin k → Bool) (v : Fin k → Directions)
      (z : Sites g slope N p k), (∀ i, Interior (half N p) (z i)) →
      ∀ Y : HalfRead g slope N p, Continuous Y →
      ‖∫ U : Configuration g (ravelLattice g slope N p),
        faceError g slope N p s v z (posPart U) * (Y (mirPart U) : ℂ)
        ∂CloverNative.law g slope N p‖^2 ≤ ε * cost g slope N p Y := by
  let B : ℝ := 2 * ((g.n+1:ℕ):ℝ)^k
  have bp : 0 < B := by unfold B; positivity
  filter_upwards [faceError_integral hs g k (div_pos (half_pos ep) bp)] with
    N small p s v z interior Y cy
  refine (reflected_pair hs.le (faceError_cont s v z) cy (faceError_cap s v z)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (pairing_nonneg hs.le N p cy)
  have h := (le_div_iff₀ bp).mp (small p s v z interior)
  exact (mul_le_mul_of_nonneg_left h zero_le_two).trans_eq (mul_div_cancel₀ _ two_ne_zero)


/-- The identity term factors out of the full integral even before
taking a volume or mesh limit, since the other insertion is centered. -/
theorem centered_split (hs : 0 < slope) (hz : 0 < traceNormalization g slope N)
    (i : Fin (k+1)) (v : Letters (k+1)) (single : SingleScale v i)
    (z : Sites g slope N p (k+1)) (y : Site L) (iy : Interior (half N p) y)
    (atY : z i = reflSite y) (rest : ∀ j ≠ i, Interior (half N p) (z j)) :
    ∃ u : Fin k → Directions, ∃ x : Sites g slope N p k,
      (∀ j, Interior (half N p) (x j)) ∧
      entry g slope v N p z =
        ∫ U : Configuration g L,
          faceError g slope N p (fun _ => false) u x (posPart U) *
          (realRead g slope N p (v i) y (mirPart U) : ℂ) ∂CloverNative.law g slope N p := by
  choose u hu using fun j => single.2 (i.succAbove j) (Fin.succAbove_ne i j)
  let x := z ∘ i.succAbove
  refine ⟨u,x,fun j => rest _ (Fin.succAbove_ne i j),?_⟩
  let μ := CloverNative.law g slope N p
  have : IsProbabilityMeasure μ := law_prob g slope N p
  let f := fun j (U : Configuration g L) => (family g slope).insertion N p (basis (v j)) (z j) U
  have cf (j) : Continuous (f j) := (regular g hs).continuous N p _ _
  have zero : (∫ U, f i U ∂μ) = 0 := by
    have h := centered_one g slope N p (v i) (fun _ => z i) single.1
    unfold Wordwise.entry WilsonFamily.finiteMoment at h
    simp only [Fin.prod_univ_one] at h
    exact h
  let c := ((g.n+1:ℕ):ℂ)^k
  have prod : Continuous fun U => ∏ j, f j U := continuous_finsetProd _ fun j _ => cf j
  have eq : entry g slope v N p z = ∫ U, ((∏ j, f j U) - c * f i U) ∂μ := by
    rw [integral_sub (prod.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (((cf i).const_mul c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      integral_const_mul,zero,mul_zero,sub_zero]
    rfl
  rw [eq]
  apply integral_congr_ae
  filter_upwards with U
  have atAnchor : f i U = (realRead g slope N p (v i) y (mirPart U) : ℂ) := by
    unfold f
    rw [atY]
    exact real_mir hz single.1 iy U
  rw [Fin.prod_univ_succAbove _ i,mul_comm (f i U),← sub_mul,atAnchor,faceError]
  refine congrArg (· * _) (congrArg (· - c) (Finset.prod_congr rfl fun j _ => ?_))
  unfold f
  rw [hu j]
  exact face_pos _ (rest _ (Fin.succAbove_ne i j)) U

theorem arc_vanish (hg : g.IsSimple) (hs : 0 < slope) (k : ℕ)
    {r ε : ℝ} (rp : 0 < r) (fit : r ≤ traceRadius) (ep : 0 < ε) :
    ∀ᶠ N in atTop, ∀ p (i : Fin (k+1)) (v : Letters (k+1)), SingleScale v i →
      ∀ z : Sites g slope N p (k+1),
      HalfArc i p r (locate (family g slope) N p z) → ‖entry g slope v N p z‖ ≤ ε := by
  obtain ⟨B,bp,bound⟩ := plane_cap hg hs
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  have far : Tendsto (fun N : ℕ => (N:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have cp := div_pos bp (pow_pos (half_pos rp) 8)
  have small := div_pos (pow_pos ep 2) cp
  filter_upwards [bound,env,(far.atTop_mul_const rp).eventually_ge_atTop 4,
    thermal_pair hs g k small] with N cap ready wide pair p i v single z inside
  obtain ⟨w,y,atY,iy,gap,rest⟩ := arc_place rp wide inside
  obtain ⟨u,x,ix,eq⟩ := centered_split hs ready.2.2.1 i v single
    (fun j => z j + w) y iy atY rest
  have move : entry g slope v N p (fun j => z j + w) = entry g slope v N p z :=
    moment_translate hs N p (basis ∘ v) z w
  rw [← move,eq]
  apply le_of_sq_le_sq _ ep.le
  have pay := cap p y iy (v i) single.1 _ (half_pos rp) ((half_lt_self rp).le.trans fit) gap
  exact (pair p (fun _ => false) u x ix _ (real_cont _ _ _ _ _ _)).trans
    ((mul_le_mul_of_nonneg_left pay small.le).trans_eq (div_mul_cancel₀ _ cp.ne'))

end
end NativePisotInterface.Singular.Past.Wilson

#print axioms NativePisotInterface.Singular.Past.Wilson.faceError_integral
#print axioms NativePisotInterface.Singular.Past.Wilson.reflected_pair
#print axioms NativePisotInterface.Singular.Past.Wilson.thermal_pair
#print axioms NativePisotInterface.Singular.Past.Wilson.centered_split
#print axioms NativePisotInterface.Singular.Past.Wilson.arc_vanish
