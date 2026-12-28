import research.CausalCylinderMixedLimit
import Foundations.Substitutions.WilsonTick.RavelWilsonConvergence

namespace NativePisotInterface.Singular.Past.Wilson
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative Bands Bands.Wordwise
open Recut (half cost)
open scoped ComplexConjugate
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {N p k : ℕ}
local notation "L" => ravelLattice g slope N p

/-- Keep the individual orientations of the spectators when moving the
distinguished clover to a reflection plane chosen from the configuration. -/
theorem moved_split (hs : 0 < slope) (hz : 0 < traceNormalization g slope N)
    {i : Fin (k+1)} {v : Letters (k+1)} (single : SingleScale v i)
    (anchor : v i = none) (σ : Equiv.Perm Axis) (z : Sites g slope N p (k+1))
    (w y : Site L) (hy : permuteSite σ (z i) + w = reflSite y)
    (iy : Interior (half N p) y)
    (others : ∀ j ≠ i, Interior (half N p) (permuteSite σ (z j) + w)) :
    ∃ s : Fin k → Bool, ∃ u : Fin k → Directions, ∃ x : Sites g slope N p k,
      (∀ j, Interior (half N p) (x j)) ∧
      entry g slope v N p z =
        ∫ U : Configuration g L,
          faceError g slope N p s u x (posPart U) *
          (realRead g slope N p none y (mirPart U) : ℂ) ∂CloverNative.law g slope N p := by
  let μ := CloverNative.law g slope N p
  have : IsProbabilityMeasure μ := law_prob g slope N p
  let x := fun j => permuteSite σ (z (i.succAbove j)) + w
  let f := fun j (U : Configuration g L) => (family g slope).insertion N p (basis (v j)) (z j)
    (permuteConf σ (shiftConf w U))
  have c (j) : Continuous (f j) :=
    ((regular g hs).continuous N p _ _).comp
      ((permuteConf_continuous σ).comp (shiftConf_continuous w))
  have moved (j : Fin k) : ∃ b : Bool, ∃ d : Directions, ∀ U,
      f (i.succAbove j) U = Wordwise.orient b (faceRead g slope N p d (x j) (posPart U)) := by
    obtain ⟨u,eq⟩ := single.2 _ (Fin.succAbove_ne i j)
    obtain ⟨b,d,h⟩ := oriented_shift σ u (z (i.succAbove j)) w
    refine ⟨b,d,fun U => ?_⟩
    unfold f
    rw [eq,h]
    exact congrArg (Wordwise.orient b)
      (positive_face (ravel_lattice_even (g := g) slope N p) d
        (others _ (Fin.succAbove_ne i j)) U)
  choose s u read using moved
  refine ⟨s,u,x,fun j => others _ (Fin.succAbove_ne i j),?_⟩
  have atY (U) : f i U = (realRead g slope N p none y (mirPart U) : ℂ) := by
    unfold f
    rw [anchor,rotated_anchor hz,hy]
    exact real_mir hz (Or.inl rfl) iy U
  have zero : (∫ U, f i U ∂μ) = 0 := by
    have h := centered_one g slope N p none (fun _ => reflSite y) (Or.inl rfl)
    unfold Wordwise.entry WilsonFamily.finiteMoment at h
    simp only [Fin.prod_univ_one] at h
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun U => ?_)) h
    unfold f
    rw [anchor,rotated_anchor hz,hy]
    rfl
  let b := ((g.n+1:ℕ):ℂ)^k
  have prod : Continuous fun U => ∏ j, f j U := continuous_finsetProd _ fun j _ => c j
  have eq : entry g slope v N p z = ∫ U, ((∏ j, f j U) - b * f i U) ∂μ := by
    rw [integral_sub (prod.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (((c i).const_mul b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      integral_const_mul,zero,mul_zero,sub_zero]
    exact moved_entry hs v z σ w
  rw [eq]
  apply integral_congr_ae
  filter_upwards with U
  rw [Fin.prod_univ_succAbove _ i,mul_comm (f i U),← sub_mul,atY,faceError]
  simp_rw [read]
  rfl

theorem mobile_vanish (hg : g.IsSimple) (hs : 0 < slope)
    {v : Letters (k+1)} {i : Fin (k+1)} (single : SingleScale (promote ∘ v) i)
    {r ε : ℝ} (rp : 0 < r) (fit : r ≤ traceRadius) (ep : 0 < ε) :
    ∀ᶠ N in atTop, ∀ p, ∀ z : Sites g slope N p (k+1),
      AnyCut (promote ∘ v) i p r (locate (family g slope) N p z) →
      ‖entry g slope v N p z‖ ≤ ε := by
  obtain ⟨B,bp,cap⟩ := plane_cap hg hs
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  have far : Tendsto (fun N : ℕ => (N:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have cp := div_pos bp (pow_pos (half_pos rp) 8)
  have small := div_pos (pow_pos ep 2) cp
  filter_upwards [cap,env,(far.atTop_mul_const rp).eventually_ge_atTop 4,
    compression hg hs v,arc_vanish hg hs k rp fit ep,thermal_pair hs g k small]
    with N plane ready wide bound fixed pair p z hit
  refine (bound p z).trans ?_
  obtain ⟨a,available,arc⟩ := hit
  rcases available with eq|anchor
  · rw [eq,along_self] at arc
    exact fixed p i _ single z arc
  rw [along_locate] at arc
  let σ := Equiv.swap timeAxis a
  obtain ⟨w,y,hy,iy,gap,others⟩ := arc_place (z := fun l => permuteSite σ (z l)) rp wide arc
  obtain ⟨s,u,x,ix,eq⟩ := moved_split hs ready.2.2.1 single anchor σ z w y hy iy others
  rw [eq]
  have pay := plane p y iy none (Or.inl rfl) _ (half_pos rp) ((half_lt_self rp).le.trans fit) gap
  apply le_of_sq_le_sq _ ep.le
  exact (pair p s u x ix _ (real_cont _ _ _ _ none _)).trans
    ((mul_le_mul_of_nonneg_left pay small.le).trans_eq (div_mul_cancel₀ _ cp.ne'))


open CloverNative.Assembly
open CloverSplit (nested_mesh nested_volume)
variable {m o : ℕ → ℕ}

/-- In the volume limit a common reflection cut may be selected anew
at each site. The statement controls the absolute sum before smearing. -/
theorem mobile_absolute (hg : g.IsSimple) (hs : 0 < slope)
    (hm : StrictMono m) (ho : StrictMono o) {v : Letters (k+1)} {i : Fin (k+1)}
    {t : WilsonFamily.SeparatedTest (k+1)} (single : SingleScale (promote ∘ v) i)
    (cut : EndSupport i t ∨ ArcCover g slope o i t ∨ CoveredBoxes g slope (promote ∘ v) i t) :
    Tendsto (fun a => ∑ x, ‖contribution g slope v t (m a.2) (o a.1) x‖)
      CloverSplit.nested (𝓝 0) := by
  have eventuallyCut : ∃ r : ℝ, 0 < r ∧ r ≤ traceRadius ∧
      ∀ᶠ l in atTop, ∀ y ∈ tsupport t, AnyCut (promote ∘ v) i (o l) r y := by
    rcases cut with edge|arc|⟨P,roomy,big,_⟩
    · obtain ⟨r,rp,fit,outer⟩ := end_outer edge ho
      refine ⟨r,rp,fit,outer.mono fun l h y hy => ⟨timeAxis,Or.inl rfl,?_⟩⟩
      rw [along_self]
      exact h y hy
    · obtain ⟨r,rp,fit,outer⟩ := arc.2
      refine ⟨r,rp,fit,outer.mono fun l h y hy => ⟨timeAxis,Or.inl rfl,?_⟩⟩
      rw [along_self]
      exact h y hy
    obtain ⟨r,rp,fit,cover⟩ := compact_cut big
    exact ⟨r,rp,fit,(ho.tendsto_atTop.eventually_ge_atTop P).mono fun l le y hy =>
      grow_cut rp fit roomy hy (cover y hy) le⟩
  obtain ⟨r,rp,fit,cover⟩ := eventuallyCut
  obtain ⟨B,bp,total⟩ := WordBudget.test_bound g slope hm ho t
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have dp := div_pos (half_pos ep) bp
  filter_upwards [total,nested_volume.eventually cover,
    (hm.tendsto_atTop.comp nested_mesh).eventually (mobile_vanish hg hs single rp fit dp)]
    with a bound ok cap
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  have small := mul_le_mul_of_nonneg_right bound dp.le
  rw [mul_div_cancel₀ _ bp.ne',Finset.sum_mul] at small
  refine lt_of_le_of_lt ((Finset.sum_le_sum ?_).trans small) (half_lt_self ep)
  intro x _
  rw [contribution,norm_mul]
  by_cases nz : Recut.testWeights g slope t (m a.2) (o a.1) x = 0
  · rw [nz,norm_zero,zero_mul,zero_mul]
  have mem : t (locate (family g slope) (m a.2) (o a.1) x) ≠ 0 :=
    fun h => nz (mul_eq_zero_of_right _ h)
  exact mul_le_mul_of_nonneg_left (cap _ x (ok _ (subset_tsupport _ mem))) (norm_nonneg _)

theorem mobile_selected (hg : g.IsSimple) (hs : 0 < slope)
    {F : ℕ → ℝ → ℝ} {hm : StrictMono m} (S : Row g slope m o hm F)
    {v : Letters (k+1)} {i : Fin (k+1)} {t : WilsonFamily.SeparatedTest (k+1)}
    (single : SingleScale (promote ∘ v) i)
    (cut : ArcCover g slope o i t ∨ CoveredBoxes g slope (promote ∘ v) i t) :
    (∫ x, t x * S.answers (k+1) v x) = 0 := by
  have tight : Tight g slope m o v t := by
    rcases cut with c|c
    · exact tight_mono hm (compression hg hs v) (arc_tight hg hs hm single c)
    exact finite_tight hg hs hm S.order single c
  obtain ⟨_,boxes,row,mesh,outer⟩ := (S.recover _ v).2 t (tight_quiet tight)
  have lim := CloverSplit.nested_limit
    (X := fun l j => ‖full g slope (basis ∘ v) t (m j) (o l)‖)
    (Y := fun l => ‖row (o l)‖) (boxes.mono fun l fit => (mesh _ fit).norm) outer.norm
  have absLim := mobile_absolute hg hs hm S.order single (Or.inr cut)
  apply norm_eq_zero.mp
  apply tendsto_nhds_unique lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds absLim
    (fun _ => norm_nonneg _) fun a => ?_
  rw [full_sum]
  exact norm_sum_le _ _


variable {d : ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ} (S : Row g slope m o hm F)

theorem bare_smear (g : GaugeGroup) (slope : ℝ) (f : Fin d → Directions)
    (t : WilsonFamily.SeparatedTest d) (N p : ℕ) :
    full g slope (basis ∘ (plaq ∘ f)) t N p =
      (ravelWilsonFamily g slope).smear N p f t := by
  have eq (x : Sites g slope N p d) : entry g slope (plaq ∘ f) N p x =
      (ravelWilsonFamily g slope).finiteMoment N p f x := by
    unfold Wordwise.entry WilsonFamily.finiteMoment
    apply integral_congr_ae
    filter_upwards with U
    refine Finset.prod_congr rfl fun j _ => ?_
    exact face_value _ _ _
  unfold full WilsonFamily.smear
  apply congrArg (_ * ·)
  refine Finset.sum_congr rfl fun x _ => ?_
  exact congrArg (_ * ·) (eq x)

theorem bare_selected (hs : 0 < slope) (f : Fin d → Directions)
    (t : WilsonFamily.SeparatedTest d) :
    (∫ x, t x * S.answers d (plaq ∘ f) x) =
      ∫ x, t x * ((g.n+1:ℕ):ℂ)^d := by
  obtain ⟨_,_,w,mesh,outer⟩ :=
    (S.recover d (plaq ∘ f)).2 t (tight_quiet (plaq_only g slope hm f t))
  obtain ⟨fit,z,mesh',outer'⟩ := ravel_converges (g := g) hs o S.order d f t
  apply tendsto_nhds_unique_of_eventuallyEq outer outer'
  filter_upwards [fit] with h ok
  apply tendsto_nhds_unique (mesh _ ok)
  apply ((mesh' _ ok).comp hm.tendsto_atTop).congr
  exact fun j => (bare_smear g slope f t (m j) (o h)).symm

open scoped Classical in
def bareValue (g : GaugeGroup) (v : Letters d) : ℂ :=
  if ∃ f : Fin d → Directions, v = plaq ∘ f then ((g.n+1:ℕ):ℂ)^d else 0

open scoped Classical in
theorem mobile_value (hg : g.IsSimple) (hs : 0 < slope) (v : Fin d → Token)
    (t : WilsonFamily.SeparatedTest d) (admitWord : MobileAdmitted g slope o v t) :
    (∫ x, t x * Wordwise.extend S.answers v x) =
      (∑ a, Bands.weight v a * bareValue g a) * (∫ x, t x) := by
  have quiet (a : Letters d) (nz : Bands.weight v a ≠ 0) :
      Quiet g slope m o a t := by
    apply tight_quiet
    rcases admitWord a nz with ⟨f,rfl⟩ | ⟨i,single,arc|boxes⟩
    · exact plaq_only g slope hm f t
    · exact tight_mono hm (compression hg hs a) (arc_tight hg hs hm single arc)
    exact finite_tight hg hs hm S.order single boxes
  unfold Wordwise.extend
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun a _ => (Wordwise.weighted S.recover v t a (quiet a)).1),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [mul_left_comm (t _) (Bands.weight v a),integral_const_mul,mul_assoc]
  by_cases zero : Bands.weight v a = 0
  · simp [zero]
  apply congrArg (Bands.weight v a * ·)
  rw [bareValue]
  split
  · next h =>
    obtain ⟨f,rfl⟩ := h
    rw [bare_selected S hs f t,integral_mul_const,mul_comm]
  next h =>
    obtain ⟨i,single,cover⟩ := (admitWord a zero).resolve_left h
    cases d with
    | zero => exact Fin.elim0 i
    | succ k => rw [mobile_selected hg hs S single cover,zero_mul]


include S in
theorem mobile_exact (hg : g.IsSimple) (hs : 0 < slope) (v : Fin d → Token)
    (t : WilsonFamily.SeparatedTest d) (ok : MobileAdmitted g slope o v t) :
    ReadLimit g slope m o v (fun _ => ∑ a, Bands.weight v a * bareValue g a) t := by
  obtain ⟨_,fit,row,mesh,outer⟩ := S.mobile d v t ok
  refine ⟨(t.continuous.integrable_of_hasCompactSupport t.hasCompactSupport).mul_const _,
    fit,row,mesh,?_⟩
  rw [integral_mul_const,mul_comm,← mobile_value S hg hs v t ok]
  exact outer

theorem endpoint_limit (hg : g.IsSimple) (hs : 0 < slope)
    (hm : StrictMono m) (ho : StrictMono o) {v : Letters (k+1)} {i : Fin (k+1)}
    {t : WilsonFamily.SeparatedTest (k+1)} (single : SingleScale (promote ∘ v) i)
    (edge : EndSupport i t) :
    Tendsto (fun a => full g slope (basis ∘ v) t (m a.2) (o a.1))
      CloverSplit.nested (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (mobile_absolute hg hs hm ho single (Or.inl edge)) (fun _ => norm_nonneg _) fun a => ?_
  rw [full_sum]
  exact norm_sum_le _ _

end
end NativePisotInterface.Singular.Past.Wilson
#print axioms NativePisotInterface.Singular.Past.Wilson.moved_split
#print axioms NativePisotInterface.Singular.Past.Wilson.mobile_vanish
#print axioms NativePisotInterface.Singular.Past.Wilson.mobile_absolute
#print axioms NativePisotInterface.Singular.Past.Wilson.mobile_selected
#print axioms NativePisotInterface.Singular.Past.Wilson.bare_selected
#print axioms NativePisotInterface.Singular.Past.Wilson.mobile_value
#print axioms NativePisotInterface.Singular.Past.Wilson.mobile_exact
#print axioms NativePisotInterface.Singular.Past.Wilson.endpoint_limit
