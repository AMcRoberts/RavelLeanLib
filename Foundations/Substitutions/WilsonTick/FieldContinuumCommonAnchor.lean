import Foundations.Substitutions.WilsonTick.FieldContinuumClassAnchors

/-! A common replacement draw for two conditional Wilson histories.
The comparison is made on the source's actual thermal anchor, including
when its staple is weak. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open Orient Bridge
open Sphere (σ)
open Foundations.Spectral.MatchedExchange (normalized normalized_match_lower)
open scoped Quaternion

noncomputable section

/-- Density retained on the source anchor at the given squared
change of the staple vector. -/
def commonAnchorFraction (R : ℝ) : ℝ :=
  Real.exp (-2*(1+R)) / (1 + Radial.K)

private theorem commonAnchorFraction_pos (R : ℝ) : 0 < commonAnchorFraction R := by
  unfold commonAnchorFraction Radial.K
  positivity

private theorem commonAnchorFraction_le_exp (R : ℝ) :
    commonAnchorFraction R ≤ Real.exp (-2*(1+R)) := by
  unfold commonAnchorFraction
  have h : 0 ≤ Radial.K := by unfold Radial.K; positivity
  exact div_le_self (Real.exp_pos _).le (by linarith only [h])

private theorem sphere_score_integrable {f : S3 → ℝ} (cf : Continuous f) :
    Integrable (fun x => Real.exp (f x)) σ :=
  (Real.continuous_exp.comp cf).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem sphere_score_pos {f : S3 → ℝ} (cf : Continuous f) :
    0 < ∫ x, Real.exp (f x) ∂σ := by
  apply (integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le)
    (sphere_score_integrable cf)).mpr
  rw [show Function.support (fun x => Real.exp (f x)) = Set.univ from
    Set.eq_univ_of_forall fun _ => (Real.exp_pos _).ne']
  exact (ENNReal.toReal_pos_iff.mp σ_univ_pos).1

private theorem sphere_normalized_add_const (f : S3 → ℝ) (a : ℝ) (x : S3) :
    normalized σ (fun q => a+f q) x = normalized σ f x := by
  unfold normalized
  simp_rw [Real.exp_add, integral_const_mul]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

/-- The source cap carries a common density at thermal scale. On this
cap, centering the likelihood removes its large scalar term exactly. -/
theorem common_anchor_sphere_bound (c : ℍ[ℝ]) (hc : ‖c‖ = 1)
    {κ R r : ℝ} (_hk : 0 ≤ κ) (hR : 0 ≤ R) (hr : r ≤ 1) (d : ℍ[ℝ])
    (close : ‖d‖^2 ≤ R * max 1 κ) (v : S3)
    (cap : max 1 κ * (1-inner ℝ (v : ℍ[ℝ]) c) ≤ r) :
    let f := fun w : S3 => κ * inner ℝ (w : ℍ[ℝ]) c
    let g := fun w : S3 => f w + inner ℝ (w : ℍ[ℝ]) d
    commonAnchorFraction R * normalized σ f v ≤ min (normalized σ f v) (normalized σ g v) := by
  intro f g
  have fc : Continuous f := (continuous_subtype_val.inner continuous_const).const_mul _
  have gc : Continuous g := fc.add (continuous_subtype_val.inner continuous_const)
  have zp := sphere_score_pos fc
  have m : commonAnchorFraction R ≤ 1 :=
    (commonAnchorFraction_le_exp R).trans (Real.exp_le_one_iff.mpr (by linarith only [hR]))
  apply le_min (mul_le_of_le_one_left (div_nonneg (Real.exp_pos _).le zp.le) m)
  by_cases hs : 1 ≤ κ
  · let g₀ := fun w : S3 => f w + inner ℝ ((w : ℍ[ℝ])-c) d
    let Z := ∫ w, Real.exp (f w) ∂σ
    let Z₀ := ∫ w, Real.exp (g₀ w) ∂σ
    have gp : 0 < Z₀ := sphere_score_pos
      (fc.add ((continuous_subtype_val.sub continuous_const).inner continuous_const))
    have ge : g = fun w => inner ℝ c d + g₀ w := by
      funext w
      simp only [g,g₀,inner_sub_left]
      ring
    rw [ge, sphere_normalized_add_const]
    have kpos : 0 < κ := by linarith
    have Rclose : ‖d‖^2/κ ≤ R :=
      (div_le_iff₀ kpos).mpr (by simpa only [max_eq_right hs] using close)
    have bound₀ : Z₀ ≤ (Radial.K * Real.exp R) * Z := by
      have h := centered_staple_moment c hc hs d
      have e : Z₀ = ∫ w : S3, Real.exp (inner ℝ ((w : ℍ[ℝ]) - c) d) *
          Real.exp (κ * inner ℝ (w : ℍ[ℝ]) c) ∂σ := by
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        change Real.exp (f w + _) = _
        rw [Real.exp_add, mul_comm]
      rw [e]
      refine h.trans ?_
      have K0 : 0 ≤ Radial.K := by unfold Radial.K; positivity
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr Rclose) K0) zp.le
    have dec : -(1+R) ≤ inner ℝ ((v : ℍ[ℝ])-c) d := by
      have h := abs_real_inner_le_norm ((v : ℍ[ℝ])-c) d
      have hv := Radial.dist_center (v : ℍ[ℝ]) c (unit_of v) hc
      let a := ‖(v : ℍ[ℝ])-c‖
      let b := ‖d‖
      have y : a*b ≤ (κ*a^2)/4 + b^2/κ := by
        calc
          _ ≤ ((κ*a/2)^2 + b^2)/κ := (le_div_iff₀ kpos).mpr
            (by nlinarith only [sq_nonneg (κ*a/2-b)])
          _ = _ := by field_simp; ring
      have cap₁ : κ*(1-inner ℝ (v : ℍ[ℝ]) c) ≤ 1 :=
        (by simpa only [max_eq_right hs] using cap.trans hr)
      have z : a*b ≤ 1+R := by
        change a^2 = 2*(1-inner ℝ (v : ℍ[ℝ]) c) at hv
        have H := congrArg (fun w : ℝ => κ*w) hv
        linarith only [y,Rclose,H,cap₁]
      exact (by linarith only [(abs_le.mp (h.trans z)).1])
    have amp : commonAnchorFraction R * (Radial.K * Real.exp R) ≤ Real.exp (-(1+R)) := by
      have K0 : 0 ≤ Radial.K := by unfold Radial.K; positivity
      have k1 : Radial.K / (1+Radial.K) ≤ 1 :=
        (div_le_one (by linarith only [K0])).mpr (by linarith)
      unfold commonAnchorFraction
      calc
        _ = (Radial.K / (1+Radial.K)) * Real.exp (-2*(1+R)+R) := by
          rw [Real.exp_add]
          ring
        _ ≤ Real.exp (-2*(1+R)+R) := mul_le_of_le_one_left (Real.exp_pos _).le k1
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    change commonAnchorFraction R * (Real.exp (f v)/Z) ≤ Real.exp (g₀ v)/Z₀
    apply (le_div_iff₀ gp).mpr
    calc
      _ ≤ commonAnchorFraction R * (Real.exp (f v)/Z) *
          ((Radial.K * Real.exp R) * Z) :=
        mul_le_mul_of_nonneg_left bound₀
          (mul_nonneg (commonAnchorFraction_pos R).le (div_nonneg (Real.exp_pos _).le zp.le))
      _ = (commonAnchorFraction R * (Radial.K * Real.exp R)) * Real.exp (f v) := by
        field_simp [show Z ≠ 0 from zp.ne']
      _ ≤ Real.exp (-(1+R)) * Real.exp (f v) :=
        mul_le_mul_of_nonneg_right amp (Real.exp_pos _).le
      _ ≤ Real.exp (g₀ v) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by unfold g₀; linarith only [dec])
  · have weak : ‖d‖^2 ≤ R := by simpa only [max_eq_left (le_of_not_ge hs),mul_one] using close
    have weak' : ‖d‖ ≤ 1+R := by nlinarith only [weak,sq_nonneg (‖d‖-1),hR]
    have w (x : S3) : |f x-g x| ≤ 1+R := by
      change |f x - (f x + inner ℝ (x : ℍ[ℝ]) d)| ≤ _
      rw [show f x - (f x + inner ℝ (x : ℍ[ℝ]) d) = -inner ℝ (x : ℍ[ℝ]) d by ring,abs_neg]
      have h := abs_real_inner_le_norm (x : ℍ[ℝ]) d
      rw [unit_of x,one_mul] at h
      exact h.trans weak'
    exact (mul_le_mul_of_nonneg_right (commonAnchorFraction_le_exp R)
      (div_nonneg (Real.exp_pos _).le zp.le)).trans
      ((normalized_match_lower σ f g (1+R) (sphere_score_integrable fc)
        (sphere_score_integrable gc) zp (sphere_score_pos gc) w v).trans (min_le_right _ _))

variable {a : Axis} {n : Side}

theorem common_anchor_frontier_bound {β r R : ℝ} (hβ : 0 ≤ β) (hR : 0 ≤ R) (hr : r ≤ 1)
    (U V : Config SUtwo n) (l : Edge (Site n))
    (close : β^2 * ‖sq V l - sq U l‖^2 ≤ R * max 1 (β * ‖sq U l‖))
    (u : S3) (hu : Φ u ∈ wilsonLinkAnchor β r U l) :
    commonAnchorFraction R * normalized σ (frontierScore β U l) u ≤
      min (normalized σ (frontierScore β U l) u) (normalized σ (frontierScore β V l) u) := by
  let κ := β*‖sq U l‖
  let c := (cS3 l U : ℍ[ℝ])
  let d := β • star (sq V l - sq U l)
  have hc : ‖c‖ = 1 := unit_of (cS3 l U)
  have hd : ‖d‖^2 ≤ R * max 1 κ := by
    unfold d
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hβ,norm_star,mul_pow]
    exact close
  have he (w : S3) : frontierScore β U l w = κ * inner ℝ (w : ℍ[ℝ]) c :=
    frontier_score_center β U l w
  have hf (w : S3) : κ * inner ℝ (w : ℍ[ℝ]) c + inner ℝ (w : ℍ[ℝ]) d =
      frontierScore β V l w := by
    rw [← he w]
    unfold d frontierScore
    rw [star_sub, inner_smul_right,inner_sub_right]
    ring
  have hcap : max 1 κ * (1-inner ℝ (u : ℍ[ℝ]) c) ≤ r := by
    simpa only [wilsonLinkAnchor, Set.mem_ofPred_eq, lift_Φ] using hu
  have h := common_anchor_sphere_bound c hc (mul_nonneg hβ (norm_nonneg (sq U l)))
    hR hr d hd u hcap
  dsimp only at h
  rw [← funext he, funext hf] at h
  exact h

private theorem wilson_anchor_measurable (β r : ℝ) (W : Config SUtwo n) (l : Edge (Site n)) :
    MeasurableSet (wilsonLinkAnchor β r W l) := by
  have c : Continuous (fun u : SUtwo.El =>
      max 1 (β * ‖sq W l‖) * (1-inner ℝ (lift u : ℍ[ℝ]) (cS3 l W : ℍ[ℝ]))) := by
    have h : Continuous (fun u : SUtwo.El => inner ℝ (lift u : ℍ[ℝ]) (cS3 l W : ℍ[ℝ])) :=
      (continuous_subtype_val.comp lift_cont).inner continuous_const
    exact (continuous_const.sub h).const_mul _
  exact measurableSet_le c.measurable measurable_const

/-- Two histories can spend exactly the same replacement draw. It
keeps a fixed fraction of the first history's Gibbs density on its
anchor and is a submeasure of both native link laws. -/
theorem common_anchor_link_from_circles (hn : 2 ≤ n.val)
    (F G : Circle SUtwo a n) (t : Per n) (ht : (1 : Per n) ≠ 0)
    {β r R : ℝ} (hβ : 0 ≤ β) (hR : 0 ≤ R) (hr : 0 < r) (hr₁ : r ≤ 1)
    (c : Flat a × (Flat a → Fin 3)) (e : Tile a n) (he : bridgeCellClass e = c)
    (close : let l : Edge (Site n) := (plane a (t+1) e.1,e.2.val)
      β^2 * ‖sq (chain a G) l - sq (chain a F) l‖^2 ≤
        R * max 1 (β * ‖sq (chain a F) l‖)) :
    let law := fun H : Circle SUtwo a n =>
      bridgeClassCoordinateLaw β (endSignal (H t).1 (H (t+1+1)).1 (H t).2 (H (t+1)).2)
        c (H (t+1)).1 e
    let l : Edge (Site n) := (plane a (t+1) e.1,e.2.val)
    let C := wilsonLinkAnchor β r (chain a F) l
    let ξ := ENNReal.ofReal (commonAnchorFraction R) • (law F).restrict C
    ξ ≤ law F ∧ ξ ≤ law G ∧
      commonAnchorFraction R * (Real.exp (-2) * (r^2 * Real.exp (-1) / 128)) ≤
        (ξ Set.univ).toReal := by
  classical
  intro law l C ξ
  let p := fun H : Circle SUtwo a n => bridgeClassLinkDensity β
    (endSignal (H t).1 (H (t+1+1)).1 (H t).2 (H (t+1)).2) c (H (t+1)).1 e
  let γ := commonAnchorFraction R
  have γp : 0 < γ := commonAnchorFraction_pos R
  have hb (u : SUtwo.El) (hu : u ∈ C) :
      γ * p F u ≤ min (p F u) (p G u) := by
    let v := lift u
    have hv : Φ v = u := Φ_lift u
    have b := common_anchor_frontier_bound hβ hR hr₁ (chain a F) (chain a G) l
      close v (hv.symm ▸ hu)
    let H := (σ Set.univ).toReal
    have hx := bridge_class_link_sphere hn F t β c e he v
    have hy := bridge_class_link_sphere hn G t β c e he v
    change p F (Φ v) = H * normalized σ (frontierScore β (chain a F) l) v at hx
    change p G (Φ v) = H * normalized σ (frontierScore β (chain a G) l) v at hy
    rw [hv] at hx hy
    rw [hx,hy, ← mul_min_of_nonneg _ _ σ_univ_pos.le, mul_left_comm]
    exact mul_le_mul_of_nonneg_left b σ_univ_pos.le
  have cC := wilson_anchor_measurable β r (chain a F) l
  have dom (H : Circle SUtwo a n) (bound : ∀ u ∈ C, γ * p F u ≤ p H u) :
      ξ ≤ law H := by
    apply Measure.le_iff.mpr
    intro A hA
    change ENNReal.ofReal γ * ((law F).restrict C) A ≤ (law H) A
    rw [Measure.restrict_apply hA]
    change ENNReal.ofReal γ * (SUtwo.probHaar.withDensity
      (fun u => ENNReal.ofReal (p F u))) (A ∩ C) ≤ (SUtwo.probHaar.withDensity
        (fun u => ENNReal.ofReal (p H u))) A
    rw [withDensity_apply _ (hA.inter cC), withDensity_apply _ hA,
      ← lintegral_indicator (hA.inter cC), ← lintegral_indicator hA]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro u
    change ENNReal.ofReal γ * (A ∩ C).indicator (fun v => ENNReal.ofReal (p F v)) u ≤
      A.indicator (fun v => ENNReal.ofReal (p H v)) u
    by_cases hu : u ∈ A ∩ C
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu.1, ← ENNReal.ofReal_mul γp.le]
      exact ENNReal.ofReal_le_ofReal (bound u hu.2)
    · rw [Set.indicator_of_notMem hu, mul_zero]
      exact bot_le
  refine ⟨dom F (fun u hu => (hb u hu).trans (min_le_left _ _)),
    dom G (fun u hu => (hb u hu).trans (min_le_right _ _)),?_⟩
  change _ ≤ (ENNReal.ofReal γ * ((law F).restrict C) Set.univ).toReal
  rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal γp.le]
  exact mul_le_mul_of_nonneg_left (wilson_class_anchor_mass hn F t ht hβ hr hr₁ c e he) γp.le


private def linkAt (t : Per n) (e : Tile a n) : Edge (Site n) :=
  (plane a (t+1) e.1,e.2.val)

private def signalAt (F : Circle SUtwo a n) (t : Per n) : Tile a n → ℍ[ℝ] :=
  endSignal (F t).1 (F (t+1+1)).1 (F t).2 (F (t+1)).2

open Classical in
/-- At the given Wilson cut, select exactly the links where the
two histories permit the thermal likelihood comparison. -/
def wilsonCommonAnchorLinks (β R : ℝ) (F G : Circle SUtwo a n) (t : Per n)
    (c : Flat a × (Flat a → Fin 3)) : Finset (Tile a n) :=
  Finset.univ.filter fun e =>
    bridgeCellClass e = c ∧
      β^2 * ‖sq (chain a G) (linkAt t e) - sq (chain a F) (linkAt t e)‖^2 ≤
        R * max 1 (β * ‖sq (chain a F) (linkAt t e)‖)

open Classical in
/-- The shared replacement at an eligible link, with zero mass
assigned where the comparison does not certify a replacement. -/
def wilsonCommonAnchorLaw (β r R : ℝ) (F G : Circle SUtwo a n) (t : Per n)
    (c : Flat a × (Flat a → Fin 3)) (e : Tile a n) : Measure SUtwo.El :=
  if e ∈ wilsonCommonAnchorLinks β R F G t c then
    ENNReal.ofReal (commonAnchorFraction R) •
      (bridgeClassCoordinateLaw β (signalAt F t) c (F (t+1)).1 e).restrict
        (wilsonLinkAnchor β r (chain a F) (linkAt t e))
  else 0

/-- Each eligible source-link pays its contribution at the same
conditional cut as the exact spatial pass. The residual carries the
variance of the unselected links under the original bridge. -/
theorem wilson_common_anchors_pay_selected (hn : 2 ≤ n.val)
    (F G : Circle SUtwo a n) (t : Per n) (ht : (1 : Per n) ≠ 0)
    {β r R : ℝ} (hβ : 0 ≤ β) (hR : 0 ≤ R) (hr : 0 < r) (hr₁ : r ≤ 1)
    (c : Flat a × (Flat a → Fin 3)) (f : Leaf SUtwo a n → ℝ) (cf : Continuous f) :
    let Y := (F (t+1)).1
    let s := signalAt F t
    let S := wilsonCommonAnchorLinks β R F G t c
    let η := wilsonCommonAnchorLaw β r R F G t c
    let b := commonAnchorFraction R * (Real.exp (-2) * (r^2 * Real.exp (-1) / 128))
    (∀ e, η e ≤ bridgeClassCoordinateLaw β s c Y e ∧
      η e ≤ bridgeClassCoordinateLaw β (signalAt G t) c (G (t+1)).1 e) ∧
    (b/2) * (bridgeClassSweepLoss β s c Y f - bridgeClassResidualLoss β s c Y f S) ≤
      bridgeClassReplacementSweep β s c Y f S η := by
  classical
  intro Y s S η b
  have sub (e : Tile a n) (he : e ∈ S) : bridgeCellClass e = c := by
    exact (Finset.mem_filter.mp he).2.1
  have eligible (e : Tile a n) (he : e ∈ S) :=
    common_anchor_link_from_circles hn F G t ht hβ hR hr hr₁ c e (sub e he)
      (Finset.mem_filter.mp he).2.2
  have hl (e : Tile a n) (he : e ∈ S) : η e =
      ENNReal.ofReal (commonAnchorFraction R) • (bridgeClassCoordinateLaw β s c Y e).restrict
        (wilsonLinkAnchor β r (chain a F) (linkAt t e)) := by
    unfold η wilsonCommonAnchorLaw
    exact if_pos he
  have dom (e : Tile a n) : η e ≤ bridgeClassCoordinateLaw β s c Y e ∧
      η e ≤ bridgeClassCoordinateLaw β (signalAt G t) c (G (t+1)).1 e := by
    by_cases he : e ∈ S
    · rw [hl e he]
      exact ⟨(eligible e he).1,(eligible e he).2.1⟩
    · have hz : η e = 0 := by unfold η wilsonCommonAnchorLaw; exact if_neg he
      rw [hz]
      exact ⟨bot_le,bot_le⟩
  have : ∀ e, IsFiniteMeasure (η e) := fun e =>
    ⟨((dom e).1 Set.univ).trans_lt (measure_lt_top _ _)⟩
  refine ⟨dom,bridge_class_replacements_pay_selected β s c Y f cf S sub η ?_⟩
  intro e he
  rw [hl e he]
  exact (eligible e he).2.2

/-- Distinct descendants of a common parent anchor obey the
normalized staple bound at the next low-energy frontier. -/
theorem common_anchor_cost_from_parent {β r θ : ℝ} (hn : 2 ≤ n.val)
    (hβ : 0 < β) (hθ : 0 < θ) (hr : 0 ≤ r)
    (W : Config SUtwo n) (e f : Edge (Site n)) (u v : SUtwo.El)
    (source : θ ≤ ‖sq W f‖)
    (margin : 2*θ ≤ ((through e).card : ℝ) -
      (∑ p ∈ through e, SUtwo.price (faceValue W p)) -
      (∑ p ∈ through f, SUtwo.price (faceValue W p)))
    (scale : 72^2 * (2*r) ≤ β*θ^3)
    (hu : u ∈ wilsonLinkAnchor β r W f) (hv : v ∈ wilsonLinkAnchor β r W f) :
    let U := Function.update W f u
    let V := Function.update W f v
    β^2 * ‖sq V e - sq U e‖^2 ≤ (72^2 * (8*r) / θ^2) * max 1 (β * ‖sq U e‖) := by
  intro U V
  let c := cS3 f W
  let Z := Function.update W f (Φ c)
  have center : ‖sq W f‖ • (c : ℍ[ℝ]) = star (sq W f) := by
    have z : sq W f ≠ 0 := (norm_pos_iff.mp (hθ.trans_le source))
    simp only [c,cS3,dif_neg z,cq,smul_smul,
      mul_inv_cancel₀ (norm_pos_iff.mpr z).ne',one_smul]
  have strongZ : 2*θ ≤ ‖sq Z e‖ := margin.trans
    (centered_frontier_from_energy hn W e f c center)
  have rad (w : SUtwo.El) (hw : w ∈ wilsonLinkAnchor β r W f) :
      ‖(lift w : ℍ[ℝ]) - (c : ℍ[ℝ])‖^2 ≤ 2*r/(β*θ) := by
    let y := 1-inner ℝ (lift w : ℍ[ℝ]) (c : ℍ[ℝ])
    have hy : 0 ≤ y := by
      have h := Radial.dist_center (lift w : ℍ[ℝ]) (c : ℍ[ℝ]) (lift_norm w) (unit_of c)
      change _ = 2*y at h
      linarith only [h,sq_nonneg ‖(lift w : ℍ[ℝ])-(c : ℍ[ℝ])‖]
    have hab : β*θ*y ≤ r := by
      change max 1 (β*‖sq W f‖)*y ≤ r at hw
      exact (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left source hβ.le).trans (le_max_right _ _)) hy).trans hw
    rw [Radial.dist_center _ _ (lift_norm w) (unit_of c)]
    change 2*y ≤ _
    exact (le_div_iff₀ (mul_pos hβ hθ)).mpr (by linarith only [hab])
  have move (X Y : Config SUtwo n) (agree : ∀ l, l ≠ f → X l = Y l) :
      ‖sq Y e - sq X e‖^2 ≤ 72^2 * ‖(lift (Y f) : ℍ[ℝ]) - (lift (X f) : ℍ[ℝ])‖^2 := by
    simpa only [mul_pow] using
      pow_le_pow_left₀ (norm_nonneg _) (staple_after_one_edit X Y e f agree) 2
  have zu := move Z U (fun l hl => by simp [Z,U,Function.update_of_ne hl])
  simp only [Z,U,Function.update_self,lift_Φ] at zu
  have small : ‖sq U e - sq Z e‖^2 ≤ θ^2 := by
    refine zu.trans ((mul_le_mul_of_nonneg_left (rad u hu) (by norm_num)).trans ?_)
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (mul_pos hβ hθ)).mpr
    linarith only [scale]
  have strongU : θ ≤ ‖sq U e‖ := by
    have hd := (sq_le_sq₀ (norm_nonneg _) hθ.le).mp small
    have h := norm_sub_norm_le (sq Z e) (sq U e)
    rw [norm_sub_rev] at h
    linarith only [strongZ,h,hd]
  have dist : ‖(lift v : ℍ[ℝ]) - (lift u : ℍ[ℝ])‖^2 ≤ 8*r/(β*θ) := by
    let A := ‖(lift v : ℍ[ℝ]) - (c : ℍ[ℝ])‖
    let B := ‖(lift u : ℍ[ℝ]) - (c : ℍ[ℝ])‖
    have h : ‖(lift v : ℍ[ℝ]) - (lift u : ℍ[ℝ])‖ ≤ A+B := by
      change ‖(lift v : ℍ[ℝ]) - (lift u : ℍ[ℝ])‖ ≤
        ‖(lift v : ℍ[ℝ]) - (c : ℍ[ℝ])‖ + ‖(lift u : ℍ[ℝ]) - (c : ℍ[ℝ])‖
      rw [norm_sub_rev (lift u : ℍ[ℝ]) (c : ℍ[ℝ])]
      simpa only [dist_eq_norm] using dist_triangle (lift v : ℍ[ℝ]) (c : ℍ[ℝ]) (lift u : ℍ[ℝ])
    have sq := pow_le_pow_left₀ (norm_nonneg _) h 2
    change _ ≤ (A+B)^2 at sq
    have av : A^2 ≤ 2*r/(β*θ) := rad v hv
    have bu : B^2 ≤ 2*r/(β*θ) := rad u hu
    calc
      _ ≤ (A+B)^2 := sq
      _ ≤ 2 * (A^2 + B^2) := by nlinarith only [sq_nonneg (A-B)]
      _ ≤ 2 * (2*r/(β*θ) + 2*r/(β*θ)) := by linarith only [av,bu]
      _ = _ := by ring
  have uv := move U V (fun l hl => by simp [U,V,Function.update_of_ne hl])
  simp only [U,V,Function.update_self] at uv
  have coeff : 0 ≤ 72^2*(8*r)/θ^2 := by positivity
  calc
    _ ≤ β^2 * (72^2 * (8*r/(β*θ))) :=
      mul_le_mul_of_nonneg_left (uv.trans (mul_le_mul_of_nonneg_left dist (by norm_num))) (sq_nonneg _)
    _ = (72^2*(8*r)/θ^2)*(β*θ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left strongU hβ.le).trans (le_max_right _ _)) coeff


/-- For two descendants differing by one parent draw, the next
selected set contains all class links whose two original plaquette
stars pay the local energy margin. -/
theorem common_anchor_selection_after_parent (hn : 2 ≤ n.val)
    {β r θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hr : 0 ≤ r)
    (H : Circle SUtwo a n) (mark t : Per n) (c : Flat a × (Flat a → Fin 3))
    (f : Tile a n) (u v : SUtwo.El)
    (source : θ ≤ ‖sq (chain a H) (plane a mark f.1,f.2.val)‖)
    (scale : 72^2 * (2*r) ≤ β*θ^3)
    (hu : u ∈ wilsonLinkAnchor β r (chain a H) (plane a mark f.1,f.2.val))
    (hv : v ∈ wilsonLinkAnchor β r (chain a H) (plane a mark f.1,f.2.val)) :
    let F := replaceLeaf H mark (Function.update (H mark).1 f u)
    let G := replaceLeaf H mark (Function.update (H mark).1 f v)
    let W := chain a H
    let parent : Edge (Site n) := (plane a mark f.1,f.2.val)
    ∀ e : Tile a n, bridgeCellClass e = c →
      2*θ ≤ ((through (linkAt t e)).card : ℝ) -
        (∑ p ∈ through (linkAt t e), SUtwo.price (faceValue W p)) -
        (∑ p ∈ through parent, SUtwo.price (faceValue W p)) →
      e ∈ wilsonCommonAnchorLinks β (72^2*(8*r)/θ^2) F G t c := by
  classical
  intro F G W parent e he margin
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,he,?_⟩
  have hF : chain a F = Function.update W parent u := chain_replace_one H mark f u
  have hG : chain a G = Function.update W parent v := chain_replace_one H mark f v
  rw [hF,hG]
  exact common_anchor_cost_from_parent hn hβ hθ hr W (linkAt t e) parent u v
    source margin scale hu hv


end
end Foundations.Substitutions.WilsonTick
