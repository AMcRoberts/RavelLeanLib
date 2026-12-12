import ChallengeSpec

/-!
# OAI Lorentz-Boost Reduction for `YangMills.WightmanTheory`

Eliminates the Lorentz-boost hypothesis `hboost` from `oai_wightman_mass_gap_pos_of_wilson_decay`
using only OAI's Wightman axioms `W0` and `W2` (`ChallengeSpec` / `PublicTheory`).
-/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Topology

noncomputable section

private def spatialAxisEquiv : YangMills.Space ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.refl ℝ _

private lemma time_mk (x : YangMills.Space) (t : ℝ) :
    YangMills.time (WithLp.toLp 2 (Fin.snoc (fun i : Fin 3 => x i) t)) = t := by
  simp [YangMills.time, YangMills.timeAxis, Fin.snoc]

private lemma spatial_mk (x : YangMills.Space) (t : ℝ) :
    YangMills.spatial (WithLp.toLp 2 (Fin.snoc (fun i : Fin 3 => x i) t)) = x := by
  ext i
  simp [YangMills.spatial, Fin.snoc]

/-- Underlying function of `lorentzBoostMap r u`. -/
def lorentzBoostFun (r : ℝ) (u : YangMills.Space) (p : YangMills.Spacetime) : YangMills.Spacetime :=
  let x := YangMills.spatial p
  let t := YangMills.time p
  let ux := inner ℝ u x
  let x' := x + ((Real.cosh r - 1) * ux + Real.sinh r * t) • u
  let t' := Real.cosh r * t + Real.sinh r * ux
  WithLp.toLp 2 (Fin.snoc (fun i : Fin 3 => x' i) t')

/-- Explicit Lorentz boost of rapidity `r` along a unit spatial vector `u : YangMills.Space`. -/
def lorentzBoostMap (r : ℝ) (u : YangMills.Space) : YangMills.Spacetime →ₗ[ℝ] YangMills.Spacetime where
  toFun := lorentzBoostFun r u
  map_add' p q := by
    have hsp : YangMills.spatial (p + q) = YangMills.spatial p + YangMills.spatial q := by ext i; rfl
    have htm : YangMills.time (p + q) = YangMills.time p + YangMills.time q := rfl
    ext i
    induction i using Fin.lastCases with
    | last =>
      change YangMills.time (lorentzBoostFun r u (p + q)) =
        YangMills.time (lorentzBoostFun r u p) + YangMills.time (lorentzBoostFun r u q)
      simp only [lorentzBoostFun, time_mk, hsp, htm, inner_add_right]
      ring
    | cast j =>
      change (YangMills.spatial (lorentzBoostFun r u (p + q))) j =
        (YangMills.spatial (lorentzBoostFun r u p)) j + (YangMills.spatial (lorentzBoostFun r u q)) j
      simp only [lorentzBoostFun]
      rw [spatial_mk, spatial_mk, spatial_mk]
      simp only [hsp, htm, inner_add_right, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
  map_smul' c p := by
    have hsp : YangMills.spatial (c • p) = c • YangMills.spatial p := by ext i; rfl
    have htm : YangMills.time (c • p) = c * YangMills.time p := rfl
    ext i
    induction i using Fin.lastCases with
    | last =>
      change YangMills.time (lorentzBoostFun r u (c • p)) =
        c * YangMills.time (lorentzBoostFun r u p)
      simp only [lorentzBoostFun, time_mk, hsp, htm, inner_smul_right]
      ring
    | cast j =>
      change (YangMills.spatial (lorentzBoostFun r u (c • p))) j =
        c * (YangMills.spatial (lorentzBoostFun r u p)) j
      simp only [lorentzBoostFun]
      rw [spatial_mk, spatial_mk]
      simp only [hsp, htm, inner_smul_right, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring

lemma lorentzBoostMap_time (r : ℝ) (u : YangMills.Space) (p : YangMills.Spacetime) :
    YangMills.time (lorentzBoostMap r u p) =
      Real.cosh r * YangMills.time p + Real.sinh r * inner ℝ u (YangMills.spatial p) :=
  time_mk _ _

lemma lorentzBoostMap_spatial (r : ℝ) (u : YangMills.Space) (p : YangMills.Spacetime) :
    YangMills.spatial (lorentzBoostMap r u p) =
      YangMills.spatial p + ((Real.cosh r - 1) * inner ℝ u (YangMills.spatial p) +
        Real.sinh r * YangMills.time p) • u :=
  spatial_mk _ _

lemma lorentzBoostMap_comp (r s : ℝ) {u : YangMills.Space} (hu : ‖u‖ = 1) (p : YangMills.Spacetime) :
    lorentzBoostMap r u (lorentzBoostMap s u p) = lorentzBoostMap (r + s) u p := by
  have hu2 : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hux : inner ℝ u (YangMills.spatial (lorentzBoostMap s u p)) =
      Real.cosh s * inner ℝ u (YangMills.spatial p) + Real.sinh s * YangMills.time p := by
    rw [lorentzBoostMap_spatial, inner_add_right, inner_smul_right, hu2]
    ring
  ext i
  induction i using Fin.lastCases with
  | last =>
    change YangMills.time (lorentzBoostMap r u (lorentzBoostMap s u p)) =
      YangMills.time (lorentzBoostMap (r + s) u p)
    rw [lorentzBoostMap_time, lorentzBoostMap_time, hux, lorentzBoostMap_time,
      Real.cosh_add, Real.sinh_add]
    ring
  | cast j =>
    have h1 := congrFun (congrArg WithLp.ofLp (lorentzBoostMap_spatial r u (lorentzBoostMap s u p))) j
    have h2 := congrFun (congrArg WithLp.ofLp (lorentzBoostMap_spatial (r + s) u p)) j
    change (YangMills.spatial (lorentzBoostMap r u (lorentzBoostMap s u p))) j =
      (YangMills.spatial (lorentzBoostMap (r + s) u p)) j
    rw [h1, h2, hux, lorentzBoostMap_spatial, lorentzBoostMap_time]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.cosh_add, Real.sinh_add]
    ring

lemma lorentzBoostMap_zero (u : YangMills.Space) (p : YangMills.Spacetime) :
    lorentzBoostMap 0 u p = p := by
  ext i
  induction i using Fin.lastCases with
  | last =>
    change YangMills.time (lorentzBoostMap 0 u p) = YangMills.time p
    simp [lorentzBoostMap_time]
  | cast j =>
    have h := congrFun (congrArg WithLp.ofLp (lorentzBoostMap_spatial 0 u p)) j
    change (YangMills.spatial (lorentzBoostMap 0 u p)) j = (YangMills.spatial p) j
    rw [h]; simp

lemma lorentzBoostMap_minkowski (r : ℝ) {u : YangMills.Space} (hu : ‖u‖ = 1)
    (p : YangMills.Spacetime) :
    YangMills.minkowskiSquare (lorentzBoostMap r u p) = YangMills.minkowskiSquare p := by
  have hu2 : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hnorm : ‖YangMills.spatial (lorentzBoostMap r u p)‖ ^ 2 =
      ‖YangMills.spatial p‖ ^ 2 +
        2 * ((Real.cosh r - 1) * inner ℝ u (YangMills.spatial p) + Real.sinh r * YangMills.time p) *
          inner ℝ u (YangMills.spatial p) +
        ((Real.cosh r - 1) * inner ℝ u (YangMills.spatial p) + Real.sinh r * YangMills.time p) ^ 2 := by
    rw [lorentzBoostMap_spatial, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs,
      inner_smul_right, real_inner_comm]
    ring
  simp only [YangMills.minkowskiSquare, lorentzBoostMap_time, hnorm]
  have hch : Real.cosh r ^ 2 - Real.sinh r ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq r
  nlinarith [hch, sq_nonneg (inner ℝ u (YangMills.spatial p)), sq_nonneg (YangMills.time p)]

lemma lorentzBoostMap_forwardCone (r : ℝ) {u : YangMills.Space} (hu : ‖u‖ = 1)
    (p : YangMills.Spacetime) :
    lorentzBoostMap r u p ∈ YangMills.forwardCone ↔ p ∈ YangMills.forwardCone := by
  have hdir : ∀ s (q : YangMills.Spacetime), q ∈ YangMills.forwardCone →
      lorentzBoostMap s u q ∈ YangMills.forwardCone := by
    intro s q hq
    have hq_norm : ‖YangMills.spatial q‖ ≤ YangMills.time q := hq
    have hm_nonneg : 0 ≤ YangMills.minkowskiSquare q := by
      simp only [YangMills.minkowskiSquare]
      nlinarith [norm_nonneg (YangMills.spatial q)]
    have hm' : 0 ≤ YangMills.minkowskiSquare (lorentzBoostMap s u q) := by
      rw [lorentzBoostMap_minkowski s hu q]; exact hm_nonneg
    have htime_nonneg : 0 ≤ YangMills.time (lorentzBoostMap s u q) := by
      rw [lorentzBoostMap_time]
      have hcs : |inner ℝ u (YangMills.spatial q)| ≤ ‖u‖ * ‖YangMills.spatial q‖ :=
        abs_real_inner_le_norm u (YangMills.spatial q)
      rw [hu, one_mul] at hcs
      have h1 : |Real.sinh s * inner ℝ u (YangMills.spatial q)| ≤
          |Real.sinh s| * ‖YangMills.spatial q‖ := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
      have h2 : |Real.sinh s| < Real.cosh s := by
        have hsq : Real.sinh s ^ 2 < Real.cosh s ^ 2 := by
          linarith [Real.cosh_sq_sub_sinh_sq s]
        exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq (Real.cosh_pos s).le)
      have h3 : |Real.sinh s| * ‖YangMills.spatial q‖ ≤ Real.cosh s * ‖YangMills.spatial q‖ :=
        mul_le_mul_of_nonneg_right h2.le (norm_nonneg _)
      have h4 : Real.cosh s * ‖YangMills.spatial q‖ ≤ Real.cosh s * YangMills.time q :=
        mul_le_mul_of_nonneg_left hq_norm (Real.cosh_pos s).le
      linarith [abs_le.mp h1, h3, h4]
    have hsq : ‖YangMills.spatial (lorentzBoostMap s u q)‖ ^ 2 ≤
        YangMills.time (lorentzBoostMap s u q) ^ 2 := by
      simp only [YangMills.minkowskiSquare] at hm'; linarith
    exact le_of_sq_le_sq hsq htime_nonneg
  refine ⟨fun h => ?_, hdir r p⟩
  have := hdir (-r) (lorentzBoostMap r u p) h
  rwa [lorentzBoostMap_comp (-r) r hu p, neg_add_cancel, lorentzBoostMap_zero] at this

lemma lorentzBoostMap_adjoint (r : ℝ) (u : YangMills.Space) :
    (lorentzBoostMap r u).toContinuousLinearMap.adjoint = (lorentzBoostMap r u).toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun p => ext_inner_right ℝ fun q => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  change inner ℝ p (lorentzBoostMap r u q) = inner ℝ (lorentzBoostMap r u p) q
  have hsplit : ∀ a b : YangMills.Spacetime,
      inner ℝ a b = YangMills.time a * YangMills.time b +
        inner ℝ (YangMills.spatial a) (YangMills.spatial b) := by
    intro a b
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, YangMills.time,
      YangMills.timeAxis, YangMills.spatial, Fin.sum_univ_four, Fin.sum_univ_three]
    simp [Fin.last, Fin.castSucc]; ring
  rw [hsplit p (lorentzBoostMap r u q), hsplit (lorentzBoostMap r u p) q,
    lorentzBoostMap_time, lorentzBoostMap_time, lorentzBoostMap_spatial, lorentzBoostMap_spatial,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    real_inner_comm (YangMills.spatial q) u, real_inner_comm (YangMills.spatial p) u, conj_trivial]
  ring

lemma lorentzBoostMap_det (r : ℝ) {u : YangMills.Space} (hu : ‖u‖ = 1) :
    LinearMap.det (lorentzBoostMap r u) = 1 := by
  -- Use `ProperLorentz`? Wait: `det` of `lorentzBoostMap (r) u`:
  -- `lorentzBoostMap r u` has `det^2 = 1`? Even better: `r ↦ det (lorentzBoostMap r u)` is continuous,
  -- takes values in `{±1}` (since `lorentzBoostMap r u` has inverse `lorentzBoostMap (-r) u` and `lorentzBoostMap r u` preserves Minkowski metric),
  -- and at `r = 0` equals `1`! Since `ℝ` is connected, `det = 1`!
  have hcont : Continuous (fun s : ℝ => LinearMap.det (lorentzBoostMap s u)) := by
    simp_rw [← LinearMap.det_toMatrix (PiLp.basisFun 2 ℝ (Fin 4))]
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    simp only [LinearMap.toMatrix_apply, PiLp.basisFun_repr, PiLp.basisFun_apply]
    induction i using Fin.lastCases with
    | last =>
      change Continuous (fun s => YangMills.time (lorentzBoostMap s u (WithLp.toLp 2 (Pi.single j 1))))
      simp only [lorentzBoostMap_time]
      fun_prop
    | cast k =>
      change Continuous (fun s => (YangMills.spatial (lorentzBoostMap s u (WithLp.toLp 2 (Pi.single j 1)))) k)
      simp only [lorentzBoostMap_spatial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      fun_prop
  have hpm : ∀ s : ℝ, LinearMap.det (lorentzBoostMap s u) = 1 ∨
      LinearMap.det (lorentzBoostMap s u) = -1 := by
    intro s
    let η : YangMills.Spacetime →ₗ[ℝ] YangMills.Spacetime :=
      { toFun := fun p => WithLp.toLp 2 (Fin.snoc (fun i : Fin 3 => -(YangMills.spatial p i)) (YangMills.time p))
        map_add' := fun a b => by
          ext i
          induction i using Fin.lastCases with
          | last => simp [YangMills.time, YangMills.timeAxis, Fin.snoc]
          | cast k => simp [YangMills.spatial, Fin.snoc]; ring
        map_smul' := fun c a => by
          ext i
          induction i using Fin.lastCases with
          | last => simp [YangMills.time, YangMills.timeAxis, Fin.snoc]
          | cast k => simp [YangMills.spatial, Fin.snoc] }
    have hη_sq : η.comp η = LinearMap.id := by
      ext p i
      induction i using Fin.lastCases with
      | last => simp [η, YangMills.time, YangMills.timeAxis, Fin.snoc]
      | cast k => simp [η, YangMills.spatial, Fin.snoc]
    have hconj : η.comp (lorentzBoostMap s u) = (lorentzBoostMap (-s) u).comp η := by
      ext p i
      have hη_spat : ∀ q : YangMills.Spacetime, YangMills.spatial (η q) = -YangMills.spatial q := by
        intro q; ext j; simp [η, YangMills.spatial, Fin.snoc]
      have hη_time : ∀ q : YangMills.Spacetime, YangMills.time (η q) = YangMills.time q := by
        intro q; simp [η, YangMills.time, YangMills.timeAxis, Fin.snoc]
      induction i using Fin.lastCases with
      | last =>
        change YangMills.time (η (lorentzBoostMap s u p)) =
          YangMills.time (lorentzBoostMap (-s) u (η p))
        rw [hη_time, lorentzBoostMap_time, lorentzBoostMap_time, hη_time, hη_spat,
          inner_neg_right, Real.sinh_neg, Real.cosh_neg]
        ring
      | cast k =>
        change (YangMills.spatial (η (lorentzBoostMap s u p))) k =
          (YangMills.spatial (lorentzBoostMap (-s) u (η p))) k
        rw [hη_spat, PiLp.neg_apply, lorentzBoostMap_spatial, lorentzBoostMap_spatial,
          hη_time, hη_spat, inner_neg_right, Real.sinh_neg, Real.cosh_neg]
        simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
        ring
    have hcomp_id : (lorentzBoostMap s u).comp (lorentzBoostMap (-s) u) = LinearMap.id := by
      ext p i
      have := congrFun (congrArg WithLp.ofLp (lorentzBoostMap_comp s (-s) hu p)) i
      simpa [add_neg_cancel, lorentzBoostMap_zero] using this
    have hBηB : ((lorentzBoostMap s u).comp η).comp (lorentzBoostMap s u) = η := by
      calc ((lorentzBoostMap s u).comp η).comp (lorentzBoostMap s u)
          = (lorentzBoostMap s u).comp (η.comp (lorentzBoostMap s u)) := rfl
        _ = (lorentzBoostMap s u).comp ((lorentzBoostMap (-s) u).comp η) := by rw [hconj]
        _ = ((lorentzBoostMap s u).comp (lorentzBoostMap (-s) u)).comp η := rfl
        _ = η := by rw [hcomp_id, LinearMap.id_comp]
    have hdet_eq := congrArg LinearMap.det hBηB
    simp only [LinearMap.det_comp] at hdet_eq
    have hdet_η : LinearMap.det η ≠ 0 := by
      intro h0
      have := congrArg LinearMap.det hη_sq
      rw [LinearMap.det_comp, h0, mul_zero, LinearMap.det_id] at this
      norm_num at this
    have hsq : LinearMap.det (lorentzBoostMap s u) ^ 2 = 1 := by
      have : LinearMap.det (lorentzBoostMap s u) ^ 2 * LinearMap.det η = 1 * LinearMap.det η := by
        linarith
      exact mul_right_cancel₀ hdet_η this
    exact sq_eq_one_iff.mp hsq
  have h0 : LinearMap.det (lorentzBoostMap 0 u) = 1 := by
    have hid : lorentzBoostMap 0 u = LinearMap.id := by
      ext p i; exact congrFun (congrArg WithLp.ofLp (lorentzBoostMap_zero u p)) i
    rw [hid, LinearMap.det_id]
  have hconn : IsPreconnected (Set.range (fun s : ℝ => LinearMap.det (lorentzBoostMap s u))) := by
    simpa using isPreconnected_univ.image _ hcont.continuousOn
  have hsub : Set.range (fun s : ℝ => LinearMap.det (lorentzBoostMap s u)) ⊆ {1, -1} := by
    rintro _ ⟨s, rfl⟩; exact hpm s
  have h1_mem : (1 : ℝ) ∈ Set.range (fun s : ℝ => LinearMap.det (lorentzBoostMap s u)) := ⟨0, h0⟩
  have hne : LinearMap.det (lorentzBoostMap r u) ≠ -1 := by
    intro hr
    have hm1_mem : (-1 : ℝ) ∈ Set.range (fun s : ℝ => LinearMap.det (lorentzBoostMap s u)) := ⟨r, hr⟩
    have hsub2 : Set.Icc (-1 : ℝ) 1 ⊆ Set.range (fun s : ℝ => LinearMap.det (lorentzBoostMap s u)) :=
      hconn.Icc_subset hm1_mem h1_mem
    have : (0 : ℝ) ∈ ({1, -1} : Set ℝ) := hsub (hsub2 (by norm_num))
    norm_num at this
  rcases hpm r with h | h
  · exact h
  · exact absurd h hne

/-- `lorentzBoostMap r u` packaged as a `YangMills.ProperLorentz` transformation. -/
def lorentzBoost (r : ℝ) {u : YangMills.Space} (hu : ‖u‖ = 1) : YangMills.ProperLorentz where
  val :=
    { val := (lorentzBoostMap r u).toContinuousLinearMap
      inv := (lorentzBoostMap (-r) u).toContinuousLinearMap
      inv_val := by
        ext p i
        exact congrFun (congrArg WithLp.ofLp (lorentzBoostMap_comp (-r) r hu p |>.trans (by
          rw [neg_add_cancel]; exact lorentzBoostMap_zero u p))) i
      val_inv := by
        ext p i
        exact congrFun (congrArg WithLp.ofLp (lorentzBoostMap_comp r (-r) hu p |>.trans (by
          rw [add_neg_cancel]; exact lorentzBoostMap_zero u p))) i }
  property := ⟨lorentzBoostMap_det r hu, lorentzBoostMap_minkowski r hu,
    lorentzBoostMap_forwardCone r hu⟩

private lemma isometry_inner_eq {H : YangMills.HilbertSpace} (U : H.Operator)
    (hU : ∀ v : H.carrier, ‖U v‖ = ‖v‖) (u v : H.carrier) :
    inner ℂ (U u) (U v) = inner ℂ u v := by
  have hpol := inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (E := H.carrier)
  rw [hpol (U u) (U v), hpol u v]
  simp only [← map_add, ← map_sub, ← map_smul, hU]

private lemma poincare_conj_translation {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels) (Λ : YangMills.ProperLorentz)
    (x : YangMills.Spacetime) :
    let g := theory.poincare.coordinates.symm (Λ, 0)
    g * theory.poincare.pureTranslation x = theory.poincare.pureTranslation (Λ.val.val x) * g := by
  intro g
  apply theory.poincare.coordinates.injective
  have hg : theory.poincare.coordinates g = (Λ, 0) :=
    theory.poincare.coordinates.apply_symm_apply (Λ, 0)
  have hprod1 := theory.poincare.productCoordinates g (theory.poincare.pureTranslation x)
  have hprod2 := theory.poincare.productCoordinates (theory.poincare.pureTranslation (Λ.val.val x)) g
  have htr1 := theory.poincare.translationCoordinates x
  have htr2 := theory.poincare.translationCoordinates (Λ.val.val x)
  ext1
  · ext1
    rw [hprod1.1, hprod2.1, htr1.1, htr2.1, mul_one, one_mul]
  · rw [hprod1.2, hprod2.2, htr1.2, htr2.2, hg]
    simp

private lemma poincare_diagonal_map {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels) (hW0 : theory.W0)
    (Λ : YangMills.ProperLorentz)
    (hself : (Λ.val⁻¹).val.adjoint = (Λ.val⁻¹).val)
    (state : H.carrier) :
    let g := theory.poincare.coordinates.symm (Λ, 0)
    theory.energyMomentum.diagonal (theory.poincare.onStates g state) =
      Measure.map (Λ.val⁻¹).val (theory.energyMomentum.diagonal state) := by
  intro g
  apply MeasureTheory.Measure.ext_of_charFun
  ext y
  have hchar_L : charFun (theory.energyMomentum.diagonal (theory.poincare.onStates g state)) y =
      inner ℂ (theory.poincare.onStates g state)
        (theory.translations.operator y (theory.poincare.onStates g state)) :=
    hW0.spectralRepresentation (theory.poincare.onStates g state) y
  have hconj_op : theory.translations.operator y (theory.poincare.onStates g state) =
      theory.poincare.onStates g (theory.translations.operator ((Λ.val⁻¹).val y) state) := by
    have h1 := poincare_conj_translation theory Λ ((Λ.val⁻¹).val y)
    have hy : Λ.val.val ((Λ.val⁻¹).val y) = y :=
      congrFun (congrArg DFunLike.coe Λ.val.val_inv) y
    rw [hy] at h1
    have h2 := congrArg theory.poincare.onStates h1
    simp only [theory.poincare.composition, theory.translationCompatibility] at h2
    exact (congrFun (congrArg DFunLike.coe h2) state).symm
  have hchar_R : charFun (Measure.map (Λ.val⁻¹).val (theory.energyMomentum.diagonal state)) y =
      inner ℂ state (theory.translations.operator ((Λ.val⁻¹).val y) state) := by
    rw [← hW0.spectralRepresentation state ((Λ.val⁻¹).val y)]
    rw [MeasureTheory.charFun_apply, MeasureTheory.charFun_apply,
      MeasureTheory.integral_map ((Λ.val⁻¹).val.continuous.measurable.aemeasurable)
        (by fun_prop)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    have hin : inner ℝ ((Λ.val⁻¹).val p) y = inner ℝ p ((Λ.val⁻¹).val y) := by
      rw [← ContinuousLinearMap.adjoint_inner_right ((Λ.val⁻¹).val) p y, hself]
    dsimp only
    rw [hin]
  rw [hchar_L, hconj_op, isometry_inner_eq (theory.poincare.onStates g)
    (theory.poincare.unitary g), hchar_R]

private lemma projection_eq_zero_of_diagonal_zero
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    (S : Set YangMills.Spacetime) (hS_meas : MeasurableSet S)
    (state : H.carrier)
    (hμS_zero : theory.energyMomentum.diagonal state S = 0) :
    theory.energyMomentum.projection S state = 0 := by
  let P := theory.energyMomentum.projection S
  have hdiag := theory.energyMomentum.diagonalIdentity hS_meas state
  have hμS_real : (theory.energyMomentum.diagonal state).real S = 0 := by
    simp [MeasureTheory.measureReal_def, hμS_zero]
  rw [hμS_real] at hdiag
  have hinner0 : inner ℂ state (P state) = 0 := by simpa using hdiag.symm
  have hnorm_sq : ‖P state‖ ^ 2 = 0 := by
    have h1 : (‖P state‖ ^ 2 : ℂ) = inner ℂ (P state) (P state) := by
      rw [inner_self_eq_norm_sq_to_K]; rfl
    have h2 : inner ℂ (P state) (P state) = inner ℂ state (P (P state)) := by
      have hsa := theory.energyMomentum.selfAdjoint hS_meas
      have hid := ContinuousLinearMap.adjoint_inner_right P state (P state)
      rw [hsa] at hid
      exact hid.symm
    have h3 : P (P state) = P state := by
      have hinter := theory.energyMomentum.intersection hS_meas hS_meas
      rw [Set.inter_self] at hinter
      exact congrFun (congrArg DFunLike.coe hinter) state
    rw [h3, hinner0] at h2
    have h4 : ((‖P state‖ ^ 2 : ℝ) : ℂ) = 0 := by simpa using h1.trans h2
    exact_mod_cast h4
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)

private abbrev QUnit := {q : Fin 3 → ℚ // q ≠ 0}

private def qUnitVec (q : QUnit) : YangMills.Space :=
  let v : YangMills.Space := WithLp.toLp 2 fun i => (q.1 i : ℝ)
  (1 / ‖v‖) • v

private lemma qUnitVec_norm (q : QUnit) : ‖qUnitVec q‖ = 1 := by
  let v : YangMills.Space := WithLp.toLp 2 fun i => (q.1 i : ℝ)
  have hv : v ≠ 0 := by
    intro h0
    apply q.2
    funext i
    have := congrFun (congrArg WithLp.ofLp h0) i
    simpa [v] using this
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  change ‖(1 / ‖v‖) • v‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (norm_pos_iff.mpr hv)),
    one_div_mul_cancel hnv]

private lemma forwardCone_boost_real_exists
    {Δ : ℝ} (hΔ : 0 < Δ)
    {p : YangMills.Spacetime}
    (hp_cone : p ∈ YangMills.forwardCone)
    (hp_mink : YangMills.minkowskiSquare p < Δ ^ 2) :
    ∃ (u₀ : YangMills.Space) (r₀ : ℝ), ‖u₀‖ = 1 ∧
      YangMills.time (lorentzBoostMap (-r₀) u₀ p) < Δ := by
  by_cases hx0 : YangMills.spatial p = 0
  · have ht0 : 0 ≤ YangMills.time p := by
      have : ‖YangMills.spatial p‖ ≤ YangMills.time p := hp_cone
      simpa [hx0] using this
    have htsq : YangMills.time p ^ 2 < Δ ^ 2 := by
      simpa [YangMills.minkowskiSquare, hx0] using hp_mink
    have htΔ : YangMills.time p < Δ := by nlinarith
    refine ⟨WithLp.toLp 2 (Pi.single 0 1), 0, by simp, ?_⟩
    simpa [lorentzBoostMap_zero] using htΔ
  · let x := YangMills.spatial p
    let t := YangMills.time p
    let u₀ : YangMills.Space := (1 / ‖x‖) • x
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hu₀ : ‖u₀‖ = 1 := by
      simp [u₀, norm_smul, hx_pos.ne']
    have hux : inner ℝ u₀ x = ‖x‖ := by
      simp [u₀, inner_smul_left, hx_pos.ne', sq]
    have hxt : ‖x‖ ≤ t := hp_cone
    by_cases heq : ‖x‖ = t
    · obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, Real.exp (-r₀) * t < Δ := by
        have ht_pos : 0 < t := lt_of_lt_of_le hx_pos hxt
        refine ⟨Real.log (2 * t / Δ), ?_⟩
        rw [Real.exp_neg, Real.exp_log (by positivity)]
        have : (2 * t / Δ)⁻¹ * t = Δ / 2 := by field_simp
        linarith
      refine ⟨u₀, r₀, hu₀, ?_⟩
      rw [lorentzBoostMap_time, hux, heq, Real.cosh_neg, Real.sinh_neg]
      have hsub : Real.cosh r₀ * t + (-Real.sinh r₀) * t = Real.exp (-r₀) * t := by
        rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg]; ring
      rw [hsub]; exact hr₀
    · have hlt : ‖x‖ < t := lt_of_le_of_ne hxt heq
      have hm_pos : 0 < t ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      let m := Real.sqrt (t ^ 2 - ‖x‖ ^ 2)
      have hm_pos' : 0 < m := Real.sqrt_pos.mpr hm_pos
      have hm_sq : m ^ 2 = t ^ 2 - ‖x‖ ^ 2 := Real.sq_sqrt hm_pos.le
      have hmΔ : m < Δ := by
        have h1 : m ^ 2 < Δ ^ 2 := by rw [hm_sq]; exact hp_mink
        nlinarith
      let r₀ := Real.log ((t + ‖x‖) / m)
      have ht_pos : 0 < t := lt_of_le_of_lt (norm_nonneg x) hlt
      have hsum_pos : 0 < (t + ‖x‖) / m := div_pos (by linarith [norm_nonneg x]) hm_pos'
      have hexp_r : Real.exp r₀ = (t + ‖x‖) / m := Real.exp_log hsum_pos
      have hexp_nr : Real.exp (-r₀) = (t - ‖x‖) / m := by
        rw [Real.exp_neg, hexp_r, inv_div]
        have hdiff : (t + ‖x‖) * (t - ‖x‖) = m ^ 2 := by linarith [hm_sq]
        field_simp [hm_pos'.ne', (by linarith : t + ‖x‖ ≠ 0)]
        linarith
      refine ⟨u₀, r₀, hu₀, ?_⟩
      rw [lorentzBoostMap_time, hux, Real.cosh_neg, Real.sinh_neg, Real.cosh_eq, Real.sinh_eq,
        hexp_r, hexp_nr]
      have hcalc : ((t + ‖x‖) / m + (t - ‖x‖) / m) / 2 * t +
          (-(((t + ‖x‖) / m - (t - ‖x‖) / m) / 2)) * ‖x‖ = m := by
        field_simp [hm_pos'.ne']
        linarith [hm_sq]
      rw [hcalc]; exact hmΔ

private lemma approx_unit_space_rat
    (u₀ : YangMills.Space) (hu₀ : ‖u₀‖ = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : QUnit, ‖qUnitVec q - u₀‖ < ε := by
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : Fin 3 → ℚ,
      ‖(WithLp.toLp 2 fun i => (q₀ i : ℝ) : YangMills.Space) - u₀‖ < min (ε / 4) (1 / 2) := by
    let δ := min (ε / 4) (1 / 2)
    have hδ : 0 < δ := by positivity
    have h3 : ∀ i : Fin 3, ∃ qi : ℚ, |(qi : ℝ) - u₀.ofLp i| < δ / 3 := fun i => by
      obtain ⟨qi, hq1, hq2⟩ := exists_rat_btwn (show u₀.ofLp i - δ / 3 < u₀.ofLp i + δ / 3 by linarith)
      exact ⟨qi, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
    choose q₀ hq₀ using h3
    refine ⟨q₀, ?_⟩
    have hsq_lt : ‖(WithLp.toLp 2 fun i => (q₀ i : ℝ) : YangMills.Space) - u₀‖ ^ 2 < δ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ i : Fin 3, ‖((WithLp.toLp 2 fun j => (q₀ j : ℝ) : YangMills.Space) - u₀).ofLp i‖ ^ 2
          = ∑ i : Fin 3, ((q₀ i : ℝ) - u₀.ofLp i) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [Real.norm_eq_abs, sq_abs]
        _ < ∑ _i : Fin 3, (δ / 3) ^ 2 := by
            refine Finset.sum_lt_sum (fun i _ => ?_) ⟨0, Finset.mem_univ 0, ?_⟩
            · rw [← sq_abs ((q₀ i : ℝ) - u₀.ofLp i)]
              exact sq_le_sq' (by linarith [abs_nonneg ((q₀ i : ℝ) - u₀.ofLp i), hq₀ i]) (hq₀ i).le
            · rw [← sq_abs ((q₀ 0 : ℝ) - u₀.ofLp 0)]
              exact sq_lt_sq' (by linarith [abs_nonneg ((q₀ 0 : ℝ) - u₀.ofLp 0), hq₀ 0]) (hq₀ 0)
        _ = 3 * (δ / 3) ^ 2 := by simp
        _ < δ ^ 2 := by nlinarith [sq_pos_of_pos hδ]
    exact (abs_lt_of_sq_lt_sq' hsq_lt hδ.le).2
  let v : YangMills.Space := WithLp.toLp 2 fun i => (q₀ i : ℝ)
  change ‖v - u₀‖ < min (ε / 4) (1 / 2) at hq₀
  have hv_ne : v ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg, hu₀] at hq₀
    linarith [min_le_right (ε / 4) (1 / 2)]
  have hq_ne : q₀ ≠ 0 := by
    intro h0; apply hv_ne; ext i; simp [v, h0]
  let q : QUnit := ⟨q₀, hq_ne⟩
  refine ⟨q, ?_⟩
  have hnv2 : 1 - ‖v‖ ≤ ‖v - u₀‖ := by
    simpa [hu₀, norm_sub_rev] using norm_sub_norm_le u₀ v
  have hnv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hdiff_eq : qUnitVec q - u₀ = (1 / ‖v‖) • (v - u₀) + (1 / ‖v‖ - 1) • u₀ := by
    simp [qUnitVec, q, v, smul_sub, sub_smul]
  have h12 : 1 / 2 < ‖v‖ := by linarith [min_le_right (ε / 4) (1 / 2), hq₀]
  have hε4 : ‖v - u₀‖ < ε / 4 := lt_of_lt_of_le hq₀ (min_le_left _ _)
  have habs : |1 - ‖v‖| ≤ ‖v - u₀‖ := by
    have hnv1 : ‖v‖ - 1 ≤ ‖v - u₀‖ := by rw [← hu₀]; exact norm_sub_norm_le v u₀
    exact abs_le.mpr ⟨by linarith, hnv2⟩
  calc ‖qUnitVec q - u₀‖
      ≤ ‖(1 / ‖v‖) • (v - u₀)‖ + ‖(1 / ‖v‖ - 1) • u₀‖ := by
        rw [hdiff_eq]; exact norm_add_le _ _
    _ = (1 / ‖v‖) * ‖v - u₀‖ + |1 / ‖v‖ - 1| := by
        rw [norm_smul, norm_smul, hu₀, mul_one, Real.norm_eq_abs,
          abs_of_pos (one_div_pos.mpr hnv_pos), Real.norm_eq_abs]
    _ = (1 / ‖v‖) * ‖v - u₀‖ + |1 - ‖v‖| / ‖v‖ := by
        rw [show 1 / ‖v‖ - 1 = (1 - ‖v‖) / ‖v‖ by field_simp, abs_div,
          abs_of_pos hnv_pos]
    _ ≤ 2 * ‖v - u₀‖ / ‖v‖ := by
        have hle : |1 - ‖v‖| / ‖v‖ ≤ ‖v - u₀‖ / ‖v‖ :=
          div_le_div_of_nonneg_right habs hnv_pos.le
        linarith [show (1 / ‖v‖) * ‖v - u₀‖ + ‖v - u₀‖ / ‖v‖ = 2 * ‖v - u₀‖ / ‖v‖ by ring]
    _ < (2 * (ε / 4)) / (1 / 2) := by
        have hnum : 2 * ‖v - u₀‖ < 2 * (ε / 4) := by linarith
        calc 2 * ‖v - u₀‖ / ‖v‖ < 2 * (ε / 4) / ‖v‖ :=
              div_lt_div_of_pos_right hnum hnv_pos
          _ ≤ 2 * (ε / 4) / (1 / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) h12.le
    _ = ε := by ring

private lemma forwardCone_boost_cover
    {Δ : ℝ} (hΔ : 0 < Δ)
    {p : YangMills.Spacetime}
    (hp_cone : p ∈ YangMills.forwardCone)
    (hp_mink : YangMills.minkowskiSquare p < Δ ^ 2) :
    ∃ (q : QUnit) (r : ℚ),
      YangMills.time (lorentzBoostMap (-(r : ℝ)) (qUnitVec q) p) < Δ := by
  obtain ⟨u₀, r₀, hu₀, hlt⟩ := forwardCone_boost_real_exists hΔ hp_cone hp_mink
  let f : YangMills.Space × ℝ → ℝ := fun ur =>
    YangMills.time (lorentzBoostMap (-ur.2) ur.1 p)
  have hf_cont : Continuous f := by
    have : f = fun ur : YangMills.Space × ℝ =>
        Real.cosh (-ur.2) * YangMills.time p +
          Real.sinh (-ur.2) * inner ℝ ur.1 (YangMills.spatial p) := by
      ext ur; exact lorentzBoostMap_time (-ur.2) ur.1 p
    rw [this]
    fun_prop
  have hopen : IsOpen (f ⁻¹' Set.Iio Δ) := isOpen_Iio.preimage hf_cont
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (u₀, r₀) hlt
  obtain ⟨q, hqu⟩ := approx_unit_space_rat u₀ hu₀ hε
  obtain ⟨r, hr⟩ : ∃ r : ℚ, |(r : ℝ) - r₀| < ε := by
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show r₀ - ε < r₀ + ε by linarith)
    exact ⟨r, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
  have hmem_ball : (qUnitVec q, (r : ℝ)) ∈ Metric.ball (u₀, r₀) ε := by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt hqu hr
  have hlt_qr : YangMills.time (lorentzBoostMap (-(r : ℝ)) (qUnitVec q) p) < Δ := by
    have h1 : (qUnitVec q, (r : ℝ)) ∈ f ⁻¹' Set.Iio Δ := hball hmem_ball
    simpa [f] using h1
  exact ⟨q, r, hlt_qr⟩

/-- OAI `WightmanTheory` mass-gap positivity reduced from the forward-cone time strip
using ONLY OAI's Wightman axioms `W0` and `W2`. -/
theorem oai_wightman_mass_gap_pos_of_time_strip
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    (hW0 : theory.W0) (hW2 : theory.W2)
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hstrip : ∀ state' : H.carrier, inner ℂ theory.fields.vacuum.1 state' = 0 →
      theory.energyMomentum.projection
        {p : YangMills.Spacetime | p ∈ YangMills.forwardCone ∧ YangMills.time p < Δ} state' = 0) :
    ∀ state : H.carrier, inner ℂ theory.fields.vacuum.1 state = 0 →
      theory.energyMomentum.projection
        {p : YangMills.Spacetime | p ∈ YangMills.forwardCone ∧ p ≠ 0 ∧
          YangMills.minkowskiSquare p < Δ ^ 2} state = 0 := by
  classical
  have htime_cont : Continuous YangMills.time :=
    (continuous_apply YangMills.timeAxis).comp (PiLp.continuous_ofLp 2 _)
  have hspat_cont : Continuous YangMills.spatial := by
    refine (PiLp.continuous_toLp 2 _).comp ?_
    exact continuous_pi fun i => (continuous_apply i.castSucc).comp (PiLp.continuous_ofLp 2 _)
  have hcone_meas : MeasurableSet YangMills.forwardCone :=
    (isClosed_le hspat_cont.norm htime_cont).measurableSet
  have hT_meas : MeasurableSet
      {p : YangMills.Spacetime | p ∈ YangMills.forwardCone ∧ YangMills.time p < Δ} :=
    hcone_meas.inter (isOpen_lt htime_cont continuous_const).measurableSet
  have hS_meas : MeasurableSet
      {p : YangMills.Spacetime | p ∈ YangMills.forwardCone ∧ p ≠ 0 ∧
        YangMills.minkowskiSquare p < Δ ^ 2} := by
    have hmink_cont : Continuous YangMills.minkowskiSquare := by
      unfold YangMills.minkowskiSquare
      exact (htime_cont.pow 2).sub (hspat_cont.norm.pow 2)
    exact hcone_meas.inter ((isOpen_ne).measurableSet.inter
      (isOpen_lt hmink_cont continuous_const).measurableSet)
  intro state hvac
  let μ := theory.energyMomentum.diagonal state
  let S : Set YangMills.Spacetime :=
    {p : YangMills.Spacetime | p ∈ YangMills.forwardCone ∧ p ≠ 0 ∧
      YangMills.minkowskiSquare p < Δ ^ 2}
  let B : QUnit × ℚ → Set YangMills.Spacetime := fun idx =>
    {p : YangMills.Spacetime | p ∈ YangMills.forwardCone ∧
      YangMills.time (lorentzBoostMap (-(idx.2 : ℝ)) (qUnitVec idx.1) p) < Δ}
  have hboost_null : ∀ (q : QUnit) (r : ℚ), μ (B (q, r)) = 0 := by
    intro q r
    let Λ := lorentzBoost (r : ℝ) (qUnitVec_norm q)
    let g := theory.poincare.coordinates.symm (Λ, 0)
    let state' := theory.poincare.onStates g state
    have hvac' : inner ℂ theory.fields.vacuum.1 state' = 0 := by
      rw [← hW2.vacuumInvariant g, isometry_inner_eq (theory.poincare.onStates g)
        (theory.poincare.unitary g), hvac]
    have hproj0 := hstrip state' hvac'
    have hdiag0 : (theory.energyMomentum.diagonal state').real
        {p : YangMills.Spacetime | p ∈ YangMills.forwardCone ∧ YangMills.time p < Δ} = 0 := by
      have h := theory.energyMomentum.diagonalIdentity hT_meas state'
      rw [hproj0, inner_zero_right] at h
      exact_mod_cast h
    have hmeas0 : (theory.energyMomentum.diagonal state')
        {p : YangMills.Spacetime | p ∈ YangMills.forwardCone ∧ YangMills.time p < Δ} = 0 := by
      rw [MeasureTheory.measureReal_def] at hdiag0
      exact (ENNReal.toReal_eq_zero_iff _).mp hdiag0 |>.resolve_right
        (MeasureTheory.measure_ne_top _ _)
    have hself : (Λ.val⁻¹).val.adjoint = (Λ.val⁻¹).val := lorentzBoostMap_adjoint (-(r : ℝ)) (qUnitVec q)
    have hmap := poincare_diagonal_map theory hW0 Λ hself state
    rw [hmap, MeasureTheory.Measure.map_apply (Λ.val⁻¹).val.continuous.measurable hT_meas] at hmeas0
    have hpre : (Λ.val⁻¹).val ⁻¹'
        {p : YangMills.Spacetime | p ∈ YangMills.forwardCone ∧ YangMills.time p < Δ} =
        {p : YangMills.Spacetime | p ∈ YangMills.forwardCone ∧
          YangMills.time (lorentzBoostMap (-(r : ℝ)) (qUnitVec q) p) < Δ} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      have hfc : (Λ.val⁻¹).val p ∈ YangMills.forwardCone ↔ p ∈ YangMills.forwardCone :=
        lorentzBoostMap_forwardCone (-(r : ℝ)) (qUnitVec_norm q) p
      rw [hfc]
      rfl
    change μ (B (q, r)) = 0
    rwa [hpre] at hmeas0
  have hcover : S ⊆ ⋃ idx : QUnit × ℚ, B idx := by
    intro p ⟨hp_cone, _hp_ne, hp_mink⟩
    obtain ⟨q, r, hlt⟩ := forwardCone_boost_cover hΔ hp_cone hp_mink
    exact Set.mem_iUnion.mpr ⟨(q, r), ⟨hp_cone, hlt⟩⟩
  have hunion_null : μ (⋃ idx : QUnit × ℚ, B idx) = 0 :=
    measure_iUnion_null fun idx => hboost_null idx.1 idx.2
  have hμS_zero : μ S = 0 := measure_mono_null hcover hunion_null
  exact projection_eq_zero_of_diagonal_zero theory S hS_meas state hμS_zero

end

end Foundations.Substitutions.WilsonTick
