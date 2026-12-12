import Foundations.Substitutions.WilsonTick.GaugeSweep

/-! The aligned paired block: frame coupling with common exterior, through the gauge quotient.

* `dens_conj`: the centered conditional density is invariant under conjugation `y ↦ b y b*`.
* `gauge_resamp`, `condK_gauge`: the conditional Wilson kernel is gauge covariant:
  `condK β (gauge t U) e` is the push-forward of the centered draw under `y ↦ gauge t (resamp U e (c y))`.
* `condK_obs`: gauge-invariant measurable observables have the same conditional expectation under
  `condK β (gauge t U) e` and `condK β U e` (DLR kernel restricted to the gauge-invariant sector).
* `gauge_inv`, `fsweep_reduce`, `fsweep_obs_reduce`: the frame-coupled sweep of `(U, U')` is the plain
  shared-noise sweep of `(U, V)`, `V = gauge t⁻¹ U'`, followed by `gauge t`; gauge-invariant
  observables of the second replica are those of `hsweep V`.
* `aligned_ext`: if the frame is trivial at both endpoints of every exterior link, `V` keeps the
  common exterior.
* `aligned_kernel`: the checked common-exterior coupling (`Exterior.pair_kernel_ext`) applied to the
  aligned pair `(U, V)`, with the signed center bounds `bJ U V`, `bR U V` and the aligned staple
  difference `‖s(U) - s(V)‖`, and its second marginal has the same gauge-invariant expectations as the
  true kernel of `U'`. The frame `t` is free on interior sites: every bound may be minimized over interior
  gauges, i.e. it is a bound on the gauge quotient.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge
open Foundations.Substitutions.WilsonTick.Sphere (σ onSphere onSphere_meas sphere_isometry)
open Foundations.Substitutions.WilsonTick.Radial (K)

noncomputable section

set_option autoImplicit false

variable {n : Side}

/-! ### Conjugation invariance and gauge covariance of the conditional kernel -/

theorem dens_conj {b : ℍ[ℝ]} (hb : ‖b‖ = 1) (κ : ℝ) :
    (dens (fc κ)).map (onSphere (conjIso b hb)) = dens (fc κ) := by
  have hT := sphere_isometry (conjIso b hb)
  have hmeas := onSphere_meas (conjIso b hb)
  ext s hs
  rw [Measure.map_apply hmeas hs]
  unfold dens
  rw [withDensity_apply _ (hmeas hs), withDensity_apply _ hs]
  have hf : ∀ y : S3, ENNReal.ofReal (fc κ y) =
      ENNReal.ofReal (fc κ (onSphere (conjIso b hb) y)) := fun y => by
    congr 1; unfold fc
    show _ = Real.exp (κ * (b * (y : ℍ[ℝ]) * star b).re) / Zc κ
    rw [conj_re hb]
  calc ∫⁻ y in onSphere (conjIso b hb) ⁻¹' s, ENNReal.ofReal (fc κ y) ∂σ
      = ∫⁻ y in onSphere (conjIso b hb) ⁻¹' s, ENNReal.ofReal (fc κ (onSphere (conjIso b hb) y)) ∂σ :=
        lintegral_congr fun y => hf y
    _ = _ := hT.setLIntegral_comp_preimage_emb (iso_emb _) (fun y => ENNReal.ofReal (fc κ y)) s

/-- Pointwise covariance of the resampling map. -/
theorem gauge_resamp (t : Site n → SUtwo.El) (U : Config SUtwo n) (e : Edge (Site n))
    (hs : sq U e ≠ 0) (hs' : sq (YM.Lattice.gauge t U) e ≠ 0) (y : S3) :
    YM.Lattice.gauge t (resamp U e (lmul (cq e U) (cq_norm e U hs) y)) =
      resamp (YM.Lattice.gauge t U) e (lmul (cq e (YM.Lattice.gauge t U)) (cq_norm e _ hs')
        (onSphere (conjIso (tq t (e.1 + step e.2)) (tq_norm t _)) y)) := by
  funext l
  by_cases hl : l = e
  · subst hl
    unfold resamp
    rw [Function.update_self]
    apply lift_inj
    rw [lift_gauge, Function.update_self, lift_Φ, lift_Φ]
    show tq t l.1 * (cq l U * y) * star (tq t (l.1 + step l.2)) =
      cq l (YM.Lattice.gauge t U) * (tq t (l.1 + step l.2) * y * star (tq t (l.1 + step l.2)))
    rw [cq_gauge, gauge_pair (tq_norm t _)]
  · unfold resamp
    simp only [YM.Lattice.gauge]
    rw [Function.update_of_ne hl, Function.update_of_ne hl]
    rfl

lemma gauge_resamp_meas (t : Site n → SUtwo.El) (U : Config SUtwo n) (e : Edge (Site n))
    (hs : sq U e ≠ 0) (hs' : sq (YM.Lattice.gauge t U) e ≠ 0) :
    Measurable fun y => YM.Lattice.gauge t (resamp U e (lmul (cq e U) (cq_norm e U hs) y)) := by
  rw [funext (gauge_resamp t U e hs hs')]
  exact ((resamp_meas _ e).comp (lmul_meas _ _)).comp (onSphere_meas _)

/-- **Gauge covariance of the conditional Wilson kernel.** -/
theorem condK_gauge (β : ℝ) (t : Site n → SUtwo.El) (U : Config SUtwo n) (e : Edge (Site n))
    (hs : sq U e ≠ 0) (hs' : sq (YM.Lattice.gauge t U) e ≠ 0) :
    condK β (YM.Lattice.gauge t U) e hs' =
      (dens (fc (β * ‖sq U e‖))).map
        (fun y => YM.Lattice.gauge t (resamp U e (lmul (cq e U) (cq_norm e U hs) y))) := by
  rw [funext (gauge_resamp t U e hs hs')]
  rw [show (fun y => resamp (YM.Lattice.gauge t U) e (lmul (cq e (YM.Lattice.gauge t U))
      (cq_norm e _ hs') (onSphere (conjIso (tq t (e.1 + step e.2)) (tq_norm t _)) y))) =
      (resamp (YM.Lattice.gauge t U) e ∘ lmul (cq e (YM.Lattice.gauge t U)) (cq_norm e _ hs')) ∘
        onSphere (conjIso (tq t (e.1 + step e.2)) (tq_norm t _)) from rfl]
  rw [← Measure.map_map ((resamp_meas _ e).comp (lmul_meas _ _)) (onSphere_meas _), dens_conj,
    ← Measure.map_map (resamp_meas _ e) (lmul_meas _ _)]
  unfold condK law
  rw [sq_gauge_norm]

/-- **Gauge-invariant sector**: gauge-invariant observables have the same conditional expectation. -/
theorem condK_obs (β : ℝ) (t : Site n → SUtwo.El) (U : Config SUtwo n) (e : Edge (Site n))
    (hs : sq U e ≠ 0) (hs' : sq (YM.Lattice.gauge t U) e ≠ 0) (F : Config SUtwo n → ℝ)
    (hF : GaugeInvariant F) (hFm : Measurable F) :
    ∫ q, F q ∂condK β (YM.Lattice.gauge t U) e hs' = ∫ q, F q ∂condK β U e hs := by
  rw [condK_gauge β t U e hs hs',
    integral_map (gauge_resamp_meas t U e hs hs').aemeasurable hFm.aestronglyMeasurable]
  unfold condK law
  rw [Measure.map_map (resamp_meas _ e) (lmul_meas _ _),
    integral_map ((resamp_meas _ e).comp (lmul_meas _ _)).aemeasurable hFm.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => hF t _)

/-! ### Reduction of the frame-coupled sweep -/

theorem gauge_inv (t : Site n → SUtwo.El) (U : Config SUtwo n) :
    YM.Lattice.gauge t (YM.Lattice.gauge (fun x => (t x)⁻¹) U) = U := by
  funext e; simp [YM.Lattice.gauge, mul_assoc]

/-- **The frame-coupled sweep is the aligned shared-noise sweep**:
`fsweep t U' = gauge t (hsweep (gauge t⁻¹ U'))`. -/
theorem fsweep_reduce (t : Site n → SUtwo.El) (U' : Config SUtwo n)
    (steps : List (Edge (Site n) × S3)) :
    fsweep t U' steps = YM.Lattice.gauge t (hsweep (YM.Lattice.gauge (fun x => (t x)⁻¹) U') steps) := by
  conv_lhs => rw [← gauge_inv t U']
  exact fsweep_gauge t _ steps

theorem fsweep_obs_reduce {X : Type*} (F : Config SUtwo n → X) (hF : GaugeInvariant F)
    (t : Site n → SUtwo.El) (U' : Config SUtwo n) (steps : List (Edge (Site n) × S3)) :
    F (fsweep t U' steps) = F (hsweep (YM.Lattice.gauge (fun x => (t x)⁻¹) U') steps) := by
  rw [fsweep_reduce]; exact hF t _

/-- **Interior frames keep the common exterior.** -/
theorem aligned_ext (t : Site n → SUtwo.El) (U U' : Config SUtwo n) (Ext : Set (Edge (Site n)))
    (hExt : ∀ l ∈ Ext, U l = U' l) (ht : ∀ l ∈ Ext, t l.1 = 1 ∧ t (l.1 + step l.2) = 1) :
    ∀ l ∈ Ext, U l = YM.Lattice.gauge (fun x => (t x)⁻¹) U' l := by
  intro l hl
  simp [YM.Lattice.gauge, (ht l hl).1, (ht l hl).2, hExt l hl]

/-! ### The aligned paired block -/

lemma ne_of_le {θ : ℝ} {s : ℍ[ℝ]} (hθ : 0 < θ) (h : θ ≤ ‖s‖) : s ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le hθ h)

lemma aligned_le {θ : ℝ} (t : Site n → SUtwo.El) (U' : Config SUtwo n) (e : Edge (Site n))
    (h : θ ≤ ‖sq U' e‖) : θ ≤ ‖sq (YM.Lattice.gauge (fun x => (t x)⁻¹) U') e‖ := by
  rwa [sq_gauge_norm]

lemma condK_congr (β : ℝ) {U1 U2 : Config SUtwo n} (h : U1 = U2) (e : Edge (Site n))
    (h1 : sq U1 e ≠ 0) (h2 : sq U2 e ≠ 0) : condK β U1 e h1 = condK β U2 e h2 := by
  subst h; rfl

/-- **Aligned paired-block coupling.** For a common exterior `Ext` and any frame `t` trivial on the
exterior endpoints, with `V = gauge t⁻¹ U'`: a coupling of the conditional kernels of `U` and `V` with
the common-exterior signed bound for the pair `(U, V)`, whose second marginal reproduces every
gauge-invariant conditional expectation of the true kernel of `U'`. -/
theorem aligned_kernel (hn : 2 ≤ (n : ℕ)) (U U' : Config SUtwo n) (Ext : Set (Edge (Site n)))
    (hExt : ∀ l ∈ Ext, U l = U' l) (t : Site n → SUtwo.El)
    (ht : ∀ l ∈ Ext, t l.1 = 1 ∧ t (l.1 + step l.2) = 1) (e : Edge (Site n)) {β θ : ℝ}
    (hβ : 0 < β) (hθ : 0 < θ) (hβθ : 1 ≤ β * θ) (hs : θ ≤ ‖sq U e‖) (hs' : θ ≤ ‖sq U' e‖)
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ Γ : Measure (Config SUtwo n × Config SUtwo n),
      Γ.map Prod.fst = condK β U e (ne_of_le hθ hs) ∧
      Γ.map Prod.snd = condK β (YM.Lattice.gauge (fun x => (t x)⁻¹) U') e
        (ne_of_le hθ (aligned_le t U' e hs')) ∧
      ∫⁻ q, ENNReal.ofReal (β * ∑ l, dlink q.1 q.2 l ^ 2) ∂Γ ≤
        ENNReal.ofReal (β * ∑ l ∈ univ.erase e,
            dlink U (YM.Lattice.gauge (fun x => (t x)⁻¹) U') l ^ 2 +
          2 * (β * (bR U (YM.Lattice.gauge (fun x => (t x)⁻¹) U') e ^ 2 +
              3 * bJ U (YM.Lattice.gauge (fun x => (t x)⁻¹) U') Ext e ^ 2) *
              (1 + 2 * (8 * K * ‖sq U e - sq (YM.Lattice.gauge (fun x => (t x)⁻¹) U') e‖ / θ)) +
            12 / θ * (r * (8 * K * ‖sq U e - sq (YM.Lattice.gauge (fun x => (t x)⁻¹) U') e‖ / θ) +
              (2 + r) * Real.exp (-(r / 2)) * K))) ∧
      ∀ F : Config SUtwo n → ℝ, GaugeInvariant F → Measurable F →
        ∫ q, F q ∂(Γ.map Prod.snd) = ∫ q, F q ∂condK β U' e (ne_of_le hθ hs') := by
  obtain ⟨Γ, h1, h2, h3⟩ := pair_kernel_ext hn U (YM.Lattice.gauge (fun x => (t x)⁻¹) U') Ext (aligned_ext t U U' Ext hExt ht) e hβ hθ hβθ
    hs (aligned_le t U' e hs') hr
  refine ⟨Γ, h1, h2, h3, fun F hF hFm => ?_⟩
  rw [h2]
  have hU' : YM.Lattice.gauge t (YM.Lattice.gauge (fun x => (t x)⁻¹) U') = U' := gauge_inv t U'
  have hsg : sq (YM.Lattice.gauge t (YM.Lattice.gauge (fun x => (t x)⁻¹) U')) e ≠ 0 := by rw [hU']; exact ne_of_le hθ hs'
  rw [condK_congr β hU'.symm e (ne_of_le hθ hs') hsg, condK_obs β t _ e _ hsg F hF hFm]

end

end Foundations.Substitutions.WilsonTick.Orient
