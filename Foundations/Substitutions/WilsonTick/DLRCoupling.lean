import Foundations.Substitutions.WilsonTick.BlockDLR
import Foundations.Substitutions.WilsonTick.CoupledPlaq

/-! The shared-exterior DLR coupling, constructed, and the unconditional coupled block inequality.

`Γ_B`: draw `W` from the Wilson measure and two interiors `U, V` independently from the normalized
block-conditional law given the exterior of `W`; output `(merge B W U, merge B W V)`. Concretely
`Γ_B = map ψ (prior³.withDensity ρ)`, `ψ(W,U,V) = (merge B W U, merge B W V)`,
`ρ = bare(W) bare(merge W U) bare(merge W V) / (Z · Z_B(W)²)`.

* `Γint`: `∫ G dΓ_B = ∫_W ∫_U ∫_V G(ψ) ρ`.
* `Γ_shared`: the two replicas agree off `B` (shared exterior), everywhere on the support.
* `Γ_marg`: `∫ f(z.1) dΓ_B = ∫ f dμ_β` (first marginal is the actual Wilson measure, `block_dlr`).
* `Γ_prob`: `Γ_B` is a probability measure.
* `Γ_inv`: `∫ G(gauge_x(g) z.1, z.2) dΓ_B = ∫ G dΓ_B` for interior `x` (`cond_gauge_inv`).
* `Γ_squared_loss`: the replica squared difference is twice the block conditional variance.
* `dlr_block`: for plaquettes `P_B` with interior base corners,
  `E_{Γ_B}[(Σ_{p ∈ P_B} ⟨F_p(V), F_p(U)⟩)²] ≤ 48 |P_B| R(β)`, `R(β) = (96 + 4 log 8π + 6 log β)/β`,
  unconditionally, independent of the torus size.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge
open scoped Real ENNReal

noncomputable section

set_option autoImplicit false

variable {n : Side}

local notation "Cf" => Config SUtwo n

/-- The density of the coupling. -/
def rhoB (β : ℝ) (B : Finset (Edge (Site n))) (w : Cf × (Cf × Cf)) : ℝ :=
  bare β w.1 / (partition SUtwo n β * ZB β B w.1 ^ 2) *
    (bare β (merge B w.1 w.2.1) * bare β (merge B w.1 w.2.2))

/-- The output map. -/
def psiB (B : Finset (Edge (Site n))) (w : Cf × (Cf × Cf)) : Cf × Cf :=
  (merge B w.1 w.2.1, merge B w.1 w.2.2)

/-- The shared-exterior DLR coupling. -/
def GammaB (β : ℝ) (B : Finset (Edge (Site n))) : Measure (Cf × Cf) :=
  (((prior SUtwo n).prod ((prior SUtwo n).prod (prior SUtwo n))).withDensity
    fun w => ENNReal.ofReal (rhoB β B w)).map (psiB B)

lemma rhoB_cont (β : ℝ) (B : Finset (Edge (Site n))) : Continuous (rhoB (n := n) β B) := by
  unfold rhoB
  have hZc : Continuous fun w : Cf × (Cf × Cf) => partition SUtwo n β * ZB β B w.1 ^ 2 :=
    continuous_const.mul (((ZB_cont β B).comp continuous_fst).pow 2)
  refine Continuous.mul ?_ ?_
  · exact ((bare_cont β).comp continuous_fst).div hZc fun w => by
      have h1 : 0 < partition SUtwo n β := partition_pos β
      have h2 := ZB_pos β B w.1
      positivity
  · exact ((bare_cont β).comp ((merge_cont B).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).mul
      ((bare_cont β).comp ((merge_cont B).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))

lemma rhoB_nonneg (β : ℝ) (B : Finset (Edge (Site n))) (w : Cf × (Cf × Cf)) : 0 ≤ rhoB β B w := by
  unfold rhoB
  have h1 : 0 < partition SUtwo n β := partition_pos β
  have h2 := ZB_pos β B w.1
  exact mul_nonneg (div_nonneg (bare_pos β _).le (mul_pos h1 (pow_pos h2 2)).le)
    (mul_nonneg (bare_pos β _).le (bare_pos β _).le)

lemma psiB_cont (B : Finset (Edge (Site n))) : Continuous (psiB (n := n) B) :=
  ((merge_cont B).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
    ((merge_cont B).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

/-- Integrals against the coupling. -/
theorem Γint (β : ℝ) (B : Finset (Edge (Site n))) {G : Cf × Cf → ℝ} (hG : Continuous G) :
    ∫ z, G z ∂GammaB β B = ∫ W, ∫ U, ∫ V, G (merge B W U, merge B W V) * rhoB β B (W, (U, V))
      ∂prior SUtwo n ∂prior SUtwo n ∂prior SUtwo n := by
  unfold GammaB
  rw [integral_map (psiB_cont B).measurable.aemeasurable hG.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul ((rhoB_cont β B).measurable.ennreal_ofReal)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hc : Continuous fun w : Cf × (Cf × Cf) => G (psiB B w) * rhoB β B w := (hG.comp (psiB_cont B)).mul (rhoB_cont β B)
  have e : ∀ w : Cf × (Cf × Cf), (ENNReal.ofReal (rhoB β B w)).toReal • G (psiB B w) = G (psiB B w) * rhoB β B w :=
    fun w => by rw [ENNReal.toReal_ofReal (rhoB_nonneg β B w), smul_eq_mul, mul_comm]
  simp_rw [e]
  have i1 : Integrable (fun w : Cf × (Cf × Cf) => G (psiB B w) * rhoB β B w)
      ((prior SUtwo n).prod ((prior SUtwo n).prod (prior SUtwo n))) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ i1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  have i2 : Integrable (fun q : Cf × Cf => G (psiB B (W, q)) * rhoB β B (W, q))
      ((prior SUtwo n).prod (prior SUtwo n)) :=
    (hc.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact integral_prod _ i2

/-- The two replicas share the exterior. -/
theorem Γ_shared (B : Finset (Edge (Site n))) (w : Cf × (Cf × Cf)) (e : Edge (Site n)) (he : e ∉ B) :
    (psiB B w).1 e = (psiB B w).2 e := by
  classical
  simp [psiB, merge, he]

lemma inner_V (β : ℝ) (B : Finset (Edge (Site n))) (W : Cf) {f : Cf → ℝ} (_hf : Continuous f) :
    ∫ U, ∫ V, f (merge B W U) * rhoB β B (W, (U, V)) ∂prior SUtwo n ∂prior SUtwo n =
      bare β W / (partition SUtwo n β * ZB β B W) *
        ∫ U, f (merge B W U) * bare β (merge B W U) ∂prior SUtwo n := by
  have hZB := ZB_pos β B W
  have e1 : ∀ U, ∫ V, f (merge B W U) * rhoB β B (W, (U, V)) ∂prior SUtwo n =
      bare β W / (partition SUtwo n β * ZB β B W) * (f (merge B W U) * bare β (merge B W U)) := fun U => by
    simp only [rhoB]
    rw [show (fun V => f (merge B W U) * (bare β W / (partition SUtwo n β * ZB β B W ^ 2) *
        (bare β (merge B W U) * bare β (merge B W V)))) = fun V =>
        (f (merge B W U) * (bare β W / (partition SUtwo n β * ZB β B W ^ 2)) * bare β (merge B W U)) *
          bare β (merge B W V) from funext fun V => by ring, integral_const_mul]
    change _ * ZB β B W = _
    field_simp
  simp_rw [e1]
  rw [integral_const_mul]

/-- **First marginal is the actual Wilson measure.** -/
theorem Γ_marg (β : ℝ) (B : Finset (Edge (Site n))) {f : Cf → ℝ} (hf : Continuous f) :
    ∫ z, f z.1 ∂GammaB β B = ∫ U, f U ∂wmeas β := by
  rw [Γint β B (G := fun z => f z.1) (hf.comp continuous_fst), integral_wmeas β hf, block_dlr β B hf]
  rw [show (∫ W, (∫ U, f (merge B W U) * bare β (merge B W U) ∂prior SUtwo n) / ZB β B W * bare β W
      ∂prior SUtwo n) / partition SUtwo n β = ∫ W, bare β W / (partition SUtwo n β * ZB β B W) *
        ∫ U, f (merge B W U) * bare β (merge B W U) ∂prior SUtwo n ∂prior SUtwo n by
    rw [← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    have := ZB_pos β B W
    have : 0 < partition SUtwo n β := partition_pos β
    field_simp]
  exact integral_congr_ae (Filter.Eventually.of_forall fun W => inner_V β B W hf)

instance GammaB_finite (β : ℝ) (B : Finset (Edge (Site n))) : IsFiniteMeasure (GammaB (n := n) β B) := by
  unfold GammaB
  have : IsFiniteMeasure (((prior SUtwo n).prod ((prior SUtwo n).prod (prior SUtwo n))).withDensity
      fun w => ENNReal.ofReal (rhoB β B w)) :=
    isFiniteMeasure_withDensity_ofReal ((rhoB_cont β B).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).2
  infer_instance

theorem Γ_prob (β : ℝ) (B : Finset (Edge (Site n))) : IsProbabilityMeasure (GammaB (n := n) β B) := by
  have := wmeas_prob (n := n) β
  constructor
  have h : ∫ _z, (1 : ℝ) ∂GammaB (n := n) β B = ∫ _U, (1 : ℝ) ∂wmeas (n := n) β :=
    Γ_marg (n := n) β B (f := fun _ => (1 : ℝ)) continuous_const
  rw [integral_const, integral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    show (wmeas (n := n) β).real Set.univ = 1 from probReal_univ] at h
  rw [← ENNReal.ofReal_toReal (measure_ne_top (GammaB β B) Set.univ)]
  rw [show (GammaB (n := n) β B Set.univ).toReal = (GammaB (n := n) β B).real Set.univ from rfl, h,
    ENNReal.ofReal_one]

/-- **Interior gauge invariance of the coupling** (first replica rotated alone). -/
theorem Γ_inv (β : ℝ) (B : Finset (Edge (Site n))) {x : Site n} (hx : Interior B x) (g : SUtwo.El)
    {G : Cf × Cf → ℝ} (hG : Continuous G) :
    ∫ z, G (YM.Lattice.gauge (siteG x g) z.1, z.2) ∂GammaB β B = ∫ z, G z ∂GammaB β B := by
  have hgc : Continuous (YM.Lattice.gauge (siteG x g) : Cf → Cf) :=
    continuous_pi fun e => by
      show Continuous fun U : Cf => siteG x g e.1 * U e * (siteG x g (e.1 + step e.2))⁻¹
      exact (continuous_const.mul (continuous_apply e)).mul continuous_const
  have hG' : Continuous fun z : Cf × Cf => G (YM.Lattice.gauge (siteG x g) z.1, z.2) :=
    hG.comp ((hgc.comp continuous_fst).prodMk continuous_snd)
  rw [Γint β B hG', Γint β B hG]
  refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  dsimp only
  have hcU : ∀ (H : Cf × Cf → ℝ), Continuous H →
      Continuous (Function.uncurry fun (U V : Cf) => H (merge B W U, merge B W V) * rhoB β B (W, (U, V))) :=
    fun H hH => (hH.comp (((merge_cont B).comp (continuous_const.prodMk continuous_fst)).prodMk
      ((merge_cont B).comp (continuous_const.prodMk continuous_snd)))).mul
      ((rhoB_cont β B).comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
  rw [integral_integral_swap ((hcU _ hG').integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_integral_swap ((hcU _ hG).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  have e1 : ∀ (H : Cf → ℝ) (U : Cf), H (merge B W U) * rhoB β B (W, (U, V)) =
      (bare β W / (partition SUtwo n β * ZB β B W ^ 2) * bare β (merge B W V)) *
        (H (merge B W U) * bare β (merge B W U)) := fun H U => by simp only [rhoB]; ring
  have hF : Continuous fun Y : Cf => G (Y, merge B W V) :=
    hG.comp (continuous_id.prodMk continuous_const)
  have h1 := e1 (fun Y => G (YM.Lattice.gauge (siteG x g) Y, merge B W V))
  have h2 := e1 (fun Y => G (Y, merge B W V))
  simp_rw [h1, h2, integral_const_mul]
  congr 1
  exact cond_gauge_inv β B hx g W hF

/-- The conditional mean over a block, with the exterior kept fixed. -/
def blockMean (β : ℝ) (B : Finset (Edge (Site n))) (f : Cf → ℝ) (W : Cf) : ℝ :=
  (∫ U, f (merge B W U) * bare β (merge B W U) ∂prior SUtwo n) / ZB β B W

lemma blockMean_cont (β : ℝ) (B : Finset (Edge (Site n))) {f : Cf → ℝ} (hf : Continuous f) :
    Continuous (blockMean β B f) :=
  (param_cont ((hf.comp (merge_cont B)).mul ((bare_cont β).comp (merge_cont B)))).div
    (ZB_cont β B) fun W => (ZB_pos β B W).ne'

lemma blockMean_merge (β : ℝ) (B : Finset (Edge (Site n))) (f : Cf → ℝ) (W V : Cf) :
    blockMean β B f (merge B W V) = blockMean β B f W := by
  simp only [blockMean, merge_idem, ZB_ext]

lemma blockMean_one (β : ℝ) (B : Finset (Edge (Site n))) (W : Cf) :
    blockMean β B (fun _ => 1) W = 1 := by
  simp only [blockMean, one_mul]
  change ZB β B W / ZB β B W = 1
  exact div_self (ZB_pos β B W).ne'

/-- Conditional independence of the two interiors gives the scalar cross moment. -/
theorem Γ_mul (β : ℝ) (B : Finset (Edge (Site n))) {f g : Cf → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    ∫ z, f z.1 * g z.2 ∂GammaB β B =
      ∫ W, blockMean β B f W * blockMean β B g W ∂wmeas β := by
  rw [Γint β B (G := fun z => f z.1 * g z.2) ((hf.comp continuous_fst).mul (hg.comp continuous_snd)),
    integral_wmeas β (f := fun W => blockMean β B f W * blockMean β B g W)
      ((blockMean_cont β B hf).mul (blockMean_cont β B hg)),
    ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  have hz := (ZB_pos β B W).ne'
  have hp := (partition_pos (G := SUtwo) (n := n) β).ne'
  have e : ∀ U V, f (merge B W U) * g (merge B W V) * rhoB β B (W, (U, V)) =
      ((bare β W / (partition SUtwo n β * ZB β B W ^ 2)) *
        (f (merge B W U) * bare β (merge B W U))) *
        (g (merge B W V) * bare β (merge B W V)) := fun U V => by
    simp only [rhoB]
    ring
  simp_rw [e, integral_const_mul]
  rw [integral_mul_const, integral_const_mul]
  unfold blockMean
  field_simp

/-- The second marginal is the same Wilson law, by conditional independence and DLR. -/
theorem Γ_marg_snd (β : ℝ) (B : Finset (Edge (Site n))) {f : Cf → ℝ} (hf : Continuous f) :
    ∫ z, f z.2 ∂GammaB β B = ∫ U, f U ∂wmeas β := by
  have h := Γ_mul β B (f := fun _ => (1 : ℝ)) continuous_const hf
  simp only [one_mul, blockMean_one] at h
  rw [h, integral_wmeas β (blockMean_cont β B hf), integral_wmeas β hf, block_dlr β B hf]
  rfl

/-- An exterior-measurable factor can be pulled out of the conditional mean. -/
lemma blockMean_mul_exterior (β : ℝ) (B : Finset (Edge (Site n))) (f g : Cf → ℝ)
    (hg : ∀ W V, g (merge B W V) = g W) (W : Cf) :
    blockMean β B (fun U => f U * g U) W = blockMean β B f W * g W := by
  unfold blockMean
  have e (U : Cf) : f (merge B W U) * g (merge B W U) * bare β (merge B W U) =
      (f (merge B W U) * bare β (merge B W U)) * g W := by
    rw [hg]
    ring
  simp_rw [e, integral_mul_const]
  ring

private theorem integral_square_difference {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f g : X → ℝ) (hf : Integrable (fun x => f x ^ 2) μ)
    (hg : Integrable (fun x => g x ^ 2) μ) (hfg : Integrable (fun x => f x * g x) μ) :
    ∫ x, (f x - g x) ^ 2 ∂μ =
      (∫ x, f x ^ 2 ∂μ) + (∫ x, g x ^ 2 ∂μ) - 2 * ∫ x, f x * g x ∂μ := by
  have e (x : X) : (f x - g x) ^ 2 = f x ^ 2 + g x ^ 2 - 2 * (f x * g x) := by ring
  simp_rw [e]
  rw [integral_sub (f := fun x => f x ^ 2 + g x ^ 2) (g := fun x => 2 * (f x * g x))
    (hf.add hg) (hfg.const_mul 2),
    integral_add (f := fun x => f x ^ 2) (g := fun x => g x ^ 2) hf hg, integral_const_mul]

/-- The shared-exterior coupling measures the exact squared loss of the block mean. -/
theorem Γ_squared_loss (β : ℝ) (B : Finset (Edge (Site n))) {f : Cf → ℝ} (hf : Continuous f) :
    ∫ z, (f z.1 - f z.2) ^ 2 ∂GammaB β B =
      2 * ∫ W, (f W - blockMean β B f W) ^ 2 ∂wmeas β := by
  let m := blockMean β B f
  have hm : Continuous m := blockMean_cont β B hf
  have hfm : ∫ W, f W * m W ∂wmeas β = ∫ W, m W * m W ∂wmeas β := by
    rw [integral_wmeas β (f := fun W => f W * m W) (hf.mul hm),
      integral_wmeas β (f := fun W => m W * m W) (hm.mul hm)]
    congr 1
    rw [block_dlr β B (F := fun W => f W * m W) (hf.mul hm)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun W => congrArg (· * bare β W)
      (blockMean_mul_exterior β B f m (blockMean_merge β B f) W)
  let γ : Measure (Cf × Cf) := GammaB β B
  let μ : Measure Cf := wmeas β
  have il {h : Cf × Cf → ℝ} (hc : Continuous h) : Integrable h γ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ir {h : Cf → ℝ} (hc : Continuous h) : Integrable h μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf₁ : Continuous fun z : Cf × Cf => f z.1 := hf.comp continuous_fst
  have hf₂ : Continuous fun z : Cf × Cf => f z.2 := hf.comp continuous_snd
  have hl := integral_square_difference γ (fun z => f z.1) (fun z => f z.2)
    (il (hf₁.pow 2)) (il (hf₂.pow 2)) (il (hf₁.mul hf₂))
  have hr := integral_square_difference μ f m (ir (hf.pow 2)) (ir (hm.pow 2)) (ir (hf.mul hm))
  have h₁ := Γ_marg β B (f := fun W => f W ^ 2) (hf.pow 2)
  have h₂ := Γ_marg_snd β B (f := fun W => f W ^ 2) (hf.pow 2)
  have h₁₂ := Γ_mul β B hf hf
  change (∫ z, (f z.1 - f z.2) ^ 2 ∂γ) = 2 * ∫ W, (f W - m W) ^ 2 ∂μ
  change (∫ z, f z.1 ^ 2 ∂γ) = ∫ W, f W ^ 2 ∂μ at h₁
  change (∫ z, f z.2 ^ 2 ∂γ) = ∫ W, f W ^ 2 ∂μ at h₂
  change (∫ z, f z.1 * f z.2 ∂γ) = ∫ W, m W * m W ∂μ at h₁₂
  change (∫ W, f W * m W ∂μ) = ∫ W, m W * m W ∂μ at hfm
  rw [hl, hr, h₁, h₂, h₁₂, hfm]
  simp_rw [pow_two]
  ring

theorem Γ_map_fst (β : ℝ) (B : Finset (Edge (Site n))) :
    (GammaB β B).map Prod.fst = wmeas β := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
  exact Γ_marg β B f.continuous

theorem Γ_gauge_preserving (β : ℝ) (B : Finset (Edge (Site n))) {x : Site n}
    (hx : Interior B x) (g : SUtwo.El) :
    MeasurePreserving (fun z : Cf × Cf => (YM.Lattice.gauge (siteG x g) z.1, z.2))
      (GammaB β B) (GammaB β B) := by
  have hgc : Continuous (YM.Lattice.gauge (siteG x g) : Cf → Cf) :=
    continuous_pi fun e => by
      show Continuous fun U : Cf => siteG x g e.1 * U e * (siteG x g (e.1 + step e.2))⁻¹
      exact (continuous_const.mul (continuous_apply e)).mul continuous_const
  have hm : Measurable (fun z : Cf × Cf => (YM.Lattice.gauge (siteG x g) z.1, z.2)) :=
    ((hgc.comp continuous_fst).prodMk continuous_snd).measurable
  refine ⟨hm, ?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro G
  rw [integral_map hm.aemeasurable G.continuous.aestronglyMeasurable]
  exact Γ_inv β B hx g G.continuous

/-- The replica plaquette bound for the constructed shared-exterior Wilson coupling. -/
theorem dlr_block {β : ℝ} (hβ : 1 ≤ β) (B : Finset (Edge (Site n)))
    (PB : Finset (Face (Per n))) (hPB : ∀ p ∈ PB, Interior B p.1) :
    ∫ z, (∑ p ∈ PB, apair p z) ^ 2 ∂GammaB β B ≤
      48 * PB.card * ((96 + 4 * Real.log (8 * Real.pi) + 6 * Real.log β) / β) := by
  classical
  let := Γ_prob β B
  let XI := PB.image Prod.fst
  refine coupled_block hβ (GammaB β B) (Γ_map_fst β B) XI ?_ PB ?_
  · intro x hx g
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact Γ_gauge_preserving β B (hPB p hp) g
  · intro p hp
    exact Finset.mem_image_of_mem Prod.fst hp

/-- Wilson expectation of the plaquette coefficient that bounds the mixed tangent map. -/
theorem plaquette_mixed_weight_mean {β : ℝ} (hβ : 1 ≤ β) (p : Face (Per n)) :
    1 - 2 * ((96 + 4 * Real.log (8 * Real.pi) + 6 * Real.log β) / β) ≤
      ∫ U, ((lift (faceValue U p) : ℍ[ℝ]).re) ^ 2 ∂wmeas β := by
  have := wmeas_prob (n := n) β
  have hprice : Continuous fun U : Cf => SUtwo.price (faceValue U p) := face_cont p
  have h := price_wmean hβ p
  have hre (U : Cf) : ((lift (faceValue U p) : ℍ[ℝ]).re) = 1 - SUtwo.price (faceValue U p) := by
    have hp := price_Φ (lift (faceValue U p))
    rw [Φ_lift] at hp
    linarith only [hp]
  have hintegrable {f : Cf → ℝ} (hf : Continuous f) : Integrable f (wmeas β) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlow :
      (∫ U, 1 - 2 * SUtwo.price (faceValue U p) ∂wmeas β) ≤
        ∫ U, (1 - SUtwo.price (faceValue U p)) ^ 2 ∂wmeas β := by
    apply integral_mono (hintegrable (continuous_const.sub (hprice.const_mul 2)))
      (hintegrable ((continuous_const.sub hprice).pow 2))
    intro U
    change 1 - 2 * SUtwo.price (faceValue U p) ≤ (1 - SUtwo.price (faceValue U p)) ^ 2
    nlinarith only [sq_nonneg (SUtwo.price (faceValue U p))]
  rw [integral_sub (f := fun _ : Cf => 1) (g := fun U => 2 * SUtwo.price (faceValue U p))
      (integrable_const 1) (hintegrable (hprice.const_mul 2)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hlow
  simp_rw [hre]
  linarith only [h, hlow]

end

end Foundations.Substitutions.WilsonTick.Orient
