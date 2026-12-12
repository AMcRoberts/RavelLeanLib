import Foundations.Substitutions.WilsonTick.CoupledPlaq

/-! Block-level DLR with the exterior-weighted normalization.

For a block link set `B`, the configuration is split into its exterior (links off `B`) and its interior
(links in `B`). This is the construction underlying the shared-exterior coupling of `CoupledPlaq`
(two interiors drawn independently from the block-conditional law given a common exterior).

* `merge B W U`: `U` on `B`, `W` off `B`; `merge_mp`: `(W, U) ↦ merge B W U` pushes `prior ⊗ prior` to
  `prior` (product Haar); `block_split`: `∫ F dprior = ∫_W ∫_U F(merge B W U)`.
* `ZB β B W = ∫_U bare_β(merge B W U) dprior(U)`, the block partition function given the exterior of `W`:
  `ZB_cont`, `ZB_pos`, `ZB_ext` (depends only on the exterior).
* `block_dlr`: **block DLR identity**,
  `∫ F · bare dprior = ∫_W [(∫_U F(merge B W U) bare(merge B W U)) / ZB(W)] · bare(W) dprior(W)`:
  the Wilson expectation is the Wilson average over exteriors of the normalized block-conditional
  expectation.
* `Interior`, `gauge_merge`, `cond_gauge_inv`: the normalized block-conditional law is invariant under
  gauge rotations at interior sites, the property required of the coupling in `CoupledPlaq`.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge
open scoped Real

noncomputable section

set_option autoImplicit false

variable {n : Side}

open Classical in
/-- The configuration equal to `U` on the block and to `W` off it. -/
def merge (B : Finset (Edge (Site n))) (W U : Config SUtwo n) : Config SUtwo n :=
  fun e => if e ∈ B then U e else W e

lemma merge_cont (B : Finset (Edge (Site n))) :
    Continuous fun q : Config SUtwo n × Config SUtwo n => merge B q.1 q.2 := by
  classical
  refine continuous_pi fun e => ?_
  unfold merge
  split_ifs
  · exact (continuous_apply e).comp continuous_snd
  · exact (continuous_apply e).comp continuous_fst

lemma merge_idem (B : Finset (Edge (Site n))) (W V U : Config SUtwo n) :
    merge B (merge B W V) U = merge B W U := by
  classical
  funext e; unfold merge; split_ifs <;> rfl

theorem merge_mp (B : Finset (Edge (Site n))) :
    MeasurePreserving (fun q : Config SUtwo n × Config SUtwo n => merge B q.1 q.2)
      ((prior SUtwo n).prod (prior SUtwo n)) (prior SUtwo n) := by
  classical
  have hm : Measurable fun q : Config SUtwo n × Config SUtwo n => merge B q.1 q.2 := (merge_cont B).measurable
  refine ⟨hm, ?_⟩
  conv_rhs => unfold prior
  refine (Measure.pi_eq (μ := fun _ : Edge (Site n) => SUtwo.probHaar) fun s hs => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun q : Config SUtwo n × Config SUtwo n => merge B q.1 q.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi fun e => if e ∈ B then Set.univ else s e) ×ˢ
        (Set.univ.pi fun e => if e ∈ B then s e else Set.univ) := by
    ext ⟨W, U⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, merge]
    constructor
    · intro h
      refine ⟨fun e => ?_, fun e => ?_⟩ <;> by_cases he : e ∈ B <;> simp [he] <;> simpa [he] using h e
    · rintro ⟨h1, h2⟩ e
      by_cases he : e ∈ B
      · simpa [he] using h2 e
      · simpa [he] using h1 e
  rw [hpre, Measure.prod_prod]
  unfold prior
  rw [Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases he : e ∈ B <;> simp [he]

theorem block_split (B : Finset (Edge (Site n))) {F : Config SUtwo n → ℝ} (hF : Continuous F) :
    ∫ U, F U ∂prior SUtwo n = ∫ W, ∫ U, F (merge B W U) ∂prior SUtwo n ∂prior SUtwo n := by
  have hT := merge_mp (n := n) B
  conv_lhs => rw [← hT.map_eq]
  rw [integral_map hT.measurable.aemeasurable hF.aestronglyMeasurable]
  have hint : Integrable (fun q : Config SUtwo n × Config SUtwo n => F (merge B q.1 q.2))
      ((prior SUtwo n).prod (prior SUtwo n)) :=
    (hF.comp (merge_cont B)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact integral_prod _ hint

/-! ### The block partition function -/

/-- The block partition function given the exterior of `W`. -/
def ZB (β : ℝ) (B : Finset (Edge (Site n))) (W : Config SUtwo n) : ℝ :=
  ∫ U, bare β (merge B W U) ∂prior SUtwo n

/-- Continuity of a parametric integral over the compact configuration space. -/
lemma param_cont {f : Config SUtwo n → Config SUtwo n → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous fun W => ∫ U, f W U ∂prior SUtwo n := by
  have h := continuous_parametric_integral_of_continuous (μ := prior SUtwo n) hf
    (isCompact_univ (X := Config SUtwo n))
  simpa [Measure.restrict_univ] using h

lemma ZB_cont (β : ℝ) (B : Finset (Edge (Site n))) : Continuous (ZB β B) :=
  param_cont ((bare_cont β).comp (merge_cont B))

lemma ZB_pos (β : ℝ) (B : Finset (Edge (Site n))) (W : Config SUtwo n) : 0 < ZB β B W := by
  unfold ZB
  have hc : Continuous fun U : Config SUtwo n => bare β (merge B W U) :=
    (bare_cont β).comp ((merge_cont B).comp (continuous_const.prodMk continuous_id))
  have hint : Integrable (fun U : Config SUtwo n => bare β (merge B W U)) (prior SUtwo n) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply (integral_pos_iff_support_of_nonneg (fun U => (bare_pos β _).le) hint).mpr
  have hs : Function.support (fun U : Config SUtwo n => bare β (merge B W U)) = Set.univ :=
    Set.eq_univ_of_forall fun U => (bare_pos β _).ne'
  simp [hs]

lemma ZB_ext (β : ℝ) (B : Finset (Edge (Site n))) (W V : Config SUtwo n) :
    ZB β B (merge B W V) = ZB β B W := by
  unfold ZB; simp only [merge_idem]

/-! ### The block DLR identity -/

/-- **Block DLR identity with the exterior-weighted normalization.** -/
theorem block_dlr (β : ℝ) (B : Finset (Edge (Site n))) {F : Config SUtwo n → ℝ} (hF : Continuous F) :
    ∫ U, F U * bare β U ∂prior SUtwo n =
      ∫ W, (∫ U, F (merge B W U) * bare β (merge B W U) ∂prior SUtwo n) / ZB β B W * bare β W
        ∂prior SUtwo n := by
  set N : Config SUtwo n → ℝ := fun W => ∫ U, F (merge B W U) * bare β (merge B W U) ∂prior SUtwo n
  have hNc : Continuous N := param_cont ((hF.comp (merge_cont B)).mul ((bare_cont β).comp (merge_cont B)))
  have hNext : ∀ W V, N (merge B W V) = N W := fun W V => by simp only [N, merge_idem]
  set H : Config SUtwo n → ℝ := fun W => N W / ZB β B W
  have hHc : Continuous H := hNc.div (ZB_cont β B) fun W => (ZB_pos β B W).ne'
  have hHext : ∀ W V, H (merge B W V) = H W := fun W V => by simp only [H, hNext, ZB_ext]
  -- left side: split and recombine
  have hL : ∫ U, F U * bare β U ∂prior SUtwo n = ∫ W, N W ∂prior SUtwo n :=
    block_split B (hF.mul (bare_cont β))
  -- right side: split with an exterior function
  have hR : ∫ W, H W * bare β W ∂prior SUtwo n =
      ∫ W, ∫ V, H (merge B W V) * bare β (merge B W V) ∂prior SUtwo n ∂prior SUtwo n :=
    block_split B (hHc.mul (bare_cont β))
  have hR2 : ∀ W, ∫ V, H (merge B W V) * bare β (merge B W V) ∂prior SUtwo n = N W := fun W => by
    simp_rw [hHext]
    rw [integral_const_mul]
    show N W / ZB β B W * ZB β B W = N W
    rw [div_mul_cancel₀ _ (ZB_pos β B W).ne']
  rw [hL]
  show ∫ W, N W ∂prior SUtwo n = ∫ W, H W * bare β W ∂prior SUtwo n
  rw [hR]
  exact integral_congr_ae (Filter.Eventually.of_forall fun W => (hR2 W).symm)

/-! ### Interior gauge invariance of the block-conditional law -/

/-- `x` is interior to the block: every link with an endpoint at `x` lies in `B`. -/
def Interior (B : Finset (Edge (Site n))) (x : Site n) : Prop :=
  ∀ e : Edge (Site n), (e.1 = x ∨ e.1 + step e.2 = x) → e ∈ B

theorem gauge_merge (B : Finset (Edge (Site n))) {x : Site n} (hx : Interior B x) (g : SUtwo.El)
    (W U : Config SUtwo n) :
    YM.Lattice.gauge (siteG x g) (merge B W U) = merge B W (YM.Lattice.gauge (siteG x g) U) := by
  classical
  funext e
  simp only [YM.Lattice.gauge, merge]
  by_cases he : e ∈ B
  · simp [he]
  · have h1 : e.1 ≠ x := fun h => he (hx e (Or.inl h))
    have h2 : e.1 + step e.2 ≠ x := fun h => he (hx e (Or.inr h))
    simp [he, siteG, h1, h2]

/-- **Interior gauge invariance of the normalized block-conditional law**: for an interior site `x`,
`∫_U F(gauge_x(g)(merge W U)) bare(merge W U) = ∫_U F(merge W U) bare(merge W U)` for every exterior `W`. -/
theorem cond_gauge_inv (β : ℝ) (B : Finset (Edge (Site n))) {x : Site n} (hx : Interior B x)
    (g : SUtwo.El) (W : Config SUtwo n) {F : Config SUtwo n → ℝ} (hF : Continuous F) :
    ∫ U, F (YM.Lattice.gauge (siteG x g) (merge B W U)) * bare β (merge B W U) ∂prior SUtwo n =
      ∫ U, F (merge B W U) * bare β (merge B W U) ∂prior SUtwo n := by
  set Φ : Config SUtwo n → ℝ := fun V => F (merge B W V) * bare β (merge B W V)
  have hΦ : Continuous Φ := (hF.comp ((merge_cont B).comp (continuous_const.prodMk continuous_id))).mul
    ((bare_cont β).comp ((merge_cont B).comp (continuous_const.prodMk continuous_id)))
  have hpt : ∀ U, F (YM.Lattice.gauge (siteG x g) (merge B W U)) * bare β (merge B W U) =
      Φ (YM.Lattice.gauge (siteG x g) U) := fun U => by
    simp only [Φ]
    rw [← gauge_merge B hx g W U, bare_gauge]
  simp_rw [hpt]
  have hT := gauge_mp (n := n) (siteG x g)
  calc ∫ U, Φ (YM.Lattice.gauge (siteG x g) U) ∂prior SUtwo n
      = ∫ V, Φ V ∂(Measure.map (YM.Lattice.gauge (siteG x g) : Config SUtwo n → Config SUtwo n)
          (prior SUtwo n)) := (integral_map hT.measurable.aemeasurable hΦ.aestronglyMeasurable).symm
    _ = ∫ V, Φ V ∂prior SUtwo n := by rw [hT.map_eq]

end

end Foundations.Substitutions.WilsonTick.Orient
