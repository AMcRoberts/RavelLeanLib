import Foundations.Substitutions.WilsonTick.FieldContinuumColumnCharge

/-! The full Wilson signed correlation can be estimated by the actual
activation products of its bounded-branching contact routes. -/

namespace Foundations.Substitutions.WilsonTick.Orient
open MeasureTheory YM YM.Lattice YM.Wilson Finset
open Foundations.Spectral.ReplicaCluster
open scoped BigOperators
noncomputable section

variable {n : Side} {G : Gauge}

private theorem pick_replica_continuous (η : Edge (Site n) → Bool) :
    Continuous (fun q : Config G n × Config G n => pickReplica q.1 q.2 η) := by
  apply continuous_pi
  intro e
  cases h : η e
  · simpa [pickReplica, h, Function.comp_def] using (continuous_apply e).comp
      (continuous_fst : Continuous (Prod.fst : Config G n × Config G n → Config G n))
  · simpa [pickReplica, h, Function.comp_def] using (continuous_apply e).comp
      (continuous_snd : Continuous (Prod.snd : Config G n × Config G n → Config G n))

private theorem contact_weight_continuous (β : ℝ) (p : Face (Per n))
    (color : Edge (Site n) → Bool) :
    Continuous (fun q : Config G n × Config G n => pairedPlaquetteWeight β q.1 q.2 p color) := by
  let base := G.continuous_price.comp (continuous_travel (G := G)
    (square p.2.val.1 p.2.val.2) p.1)
  exact Real.continuous_exp.comp
    (((base.comp (pick_replica_continuous color)).add
      (base.comp (pick_replica_continuous (fun e => !color e)))).const_mul (-β))

private theorem contact_activation_continuous (β : ℝ) (p : Face (Per n))
    (color : Edge (Site n) → Bool) :
    Continuous (fun q : Config G n × Config G n => wilsonContactActivation β q.1 q.2 color p) := by
  classical
  let w := fun q : Config G n × Config G n => pairedPlaquetteWeight β q.1 q.2 p color
  have cw : Continuous w := contact_weight_continuous β p color
  have cb : Continuous (fun q : Config G n × Config G n => pairedPlaquetteCommon β q.1 q.2 p) := by
    unfold pairedPlaquetteCommon
    exact Continuous.finset_inf'_apply ⟨fun _ => false, Finset.mem_univ _⟩
      (fun η _ => contact_weight_continuous β p η)
  exact (cw.sub cb).div cw (fun _ => (Real.exp_pos _).ne')

/-- The route sum includes the actual coloring weight, with no
restriction to strong windows or capped plaquettes. -/
def wilsonContactRouteWeight (β : ℝ) (L : ℕ) (left : Finset (Edge (Site n)))
    (U V : Config G n) : ℝ :=
  ∑ η : Edge (Site n) → Bool,
    (∑ w ∈ wilsonChargedContactWords Finset.univ left L,
      ∏ p ∈ w.toFinset, wilsonContactActivation β U V η p) *
      ∏ p, pairedPlaquetteWeight β U V p η

theorem wilson_contact_route_weight_continuous (β : ℝ) (L : ℕ) (left : Finset (Edge (Site n))) :
    Continuous (fun q : Config G n × Config G n => wilsonContactRouteWeight β L left q.1 q.2) := by
  unfold wilsonContactRouteWeight
  exact continuous_finsetSum _ fun η _ =>
    (continuous_finsetSum _ fun w _ =>
      continuous_finsetProd _ fun p _ => contact_activation_continuous β p η).mul
        (continuous_finsetProd _ fun p _ => contact_weight_continuous β p η)

private def replicaColorMap (η : Edge (Site n) → Bool)
    (q : Config G n × Config G n) : Config G n × Config G n :=
  (pickReplica q.1 q.2 η, pickReplica q.1 q.2 (fun e => !η e))

private theorem replica_color_map_continuous (η : Edge (Site n) → Bool) :
    Continuous (replicaColorMap (G := G) η) :=
  (pick_replica_continuous η).prodMk (pick_replica_continuous (fun e => !η e))

private theorem replica_color_average (f : Config G n × Config G n → ℝ) (hf : Continuous f) :
    let μ := (prior G n).prod (prior G n)
    (∫ q, ∑ η : Edge (Site n) → Bool, f (replicaColorMap η q) ∂μ) =
      (Fintype.card (Edge (Site n) → Bool) : ℝ) * ∫ q, f q ∂μ := by
  intro μ
  have eq (η : Edge (Site n) → Bool) :
      replicaColorMap (G := G) η = Replica.exch (Finset.univ.filter (fun e => η e = false)) := by
    funext q
    apply Prod.ext <;> funext e <;> cases h : η e <;>
      simp [replicaColorMap, pickReplica, Replica.exch, h]
  have shift (η : Edge (Site n) → Bool) :
      (∫ q, f (replicaColorMap η q) ∂μ) = ∫ q, f q ∂μ := by
    rw [eq]
    exact Replica.integral_exch _ hf.measurable
  rw [integral_finsetSum (f := fun η q => f (replicaColorMap η q)) Finset.univ
    (fun η _ => (hf.comp (replica_color_map_continuous η)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  exact (Finset.sum_congr rfl (fun η _ => shift η)).trans (by simp)

private theorem contact_route_on_pair
    (β : ℝ) (a : Axis) (origin : Per n) (k L : ℕ)
    (left right : Finset (Edge (Site n))) (initial : ∀ e ∈ left, wilsonTimeDepth a origin e ≤ k)
    (distance : ∀ v ∈ right, L ≤ wilsonTimeDepth a origin v - k)
    (f g : Config G n → ℝ)
    (hf : ∀ X Y, (∀ e ∈ left, X e = Y e) → f X = f Y)
    (hg : ∀ X Y, (∀ e ∈ right, X e = Y e) → g X = g Y)
    {F H : ℝ} (hF : 0 ≤ F) (hH : 0 ≤ H)
    (bf : ∀ U V, |f U - f V| ≤ F) (bg : ∀ U V, |g U - g V| ≤ H)
    (X Y : Config G n) :
    |∑ η, bare β (pickReplica X Y η) * bare β (pickReplica X Y (fun e => !η e)) *
      ((f (pickReplica X Y η) - f (pickReplica X Y (fun e => !η e))) *
        (g (pickReplica X Y η) - g (pickReplica X Y (fun e => !η e))))| ≤
      F * H * wilsonContactRouteWeight β L left X Y := by
  let fp := fun η => f (pickReplica X Y η)
  let gp := fun η => g (pickReplica X Y η)
  have hfp : readsOn left fp := fun η η' eq =>
    hf _ _ fun e he => by simp only [pickReplica, eq e he]
  have hgp : readsOn right gp := fun η η' eq =>
    hg _ _ fun e he => by simp only [pickReplica, eq e he]
  have bound := wilson_local_readout_contact_bound a origin k L β X Y
    left right initial distance fp gp hfp hgp hF hH (fun η => bf _ _) (fun η => bg _ _)
  simpa only [paired_weight_product, fp, gp, signedRead, wilsonContactRouteWeight] using bound

private theorem replica_color_average_abs_le
    (f u : Config G n × Config G n → ℝ) (hf : Continuous f) (hu : Continuous u)
    (bound : ∀ q, |∑ η : Edge (Site n) → Bool, f (replicaColorMap η q)| ≤ u q) :
    let μ := (prior G n).prod (prior G n)
    (Fintype.card (Edge (Site n) → Bool) : ℝ) * |∫ q, f q ∂μ| ≤ ∫ q, u q ∂μ := by
  intro μ
  let S := fun q => ∑ η : Edge (Site n) → Bool, f (replicaColorMap η q)
  have cS : Continuous S :=
    continuous_finsetSum _ fun η _ => hf.comp (replica_color_map_continuous η)
  have intS : Integrable (fun q => |S q|) μ :=
    cS.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have intU : Integrable u μ :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := (abs_integral_le_integral_abs (f := S) (μ := μ)).trans
    (integral_mono intS intU bound)
  have eq : (∫ q, S q ∂μ) = (Fintype.card (Edge (Site n) → Bool) : ℝ) * ∫ q, f q ∂μ :=
    replica_color_average f hf
  rwa [eq, abs_mul, abs_of_nonneg (show 0 ≤ (Fintype.card (Edge (Site n) → Bool) : ℝ) by positivity)] at h

set_option maxHeartbeats 550000 in
set_option backward.isDefEq.respectTransparency false in
/-- Integrating the contact route estimate on the original Wilson
replica law with both endpoints gauge-fixed by a forest. -/
theorem wilson_integrated_contact_route_bound
    (R : Forest n) (β : ℝ) (a : Axis) (origin : Per n) (k L : ℕ)
    (left right : Finset (Edge (Site n)))
    (initial : ∀ e ∈ left, wilsonTimeDepth a origin e ≤ k)
    (distance : ∀ v ∈ right, L ≤ wilsonTimeDepth a origin v - k)
    (f g : Config G n → ℝ) (cf : Continuous f) (cg : Continuous g)
    (invf : GaugeInvariant f) (invg : GaugeInvariant g)
    (hf : ∀ X Y, (∀ e ∈ left, X e = Y e) → f X = f Y)
    (hg : ∀ X Y, (∀ e ∈ right, X e = Y e) → g X = g Y)
    {F H : ℝ} (hF : 0 ≤ F) (hH : 0 ≤ H)
    (bf : ∀ U V, |f U - f V| ≤ F) (bg : ∀ U V, |g U - g V| ≤ H) :
    let μ := (prior G n).prod (prior G n)
    let fix := fixT (G := G) R.T
    (Fintype.card (Edge (Site n) → Bool) : ℝ) *
      |∫ q : Config G n × Config G n, bare β q.1 * bare β q.2 *
        ((f q.1 - f q.2) * (g q.1 - g q.2)) ∂μ| ≤
      (F * H) * ∫ q, wilsonContactRouteWeight β L left (fix q.1) (fix q.2) ∂μ := by
  classical
  intro μ fix
  rw [wilson_pair_tree R β cf cg invf invg]
  let P := Config G n × Config G n
  let W := fun q : P => bare β (fix q.1) * bare β (fix q.2) *
    ((f (fix q.1) - f (fix q.2)) * (g (fix q.1) - g (fix q.2)))
  let color := Edge (Site n) → Bool
  let Q := fun q : P => (fix q.1, fix q.2)
  let raw := fun q : P => wilsonContactRouteWeight β L left q.1 q.2
  let RHS := raw ∘ Q
  have cfix : Continuous fix := by
    apply continuous_pi
    intro e
    by_cases he : e ∈ R.T
    · simpa [fix, fixT, he] using
        (continuous_const : Continuous (fun _ : Config G n => (1 : G.El)))
    · simpa [fix, fixT, he] using (continuous_apply e : Continuous (fun U : Config G n => U e))
  have c₁ := cfix.comp (continuous_fst : Continuous (Prod.fst : P → Config G n))
  have c₂ := cfix.comp (continuous_snd : Continuous (Prod.snd : P → Config G n))
  have cW : Continuous W := by
    change Continuous (fun q : P => bare β (fix q.1) * bare β (fix q.2) *
      ((f (fix q.1) - f (fix q.2)) * (g (fix q.1) - g (fix q.2))))
    exact (((bare_cont β).comp c₁).mul ((bare_cont β).comp c₂)).mul
      (((cf.comp c₁).sub (cf.comp c₂)).mul ((cg.comp c₁).sub (cg.comp c₂)))
  have cQ : Continuous Q := c₁.prodMk c₂
  have cRaw : Continuous raw :=
    wilson_contact_route_weight_continuous (G := G) β L left
  have cR : Continuous RHS := cRaw.comp cQ
  have pBound (q : P) : |∑ η : color, W (replicaColorMap η q)| ≤ F * H * RHS q := by
    have commute (η : color) : fix (pickReplica q.1 q.2 η) = pickReplica (fix q.1) (fix q.2) η := by
      funext e
      by_cases ht : e ∈ R.T <;> cases he : η e <;> simp [fix, fixT, pickReplica, ht,he]
    unfold W replicaColorMap
    simp_rw [commute]
    change _ ≤ F*H*wilsonContactRouteWeight β L left (fix q.1) (fix q.2)
    exact contact_route_on_pair β a origin k L left right initial distance f g hf hg hF hH bf bg
      (fix q.1) (fix q.2)
  have h : (Fintype.card color : ℝ) * |∫ q, W q ∂μ| ≤ ∫ q, F * H * RHS q ∂μ :=
    replica_color_average_abs_le W (fun q => F*H*RHS q) cW (cR.const_mul _) pBound
  rw [integral_const_mul] at h
  exact h

private theorem pair_weight_under_recoloring (β : ℝ) (q : Config G n × Config G n)
    (p : Face (Per n)) (η θ : Edge (Site n) → Bool) :
    let r := replicaColorMap η q
    pairedPlaquetteWeight β r.1 r.2 p θ =
      pairedPlaquetteWeight β q.1 q.2 p (fun e => xor (η e) (θ e)) := by
  have first : pickReplica (replicaColorMap η q).1 (replicaColorMap η q).2 θ =
      pickReplica q.1 q.2 (fun e => xor (η e) (θ e)) := by
    funext e
    cases h : η e <;> cases h' : θ e <;> simp [replicaColorMap, pickReplica, h, h']
  have second : pickReplica (replicaColorMap η q).1 (replicaColorMap η q).2 (fun e => !θ e) =
      pickReplica q.1 q.2 (fun e => !(xor (η e) (θ e))) := by
    funext e
    cases h : η e <;> cases h' : θ e <;> simp [replicaColorMap, pickReplica, h, h']
  simp only [pairedPlaquetteWeight, first, second]

private theorem pair_common_under_recoloring (β : ℝ) (q : Config G n × Config G n)
    (p : Face (Per n)) (η : Edge (Site n) → Bool) :
    let r := replicaColorMap η q
    pairedPlaquetteCommon β r.1 r.2 p = pairedPlaquetteCommon β q.1 q.2 p := by
  classical
  intro r
  apply le_antisymm
  · unfold pairedPlaquetteCommon at ⊢
    apply Finset.le_inf'
    intro θ _
    have h := paired_common_le β r.1 r.2 p (fun e => xor (η e) (θ e))
    rw [pair_weight_under_recoloring β q p η] at h
    have e : (fun e => xor (η e) (xor (η e) (θ e))) = θ := by
      funext e
      cases η e <;> cases θ e <;> rfl
    change pairedPlaquetteCommon β r.1 r.2 p ≤ _
    simpa only [e] using h
  · unfold pairedPlaquetteCommon at ⊢
    apply Finset.le_inf'
    intro θ _
    rw [pair_weight_under_recoloring β q p η]
    exact paired_common_le β q.1 q.2 p _

/-- Evaluate the route cost in the original orientation, weighted by
the two Wilson densities. The color average will recover this exact
weight under integration. -/
def wilsonDirectContactRouteWeight (β : ℝ) (L : ℕ) (left : Finset (Edge (Site n)))
    (q : Config G n × Config G n) : ℝ :=
  (∑ w ∈ wilsonChargedContactWords Finset.univ left L,
    ∏ p ∈ w.toFinset, wilsonContactActivation β q.1 q.2 (fun _ => false) p) *
      (bare β q.1 * bare β q.2)

theorem wilson_direct_contact_route_continuous (β : ℝ) (L : ℕ) (left : Finset (Edge (Site n))) :
    Continuous (wilsonDirectContactRouteWeight (G := G) β L left) := by
  unfold wilsonDirectContactRouteWeight
  exact (continuous_finsetSum _ fun w _ =>
    continuous_finsetProd _ fun p _ => contact_activation_continuous β p (fun _ => false)).mul
    (((bare_cont β).comp continuous_fst).mul ((bare_cont β).comp continuous_snd))

private theorem contact_route_as_color_sum (β : ℝ) (L : ℕ) (left : Finset (Edge (Site n)))
    (q : Config G n × Config G n) :
    wilsonContactRouteWeight β L left q.1 q.2 =
      ∑ η : Edge (Site n) → Bool, wilsonDirectContactRouteWeight β L left (replicaColorMap η q) := by
  have w (p : Face (Per n)) (η : Edge (Site n) → Bool) :
      pairedPlaquetteWeight β (replicaColorMap η q).1 (replicaColorMap η q).2 p (fun _ => false) =
        pairedPlaquetteWeight β q.1 q.2 p η := by
    rw [pair_weight_under_recoloring]
    congr 1
    funext e
    cases Bool.eq_false_or_eq_true (η e) <;> simp [*]
  have a (p : Face (Per n)) (η : Edge (Site n) → Bool) :
      wilsonContactActivation β (replicaColorMap η q).1 (replicaColorMap η q).2 (fun _ => false) p =
        wilsonContactActivation β q.1 q.2 η p := by
    unfold wilsonContactActivation
    rw [w, pair_common_under_recoloring]
  unfold wilsonContactRouteWeight wilsonDirectContactRouteWeight
  simp only [a]
  simp only [replicaColorMap, paired_weight_product]

/-- The summed colors in the route estimate are an exact change of
variables in the product Haar integral, even after fixing a forest. -/
theorem wilson_integrated_contact_route_weight (β : ℝ) (L : ℕ)
    (left T : Finset (Edge (Site n))) :
    let μ := (prior G n).prod (prior G n)
    let fix := fixT (G := G) T
    (∫ q, wilsonContactRouteWeight β L left (fix q.1) (fix q.2) ∂μ) =
      (Fintype.card (Edge (Site n) → Bool) : ℝ) *
        ∫ q, wilsonDirectContactRouteWeight β L left (fix q.1, fix q.2) ∂μ := by
  intro μ fix
  let Q := fun q : Config G n × Config G n => (fix q.1, fix q.2)
  have cfix : Continuous fix := by
    apply continuous_pi
    intro e
    by_cases he : e ∈ T
    · simpa [fix, fixT, he] using
        (continuous_const : Continuous (fun _ : Config G n => (1 : G.El)))
    · simpa [fix, fixT, he] using (continuous_apply e : Continuous (fun U : Config G n => U e))
  have cQ : Continuous Q := (cfix.comp continuous_fst).prodMk (cfix.comp continuous_snd)
  have commute (η : Edge (Site n) → Bool) (q : Config G n × Config G n) :
      replicaColorMap η (Q q) = Q (replicaColorMap η q) := by
    apply Prod.ext <;> funext e <;> by_cases ht : e ∈ T <;>
      cases he : η e <;> simp [Q, replicaColorMap, fix, fixT, pickReplica, ht,he]
  change (∫ q, wilsonContactRouteWeight β L left (Q q).1 (Q q).2 ∂μ) = _
  simp_rw [contact_route_as_color_sum β L left, commute]
  exact replica_color_average (fun q => wilsonDirectContactRouteWeight β L left (Q q))
    ((wilson_direct_contact_route_continuous β L left).comp cQ)

/-- A single-orientation Wilson bound. The color cardinality cancels,
leaving only the genuine route products under the gauge-fixed law. -/
theorem wilson_direct_contact_correlation_bound
    (R : Forest n) (β : ℝ) (a : Axis) (origin : Per n) (k L : ℕ)
    (left right : Finset (Edge (Site n)))
    (initial : ∀ e ∈ left, wilsonTimeDepth a origin e ≤ k)
    (distance : ∀ v ∈ right, L ≤ wilsonTimeDepth a origin v - k)
    (f g : Config G n → ℝ) (cf : Continuous f) (cg : Continuous g)
    (invf : GaugeInvariant f) (invg : GaugeInvariant g)
    (hf : ∀ X Y, (∀ e ∈ left, X e = Y e) → f X = f Y)
    (hg : ∀ X Y, (∀ e ∈ right, X e = Y e) → g X = g Y)
    {F H : ℝ} (hF : 0 ≤ F) (hH : 0 ≤ H)
    (bf : ∀ U V, |f U - f V| ≤ F) (bg : ∀ U V, |g U - g V| ≤ H) :
    let μ := (prior G n).prod (prior G n)
    let fix := fixT (G := G) R.T
    |∫ q : Config G n × Config G n, bare β q.1 * bare β q.2 *
        ((f q.1 - f q.2) * (g q.1 - g q.2)) ∂μ| ≤
      (F * H) * ∫ q, wilsonDirectContactRouteWeight β L left (fix q.1, fix q.2) ∂μ := by
  intro μ fix
  have h := wilson_integrated_contact_route_bound R β a origin k L left right initial distance
    f g cf cg invf invg hf hg hF hH bf bg
  dsimp only at h
  rw [wilson_integrated_contact_route_weight β L left R.T] at h
  have pos : 0 < (Fintype.card (Edge (Site n) → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ pos
  calc
    _ ≤ (F*H) * ((Fintype.card (Edge (Site n) → Bool) : ℝ) *
        ∫ q, wilsonDirectContactRouteWeight β L left (fix q.1, fix q.2) ∂μ) := h
    _ = _ := by ring


private theorem wilson_law_real_integral (β : ℝ) (f : Config G n → ℝ) :
    (∫ U, f U ∂(YM.Wilson.law G n β)) = (∫ U, f U * bare β U ∂prior G n) / partition G n β := by
  unfold YM.Wilson.law
  rw [integral_withDensity_eq_integral_toReal_smul (YM.Wilson.weight_meas β)]
  · unfold YM.Wilson.weight
    rw [← integral_div]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun U => by
      change (ENNReal.ofReal (bare β U / partition G n β)).toReal • f U = _
      rw [ENNReal.toReal_ofReal (div_pos (bare_pos β U) (partition_pos (G := G) (n := n) β)).le,
        smul_eq_mul]
      ring
  exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

private theorem replica_integral_is_connected (β : ℝ) (f g : Config G n → ℝ)
    (cf : Continuous f) (cg : Continuous g) :
    let μ := prior G n
    let ρ := YM.Wilson.law G n β
    let Z := partition G n β
    (∫ q : Config G n × Config G n, bare β q.1 * bare β q.2 *
        ((f q.1 - f q.2) * (g q.1 - g q.2)) ∂(μ.prod μ)) =
      2 * Z^2 * ((∫ U, f U * g U ∂ρ) - (∫ U, f U ∂ρ) * ∫ U, g U ∂ρ) := by
  intro μ ρ Z
  let a := fun U => f U * g U * bare β U
  let b := fun U : Config G n => bare β U
  let c := fun U => f U * bare β U
  let d := fun U => g U * bare β U
  have cb : Continuous b := bare_cont β
  have ca : Continuous a := (cf.mul cg).mul cb
  have cc : Continuous c := cf.mul cb
  have cd : Continuous d := cg.mul cb
  have int (v : Config G n → ℝ) (hv : Continuous v) : Integrable v μ :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have eq (q : Config G n × Config G n) :
      bare β q.1 * bare β q.2 * ((f q.1 - f q.2) * (g q.1 - g q.2)) =
        (a q.1 * b q.2 + b q.1 * a q.2) - (c q.1 * d q.2 + d q.1 * c q.2) := by
    unfold a b c d
    ring
  simp_rw [eq]
  rw [integral_sub (f := fun q : Config G n × Config G n => a q.1 * b q.2 + b q.1 * a q.2)
    (g := fun q : Config G n × Config G n => c q.1 * d q.2 + d q.1 * c q.2)
    (((int a ca).mul_prod (int b cb)).add ((int b cb).mul_prod (int a ca)))
    (((int c cc).mul_prod (int d cd)).add ((int d cd).mul_prod (int c cc))),
    integral_add ((int a ca).mul_prod (int b cb)) ((int b cb).mul_prod (int a ca)),
    integral_add ((int c cc).mul_prod (int d cd)) ((int d cd).mul_prod (int c cc))]
  simp only [integral_prod_mul]
  have h₁ : (∫ U, f U * g U ∂ρ) = (∫ U, a U ∂μ) / Z := wilson_law_real_integral β _
  have h₂ : (∫ U, f U ∂ρ) = (∫ U, c U ∂μ) / Z := wilson_law_real_integral β _
  have h₃ : (∫ U, g U ∂ρ) = (∫ U, d U ∂μ) / Z := wilson_law_real_integral β _
  rw [h₁, h₂, h₃, show (∫ U, b U ∂μ) = Z from rfl]
  field_simp [show Z ≠ 0 from (partition_pos β).ne']
  ring


/-- Connected correlation under the normalized Wilson law is bounded
by the route products averaged over two gauge-fixed replicas. The
normalizing partition function is the original Wilson one. -/
theorem wilson_connected_contact_route_bound
    (R : Forest n) (β : ℝ) (a : Axis) (origin : Per n) (k L : ℕ)
    (left right : Finset (Edge (Site n)))
    (initial : ∀ e ∈ left, wilsonTimeDepth a origin e ≤ k)
    (distance : ∀ v ∈ right, L ≤ wilsonTimeDepth a origin v - k)
    (f g : Config G n → ℝ) (cf : Continuous f) (cg : Continuous g)
    (invf : GaugeInvariant f) (invg : GaugeInvariant g)
    (hf : ∀ X Y, (∀ e ∈ left, X e = Y e) → f X = f Y)
    (hg : ∀ X Y, (∀ e ∈ right, X e = Y e) → g X = g Y)
    {F H : ℝ} (hF : 0 ≤ F) (hH : 0 ≤ H)
    (bf : ∀ U V, |f U - f V| ≤ F) (bg : ∀ U V, |g U - g V| ≤ H) :
    let μ := (prior G n).prod (prior G n)
    let fix := fixT (G := G) R.T
    let ρ := YM.Wilson.law G n β
    |(∫ U, f U * g U ∂ρ) - (∫ U, f U ∂ρ) * ∫ U, g U ∂ρ| ≤
      (F*H/2) * ((∫ q, wilsonDirectContactRouteWeight β L left (fix q.1, fix q.2) ∂μ) /
        (partition G n β)^2) := by
  intro μ fix ρ
  let Z := partition G n β
  have hZ : 0 < Z := partition_pos β
  have hb := wilson_direct_contact_correlation_bound R β a origin k L left right initial distance
    f g cf cg invf invg hf hg hF hH bf bg
  dsimp only at hb
  rw [replica_integral_is_connected β f g cf cg, abs_mul,
    abs_of_nonneg (show 0 ≤ 2 * (partition G n β)^2 by positivity)] at hb
  apply le_of_mul_le_mul_left _ (show 0 < 2 * Z^2 by positivity)
  calc
    _ ≤ F*H * ∫ q, wilsonDirectContactRouteWeight β L left (fix q.1, fix q.2) ∂μ := hb
    _ = _ := by
      change _ = 2 * Z^2 * ((F*H/2) * (_ / Z^2))
      field_simp [hZ.ne']


/-- Continuity uses the fixed strip geometry, with all dependence on
the two replicas in the Wilson activation factors. -/
private theorem column_budget_continuous
    (a : Axis) (hn : 2 ≤ n.val) (β s : ℝ) (left : Finset (Edge (Site n)))
    (color : Edge (Site n) → Bool) :
    Continuous (fun q : Config G n × Config G n => wilsonColumnBudget a hn β s left q.1 q.2 color) := by
  let moves := continuumGeometricMoves a hn
  have hm (height : Edge (Site n) → ℝ) (N : ℕ) (x : Edge (Site n)) (last : Option Bool) :
      Continuous (fun q : Config G n × Config G n =>
        columnRouteMass moves (columnTilt height s
          (fun _ k => wilsonContactActivation β q.1 q.2 color k.1)) N x last) := by
    induction N generalizing x last with
    | zero => exact continuous_const
    | succ N ih =>
      apply continuous_const.add
      apply continuous_finsetSum
      intro k _
      apply Continuous.mul _ (ih k.2.1 k.2.2)
      exact (contact_activation_continuous β k.1 color).mul continuous_const
  exact continuous_finsetSum _ (fun e _ => (hm _ _ e _).add (hm _ _ e _))

def wilsonDirectColumnWeight
    (a : Axis) (hn : 2 ≤ n.val) (β s : ℝ) (left : Finset (Edge (Site n)))
    (q : Config G n × Config G n) : ℝ :=
  wilsonColumnBudget a hn β s left q.1 q.2 (fun _ => false) * (bare β q.1 * bare β q.2)

private theorem column_budget_under_recoloring (a : Axis) (hn : 2 ≤ n.val) (β s : ℝ)
    (left : Finset (Edge (Site n))) (q : Config G n × Config G n)
    (color : Edge (Site n) → Bool) :
    wilsonColumnBudget a hn β s left (replicaColorMap color q).1 (replicaColorMap color q).2
        (fun _ => false) =
      wilsonColumnBudget a hn β s left q.1 q.2 color := by
  have h (p : Face (Per n)) :
      wilsonContactActivation β (replicaColorMap color q).1 (replicaColorMap color q).2
        (fun _ => false) p = wilsonContactActivation β q.1 q.2 color p := by
    unfold wilsonContactActivation
    rw [pair_weight_under_recoloring, pair_common_under_recoloring]
    have ec : (fun e => xor (color e) false) = color := by
      funext e
      cases color e <;> rfl
    rw [ec]
  unfold wilsonColumnBudget
  simp_rw [h]

open Classical in
private theorem local_readout_column_charge
    (a : Axis) (hn : 2 ≤ n.val) (β : ℝ) (U V : Config G n)
    (left right : Finset (Edge (Site n))) (L : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (low : ∀ e ∈ left, L ≤ ((e.1 a).val : ℝ))
    (high : ∀ e ∈ left, ((e.1 a).val : ℝ) + L ≤ (n.val : ℝ)-1)
    (far : ∀ e ∈ left, ∀ v ∈ right, ((e.1 a).val : ℝ) + L ≤ ((v.1 a).val : ℝ))
    (f g : Config G n → ℝ)
    (hf : ∀ X Y, (∀ e ∈ left, X e = Y e) → f X = f Y)
    (hg : ∀ X Y, (∀ e ∈ right, X e = Y e) → g X = g Y)
    {F H : ℝ} (hF : 0 ≤ F) (hH : 0 ≤ H)
    (bf : ∀ U V, |f U - f V| ≤ F) (bg : ∀ U V, |g U - g V| ≤ H) :
    let X := fixT (continuumTemporalForest a hn).T U
    let Y := fixT (continuumTemporalForest a hn).T V
    |∑ η : Edge (Site n) → Bool,
      (bare β (pickReplica X Y η) * bare β (pickReplica X Y (fun e => !η e))) *
      ((f (pickReplica X Y η) - f (pickReplica X Y (fun e => !η e))) *
        (g (pickReplica X Y η) - g (pickReplica X Y (fun e => !η e))))| ≤
      (F*H*Real.exp (-s*L)) * ∑ η : Edge (Site n) → Bool,
        wilsonDirectColumnWeight a hn β s left (replicaColorMap η (X,Y)) := by
  intro X Y
  let fp := fun η => f (pickReplica X Y η)
  let gp := fun η => g (pickReplica X Y η)
  have hfp : readsOn left fp := fun η η' eq =>
    hf _ _ fun e he => by simp only [pickReplica, eq e he]
  have hgp : readsOn right gp := fun η η' eq =>
    hg _ _ fun e he => by simp only [pickReplica, eq e he]
  let all := (Finset.univ : Finset (Face (Per n)))
  let w := pairedPlaquetteWeight β X Y
  let base := pairedPlaquetteCommon β X Y
  let R := all.powerset.filter fun A => ∃ v ∈ right, Reached (unmatchedPlaquetteSupport X Y) A left v
  let fee := fun A η => expansionWeight w base all A η
  change |∑ η, (bare β (pickReplica X Y η) * bare β (pickReplica X Y (fun e => !η e))) *
      (signedRead fp η * signedRead gp η)| ≤ _
  simp_rw [← paired_weight_product β X Y]
  rw [reached_correlation (unmatchedPlaquetteSupport X Y) w
    (pairedPlaquette_unmatched_local β X Y) (pairedPlaquette_even β X Y) base all left right hfp hgp]
  change |∑ A ∈ R, ∑ η, fee A η * (signedRead fp η * signedRead gp η)| ≤ _
  rw [Finset.sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro η _
  have nn (A) : 0 ≤ fee A η := expansionWeight_nonneg w base all A η
    (paired_common_nonnegative β X Y) (fun p => paired_common_le β X Y p η)
  calc
    _ ≤ (F*H) * ∑ A ∈ R, fee A η := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro A _
      rw [abs_mul,abs_mul,abs_of_nonneg (nn A),mul_comm (F*H)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (bf _ _) (bg _ _) (abs_nonneg _) hF) (nn A)
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left
        (wilson_torus_column_budget a hn β U V η left right L hs low high far) (mul_nonneg hF hH)).trans_eq ?_
      unfold wilsonDirectColumnWeight
      rw [column_budget_under_recoloring,paired_weight_product]
      simp only [replicaColorMap,mul_assoc]
      rfl

/-- Direct estimate under the original normalized Wilson measure. The
periodic boundary has already been charged by the first-exit event. -/
theorem wilson_connected_column_bound
    (a : Axis) (hn : 2 ≤ n.val) (β : ℝ)
    (left right : Finset (Edge (Site n))) (L : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (low : ∀ e ∈ left, L ≤ ((e.1 a).val : ℝ))
    (high : ∀ e ∈ left, ((e.1 a).val : ℝ) + L ≤ (n.val : ℝ)-1)
    (far : ∀ e ∈ left, ∀ v ∈ right, ((e.1 a).val : ℝ) + L ≤ ((v.1 a).val : ℝ))
    (f g : Config G n → ℝ) (cf : Continuous f) (cg : Continuous g)
    (invf : GaugeInvariant f) (invg : GaugeInvariant g)
    (hf : ∀ X Y, (∀ e ∈ left, X e = Y e) → f X = f Y)
    (hg : ∀ X Y, (∀ e ∈ right, X e = Y e) → g X = g Y)
    {F H : ℝ} (hF : 0 ≤ F) (hH : 0 ≤ H)
    (bf : ∀ U V, |f U - f V| ≤ F) (bg : ∀ U V, |g U - g V| ≤ H) :
    let μ := (prior G n).prod (prior G n)
    let fix := fixT (G := G) (continuumTemporalForest a hn).T
    let ρ := YM.Wilson.law G n β
    |(∫ U, f U * g U ∂ρ) - (∫ U, f U ∂ρ) * ∫ U, g U ∂ρ| ≤
      (F*H/2) * Real.exp (-s*L) * ((∫ q, wilsonDirectColumnWeight a hn β s left (fix q.1, fix q.2)
        ∂μ) / (partition G n β)^2) := by
  classical
  intro μ fix ρ
  let P := Config G n × Config G n
  let Q := fun q : P => (fix q.1,fix q.2)
  let W := fun q : P => bare β q.1 * bare β q.2 *
    ((f q.1 - f q.2) * (g q.1 - g q.2))
  let D := wilsonDirectColumnWeight a hn β s left (G := G)
  have cfix : Continuous fix := by
    apply continuous_pi
    intro e
    by_cases he : e ∈ (continuumTemporalForest a hn).T
    · simpa [fix,fixT,he] using
        (continuous_const : Continuous (fun _ : Config G n => (1 : G.El)))
    · simpa [fix,fixT,he] using (continuous_apply e : Continuous (fun U : Config G n => U e))
  have cQ : Continuous Q := (cfix.comp continuous_fst).prodMk (cfix.comp continuous_snd)
  have cW : Continuous W := ((bare_cont β |>.comp continuous_fst).mul
      ((bare_cont β).comp continuous_snd)).mul
      (((cf.comp continuous_fst).sub (cf.comp continuous_snd)).mul
        ((cg.comp continuous_fst).sub (cg.comp continuous_snd)))
  have cD : Continuous D :=
    (column_budget_continuous a hn β s left _).mul
      (((bare_cont β).comp continuous_fst).mul ((bare_cont β).comp continuous_snd))
  let color := Edge (Site n) → Bool
  have commute (η : color) (q : P) : Q (replicaColorMap η q) = replicaColorMap η (Q q) := by
    apply Prod.ext <;> funext e <;> by_cases ht : e ∈ (continuumTemporalForest a hn).T <;>
      cases he : η e <;> simp [Q,replicaColorMap,fix,fixT,pickReplica,ht,he]
  let C := F*H*Real.exp (-s*L)
  have point (q : P) : |∑ η : color, (W ∘ Q) (replicaColorMap η q)| ≤
      C * ∑ η : color, (D ∘ Q) (replicaColorMap η q) := by
    simp only [Function.comp_apply,commute]
    exact local_readout_column_charge a hn β q.1 q.2 left right L hs low high far
      f g hf hg hF hH bf bg
  have cSum : Continuous (fun q => C * ∑ η : color, (D ∘ Q) (replicaColorMap η q)) :=
    (continuous_finsetSum _ fun η _ => (cD.comp cQ).comp (replica_color_map_continuous η)).const_mul C
  have integrated := replica_color_average_abs_le (W ∘ Q) _ (cW.comp cQ) cSum point
  dsimp only at integrated
  rw [integral_const_mul, replica_color_average (D ∘ Q) (cD.comp cQ)] at integrated
  have cardPos : 0 < (Fintype.card color : ℝ) := by exact_mod_cast Fintype.card_pos
  have reduced : |∫ q, (W ∘ Q) q ∂μ| ≤ C * ∫ q, (D ∘ Q) q ∂μ := by
    apply le_of_mul_le_mul_left _ cardPos
    exact integrated.trans_eq (by ring)
  change |∫ q, bare β (fix q.1) * bare β (fix q.2) *
      ((f (fix q.1) - f (fix q.2)) * (g (fix q.1) - g (fix q.2))) ∂μ| ≤ _ at reduced
  rw [← wilson_pair_tree (continuumTemporalForest a hn) β cf cg invf invg,
    replica_integral_is_connected β f g cf cg, abs_mul,
    abs_of_nonneg (show 0 ≤ 2 * (partition G n β)^2 by positivity)] at reduced
  have hZ := partition_pos (G := G) (n := n) β
  apply le_of_mul_le_mul_left _ (show 0 < 2 * (partition G n β)^2 by positivity)
  refine reduced.trans_eq ?_
  change F*H*Real.exp (-s*L)*_ = _
  field_simp [hZ.ne']
  rfl


end
end Foundations.Substitutions.WilsonTick.Orient
