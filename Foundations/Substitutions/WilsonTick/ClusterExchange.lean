import Foundations.Spectral.ReplicaCluster
import Foundations.Substitutions.WilsonTick.BlockDLR
import Foundations.Substitutions.WilsonTick.Replica
import Foundations.Substitutions.WilsonTick.Tree
import YM.Slice.Hamilton

/-! Local paired Wilson weights for the component-exchange expansion. -/

namespace Foundations.Substitutions.WilsonTick.Orient

open Finset YM YM.Lattice YM.Wilson
open Foundations.Spectral.ReplicaCluster
open MeasureTheory YM.Next.Foundations

noncomputable section

variable {G : Gauge} {n : Side}

def pickReplica (U V : Config G n) (η : Edge (Site n) → Bool) : Config G n :=
  fun e => if η e then V e else U e

def plaquetteSupport (p : Face (Per n)) : Finset (Edge (Site n)) :=
  Finset.univ.image (flink p)

def pairedPlaquetteWeight (β : ℝ) (U V : Config G n) (p : Face (Per n))
    (η : Edge (Site n) → Bool) : ℝ :=
  Real.exp (-β * (G.price (faceValue (pickReplica U V η) p) +
    G.price (faceValue (pickReplica U V (fun v => !η v)) p)))

lemma faceValue_of_agree {U V : Config G n} (p : Face (Per n))
    (h : ∀ e ∈ plaquetteSupport p, U e = V e) :
    faceValue U p = faceValue V p := by
  have h' (k : Fin 4) := h (flink p k) (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  obtain ⟨h₀, h₁, h₂, h₃⟩ := flink_vals p
  rw [faceValue, faceValue, Slice.square_val, Slice.square_val]
  rw [← h₀, ← h₁, ← h₂, ← h₃]
  rw [h' 0, h' 1, h' 2, h' 3]

theorem pairedPlaquette_local (β : ℝ) (U V : Config G n) :
    Local plaquetteSupport (pairedPlaquetteWeight β U V) := by
  intro p η θ h
  unfold pairedPlaquetteWeight
  rw [faceValue_of_agree (U := pickReplica U V η) (V := pickReplica U V θ) p
      (fun e he => by simp only [pickReplica, h e he]),
    faceValue_of_agree (U := pickReplica U V (fun v => !η v))
      (V := pickReplica U V (fun v => !θ v)) p (fun e he => by simp only [pickReplica, h e he])]

/-- A matched link cannot carry a replica distinction across a cut. -/
def unmatchedPlaquetteSupport (U V : Config G n) (p : Face (Per n)) : Finset (Edge (Site n)) := by
  classical
  exact (plaquetteSupport p).filter fun e => U e ≠ V e

theorem pairedPlaquette_unmatched_local (β : ℝ) (U V : Config G n) :
    Local (unmatchedPlaquetteSupport U V) (pairedPlaquetteWeight β U V) := by
  classical
  intro p η θ h
  have same (e) (he : e ∈ plaquetteSupport p) :
      pickReplica U V η e = pickReplica U V θ e ∧
        pickReplica U V (fun v => !η v) e = pickReplica U V (fun v => !θ v) e := by
    by_cases hUV : U e = V e
    · simp [pickReplica, hUV]
    · have hh := h e (Finset.mem_filter.mpr ⟨he, hUV⟩)
      simp only [pickReplica, hh, and_self]
  unfold pairedPlaquetteWeight
  rw [faceValue_of_agree p (fun e he => (same e he).1),
    faceValue_of_agree p (fun e he => (same e he).2)]

theorem pairedPlaquette_even (β : ℝ) (U V : Config G n) :
    Foundations.Spectral.ReplicaCluster.Even (pairedPlaquetteWeight β U V) := by
  intro p η
  simp only [pairedPlaquetteWeight, Bool.not_not, add_comm]

/-- A common weight available to every coloring of a plaquette pair. -/
theorem pairedPlaquette_bounds {β : ℝ} (hβ : 0 ≤ β) (U V : Config G n) (p : Face (Per n))
    (η : Edge (Site n) → Bool) :
    Real.exp (-4 * β) ≤ pairedPlaquetteWeight β U V p η ∧
      pairedPlaquetteWeight β U V p η ≤ 1 := by
  have h₁ := G.price_range (faceValue (pickReplica U V η) p)
  have h₂ := G.price_range (faceValue (pickReplica U V (fun v => !η v)) p)
  unfold pairedPlaquetteWeight
  constructor
  · apply Real.exp_le_exp.mpr
    nlinarith [h₁.2, h₂.2]
  · rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (add_nonneg h₁.1 h₂.1)

theorem pairedPlaquette_activation_bound {β : ℝ} (hβ : 0 ≤ β) (U V : Config G n)
    (p : Face (Per n)) (η : Edge (Site n) → Bool) :
    (pairedPlaquetteWeight β U V p η - Real.exp (-4 * β)) /
      pairedPlaquetteWeight β U V p η ≤ 1 - Real.exp (-4 * β) := by
  have hb := pairedPlaquette_bounds hβ U V p η
  have hp : 0 < pairedPlaquetteWeight β U V p η := (Real.exp_pos _).trans_le hb.1
  rw [sub_div, div_self hp.ne']
  have h := (le_div_iff₀ hp).mpr
    (mul_le_of_le_one_right (Real.exp_pos (-4 * β)).le hb.2)
  linarith only [h]

/-- Common part for all local colorings of the same pair of plaquettes. -/
def pairedPlaquetteCommon (β : ℝ) (U V : Config G n) (p : Face (Per n)) : ℝ := by
  classical
  exact (Finset.univ : Finset (Edge (Site n) → Bool)).inf' ⟨fun _ => false, Finset.mem_univ _⟩
    (pairedPlaquetteWeight β U V p)

theorem paired_common_le (β : ℝ) (U V : Config G n) (p : Face (Per n))
    (η : Edge (Site n) → Bool) :
    pairedPlaquetteCommon β U V p ≤ pairedPlaquetteWeight β U V p η := by
  unfold pairedPlaquetteCommon
  exact Finset.inf'_le _ (Finset.mem_univ _)

theorem paired_common_nonnegative (β : ℝ) (U V : Config G n) (p : Face (Per n)) :
    0 ≤ pairedPlaquetteCommon β U V p := by
  unfold pairedPlaquetteCommon
  exact Finset.le_inf' _ _ fun _ _ => (Real.exp_pos _).le

lemma paired_weight_product (β : ℝ) (U V : Config G n) (η : Edge (Site n) → Bool) :
    (∏ p, pairedPlaquetteWeight β U V p η) =
      bare β (pickReplica U V η) * bare β (pickReplica U V (fun e => !η e)) := by
  unfold pairedPlaquetteWeight bare energy
  rw [← Real.exp_sum, ← Finset.mul_sum, Finset.sum_add_distrib, mul_add, Real.exp_add]

open Classical in
/-- The marked Wilson readouts cancel exactly on all terms where the
maximal active component from the first support misses the second. -/
theorem wilson_reached_readouts (β : ℝ) (U V : Config G n)
    (left right : Finset (Edge (Site n))) (f g : Config G n → ℝ)
    (hf : ∀ X Y, (∀ e ∈ left, X e = Y e) → f X = f Y)
    (hg : ∀ X Y, (∀ e ∈ right, X e = Y e) → g X = g Y) :
    (∑ η : Edge (Site n) → Bool,
      (bare β (pickReplica U V η) * bare β (pickReplica U V (fun e => !η e))) *
        ((f (pickReplica U V η) - f (pickReplica U V (fun e => !η e))) *
          (g (pickReplica U V η) - g (pickReplica U V (fun e => !η e))))) =
      ∑ A ∈ (Finset.univ : Finset (Face (Per n))).powerset.filter
        (fun A => ∃ v ∈ right, Reached (unmatchedPlaquetteSupport U V) A left v),
        ∑ η : Edge (Site n) → Bool,
          expansionWeight (pairedPlaquetteWeight β U V) (pairedPlaquetteCommon β U V)
            Finset.univ A η *
              ((f (pickReplica U V η) - f (pickReplica U V (fun e => !η e))) *
                (g (pickReplica U V η) - g (pickReplica U V (fun e => !η e)))) := by
  classical
  have hF : readsOn left (fun η => f (pickReplica U V η)) := by
    intro η θ agree
    exact hf _ _ fun e he => by simp only [pickReplica, agree e he]
  have hG : readsOn right (fun η => g (pickReplica U V η)) := by
    intro η θ agree
    exact hg _ _ fun e he => by simp only [pickReplica, agree e he]
  simpa only [signedRead, paired_weight_product] using reached_correlation (unmatchedPlaquetteSupport U V)
    (pairedPlaquetteWeight β U V) (pairedPlaquette_unmatched_local β U V) (pairedPlaquette_even β U V)
    (pairedPlaquetteCommon β U V) Finset.univ left right hF hG

open Classical in
/-- Gauge variables drawn for the two sheets are exchanged coordinate by
coordinate. Fixing links to the identity commutes with that exchange.
The reached component uses the configurations with those links fixed. -/
theorem wilson_integrated_reached {β : ℝ} (T left right : Finset (Edge (Site n)))
    {f g : Config G n → ℝ} (hcf : Continuous f) (hcg : Continuous g)
    (hf : ∀ X Y, (∀ e ∈ left, X e = Y e) → f X = f Y)
    (hg : ∀ X Y, (∀ e ∈ right, X e = Y e) → g X = g Y) :
    let μ := (prior G n).prod (prior G n)
    let colors := Edge (Site n) → Bool
    let fix := fixT (G := G) T
    (Fintype.card colors : ℝ) *
      (∫ q : Config G n × Config G n,
        bare β (fix q.1) * bare β (fix q.2) *
          ((f (fix q.1) - f (fix q.2)) * (g (fix q.1) - g (fix q.2))) ∂μ) =
      ∫ q : Config G n × Config G n,
        let U := fix q.1
        let V := fix q.2
        ∑ A ∈ (Finset.univ : Finset (Face (Per n))).powerset.filter
          (fun A => ∃ v ∈ right, Reached (unmatchedPlaquetteSupport U V) A left v),
          ∑ η : colors,
            expansionWeight (pairedPlaquetteWeight β U V) (pairedPlaquetteCommon β U V)
              Finset.univ A η *
              ((f (pickReplica U V η) - f (pickReplica U V (fun e => !η e))) *
                (g (pickReplica U V η) - g (pickReplica U V (fun e => !η e)))) ∂μ := by
  classical
  intro μ colors fix
  let F := fun q : Config G n × Config G n =>
    bare β (fix q.1) * bare β (fix q.2) * ((f (fix q.1) - f (fix q.2)) * (g (fix q.1) - g (fix q.2)))
  have hfix : Continuous fix := by
    apply continuous_pi
    intro e
    by_cases h : e ∈ T
    · simpa [fix, fixT, h] using (continuous_const (y := (1 : G.El))
        : Continuous (fun _ : Config G n => (1 : G.El)))
    · simpa [fix, fixT, h] using (continuous_apply e : Continuous (fun X : Config G n => X e))
  have hfst := hfix.comp (continuous_fst : Continuous (Prod.fst : Config G n × Config G n → Config G n))
  have hsnd := hfix.comp (continuous_snd : Continuous (Prod.snd : Config G n × Config G n → Config G n))
  have hF : Continuous F := ((bare_cont β).comp hfst |>.mul ((bare_cont β).comp hsnd)).mul
    (((hcf.comp hfst).sub (hcf.comp hsnd)).mul ((hcg.comp hfst).sub (hcg.comp hsnd)))
  let crossed := fun (η : colors) (q : Config G n × Config G n) =>
    (pickReplica q.1 q.2 η, pickReplica q.1 q.2 (fun e => !η e))
  have hcross (η : colors) :
      crossed η = Replica.exch (Finset.univ.filter (fun e => η e = false)) := by
    funext q
    apply Prod.ext <;> funext e <;> cases h : η e <;> simp [crossed, pickReplica, Replica.exch, h]
  have hOne (η : colors) :
      Continuous (fun q : Config G n × Config G n => pickReplica q.1 q.2 η) := by
    apply continuous_pi
    intro e
    cases h : η e
    · simpa [pickReplica, h, Function.comp_def] using (continuous_apply e).comp
        (continuous_fst : Continuous (Prod.fst : Config G n × Config G n → Config G n))
    · simpa [pickReplica, h, Function.comp_def] using (continuous_apply e).comp
        (continuous_snd : Continuous (Prod.snd : Config G n × Config G n → Config G n))
  have hcont (η : colors) : Continuous (crossed η) := (hOne η).prodMk (hOne (fun e => !η e))
  have shift (η : colors) : (∫ q, F (crossed η q) ∂μ) = ∫ q, F q ∂μ := by
    rw [hcross]
    exact Replica.integral_exch _ hF.measurable
  have avg : (∫ q, ∑ η : colors, F (crossed η q) ∂μ) =
      (Fintype.card colors : ℝ) * ∫ q, F q ∂μ := by
    rw [integral_finsetSum (f := fun η q => F (crossed η q)) Finset.univ
      (fun η _ => (hF.comp (hcont η)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
    simp_rw [shift]
    simp
  rw [← avg]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun q => ?_
  have comm (η : colors) :
      fix (pickReplica q.1 q.2 η) = pickReplica (fix q.1) (fix q.2) η := by
    funext e
    by_cases ht : e ∈ T <;> cases h : η e <;> simp [fix, fixT, pickReplica, ht, h]
  simp only [F, crossed, comm]
  exact wilson_reached_readouts β (fix q.1) (fix q.2) left right f g hf hg

/-- In the integrated identity the gauge forest can be fixed on both
replicas without changing a physical signed correlation. -/
theorem wilson_pair_tree (R : Forest n) (β : ℝ) {f g : Config G n → ℝ}
    (hcf : Continuous f) (hcg : Continuous g) (hf : GaugeInvariant f) (hg : GaugeInvariant g) :
    let μ := prior G n
    let fix := fixT (G := G) R.T
    (∫ q : Config G n × Config G n,
      bare β q.1 * bare β q.2 * ((f q.1 - f q.2) * (g q.1 - g q.2)) ∂(μ.prod μ)) =
    ∫ q : Config G n × Config G n,
      bare β (fix q.1) * bare β (fix q.2) *
        ((f (fix q.1) - f (fix q.2)) * (g (fix q.1) - g (fix q.2))) ∂(μ.prod μ) := by
  intro μ fix
  have hcfix : Continuous fix := by
    apply continuous_pi
    intro e
    by_cases h : e ∈ R.T
    · simpa [fix, fixT, h] using
        (continuous_const (y := (1 : G.El)) : Continuous (fun _ : Config G n => (1 : G.El)))
    · simpa [fix, fixT, h] using (continuous_apply e : Continuous (fun X : Config G n => X e))
  have dis (F : Config G n → ℝ) (hF : Continuous F) (hgF : GaugeInvariant F) :
      (∫ U, F U * bare β U ∂μ) = ∫ U, F (fix U) * bare β (fix U) ∂μ := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
    exact wilson_tree R β F hgF hF.measurable (fun U => by
      simpa only [Real.norm_eq_abs] using hC U (Set.mem_univ _))
  have fact (k : Config G n → Config G n) (hk : Continuous k) :
      (∫ q : Config G n × Config G n, bare β (k q.1) * bare β (k q.2) *
          ((f (k q.1) - f (k q.2)) * (g (k q.1) - g (k q.2))) ∂(μ.prod μ)) =
        2 * ((∫ U, (f (k U) * g (k U)) * bare β (k U) ∂μ) *
          (∫ U, 1 * bare β (k U) ∂μ) -
        (∫ U, f (k U) * bare β (k U) ∂μ) * ∫ U, g (k U) * bare β (k U) ∂μ) := by
    let a := fun U => (f (k U) * g (k U)) * bare β (k U)
    let b := fun U => 1 * bare β (k U)
    let c := fun U => f (k U) * bare β (k U)
    let d := fun U => g (k U) * bare β (k U)
    have ca : Continuous a := (((hcf.mul hcg).mul (bare_cont β))).comp hk
    have cb : Continuous b := (continuous_const.mul (bare_cont β)).comp hk
    have cc : Continuous c := (hcf.mul (bare_cont β)).comp hk
    have cd : Continuous d := (hcg.mul (bare_cont β)).comp hk
    have int (F H : Config G n → ℝ) (hF : Continuous F) (hH : Continuous H) :
        Integrable (fun q : Config G n × Config G n => F q.1 * H q.2) (μ.prod μ) :=
      ((hF.comp continuous_fst).mul (hH.comp continuous_snd)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have e (q : Config G n × Config G n) :
        bare β (k q.1) * bare β (k q.2) *
          ((f (k q.1) - f (k q.2)) * (g (k q.1) - g (k q.2))) =
        (a q.1 * b q.2 + b q.1 * a q.2) - (c q.1 * d q.2 + d q.1 * c q.2) := by
      unfold a b c d
      ring
    simp_rw [e]
    rw [integral_sub (f := fun q : Config G n × Config G n => a q.1 * b q.2 + b q.1 * a q.2)
      (g := fun q : Config G n × Config G n => c q.1 * d q.2 + d q.1 * c q.2)
      ((int a b ca cb).add (int b a cb ca)) ((int c d cc cd).add (int d c cd cc)),
      integral_add (int a b ca cb) (int b a cb ca), integral_add (int c d cc cd) (int d c cd cc)]
    simp only [integral_prod_mul]
    ring
  have hprod : GaugeInvariant (fun U => f U * g U) := fun s U => by
    dsimp only
    rw [hf s U, hg s U]
  have original := fact id continuous_id
  simp only [id_eq] at original
  rw [original, fact fix hcfix]
  rw [dis (fun U => f U * g U) (hcf.mul hcg) hprod,
    dis (fun _ => 1) continuous_const (fun _ _ => rfl), dis f hcf hf, dis g hcg hg]

def boundaryLinks (P : Finset (Face (Per n))) (B : Finset (Edge (Site n))) :
    Finset (Edge (Site n)) := P.biUnion plaquetteSupport \ B

/-- Integrate a local Wilson block before comparing the exterior assignments. -/
def localPartition (β : ℝ) (P : Finset (Face (Per n))) (B : Finset (Edge (Site n)))
    (W : Config SUtwo n) : ℝ :=
  ∫ U, Real.exp (-β * ∑ p ∈ P, SUtwo.price (faceValue (merge B W U) p)) ∂prior SUtwo n

lemma localPartition_exterior (β : ℝ) (P : Finset (Face (Per n)))
    (B : Finset (Edge (Site n))) {W W' : Config SUtwo n}
    (h : ∀ e ∈ boundaryLinks P B, W e = W' e) :
    localPartition β P B W = localPartition β P B W' := by
  unfold localPartition
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun U => ?_
  apply congrArg (fun x : ℝ => Real.exp (-β * x))
  apply Finset.sum_congr rfl
  intro p hp
  apply congrArg SUtwo.price
  apply faceValue_of_agree
  intro e he
  by_cases hb : e ∈ B
  · simp [merge, hb]
  · have hm : e ∈ boundaryLinks P B := Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨p, hp, he⟩, hb⟩
    simp [merge, hb, h e hm]

lemma localPartition_gauge (β : ℝ) (P : Finset (Face (Per n)))
    (B : Finset (Edge (Site n))) (W : Config SUtwo n) (g : Site n → SUtwo.El) :
    localPartition β P B (gauge g W) = localPartition β P B W := by
  let f : Config SUtwo n → ℝ := fun U =>
    Real.exp (-β * ∑ p ∈ P, SUtwo.price (faceValue (merge B (gauge g W) U) p))
  have hc : Continuous f := by
    unfold f
    apply Real.continuous_exp.comp
    apply continuous_const.mul
    exact continuous_finsetSum P fun p _ =>
      (face_cont p).comp ((merge_cont B).comp (continuous_const.prodMk continuous_id))
  have mp := gauge_mp (n := n) g
  have hchange :
      (∫ U, f (gauge g U) ∂prior SUtwo n) = ∫ U, f U ∂prior SUtwo n := by
    rw [← integral_map mp.measurable.aemeasurable hc.aestronglyMeasurable, mp.map_eq]
  have hmerge (U : Config SUtwo n) : merge B (gauge g W) (gauge g U) = gauge g (merge B W U) := by
    funext e
    by_cases he : e ∈ B <;> simp [merge, YM.Lattice.gauge, he]
  change (∫ U, f U ∂prior SUtwo n) = _
  rw [← hchange]
  unfold localPartition f
  simp_rw [hmerge, face_gauge, SUtwo.price_conj]

/-- The integrated weight depends only on the boundary gauge orbit. -/
theorem localPartition_boundary_orbit (β : ℝ) (P : Finset (Face (Per n)))
    (B : Finset (Edge (Site n))) {W W' : Config SUtwo n} (g : Site n → SUtwo.El)
    (h : ∀ e ∈ boundaryLinks P B, gauge g W e = W' e) :
    localPartition β P B W = localPartition β P B W' :=
  (localPartition_gauge β P B W g).symm.trans (localPartition_exterior β P B h)

/-- Each side may choose its own boundary frame before comparing the integrated weights. -/
theorem localPartition_boundary_frames (β : ℝ) (P : Finset (Face (Per n)))
    (B : Finset (Edge (Site n))) {W W' : Config SUtwo n} (g g' : Site n → SUtwo.El)
    (h : ∀ e ∈ boundaryLinks P B, gauge g W e = gauge g' W' e) :
    localPartition β P B W = localPartition β P B W' := by
  calc
    _ = localPartition β P B (gauge g W) := (localPartition_gauge β P B W g).symm
    _ = localPartition β P B (gauge g' W') := localPartition_exterior β P B h
    _ = _ := localPartition_gauge β P B W' g'

/-- In a common boundary chart, a single differing link supplies no interaction
in the paired integrated weight. This applies to a forest chart with one chord. -/
theorem pairedPartition_one_channel (β : ℝ) (P : Finset (Face (Per n)))
    (B : Finset (Edge (Site n))) (U V : Config SUtwo n) (c : Edge (Site n))
    (h : ∀ e ∈ boundaryLinks P B, e ≠ c → U e = V e)
    (η : Edge (Site n) → Bool) :
    localPartition β P B (pickReplica U V η) *
        localPartition β P B (pickReplica U V (fun e => !η e)) =
      localPartition β P B U * localPartition β P B V := by
  have same (θ : Edge (Site n) → Bool) (he : θ c = false) :
      localPartition β P B (pickReplica U V θ) = localPartition β P B U := by
    apply localPartition_exterior
    intro e hm
    by_cases heq : e = c
    · subst e
      simp [pickReplica, he]
    · simp [pickReplica, ← h e hm heq]
  have other (θ : Edge (Site n) → Bool) (he : θ c = true) :
      localPartition β P B (pickReplica U V θ) = localPartition β P B V := by
    apply localPartition_exterior
    intro e hm
    by_cases heq : e = c
    · subst e
      simp [pickReplica, he]
    · simp [pickReplica, h e hm heq]
  cases hη : η c
  · rw [same η hη, other _ (by simp [hη])]
  · rw [other η hη, same _ (by simp [hη]), mul_comm]

end

end Foundations.Substitutions.WilsonTick.Orient
