import Foundations.Substitutions.WilsonTick.TemporalResidual

/-! Exterior data passed on by elimination in the actual Wilson middle law. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open Orient Bridge
open Foundations.Spectral.MatchedExchange (normalized normalized_match_lower)
open scoped Quaternion BigOperators

noncomputable section

variable {n : Side} {a : Axis}

/-- Replace the spatial leaf of a slice while retaining its outgoing
time links. -/
def replaceLeaf (F : Circle SUtwo a n) (j : Per n) (Y : Leaf SUtwo a n) : Circle SUtwo a n :=
  Function.update F j (Y, (F j).2)

/-- The actual two-slab bridge is the conditional middle leaf in the
full Wilson weight. All slabs outside the two adjacent ones give the
same strictly positive factor for every proposed middle leaf. -/
theorem bridge_weight_from_circle (F : Circle SUtwo a n) (t : Per n)
    (h : (1 : Per n) ≠ 0) (β : ℝ) :
    ∃ factor : ℝ, 0 < factor ∧ ∀ Y : Leaf SUtwo a n,
      bare β (chain a (replaceLeaf F (t + 1) Y)) =
        factor * (Slice.weight a β (F t).1 Y (F t).2 *
          Slice.weight a β Y (F (t + 1 + 1)).1 (F (t + 1)).2) := by
  classical
  let B : Finset (Per n) := {t, t + 1}
  let weight (H : Circle SUtwo a n) (i : Per n) :=
    Slice.weight a β (H i).1 (H (i + 1)).1 (H i).2
  refine ⟨∏ i ∈ Finset.univ \ B, weight F i, Finset.prod_pos fun _ _ => weight_pos a β _ _ _, ?_⟩
  intro Y
  let H := replaceLeaf F (t + 1) Y
  have ht : t ≠ t + 1 := fun eq => h (add_left_cancel (show t + 1 = t + 0 by simpa using eq.symm))
  have ht' : t + 1 + 1 ≠ t + 1 := fun eq =>
    h (add_left_cancel (show t + 1 + 1 = (t + 1) + 0 by simpa using eq))
  have Hoff (i : Per n) (hi : i ∉ B) : weight H i = weight F i := by
    have hi₁ : i ≠ t ∧ i ≠ t + 1 := by simpa [B] using hi
    have hi₂ : i + 1 ≠ t + 1 := fun eq => hi₁.1 (add_right_cancel eq)
    simp [weight, H, replaceLeaf, Function.update_of_ne hi₁.2, Function.update_of_ne hi₂]
  rw [totalWeight]
  change (∏ i, weight H i) = _
  rw [← Finset.prod_sdiff (Finset.subset_univ B)]
  have eq : (∏ i ∈ Finset.univ \ B, weight H i) = ∏ i ∈ Finset.univ \ B, weight F i :=
    Finset.prod_congr rfl fun i hi => Hoff i (Finset.mem_sdiff.mp hi).2
  rw [eq]
  congr 1
  simp [B, Finset.prod_insert, ht, weight, H, replaceLeaf, Function.update_of_ne ht']

/-- The bridge's one-link conditional and the full Wilson one-link
conditional are the same normalized density on Haar. -/
theorem bridge_link_conditional_from_circle (F : Circle SUtwo a n) (t : Per n)
    (h : (1 : Per n) ≠ 0) (β : ℝ) (e : Tile a n) (g : SUtwo.El) :
    let update := fun u => Function.update (F (t + 1)).1 e u
    let bridge := threadedMiddle β (F t).1 (F (t + 1 + 1)).1 (F t).2 (F (t + 1)).2
    bridge (update g) / (∫ u, bridge (update u) ∂SUtwo.probHaar) =
      bare β (chain a (replaceLeaf F (t + 1) (update g))) /
        (∫ u, bare β (chain a (replaceLeaf F (t + 1) (update u))) ∂SUtwo.probHaar) := by
  dsimp only
  obtain ⟨c, hc, factor⟩ := bridge_weight_from_circle F t h β
  simp_rw [factor, integral_const_mul]
  rw [mul_div_mul_left _ _ hc.ne']
  unfold threadedMiddle
  rw [integral_div, div_div_div_cancel_right₀]
  have f (Y : Leaf SUtwo a n) :=
    threaded_middle_factor β (F t).1 Y (F (t + 1 + 1)).1 (F t).2 (F (t + 1)).2
  simp_rw [f, integral_const_mul]
  exact (mul_pos (by unfold evenPart; positivity)
    (middle_partition_pos β (endSignal (F t).1 (F (t + 1 + 1)).1 (F t).2 (F (t + 1)).2))).ne'

theorem chain_replace_one (F : Circle SUtwo a n) (t : Per n) (e : Tile a n) (u : SUtwo.El) :
    chain a (replaceLeaf F t (Function.update (F t).1 e u)) =
      Function.update (chain a F) (plane a t e.1, e.2.val) u := by
  classical
  funext k
  rcases k with ⟨v, b⟩
  by_cases hb : b = a
  · have hn : (v, b) ≠ (plane a t e.1, e.2.val) :=
      fun he => e.2.property ((congrArg Prod.snd he).symm.trans hb)
    rw [Function.update_of_ne hn]
    simp only [chain, hb, dite_true]
    unfold replaceLeaf
    by_cases htime : v a = t <;> simp [htime]
  · let s : Tile a n := (drop a v, ⟨b,hb⟩)
    have locate : (v, b) = (plane a t e.1, e.2.val) ↔ v a = t ∧ s = e := by
      constructor
      · intro he
        obtain ⟨hv, hval⟩ := Prod.mk.inj he
        refine ⟨by rw [hv, plane_pos], ?_⟩
        exact Prod.ext (by dsimp [s]; rw [hv, dropped]) (Subtype.ext hval)
      · rintro ⟨ht, hs⟩
        have hv : drop a v = e.1 := congrArg Prod.fst hs
        have hval : b = e.2.val := congrArg (fun f : Tile a n => f.2.val) hs
        exact Prod.ext (by rw [← hv, ← ht, plane_from]) hval
    simp only [chain, hb, dite_false]
    change (replaceLeaf F t (Function.update (F t).1 e u) (v a)).1 s = _
    by_cases ht : v a = t <;> by_cases hs : s = e <;>
      simp [Function.update_apply, locate, replaceLeaf, ht, hs, chain, hb, s]

/-- A comparison path in the middle bridge uses the actual Wilson link
resampling at each move. The equality applies with arbitrary fixed
surrounding slabs. -/
theorem bridge_link_wilson_density (F : Circle SUtwo a n) (t : Per n)
    (h : (1 : Per n) ≠ 0) (β : ℝ) (e : Tile a n) (g : SUtwo.El) :
    let update := fun u => Function.update (F (t + 1)).1 e u
    let bridge := threadedMiddle β (F t).1 (F (t + 1 + 1)).1 (F t).2 (F (t + 1)).2
    let W := chain a F
    let f : Edge (Site n) := (plane a (t + 1) e.1, e.2.val)
    bridge (update g) / (∫ u, bridge (update u) ∂SUtwo.probHaar) =
      bare β (Function.update W f g) /
        (∫ u, bare β (Function.update W f u) ∂SUtwo.probHaar) := by
  simpa only [chain_replace_one] using bridge_link_conditional_from_circle F t h β e g

private lemma touches_exists (S : Finset (Tile a n)) (f : SmallFace a n) :
    touches a S f ↔ ∃ e ∈ S, touches a ({e} : Finset (Tile a n)) f := by
  unfold touches
  simp only [Finset.mem_singleton]
  constructor
  · rintro (h | h | h | h)
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr (Or.inl rfl)⟩
    · exact ⟨_, h, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨_, h, Or.inr (Or.inr (Or.inr rfl))⟩
  · rintro ⟨e, he, h | h | h | h⟩
    · exact Or.inl (h ▸ he)
    · exact Or.inr (Or.inl (h ▸ he))
    · exact Or.inr (Or.inr (Or.inl (h ▸ he)))
    · exact Or.inr (Or.inr (Or.inr (h ▸ he)))

/-- The retained links in a spatial plaquette incident to the eliminated block. -/
def middleFrontier (B : Finset (Tile a n)) : Finset (Tile a n) := by
  classical
  exact Finset.univ.filter fun e => e ∉ B ∧
    ∃ f, touches a B f ∧ touches a ({e} : Finset (Tile a n)) f

private def incidentScore (β : ℝ) (s : Tile a n → ℍ[ℝ])
    (B : Finset (Tile a n)) (Y : Leaf SUtwo a n) : ℝ := by
  classical
  exact -β * (∑ f ∈ Finset.univ.filter (touches a B), SUtwo.price (smallLoop a Y f)) +
    β * ∑ e ∈ B, inner ℝ (lift (Y e) : ℍ[ℝ]) (s e)

private def exteriorScore (β : ℝ) (s : Tile a n → ℍ[ℝ])
    (B : Finset (Tile a n)) (Y : Leaf SUtwo a n) : ℝ := by
  classical
  exact -β * (∑ f ∈ Finset.univ.filter (fun f => ¬ touches a B f),
    SUtwo.price (smallLoop a Y f)) +
    β * ∑ e ∈ Finset.univ \ B, inner ℝ (lift (Y e) : ℍ[ℝ]) (s e)

/-- Haar integration of the part of the score that can change under an
interior edit. Haar coordinates outside the block integrate to one. -/
def frontierPartition (β : ℝ) (s : Tile a n → ℍ[ℝ])
    (B : Finset (Tile a n)) (Y : Leaf SUtwo a n) : ℝ :=
  ∫ V, Real.exp (incidentScore β s B (joinAt B V Y)) ∂trans n SUtwo a

private theorem incident_patch_local (β : ℝ) (s : Tile a n → ℍ[ℝ])
    (B : Finset (Tile a n)) {Y Y' : Leaf SUtwo a n}
    (same : ∀ e ∈ middleFrontier B, Y e = Y' e) (V : Leaf SUtwo a n) :
    incidentScore β s B (joinAt B V Y) = incidentScore β s B (joinAt B V Y') := by
  classical
  let C := Finset.univ \ (B ∪ middleFrontier B)
  have agree (e : Tile a n) (he : e ∉ C) :
      joinAt B V Y e = joinAt B V Y' e := by
    have he' : e ∈ B ∨ e ∈ middleFrontier B := by
      by_contra! h
      exact he (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa using h⟩)
    rcases he' with heB | heF
    · simp [joinAt, heB]
    · simp [joinAt, same e heF]
  have off (f : SmallFace a n) (h : touches a B f) : ¬ touches a C f := by
    intro hc
    obtain ⟨e, he, hf⟩ := (touches_exists C f).mp hc
    have he' : e ∉ B ∧ e ∉ middleFrontier B := by simpa [C] using he
    apply he'.2
    unfold middleFrontier
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.1, f, h, hf⟩
  unfold incidentScore
  have hface :
      ∑ f ∈ Finset.univ.filter (touches a B), SUtwo.price (smallLoop a (joinAt B V Y) f) =
      ∑ f ∈ Finset.univ.filter (touches a B), SUtwo.price (smallLoop a (joinAt B V Y') f) :=
    Finset.sum_congr rfl fun f hf =>
      congrArg SUtwo.price (smallLoop_agree agree f (off f (Finset.mem_filter.mp hf).2))
  have hedge :
      ∑ e ∈ B, inner ℝ (lift (joinAt B V Y e) : ℍ[ℝ]) (s e) =
      ∑ e ∈ B, inner ℝ (lift (joinAt B V Y' e) : ℍ[ℝ]) (s e) :=
    Finset.sum_congr rfl fun e he => by simp [joinAt, he]
  rw [hface, hedge]

theorem frontier_partition_local (β : ℝ) (s : Tile a n → ℍ[ℝ]) (B : Finset (Tile a n))
    {Y Y' : Leaf SUtwo a n} (same : ∀ e ∈ middleFrontier B, Y e = Y' e) :
    frontierPartition β s B Y = frontierPartition β s B Y' := by
  unfold frontierPartition
  simp_rw [incident_patch_local β s B same]

private theorem score_split_patch (β : ℝ) (s : Tile a n → ℍ[ℝ])
    (B : Finset (Tile a n)) (Y V : Leaf SUtwo a n) :
      middleScore β s (joinAt B V Y) =
        exteriorScore β s B Y + incidentScore β s B (joinAt B V Y) := by
  classical
  unfold middleScore potential exteriorScore incidentScore
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (touches a B),
    ← Finset.sum_sdiff (Finset.subset_univ B)
      (f := fun e => inner ℝ (lift (joinAt B V Y e) : ℍ[ℝ]) (s e))]
  have fEq :
      ∑ f ∈ Finset.univ.filter (fun f => ¬ touches a B f),
        SUtwo.price (smallLoop a (joinAt B V Y) f) =
      ∑ f ∈ Finset.univ.filter (fun f => ¬ touches a B f),
        SUtwo.price (smallLoop a Y f) := by
    exact Finset.sum_congr rfl fun f hf => congrArg SUtwo.price
      (smallLoop_agree (fun e he => by simp [joinAt, he]) f (Finset.mem_filter.mp hf).2)
  have eEq :
      ∑ e ∈ Finset.univ \ B, inner ℝ (lift (joinAt B V Y e) : ℍ[ℝ]) (s e) =
      ∑ e ∈ Finset.univ \ B, inner ℝ (lift (Y e) : ℍ[ℝ]) (s e) := by
    exact Finset.sum_congr rfl fun e he => by simp [joinAt, (Finset.mem_sdiff.mp he).2]
  rw [fEq, eEq]
  ring

/-- The unnormalized exterior density contains precisely one partition
factor per eliminated block. The whole middle law uses this score with
the transported Wilson end signal. -/
theorem unnormalized_exterior_factor (β : ℝ) (s : Tile a n → ℍ[ℝ])
    (B : Finset (Tile a n)) (Y : Leaf SUtwo a n) :
    (∫ V, Real.exp (middleScore β s (joinAt B V Y)) ∂trans n SUtwo a) =
      Real.exp (exteriorScore β s B Y) * frontierPartition β s B Y := by
  simp_rw [score_split_patch, Real.exp_add, integral_const_mul, frontierPartition]

/-- If only the source signal of the eliminated block was edited, the
exterior response comes entirely from the frontier partition ratio. -/
theorem exterior_signal_edit (β : ℝ) {s t : Tile a n → ℍ[ℝ]}
    (B : Finset (Tile a n)) (Y : Leaf SUtwo a n) (same : ∀ e, e ∉ B → s e = t e) :
    (∫ V, Real.exp (middleScore β t (joinAt B V Y)) ∂trans n SUtwo a) /
      (∫ V, Real.exp (middleScore β s (joinAt B V Y)) ∂trans n SUtwo a) =
      frontierPartition β t B Y / frontierPartition β s B Y := by
  classical
  have eq : exteriorScore β s B Y = exteriorScore β t B Y := by
    unfold exteriorScore
    congr 2
    exact Finset.sum_congr rfl fun e he => by rw [same e (Finset.mem_sdiff.mp he).2]
  simp only [unnormalized_exterior_factor, eq]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

/-- The eliminated block's message is unchanged pointwise during any
further elimination that misses its frontier. -/
theorem frontier_crosses_disjoint (β : ℝ) (s : Tile a n → ℍ[ℝ]) (B D : Finset (Tile a n))
    (hd : Disjoint D (middleFrontier B)) (V Y : Leaf SUtwo a n) :
    frontierPartition β s B (joinAt D V Y) = frontierPartition β s B Y := by
  apply frontier_partition_local
  intro e he
  have hn : e ∉ D := fun h => Finset.disjoint_left.mp hd h he
  simp [joinAt, hn]

lemma joinAt_continuous (B : Finset (Tile a n)) :
    Continuous (fun q : Leaf SUtwo a n × Leaf SUtwo a n => joinAt B q.1 q.2) := by
  apply continuous_pi
  intro e
  by_cases he : e ∈ B
  · simpa [joinAt, he, Function.comp_def] using (continuous_apply e).comp
      (continuous_fst : Continuous (Prod.fst : Leaf SUtwo a n × Leaf SUtwo a n → Leaf SUtwo a n))
  · simpa [joinAt, he, Function.comp_def] using (continuous_apply e).comp
      (continuous_snd : Continuous (Prod.snd : Leaf SUtwo a n × Leaf SUtwo a n → Leaf SUtwo a n))

lemma joinAt_preserves_haar (B : Finset (Tile a n)) :
    MeasurePreserving (fun q : Leaf SUtwo a n × Leaf SUtwo a n => joinAt B q.2 q.1)
      ((trans n SUtwo a).prod (trans n SUtwo a)) (trans n SUtwo a) := by
  classical
  have hm : Measurable (fun q : Leaf SUtwo a n × Leaf SUtwo a n => joinAt B q.2 q.1) :=
    ((joinAt_continuous B).comp continuous_swap).measurable
  refine ⟨hm, ?_⟩
  conv_rhs => unfold Slice.trans
  refine (Measure.pi_eq (μ := fun _ : Tile a n => SUtwo.probHaar) fun s hs => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have pre :
      (fun q : Leaf SUtwo a n × Leaf SUtwo a n => joinAt B q.2 q.1) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi fun e => if e ∈ B then Set.univ else s e) ×ˢ
        (Set.univ.pi fun e => if e ∈ B then s e else Set.univ) := by
    ext ⟨W, V⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, joinAt]
    constructor
    · intro h
      refine ⟨fun e => ?_, fun e => ?_⟩ <;>
        by_cases he : e ∈ B <;> simp [he] <;> simpa [he] using h e
    · rintro ⟨hW, hV⟩ e
      by_cases he : e ∈ B
      · simpa [he] using hV e
      · simpa [he] using hW e
  rw [pre, Measure.prod_prod]
  unfold Slice.trans
  rw [Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun e _ => by by_cases he : e ∈ B <;> simp [he]

/-- Integration over named middle links. Kept as a full Haar integral so
it composes even when two elimination blocks overlap. -/
def eliminateMiddle (B : Finset (Tile a n)) (f : Leaf SUtwo a n → ℝ)
    (Y : Leaf SUtwo a n) : ℝ :=
  ∫ V, f (joinAt B V Y) ∂trans n SUtwo a

/-- Two gluing cuts amount to one elimination over their union, with the
actual Haar law. If a link is eliminated twice, its first draw is the one
read by the original score. -/
theorem eliminate_middle_union (B D : Finset (Tile a n)) {f : Leaf SUtwo a n → ℝ}
    (hf : Continuous f) (Y : Leaf SUtwo a n) :
    eliminateMiddle D (eliminateMiddle B f) Y = eliminateMiddle (B ∪ D) f Y := by
  classical
  let μ := trans n SUtwo a
  let g := fun V : Leaf SUtwo a n => f (joinAt (B ∪ D) V Y)
  have hg : Continuous g := hf.comp ((joinAt_continuous _).comp (continuous_id.prodMk continuous_const))
  have he (W V : Leaf SUtwo a n) :
      joinAt B V (joinAt D W Y) = joinAt (B ∪ D) (joinAt B V W) Y := by
    funext e
    by_cases heB : e ∈ B <;> by_cases heD : e ∈ D <;> simp [joinAt, heB, heD]
  have hp := joinAt_preserves_haar B
  have hi : Integrable (fun q : Leaf SUtwo a n × Leaf SUtwo a n => g (joinAt B q.2 q.1))
      (μ.prod μ) :=
    (hg.comp ((joinAt_continuous B).comp continuous_swap)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [eliminateMiddle, he]
  change (∫ W, ∫ V, g (joinAt B V W) ∂μ ∂μ) = ∫ V, g V ∂μ
  rw [← integral_prod _ hi]
  have hm : (μ.prod μ).map (fun q : Leaf SUtwo a n × Leaf SUtwo a n => joinAt B q.2 q.1) = μ :=
    hp.map_eq
  conv_rhs => rw [← hm]
  exact (integral_map hp.measurable.aemeasurable hg.aestronglyMeasurable).symm

private lemma eliminate_positive (B : Finset (Tile a n)) {f : Leaf SUtwo a n → ℝ}
    (hf : Continuous f) (pos : ∀ Y, 0 < f Y) (Y : Leaf SUtwo a n) :
    0 < eliminateMiddle B f Y := by
  unfold eliminateMiddle
  have hc := hf.comp ((joinAt_continuous B).comp
    (continuous_id.prodMk (continuous_const (y := Y))))
  apply (integral_pos_iff_support_of_nonneg
    (fun V => (pos (joinAt B V Y)).le)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr
  have he : Function.support (fun V => f (joinAt B V Y)) = Set.univ :=
    Set.eq_univ_of_forall fun V => (pos (joinAt B V Y)).ne'
  simp [he]

/-- Subsequent elimination outside the affected frontier cannot change
the odds of the edit, even when the eliminated area becomes very large. -/
theorem exterior_edit_extend_disjoint (β : ℝ) {s t : Tile a n → ℍ[ℝ]}
    (B D : Finset (Tile a n)) (Y : Leaf SUtwo a n) (same : ∀ e, e ∉ B → s e = t e)
    (hd : Disjoint D (middleFrontier B)) :
    eliminateMiddle (B ∪ D) (fun V => Real.exp (middleScore β t V)) Y /
      eliminateMiddle (B ∪ D) (fun V => Real.exp (middleScore β s V)) Y =
      frontierPartition β t B Y / frontierPartition β s B Y := by
  let ft := fun V => Real.exp (middleScore β t V)
  let fs := fun V => Real.exp (middleScore β s V)
  have ht : Continuous ft := Real.continuous_exp.comp (middle_score_cont β t)
  have hs : Continuous fs := Real.continuous_exp.comp (middle_score_cont β s)
  have hn : ∀ E W, 0 < eliminateMiddle E fs W :=
    fun E W => eliminate_positive E hs (fun _ => Real.exp_pos _) W
  change eliminateMiddle (B ∪ D) ft Y / eliminateMiddle (B ∪ D) fs Y = _
  have law (V : Leaf SUtwo a n) :
      eliminateMiddle B ft (joinAt D V Y) =
        (frontierPartition β t B Y / frontierPartition β s B Y) *
          eliminateMiddle B fs (joinAt D V Y) := by
    apply (div_eq_iff (hn _ _).ne').mp
    exact (exterior_signal_edit β B (joinAt D V Y) same).trans (by
      rw [frontier_crosses_disjoint β s B D hd, frontier_crosses_disjoint β t B D hd])
  have hstep : eliminateMiddle D (eliminateMiddle B ft) Y =
      (frontierPartition β t B Y / frontierPartition β s B Y) *
        eliminateMiddle D (eliminateMiddle B fs) Y := by
    unfold eliminateMiddle at ⊢
    change (∫ V, eliminateMiddle B ft (joinAt D V Y) ∂trans n SUtwo a) =
      _ * ∫ V, eliminateMiddle B fs (joinAt D V Y) ∂trans n SUtwo a
    simp_rw [law, integral_const_mul]
  rw [eliminate_middle_union B D ht Y, eliminate_middle_union B D hs Y] at hstep
  exact (div_eq_iff (hn _ _).ne').mpr hstep

/-- The conditional law of the middle links in one cell, with the
outside of the cell held at the recorded middle leaf. -/
def middleCellLaw (β : ℝ) (s : Tile a n → ℍ[ℝ]) (B : Finset (Tile a n))
    (Y : Leaf SUtwo a n) : Leaf SUtwo a n → ℝ :=
  normalized (trans n SUtwo a) (fun V => incidentScore β s B (joinAt B V Y))

/-- The cell law is obtained by conditioning the original bridge
density. The two large exterior factors cancel in the quotient. -/
theorem threaded_middle_cell_law (β : ℝ) (X Z Y : Leaf SUtwo a n)
    (u v : Thread SUtwo a n) (B : Finset (Tile a n)) (V : Leaf SUtwo a n) :
    threadedMiddle β X Z u v (joinAt B V Y) /
      eliminateMiddle B (threadedMiddle β X Z u v) Y =
      middleCellLaw β (endSignal X Z u v) B Y V := by
  let s := endSignal X Z u v
  let μ := trans n SUtwo a
  unfold eliminateMiddle
  simp only [threaded_middle_normalized, normalized]
  change (Real.exp (middleScore β s (joinAt B V Y)) /
      (∫ W, Real.exp (middleScore β s W) ∂μ)) /
    (∫ W, (Real.exp (middleScore β s (joinAt B W Y)) /
      (∫ W, Real.exp (middleScore β s W) ∂μ)) ∂μ) = _
  rw [integral_div, div_div_div_cancel_right₀ (middle_partition_pos β s).ne',
    unnormalized_exterior_factor, score_split_patch, Real.exp_add,
    mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rfl

/-- Agreement at the cell frontier and on the signal inside the cell
is sufficient for an exactly common conditional descendant. -/
theorem middle_cell_law_eq (β : ℝ) {s t : Tile a n → ℍ[ℝ]} (B : Finset (Tile a n))
    {Y Y' : Leaf SUtwo a n} (frontier : ∀ e ∈ middleFrontier B, Y e = Y' e)
    (signal : ∀ e ∈ B, s e = t e) :
    middleCellLaw β s B Y = middleCellLaw β t B Y' := by
  unfold middleCellLaw
  apply congrArg (normalized (trans n SUtwo a))
  funext V
  rw [incident_patch_local β s B frontier V]
  have eq : (∑ e ∈ B, inner ℝ (lift (joinAt B V Y' e) : ℍ[ℝ]) (s e)) =
      ∑ e ∈ B, inner ℝ (lift (joinAt B V Y' e) : ℍ[ℝ]) (t e) :=
    Finset.sum_congr rfl fun e he => by rw [signal e he]
  unfold incidentScore
  rw [eq]

private lemma incident_density_continuous (β : ℝ) (s : Tile a n → ℍ[ℝ])
    (B : Finset (Tile a n)) (Y : Leaf SUtwo a n) :
    Continuous fun V => Real.exp (incidentScore β s B (joinAt B V Y)) := by
  have hc := (Real.continuous_exp.comp (middle_score_cont β s)).comp
    ((joinAt_continuous B).comp (continuous_id.prodMk (continuous_const (y := Y))))
  have he (V : Leaf SUtwo a n) : Real.exp (incidentScore β s B (joinAt B V Y)) =
      Real.exp (middleScore β s (joinAt B V Y)) / Real.exp (exteriorScore β s B Y) := by
    rw [score_split_patch, Real.exp_add, mul_comm, mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
  simp_rw [he]
  exact hc.div_const _

private lemma frontier_partition_pos (β : ℝ) (s : Tile a n → ℍ[ℝ])
    (B : Finset (Tile a n)) (Y : Leaf SUtwo a n) :
    0 < frontierPartition β s B Y := by
  rw [← mul_pos_iff_of_pos_left (Real.exp_pos (exteriorScore β s B Y)),
    ← unnormalized_exterior_factor]
  exact eliminate_positive B (Real.continuous_exp.comp (middle_score_cont β s))
    (fun _ => Real.exp_pos _) Y

theorem middle_cell_law_continuous (β : ℝ) (s : Tile a n → ℍ[ℝ])
    (B : Finset (Tile a n)) (Y : Leaf SUtwo a n) :
    Continuous (middleCellLaw β s B Y) := by
  unfold middleCellLaw normalized
  exact (incident_density_continuous β s B Y).div_const _

theorem middle_cell_law_mass_one (β : ℝ) (s : Tile a n → ℍ[ℝ])
    (B : Finset (Tile a n)) (Y : Leaf SUtwo a n) :
    (∫ V, middleCellLaw β s B Y V ∂trans n SUtwo a) = 1 := by
  unfold middleCellLaw normalized
  rw [integral_div]
  exact div_self (frontier_partition_pos β s B Y).ne'

theorem middle_cell_law_same_input (β : ℝ) (s : Tile a n → ℍ[ℝ])
    (B : Finset (Tile a n)) (Y V W : Leaf SUtwo a n)
    (agree : ∀ e ∈ B, V e = W e) :
    middleCellLaw β s B Y V = middleCellLaw β s B Y W := by
  have eq : joinAt B V Y = joinAt B W Y := by
    funext e
    by_cases h : e ∈ B <;> simp [joinAt,h,agree]
  unfold middleCellLaw normalized
  change Real.exp (incidentScore β s B (joinAt B V Y)) / _ =
    Real.exp (incidentScore β s B (joinAt B W Y)) / _
  rw [eq]

/-- Uniform comparison of an actual matched cell. Only discrepancies
in its restricted end signal are paid. -/
theorem middle_cell_common_mass {β d : ℝ} (hβ : 0 ≤ β)
    (s t : Tile a n → ℍ[ℝ]) (B : Finset (Tile a n))
    (Y Y' : Leaf SUtwo a n) (same : ∀ e ∈ middleFrontier B, Y e = Y' e)
    (budget : β * ∑ e ∈ B, ‖s e - t e‖ ≤ d) :
    Real.exp (-2 * d) ≤ ∫ V,
      min (middleCellLaw β s B Y V) (middleCellLaw β t B Y' V) ∂trans n SUtwo a := by
  let μ := trans n SUtwo a
  let f := fun V => incidentScore β s B (joinAt B V Y)
  let g := fun V => incidentScore β t B (joinAt B V Y')
  have fi : Integrable (fun V => Real.exp (f V)) μ :=
    (incident_density_continuous β s B Y).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have gi : Integrable (fun V => Real.exp (g V)) μ :=
    (incident_density_continuous β t B Y').integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have pf := frontier_partition_pos β s B Y
  have pg := frontier_partition_pos β t B Y'
  have hb (V : Leaf SUtwo a n) : |f V - g V| ≤ d := by
    dsimp only [f, g]
    rw [incident_patch_local β s B same]
    have e : incidentScore β s B (joinAt B V Y') - incidentScore β t B (joinAt B V Y') =
        β * ∑ e ∈ B, inner ℝ (lift (V e) : ℍ[ℝ]) (s e - t e) := by
      unfold incidentScore
      rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
      apply congrArg (β * ·)
      apply Finset.sum_congr rfl
      intro e he
      simp [joinAt, he, inner_sub_right]
    rw [e, abs_mul, abs_of_nonneg hβ]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hβ).trans budget
    exact Finset.sum_le_sum fun e _ => by
      simpa only [lift_norm, one_mul] using abs_real_inner_le_norm (lift (V e) : ℍ[ℝ]) (s e - t e)
  have one : ∫ V, normalized μ f V ∂μ = 1 := by
    unfold normalized
    rw [integral_div]
    exact div_self pf.ne'
  have weight := normalized_match_lower μ f g d fi gi pf pg hb
  have fi' : Integrable (normalized μ f) μ := fi.div_const _
  have gi' : Integrable (normalized μ g) μ := gi.div_const _
  have h := integral_mono (fi'.const_mul (Real.exp (-2*d))) (fi'.inf gi') weight
  rw [integral_const_mul, one, mul_one] at h
  exact h

private theorem incident_separated_union (β : ℝ) (s : Tile a n → ℍ[ℝ])
    (B D : Finset (Tile a n)) (apart : Disjoint B D)
    (separate : ∀ f : SmallFace a n, touches a B f → ¬ touches a D f) (Y : Leaf SUtwo a n) :
    incidentScore β s (B ∪ D) Y = incidentScore β s B Y + incidentScore β s D Y := by
  classical
  have filters : Finset.univ.filter (touches a (B ∪ D)) =
      Finset.univ.filter (touches a B) ∪ Finset.univ.filter (touches a D) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro h
      obtain ⟨e, he, hf⟩ := (touches_exists (B ∪ D) f).mp h
      exact (Finset.mem_union.mp he).imp
        (fun hb => (touches_exists B f).mpr ⟨e, hb, hf⟩)
        (fun hd => (touches_exists D f).mpr ⟨e, hd, hf⟩)
    · intro h
      apply (touches_exists (B ∪ D) f).mpr
      rcases h with h | h
      · obtain ⟨e, he, hf⟩ := (touches_exists B f).mp h
        exact ⟨e, Finset.mem_union_left D he, hf⟩
      · obtain ⟨e, he, hf⟩ := (touches_exists D f).mp h
        exact ⟨e, Finset.mem_union_right B he, hf⟩
  have fd : Disjoint (Finset.univ.filter (touches a B)) (Finset.univ.filter (touches a D)) :=
    Finset.disjoint_left.mpr fun f hb hd => separate f (Finset.mem_filter.mp hb).2
      (Finset.mem_filter.mp hd).2
  unfold incidentScore
  rw [filters, Finset.sum_union fd, Finset.sum_union apart]
  ring

set_option maxHeartbeats 1200000 in
/-- The original bridge conditions independently in cells that share
no plaquette. Each cell can therefore use its own pairing of rows. -/
theorem middle_cell_law_separated (β : ℝ) (s : Tile a n → ℍ[ℝ])
    (B D : Finset (Tile a n)) (apart : Disjoint B D)
    (separate : ∀ f : SmallFace a n, touches a B f → ¬ touches a D f)
    (Y V : Leaf SUtwo a n) :
    middleCellLaw β s (B ∪ D) Y V =
      middleCellLaw β s B Y V * middleCellLaw β s D Y V := by
  classical
  let μ := trans n SUtwo a
  let w (E : Finset (Tile a n)) (U : Leaf SUtwo a n) :=
    Real.exp (incidentScore β s E (joinAt E U Y))
  have split (U : Leaf SUtwo a n) : w (B ∪ D) U = w B U * w D U := by
    unfold w
    rw [incident_separated_union β s B D apart separate, Real.exp_add]
    apply congrArg₂ (· * ·) <;> apply congrArg Real.exp
    · have e : joinAt (B ∪ D) U Y = joinAt B U (joinAt D U Y) := by
        funext k
        by_cases hB : k ∈ B <;> by_cases hD : k ∈ D <;> simp [joinAt, hB, hD]
      rw [e]
      apply incident_patch_local
      intro k hk
      have hD : k ∉ D := by
        intro hd
        obtain ⟨f, hf, ht⟩ := (Finset.mem_filter.mp hk).2.2
        exact separate f hf ((touches_exists _ _).mpr ⟨k, hd, ht⟩)
      simp [joinAt, hD]
    · have e : joinAt (B ∪ D) U Y = joinAt D U (joinAt B U Y) := by
        funext k
        by_cases hB : k ∈ B <;> by_cases hD : k ∈ D <;> simp [joinAt, hB, hD]
      rw [e]
      apply incident_patch_local
      intro k hk
      have hB : k ∉ B := by
        intro hb
        obtain ⟨f, hf, ht⟩ := (Finset.mem_filter.mp hk).2.2
        exact separate f ((touches_exists _ _).mpr ⟨k, hb, ht⟩) hf
      simp [joinAt, hB]
  have Z : (∫ U, w (B ∪ D) U ∂μ) = (∫ U, w B U ∂μ) * ∫ U, w D U ∂μ := by
    simp_rw [split]
    let F := fun U => w B U * w D U
    have hF : Continuous F :=
      (incident_density_continuous β s B Y).mul (incident_density_continuous β s D Y)
    let j := fun p : Leaf SUtwo a n × Leaf SUtwo a n => joinAt B p.2 p.1
    have pr := joinAt_preserves_haar (n := n) (a := a) B
    have e := integral_map (μ := μ.prod μ) pr.measurable.aemeasurable hF.aestronglyMeasurable
    change (∫ U, F U ∂(μ.prod μ).map j) = _ at e
    rw [show (μ.prod μ).map j = μ from pr.map_eq] at e
    have hjoin (p : Leaf SUtwo a n × Leaf SUtwo a n) :
        F (j p) = w D p.1 * w B p.2 := by
      have eqB : joinAt B (j p) Y = joinAt B p.2 Y := by
        funext k
        by_cases hk : k ∈ B <;> simp [j, joinAt, hk]
      have eqD : joinAt D (j p) Y = joinAt D p.1 Y := by
        funext k
        by_cases hk : k ∈ D
        · have hn : k ∉ B := fun hb => Finset.disjoint_left.mp apart hb hk
          simp [j, joinAt, hk, hn]
        · simp [joinAt, hk]
      unfold F w
      rw [eqB, eqD, mul_comm]
    change (∫ U, F U ∂μ) = ∫ p, F (j p) ∂(μ.prod μ) at e
    simp_rw [hjoin] at e
    rw [integral_prod_mul, mul_comm] at e
    exact e
  unfold middleCellLaw normalized
  change w (B ∪ D) V / (∫ U, w (B ∪ D) U ∂μ) = _
  rw [split V, Z]
  exact (div_mul_div_comm _ _ _ _).symm

/-- In a set of links with at most one link on each plaquette the
actual conditional density is the product of the one-link densities. -/
theorem middle_cell_law_sparse (β : ℝ) (s : Tile a n → ℍ[ℝ])
    (B : Finset (Tile a n))
    (sparse : ∀ (f : SmallFace a n) (e d : Tile a n), e ∈ B → d ∈ B →
      touches a ({e} : Finset (Tile a n)) f → touches a ({d} : Finset (Tile a n)) f → e = d)
    (Y V : Leaf SUtwo a n) :
    middleCellLaw β s B Y V = ∏ e ∈ B, middleCellLaw β s {e} Y V := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    have no (f : SmallFace a n) : ¬ touches a (∅ : Finset (Tile a n)) f := by
      simp [touches]
    simp [middleCellLaw, normalized, incidentScore, no]
  | @insert e B he ih =>
    have hD : Disjoint ({e} : Finset (Tile a n)) B := Finset.disjoint_singleton_left.mpr he
    have hf (f : SmallFace a n) (h : touches a ({e} : Finset (Tile a n)) f) :
        ¬ touches a B f := by
      intro hd
      obtain ⟨d, hdb, hdf⟩ := (touches_exists B f).mp hd
      have eq := sparse f e d (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hdb) h hdf
      exact he (eq.symm ▸ hdb)
    rw [← Finset.singleton_union, middle_cell_law_separated β s _ _ hD hf,
      Finset.singleton_union, Finset.prod_insert he]
    exact congrArg (middleCellLaw β s {e} Y V * ·)
      (ih fun f e' d he' hd h₁ h₂ =>
        sparse f e' d (Finset.mem_insert_of_mem he') (Finset.mem_insert_of_mem hd) h₁ h₂)

/-- Actual close Wilson bridges contract the oscillation of a downstream
readout, including a likelihood left by previous eliminations. -/
theorem close_middle_readout {β d lo hi : ℝ} (hβ : 0 ≤ β)
    (X Z X' Z' : Leaf SUtwo a n) (u v u' v' : Thread SUtwo a n)
    (f : Leaf SUtwo a n → ℝ) (hf : Continuous f)
    (ht : β * ∑ e, ‖endSignal X Z u v e - endSignal X' Z' u' v' e‖ ≤ d)
    (bounds : ∀ Y, lo ≤ f Y ∧ f Y ≤ hi) :
    |(∫ Y, threadedMiddle β X' Z' u' v' Y * f Y ∂trans n SUtwo a) -
      (∫ Y, threadedMiddle β X Z u v Y * f Y ∂trans n SUtwo a)| ≤
      (1 - Real.exp (-2 * d)) * (hi - lo) := by
  let μ := trans n SUtwo a
  let s := endSignal X Z u v
  let t := endSignal X' Z' u' v'
  let p := Spectral.MatchedExchange.normalized μ (middleScore β s)
  let q := Spectral.MatchedExchange.normalized μ (middleScore β t)
  have ct (r : Tile a n → ℍ[ℝ]) :
      Continuous (Spectral.MatchedExchange.normalized μ (middleScore β r)) :=
    (Real.continuous_exp.comp (middle_score_cont β r)).div_const _
  have int (g : Leaf SUtwo a n → ℝ) (hg : Continuous g) : Integrable g μ :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have mass (r : Tile a n → ℍ[ℝ]) :
      ∫ Y, Spectral.MatchedExchange.normalized μ (middleScore β r) Y ∂μ = 1 := by
    unfold Spectral.MatchedExchange.normalized
    rw [integral_div, div_self (middle_partition_pos β r).ne']
  have hd : 0 ≤ d := (mul_nonneg hβ (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans ht
  simp only [threaded_middle_normalized]
  change |(∫ Y, q Y * f Y ∂μ) - (∫ Y, p Y * f Y ∂μ)| ≤ _
  exact Spectral.MatchedExchange.likelihood_oscillation p q f
    (int p (ct s)) (int q (ct t)) (int _ ((ct s).mul hf)) (int _ ((ct t).mul hf))
    (mass s) (mass t) (fun _ => div_nonneg (Real.exp_pos _).le (middle_partition_pos β s).le)
    (Real.exp_le_one_iff.mpr (by linarith)) bounds
    (fun Y => (nearby_end_signal_match hβ s t ht Y).trans (min_le_right _ _))

end

end Foundations.Substitutions.WilsonTick
