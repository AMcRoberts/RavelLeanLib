import Foundations.Substitutions.Geometry.ConstantDegree

/-!
# Exact Haar balance of the completed return carrier

The internal Haar modulus is exactly the inverse Perron expansion. The
proof uses the SAME return lattice in both time directions, so includes
all internal factors and does not use multiplicity one or coincidence.
-/
namespace Foundations.Substitutions.Geometry

open MeasureTheory
open scoped ENNReal NNReal

namespace SelfReplicatingTiling

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B] [DecidableEq B] [Fintype E]
  [AddCommGroup Q] [ProperSpace T] [MeasurableSpace T] [BorelSpace T] [Countable Q]
  (S : SelfReplicatingTiling T B E Q)

theorem haar_modulus_balance (μ : Measure T) [μ.IsAddHaarMeasure]
    (c : ℝ≥0) (hc0 : c ≠ 0)
    (hc : ∀ U : Set T, MeasurableSet U → μ (S.Φ '' U) = (c : ℝ≥0∞) * μ U) :
    (c : ℝ) * S.lam = 1 := by
  obtain ⟨C, hCc, hC⟩ := S.exists_cocompact
  obtain ⟨r, hr, hD⟩ := S.exists_packing_radius
  exact modulus_mul_eq_one μ S.Φ S.Φ_cont S.Φ_cont' c hc0 hc S.lam
    (by linarith [S.lam_gt]) S.g S.A S.g_A C hCc hC hr hD

theorem haar_image_exact (μ : Measure T) [μ.IsAddHaarMeasure]
    (U : Set T) (hU : MeasurableSet U) :
    μ (S.Φ '' U) = ENNReal.ofReal S.lam⁻¹ * μ U := by
  obtain ⟨c, hc0, hc⟩ := exists_haar_modulus μ S.Φ S.Φ_cont S.Φ_cont'
  have hbal := S.haar_modulus_balance μ c hc0 hc
  have hln : S.lam ≠ 0 := ne_of_gt (by linarith [S.lam_gt])
  have hcr : (c : ℝ) = S.lam⁻¹ := by
    have he := (eq_div_iff hln).2 hbal
    simpa only [one_div] using he
  rw [hc U hU]
  have hce : (c : ℝ≥0∞) = ENNReal.ofReal S.lam⁻¹ := by
    rw [← hcr]
    simp
  rw [hce]

theorem haar_image_inverse_exact (μ : Measure T) [μ.IsAddHaarMeasure]
    (U : Set T) (hU : MeasurableSet U) :
    μ (S.Φ.symm '' U) = ENNReal.ofReal S.lam * μ U := by
  obtain ⟨c, hc0, hc⟩ := exists_haar_modulus μ S.Φ S.Φ_cont S.Φ_cont'
  have hbal := S.haar_modulus_balance μ c hc0 hc
  have hln : S.lam ≠ 0 := ne_of_gt (by linarith [S.lam_gt])
  have hcr : (c : ℝ) = S.lam⁻¹ := by
    have he := (eq_div_iff hln).2 hbal
    simpa only [one_div] using he
  rw [haar_modulus_inverse μ S.Φ S.Φ_cont c hc0 hc U hU]
  have hce : ((c⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal S.lam := by
    have hr : ((c⁻¹ : ℝ≥0) : ℝ) = S.lam := by
      rw [NNReal.coe_inv, hcr, inv_inv]
    calc
      ((c⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (((c⁻¹ : ℝ≥0) : ℝ)) := by
        exact ENNReal.ofReal_coe_nnreal.symm
      _ = ENNReal.ofReal S.lam := congrArg ENNReal.ofReal hr
  rw [hce]

theorem haar_map_inflate (μ : Measure T) [μ.IsAddHaarMeasure] :
    μ.map S.Φ = ENNReal.ofReal S.lam • μ := by
  ext U hU
  rw [Measure.map_apply S.Φ_cont.measurable hU, Measure.smul_apply]
  have he : S.Φ ⁻¹' U = S.Φ.symm '' U := by
    ext x
    constructor
    · intro hx
      exact ⟨S.Φ x, hx, S.Φ.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
  rw [he, S.haar_image_inverse_exact μ U hU]
  rfl

/-- Pulling an affine return cylinder back to its terminal window, with
the depth factor, recovers the entire Haar restriction on that window.
This is equality of measures, so it also covers every terminal test. -/
theorem normalized_affine_return_measure (μ : Measure T) [μ.IsAddHaarMeasure]
    (a : T) (n : ℕ) (U : Set T) (hU : MeasurableSet U) :
    (ENNReal.ofReal S.lam) ^ n •
      (μ.restrict ((fun x => a + (S.Φ^[n]) x) '' U)).map
        (fun y => (S.Φ.symm^[n]) (y - a)) = μ.restrict U := by
  have he : MeasurableEmbedding S.Φ := S.Φh.toMeasurableEquiv.measurableEmbedding
  have hmeas (W : Set T) (hW : MeasurableSet W) (j : ℕ) :
      MeasurableSet ((S.Φ^[j]) '' W) := by
    induction j with
    | zero => simpa using hW
    | succ j ih =>
      rw [Function.iterate_succ', Set.image_comp S.Φ (S.Φ^[j]) W]
      exact (he.measurableSet_image).2 ih
  have himage (W : Set T) (hW : MeasurableSet W) (j : ℕ) :
      μ ((S.Φ^[j]) '' W) = (ENNReal.ofReal S.lam⁻¹) ^ j * μ W := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ', Set.image_comp S.Φ (S.Φ^[j]) W, S.haar_image_exact μ _ (hmeas W hW j),
        ih, pow_succ', mul_assoc]
  have hback : Measurable (fun y : T => (S.Φ.symm^[n]) (y - a)) :=
    (S.Φ_cont'.iterate n).measurable.comp (measurable_sub_const a)
  have hleft : Function.LeftInverse (fun y => (S.Φ.symm^[n]) (y - a))
      (fun x => a + (S.Φ^[n]) x) := by
    intro x
    change (S.Φ.symm^[n]) (a + (S.Φ^[n]) x - a) = x
    rw [add_comm a, add_sub_cancel_right]
    exact (S.Φ.toEquiv.left_inv.iterate n) x
  ext V hV
  rw [Measure.smul_apply, Measure.map_apply hback hV,
    Measure.restrict_apply (hback hV), Measure.restrict_apply hV]
  have hset : (fun y => (S.Φ.symm^[n]) (y - a)) ⁻¹' V ∩
      ((fun x => a + (S.Φ^[n]) x) '' U) = (fun x => a + (S.Φ^[n]) x) '' (V ∩ U) := by
    ext y
    constructor
    · rintro ⟨hy, x, hx, rfl⟩
      exact ⟨x, ⟨by simpa only [Set.mem_preimage, hleft x] using hy, hx⟩, rfl⟩
    · rintro ⟨x, ⟨hv, hu⟩, rfl⟩
      exact ⟨by simpa only [Set.mem_preimage, hleft x] using hv, ⟨x, hu, rfl⟩⟩
  rw [hset, ← Set.image_image (fun x => a + x) (S.Φ^[n]), Set.image_add_left,
    measure_preimage_add, himage _ (hV.inter hU), smul_eq_mul, ← mul_assoc, ← mul_pow]
  have hp : 0 < S.lam := by linarith [S.lam_gt]
  rw [← ENNReal.ofReal_mul hp.le, mul_inv_cancel₀ hp.ne', ENNReal.ofReal_one, one_pow, one_mul]

/-- The composition of the actual occurrence maps is an affine cylinder
map with the same depth as the retained word. -/
theorem return_word_affine (edges : List E) :
    ∃ a : T, ∀ x : T,
      edges.foldr (fun e y => S.γ (S.dq e) + S.Φ y) x = a + (S.Φ^[edges.length]) x := by
  induction edges with
  | nil => exact ⟨0, fun x => by simp⟩
  | cons e es ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨S.γ (S.dq e) + S.Φ a, fun x => ?_⟩
    simp only [List.foldr_cons, ha, map_add, List.length_cons, Function.iterate_succ_apply', add_assoc]

/-- Two indexed words over the same terminal window have exactly the
same normalized terminal measure. The words themselves may differ. -/
theorem normalized_return_words_same_terminal (μ : Measure T) [μ.IsAddHaarMeasure]
    (xs ys : List E) (U : Set T) (hU : MeasurableSet U) :
    ∃ a b : T,
      (∀ x : T, xs.foldr (fun e y => S.γ (S.dq e) + S.Φ y) x = a + (S.Φ^[xs.length]) x) ∧
      (∀ x : T, ys.foldr (fun e y => S.γ (S.dq e) + S.Φ y) x = b + (S.Φ^[ys.length]) x) ∧
      (ENNReal.ofReal S.lam) ^ xs.length •
        (μ.restrict ((fun x => a + (S.Φ^[xs.length]) x) '' U)).map
          (fun y => (S.Φ.symm^[xs.length]) (y - a)) =
      (ENNReal.ofReal S.lam) ^ ys.length •
        (μ.restrict ((fun x => b + (S.Φ^[ys.length]) x) '' U)).map
          (fun y => (S.Φ.symm^[ys.length]) (y - b)) := by
  obtain ⟨a, ha⟩ := S.return_word_affine xs
  obtain ⟨b, hb⟩ := S.return_word_affine ys
  exact ⟨a, b, ha, hb, (S.normalized_affine_return_measure μ a xs.length U hU).trans
    (S.normalized_affine_return_measure μ b ys.length U hU).symm⟩

/-- Normalize and pull back a return cylinder while retaining its indexed
mark. The depth-normalized measure is supported on the terminal window
paired with that mark. -/
theorem normalized_marked_affine_return_measure (μ : Measure T) [μ.IsAddHaarMeasure]
    {Mark : Type*} [MeasurableSpace Mark] (mark : Mark)
    (a : T) (n : ℕ) (U : Set T) (hU : MeasurableSet U) :
    (ENNReal.ofReal S.lam) ^ n •
      (μ.restrict ((fun x => a + (S.Φ^[n]) x) '' U)).map
        (fun y => ((S.Φ.symm^[n]) (y - a), mark)) =
      (μ.restrict U).map (fun x => (x, mark)) := by
  have hm : Measurable (fun x : T => (x, mark)) := measurable_id.prodMk measurable_const
  have hb : Measurable (fun y : T => (S.Φ.symm^[n]) (y - a)) :=
    (S.Φ_cont'.iterate n).measurable.comp (measurable_sub_const a)
  have h := congrArg (fun ν : Measure T => ν.map (fun x => (x, mark)))
    (S.normalized_affine_return_measure μ a n U hU)
  rw [Measure.map_smul, Measure.map_map hm hb] at h
  exact h

/-- The normalized marked Haar period has an exact readout on a single
mark slice. Distinct occurrence marks remain distinct after pullback. -/
theorem normalized_marked_period (μ : Measure T) [μ.IsAddHaarMeasure]
    {Mark : Type*} [MeasurableSpace Mark] [MeasurableSingletonClass Mark] [DecidableEq Mark]
    (mark test : Mark) (a : T) (n : ℕ) (U : Set T) (hU : MeasurableSet U) :
    ((ENNReal.ofReal S.lam) ^ n •
      (μ.restrict ((fun x => a + (S.Φ^[n]) x) '' U)).map
        (fun y => ((S.Φ.symm^[n]) (y - a), mark))) (Set.univ ×ˢ {test}) =
      if mark = test then μ U else 0 := by
  have hm : Measurable (fun x : T => (x, mark)) := measurable_id.prodMk measurable_const
  rw [S.normalized_marked_affine_return_measure μ mark a n U hU,
    Measure.map_apply hm
      (MeasurableSet.univ.prod (measurableSet_singleton test))]
  by_cases h : mark = test
  · subst test
    have hs : (fun x : T => (x, mark)) ⁻¹' (Set.univ ×ˢ ({mark} : Set Mark)) = Set.univ := by
      ext x
      simp
    rw [hs, Measure.restrict_apply_univ, if_pos rfl]
  · have hs : (fun x : T => (x, mark)) ⁻¹' (Set.univ ×ˢ ({test} : Set Mark)) = ∅ := by
      ext x
      simp [h]
    rw [hs, measure_empty, if_neg h]

/-- The first indexed pair of occurrences is a canonical mark of the
return word. The internal branch map uses the first occurrences, while
the readout preserves the full pair, including the second occurrences. -/
theorem first_pair_word_period (μ : Measure T) [μ.IsAddHaarMeasure]
    [MeasurableSpace (Option (E × E))] [MeasurableSingletonClass (Option (E × E))]
    [DecidableEq E] (xs ys : List (E × E)) (hne : xs.head? ≠ ys.head?)
    (U : Set T) (hU : MeasurableSet U) :
    ∃ a b : T,
      (∀ x : T, (xs.map Prod.fst).foldr (fun e y => S.γ (S.dq e) + S.Φ y) x =
        a + (S.Φ^[xs.length]) x) ∧
      (∀ x : T, (ys.map Prod.fst).foldr (fun e y => S.γ (S.dq e) + S.Φ y) x =
        b + (S.Φ^[ys.length]) x) ∧
      ((ENNReal.ofReal S.lam) ^ xs.length •
        (μ.restrict ((fun x => a + (S.Φ^[xs.length]) x) '' U)).map
          (fun y => ((S.Φ.symm^[xs.length]) (y - a), xs.head?))) (Set.univ ×ˢ {xs.head?}) = μ U ∧
      ((ENNReal.ofReal S.lam) ^ ys.length •
        (μ.restrict ((fun x => b + (S.Φ^[ys.length]) x) '' U)).map
          (fun y => ((S.Φ.symm^[ys.length]) (y - b), ys.head?))) (Set.univ ×ˢ {xs.head?}) = 0 := by
  obtain ⟨a, ha⟩ := S.return_word_affine (xs.map Prod.fst)
  obtain ⟨b, hb⟩ := S.return_word_affine (ys.map Prod.fst)
  refine ⟨a, b, ?_, ?_, ?_, ?_⟩
  · simpa only [List.length_map] using ha
  · simpa only [List.length_map] using hb
  · simpa using S.normalized_marked_period μ xs.head? xs.head? a xs.length U hU
  · simpa only [if_neg (Ne.symm hne)] using S.normalized_marked_period μ ys.head? xs.head? b ys.length U hU

/-- Haar on the completed internal carrier times physical Lebesgue is
preserved by joint inflation. This is an equality of actual measures. -/
theorem joint_inflate_measurePreserving (μ : Measure T) [μ.IsAddHaarMeasure] :
    MeasurePreserving (fun z : T × ℝ => (S.Φ z.1, S.lam * z.2))
      (μ.prod volume) (μ.prod volume) := by
  have hp : 0 < S.lam := by linarith [S.lam_gt]
  refine ⟨S.Φ_cont.measurable.prodMap (measurable_const_mul S.lam), ?_⟩
  change Measure.map (Prod.map S.Φ (fun x : ℝ => S.lam*x)) (μ.prod volume) = _
  rw [← Measure.map_prod_map μ volume S.Φ_cont.measurable (measurable_const_mul S.lam),
    S.haar_map_inflate μ, Real.map_volume_mul_left hp.ne', abs_of_pos (inv_pos.mpr hp),
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul hp.le, mul_inv_cancel₀ hp.ne', ENNReal.ofReal_one, one_smul]

theorem some_tile_haar_positive (μ : Measure T) [μ.IsAddHaarMeasure] :
    ∃ b, 0 < μ (S.tile b) := by
  by_contra hn
  have hz (b : B) : μ (S.tile b) = 0 := by
    exact nonpos_iff_eq_zero.mp (le_of_not_gt (fun h => hn ⟨b, h⟩))
  have hc : (Set.univ : Set T) =
      ⋃ q : Q, ⋃ b : B, (fun x => S.γ q + x) '' S.tile b := by
    symm
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨q, b, _, _, h⟩ := S.cover z
    exact Set.mem_iUnion₂.mpr ⟨q, b, z-S.γ q, h, by simp⟩
  have hp : μ Set.univ ≠ 0 := (isOpen_univ.measure_pos μ ⟨0, trivial⟩).ne'
  apply hp
  rw [hc]
  apply measure_iUnion_null
  intro q
  apply measure_iUnion_null
  intro b
  rw [Set.image_add_left, measure_preimage_add, hz]

end SelfReplicatingTiling
end Foundations.Substitutions.Geometry
