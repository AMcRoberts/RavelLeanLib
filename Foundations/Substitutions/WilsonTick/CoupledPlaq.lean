import Foundations.Substitutions.WilsonTick.RepPlaq

/-! The replica plaquette pairing for coupled replicas with a shared exterior.

`RepPlaq` uses independent replicas. For two replicas sharing the exterior of a block, the decorrelation
needs only separate gauge invariance of the coupling at interior sites: for each interior site `x` and
`g ∈ SU(2)`, `(U, V) ↦ (gauge_x(g) U, V)` preserves `Γ`. (This holds for the coupling that draws the two
interiors conditionally independently given a common exterior, since the block-conditional Wilson law is
invariant under interior gauge rotations; the frame-coupled sweep is only jointly covariant.)

* `coupled_orth`: plaquettes with distinct base corners, one of them interior, are uncorrelated under `Γ`.
* `pair_sq`: `⟨F_p(V), F_p(U)⟩² ≤ 8 price_p(U)`.
* `price_wmean`: `E_β[price_p] ≤ R(β)` for every plaquette, `R(β) = (96 + 4 log 8π + 6 log β)/β`.
* `coupled_block`: for plaquettes `P_B` with interior base corners,
  `E_Γ[(Σ_{p ∈ P_B} ⟨F_p(V), F_p(U)⟩)²] ≤ 48 |P_B| R(β)`, independent of the torus size.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge
open scoped Real

noncomputable section

set_option autoImplicit false

variable {n : Side}

/-- The pairing of plaquette `p` across the two replicas. -/
def apair (p : Face (Per n)) (q : Config SUtwo n × Config SUtwo n) : ℝ := inner ℝ (Fp q.2 p) (Fp q.1 p)

lemma apair_cont (p : Face (Per n)) : Continuous (apair p) :=
  ((Fp_cont p).comp continuous_snd).inner ((Fp_cont p).comp continuous_fst)

set_option synthInstance.maxHeartbeats 200000 in
/-- **Coupled corner orthogonality.** -/
theorem coupled_orth (Γ : Measure (Config SUtwo n × Config SUtwo n)) [IsProbabilityMeasure Γ]
    (p q : Face (Per n)) (hpq : p.1 ≠ q.1)
    (hinv : ∀ g : SUtwo.El, MeasurePreserving
      (fun z : Config SUtwo n × Config SUtwo n => (YM.Lattice.gauge (siteG p.1 g) z.1, z.2)) Γ Γ) :
    ∫ z, apair p z * apair q z ∂Γ = 0 := by
  set G : Config SUtwo n × Config SUtwo n → ℝ := fun z => apair p z * apair q z
  have hGc : Continuous G := (apair_cont p).mul (apair_cont q)
  set E := ∫ z, G z ∂Γ
  have hrot : ∀ (g : SUtwo.El) (z : Config SUtwo n × Config SUtwo n),
      G (YM.Lattice.gauge (siteG p.1 g) z.1, z.2) =
        inner ℝ (Fp z.2 p) ((lift g : ℍ[ℝ]) * Fp z.1 p * star (lift g : ℍ[ℝ])) * apair q z := fun g z => by
    simp only [G, apair, Fp_gauge, tq_site_self, tq_site_other (Ne.symm hpq), one_mul, star_one, mul_one]
  have hconst : ∀ g : SUtwo.El, ∫ z, G (YM.Lattice.gauge (siteG p.1 g) z.1, z.2) ∂Γ = E := fun g => by
    have hT := hinv g
    calc ∫ z, G (YM.Lattice.gauge (siteG p.1 g) z.1, z.2) ∂Γ
        = ∫ z, G z ∂(Γ.map fun z : Config SUtwo n × Config SUtwo n =>
            (YM.Lattice.gauge (siteG p.1 g) z.1, z.2)) :=
          (integral_map hT.measurable.aemeasurable hGc.aestronglyMeasurable).symm
      _ = E := by rw [hT.map_eq]
  have hE : E = ∫ g, ∫ z, inner ℝ (Fp z.2 p) ((lift g : ℍ[ℝ]) * Fp z.1 p * star (lift g : ℍ[ℝ])) *
      apair q z ∂Γ ∂SUtwo.probHaar := by
    have h1 : ∫ _g : SUtwo.El, E ∂SUtwo.probHaar = E := by
      rw [integral_const, probReal_univ, one_smul]
    rw [← h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    rw [← hconst g]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => hrot g z)
  have hcont : Continuous (Function.uncurry fun (g : SUtwo.El) (z : Config SUtwo n × Config SUtwo n) =>
      inner ℝ (Fp z.2 p) ((lift g : ℍ[ℝ]) * Fp z.1 p * star (lift g : ℍ[ℝ])) * apair q z) := by
    have hl : Continuous fun w : SUtwo.El × (Config SUtwo n × Config SUtwo n) => ((lift w.1 : S3) : ℍ[ℝ]) :=
      continuous_subtype_val.comp (lift_cont.comp continuous_fst)
    exact (((Fp_cont p).comp (continuous_snd.comp continuous_snd)).inner
      ((hl.mul ((Fp_cont p).comp (continuous_fst.comp continuous_snd))).mul (continuous_star.comp hl))).mul
      ((apair_cont q).comp continuous_snd)
  have hfin : IsFiniteMeasure Γ := inferInstance
  have hsf : SFinite Γ := inferInstance
  have hpp : IsProbabilityMeasure (SUtwo.probHaar.prod Γ) := inferInstance
  have hpc : IsFiniteMeasureOnCompacts (SUtwo.probHaar.prod Γ) := ⟨fun K _ => measure_lt_top _ _⟩
  rw [hE, integral_integral_swap (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hz : ∀ z : Config SUtwo n × Config SUtwo n, ∫ g, inner ℝ (Fp z.2 p)
      ((lift g : ℍ[ℝ]) * Fp z.1 p * star (lift g : ℍ[ℝ])) * apair q z ∂SUtwo.probHaar = 0 := fun z => by
    rw [integral_mul_const, haar_conj_zero (Fp z.2 p) (Fp z.1 p) (by unfold Fp imQ; simp), zero_mul]
  simp_rw [hz]
  exact integral_zero _ _

lemma pair_sq (p : Face (Per n)) (z : Config SUtwo n × Config SUtwo n) :
    apair p z ^ 2 ≤ 8 * SUtwo.price (faceValue z.1 p) := by
  have h1 := abs_real_inner_le_norm (Fp z.2 p) (Fp z.1 p)
  have hV := Fp_sq z.2 p
  have hU := Fp_sq z.1 p
  have hpV := (Gauge.price_range SUtwo (faceValue z.2 p)).2
  have hpU := (Gauge.price_range SUtwo (faceValue z.1 p)).1
  have h3 : apair p z ^ 2 ≤ ‖Fp z.2 p‖ ^ 2 * ‖Fp z.1 p‖ ^ 2 := by
    unfold apair; rw [← mul_pow]; exact sq_le_sq.mpr (h1.trans_eq (abs_of_nonneg (by positivity)).symm)
  calc _ ≤ _ := h3
    _ ≤ (2 * 2) * (2 * SUtwo.price (faceValue z.1 p)) :=
        mul_le_mul (by linarith) hU (sq_nonneg _) (by norm_num)
    _ = _ := by ring

/-- `E_β[price_p] ≤ R(β)`. -/
theorem price_wmean {β : ℝ} (hβ : 1 ≤ β) (p : Face (Per n)) :
    ∫ U, SUtwo.price (faceValue U p) ∂wmeas β ≤ (96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β := by
  have hZ : 0 < partition SUtwo n β := partition_pos β
  rw [integral_wmeas β (face_cont p)]
  have h := price_mean_le (n := n) β p
  have hE := wilson_energy_mean (n := n) hβ
  rw [card_face_n, card_edge_n] at hE
  push_cast at hE
  have hsimp : (16 * (6 * ((n : ℕ) : ℝ) ^ 4) + 4 * ((n : ℕ) : ℝ) ^ 4 *
      (Real.log (8 * π) + 3 / 2 * Real.log β)) / β =
      ((n : ℕ) : ℝ) ^ 4 * ((96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β) := by
    field_simp; ring
  rw [hsimp, div_le_iff₀ hZ] at hE
  have hn4 : (0 : ℝ) < ((n : ℕ) : ℝ) ^ 4 := by have : 0 < (n : ℕ) := n.pos; positivity
  rw [div_le_iff₀ hZ]
  have := h.trans hE
  have hk : ((n : ℕ) : ℝ) ^ 4 * ∫ U, SUtwo.price (faceValue U p) * bare β U ∂prior SUtwo n ≤
      ((n : ℕ) : ℝ) ^ 4 * ((96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β * partition SUtwo n β) := by
    calc _ ≤ _ := this
      _ = _ := by ring
  exact le_of_mul_le_mul_left hk hn4

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 800000 in
/-- **Shared-exterior coupled block inequality** for the replica plaquette pairing. -/
theorem coupled_block {β : ℝ} (hβ : 1 ≤ β) (Γ : Measure (Config SUtwo n × Config SUtwo n))
    [IsProbabilityMeasure Γ] (h1 : Γ.map Prod.fst = wmeas β)
    (XI : Finset (Site n))
    (hinv : ∀ x ∈ XI, ∀ g : SUtwo.El, MeasurePreserving
      (fun z : Config SUtwo n × Config SUtwo n => (YM.Lattice.gauge (siteG x g) z.1, z.2)) Γ Γ)
    (PB : Finset (Face (Per n))) (hPB : ∀ p ∈ PB, p.1 ∈ XI) :
    ∫ z, (∑ p ∈ PB, apair p z) ^ 2 ∂Γ ≤
      48 * PB.card * ((96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β) := by
  classical
  set Rb := (96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β
  have hfin : IsFiniteMeasure Γ := inferInstance
  have hfc : IsFiniteMeasureOnCompacts Γ := ⟨fun K _ => measure_lt_top _ _⟩
  have int : ∀ {f : Config SUtwo n × Config SUtwo n → ℝ}, Continuous f → Integrable f Γ := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsplit : ∀ z, (∑ p ∈ PB, apair p z) ^ 2 =
      (∑ p ∈ PB, ∑ q ∈ PB, if p.1 = q.1 then apair p z * apair q z else 0) +
        ∑ p ∈ PB, ∑ q ∈ PB, (if p.1 = q.1 then 0 else apair p z * apair q z) := fun z => by
    rw [pow_two, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> ring
  have cS : Continuous fun z => ∑ p ∈ PB, ∑ q ∈ PB, if p.1 = q.1 then apair p z * apair q z else 0 :=
    continuous_finset_sum _ fun p _ => continuous_finset_sum _ fun q _ => by
      split_ifs
      · exact (apair_cont p).mul (apair_cont q)
      · exact continuous_const
  have cF : ∀ p q : Face (Per n), Continuous fun z => if p.1 = q.1 then 0 else apair p z * apair q z :=
    fun p q => by
      split_ifs
      · exact continuous_const
      · exact (apair_cont p).mul (apair_cont q)
  have hN : ∫ z, ∑ p ∈ PB, ∑ q ∈ PB, (if p.1 = q.1 then 0 else apair p z * apair q z) ∂Γ = 0 := by
    rw [integral_finset_sum (f := fun p z => ∑ q ∈ PB, if p.1 = q.1 then 0 else apair p z * apair q z) _
      fun p _ => int (continuous_finset_sum _ fun q _ => cF p q)]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [integral_finset_sum (f := fun q z => if p.1 = q.1 then 0 else apair p z * apair q z) _
      fun q _ => int (cF p q)]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases h : p.1 = q.1
    · simp [h]
    · simp only [h, if_false]; exact coupled_orth Γ p q h (hinv p.1 (hPB p hp))
  rw [integral_congr_ae (Filter.Eventually.of_forall hsplit), integral_add (int cS)
    (int (continuous_finset_sum _ fun p _ => continuous_finset_sum _ fun q _ => cF p q)), hN, add_zero]
  -- same corner
  have hcard : ∀ p : Face (Per n), (PB.filter fun q => p.1 = q.1).card ≤ 6 := fun p => by
    have hinj : Set.InjOn (fun q : Face (Per n) => q.2) (PB.filter fun q => p.1 = q.1) := by
      intro a ha b hb hab
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha hb
      exact Prod.ext (ha.2.symm.trans hb.2) hab
    have := Finset.card_le_card_of_injOn (fun q : Face (Per n) => q.2) (fun _ _ => Finset.mem_coe.mpr
      (Finset.mem_univ _)) hinj
    rw [Finset.card_univ] at this
    have h6 : Fintype.card PlaqAxes = 6 := by decide
    omega
  have hsame : ∀ z, (∑ p ∈ PB, ∑ q ∈ PB, if p.1 = q.1 then apair p z * apair q z else 0) ≤
      48 * ∑ p ∈ PB, SUtwo.price (faceValue z.1 p) := fun z => by
    have h1 : (∑ p ∈ PB, ∑ q ∈ PB, if p.1 = q.1 then apair p z * apair q z else 0) ≤
        ∑ p ∈ PB, ∑ q ∈ PB, if p.1 = q.1 then (apair p z ^ 2 + apair q z ^ 2) / 2 else 0 :=
      Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => by
        split_ifs
        · nlinarith [sq_nonneg (apair p z - apair q z)]
        · exact le_refl _
    have hS : (∑ p ∈ PB, ∑ q ∈ PB, (if p.1 = q.1 then apair q z ^ 2 else (0 : ℝ))) =
        ∑ p ∈ PB, ∑ q ∈ PB, (if p.1 = q.1 then apair p z ^ 2 else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      by_cases h : p.1 = q.1
      · simp [h]
      · simp [h, Ne.symm h]
    have h2 : (∑ p ∈ PB, ∑ q ∈ PB, if p.1 = q.1 then (apair p z ^ 2 + apair q z ^ 2) / 2 else (0 : ℝ)) =
        (1 / 2) * ∑ p ∈ PB, ∑ q ∈ PB, (if p.1 = q.1 then apair p z ^ 2 else 0) +
          (1 / 2) * ∑ p ∈ PB, ∑ q ∈ PB, (if p.1 = q.1 then apair p z ^ 2 else 0) := by
      have h2' : ∀ p ∈ PB, (∑ q ∈ PB, if p.1 = q.1 then (apair p z ^ 2 + apair q z ^ 2) / 2 else (0 : ℝ)) =
          (1 / 2) * (∑ q ∈ PB, if p.1 = q.1 then apair p z ^ 2 else 0) +
            (1 / 2) * (∑ q ∈ PB, if p.1 = q.1 then apair q z ^ 2 else 0) := fun p _ => by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs <;> ring
      rw [Finset.sum_congr rfl h2', Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hS]
    have hrow : ∀ p ∈ PB, ∑ q ∈ PB, (if p.1 = q.1 then apair p z ^ 2 else 0) ≤ 6 * apair p z ^ 2 :=
      fun p _ => by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard p) (sq_nonneg _)
    calc _ ≤ _ := h1
      _ = _ := h2
      _ ≤ (1 / 2) * ∑ p ∈ PB, 6 * apair p z ^ 2 + (1 / 2) * ∑ p ∈ PB, 6 * apair p z ^ 2 := by
          gcongr with p hp p hp
          · exact hrow p hp
          · exact hrow p hp
      _ = 6 * ∑ p ∈ PB, apair p z ^ 2 := by rw [← Finset.mul_sum]; ring
      _ ≤ 6 * ∑ p ∈ PB, 8 * SUtwo.price (faceValue z.1 p) := by
          gcongr with p; exact pair_sq p z
      _ = _ := by rw [← Finset.mul_sum]; ring
  have hcp : ∀ p : Face (Per n), Continuous fun z : Config SUtwo n × Config SUtwo n =>
      SUtwo.price (faceValue z.1 p) := fun p => (face_cont p).comp continuous_fst
  have cP : Continuous fun z : Config SUtwo n × Config SUtwo n => 48 * ∑ p ∈ PB, SUtwo.price (faceValue z.1 p) :=
    continuous_const.mul (continuous_finset_sum _ fun p _ => hcp p)
  calc ∫ z, (∑ p ∈ PB, ∑ q ∈ PB, if p.1 = q.1 then apair p z * apair q z else 0) ∂Γ
      ≤ ∫ z, 48 * ∑ p ∈ PB, SUtwo.price (faceValue z.1 p) ∂Γ := integral_mono (int cS) (int cP) hsame
    _ = 48 * ∑ p ∈ PB, ∫ z, SUtwo.price (faceValue z.1 p) ∂Γ := by
        rw [integral_const_mul]
        congr 1
        exact integral_finset_sum PB fun p _ => int (hcp p)
    _ = 48 * ∑ p ∈ PB, ∫ U, SUtwo.price (faceValue U p) ∂wmeas β := by
        congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← h1, integral_map measurable_fst.aemeasurable (face_cont p).aestronglyMeasurable]
    _ ≤ 48 * ∑ _p ∈ PB, Rb := by gcongr with p; exact price_wmean hβ p
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end

end Foundations.Substitutions.WilsonTick.Orient
