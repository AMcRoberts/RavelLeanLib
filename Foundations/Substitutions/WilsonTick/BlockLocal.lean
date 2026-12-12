import Foundations.Substitutions.WilsonTick.CovMixed

/-! Block-local curvature inequality at running coupling, independent of the torus size.

The second-moment bounds of `Decor`/`HeadPair`/`CovMixed` are charged to the total Wilson energy and are
extensive in the torus. For coefficients supported in a block they are charged here to the plaquettes
near the block only.

* `translate_mp`, `wilson_translate`: the actual Wilson measure is invariant under lattice translations
  (`prior` is a product over links, `bare_pull`).
* `face_translate`: `faceValue (translate b U) (x, P) = faceValue U (x + b, P)`.
* `price_mean_le`: `E_β[price_p] ≤ E_β[energy] / n⁴` for every plaquette (unnormalized expectations).
* `second_moment_w`: the second-moment block bound with an arbitrary nonnegative local weight.
* `block_local`: for star pairings `Y_e` supported in a link set `E_B` (`Y_e = 0` off `E_B`), with the
  one-link cancellation, `Y_e² ≤ M L_e` and dependency degree `Δ`,
  `E_β[(Σ_e Y_e)²] ≤ 24 Δ M |E_B| (96 + 4 log 8π + 6 log β) / β` for `β ≥ 1`,
  with no dependence on the torus size.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge
open scoped Real

noncomputable section

set_option autoImplicit false

variable {n : Side}

/-! ### Translation invariance of the Wilson measure -/

/-- The link shift by `b`. -/
def shiftE (b : Site n) : Edge (Site n) ≃ Edge (Site n) := (Equiv.addRight b).prodCongr (Equiv.refl _)

lemma translate_eq (b : Site n) (U : Config SUtwo n) : translate b U = U ∘ shiftE b := rfl

theorem translate_mp (b : Site n) :
    MeasurePreserving (translate b : Config SUtwo n → Config SUtwo n) (prior SUtwo n) (prior SUtwo n) := by
  have hm : Measurable (translate b : Config SUtwo n → Config SUtwo n) :=
    measurable_pi_lambda _ fun e => measurable_pi_apply _
  refine ⟨hm, ?_⟩
  unfold prior
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (translate b : Config SUtwo n → Config SUtwo n) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun e => s ((shiftE b).symm e)) := by
    ext U
    simp only [Set.mem_preimage, Set.mem_univ_pi, translate_eq, Function.comp]
    constructor
    · intro h e
      have := h ((shiftE b).symm e)
      rwa [Equiv.apply_symm_apply] at this
    · intro h e
      have := h (shiftE b e)
      rwa [Equiv.symm_apply_apply] at this
  rw [hpre, Measure.pi_pi]
  exact Equiv.prod_comp (shiftE b).symm (fun e => SUtwo.probHaar (s e))

theorem bare_translate (β : ℝ) (b : Site n) (U : Config SUtwo n) : bare β (translate b U) = bare β U := by
  rw [← pull_one b U, bare_pull]

/-- **Translation invariance of Wilson expectations.** -/
theorem wilson_translate (β : ℝ) (b : Site n) {F : Config SUtwo n → ℝ} (hF : Continuous F) :
    ∫ U, F (translate b U) * bare β U ∂prior SUtwo n = ∫ U, F U * bare β U ∂prior SUtwo n := by
  have hT := translate_mp (n := n) b
  have hg : Continuous fun U : Config SUtwo n => F U * bare β U := hF.mul (bare_cont β)
  calc ∫ U, F (translate b U) * bare β U ∂prior SUtwo n
      = ∫ U, (fun V => F V * bare β V) (translate b U) ∂prior SUtwo n :=
        integral_congr_ae (Filter.Eventually.of_forall fun U => by simp only [bare_translate])
    _ = ∫ V, F V * bare β V ∂(Measure.map (Lattice.translate b : Config SUtwo n → Config SUtwo n) (prior SUtwo n)) :=
        (integral_map hT.measurable.aemeasurable hg.aestronglyMeasurable).symm
    _ = _ := by rw [hT.map_eq]

/-! ### Equal plaquette means -/

theorem face_shift (b : Site n) (U : Config SUtwo n) (p : Face (Per n)) :
    faceValue (Lattice.translate b U) p = faceValue U (p.1 + b, p.2) := by
  unfold faceValue
  rw [← pull_one b U, travel_pull]
  simp [affine]

lemma face_cont (p : Face (Per n)) :
    Continuous fun U : Config SUtwo n => SUtwo.price (faceValue U p) :=
  (Gauge.continuous_price SUtwo).comp (continuous_travel _ _)

/-- **Each plaquette carries at most the average energy**: `n⁴ E[price_p] ≤ E[energy]`. -/
theorem price_mean_le (β : ℝ) (p : Face (Per n)) :
    ((n : ℕ) : ℝ) ^ 4 * ∫ U, SUtwo.price (faceValue U p) * bare β U ∂prior SUtwo n ≤
      ∫ U, energy U * bare β U ∂prior SUtwo n := by
  obtain ⟨x, P⟩ := p
  have heq : ∀ y : Site n, ∫ U, SUtwo.price (faceValue U (y, P)) * bare β U ∂prior SUtwo n =
      ∫ U, SUtwo.price (faceValue U (x, P)) * bare β U ∂prior SUtwo n := fun y => by
    have h := wilson_translate β (y - x) (face_cont (n := n) (x, P))
    simp only [face_shift, add_sub_cancel] at h
    exact h
  have int : ∀ {f : Config SUtwo n → ℝ}, Continuous f → Integrable f (prior SUtwo n) := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum : ∑ y : Site n, ∫ U, SUtwo.price (faceValue U (y, P)) * bare β U ∂prior SUtwo n =
      ((n : ℕ) : ℝ) ^ 4 * ∫ U, SUtwo.price (faceValue U (x, P)) * bare β U ∂prior SUtwo n := by
    rw [Finset.sum_congr rfl fun y _ => heq y, Finset.sum_const, Finset.card_univ, card_site,
      nsmul_eq_mul]; push_cast; ring
  rw [← hsum, ← integral_finset_sum (f := fun y U => SUtwo.price (faceValue U (y, P)) * bare β U) _
    fun y _ => int ((face_cont (y, P)).mul (bare_cont β))]
  refine integral_mono (int (continuous_finset_sum _ fun y _ => (face_cont (y, P)).mul (bare_cont β)))
    (int (energy_cont.mul (bare_cont β))) fun U => ?_
  show ∑ y, SUtwo.price (faceValue U (y, P)) * bare β U ≤ energy U * bare β U
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (bare_pos β U).le
  unfold energy
  rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun y _ => Finset.single_le_sum (f := fun P' => SUtwo.price (faceValue U (y, P')))
    (fun P' _ => (Gauge.price_range SUtwo _).1) (Finset.mem_univ P)

/-! ### Second moment with a local weight -/

theorem second_moment_w (Y : Edge (Site n) → Config SUtwo n → ℝ) (hYc : ∀ e, Continuous (Y e))
    (β : ℝ) (hzero : ∀ e e', ¬ (e' = e) → (∀ U u, Y e' (Function.update U e u) = Y e' U) →
      ∫ U, bare β U * (Y e U * Y e' U) ∂prior SUtwo n = 0)
    (w : Edge (Site n) → Config SUtwo n → ℝ) (hwc : ∀ e, Continuous (w e))
    {M : ℝ} (hsq : ∀ e U, Y e U ^ 2 ≤ M * w e U)
    (R : Edge (Site n) → Edge (Site n) → Prop) [DecidableRel R] (hRr : ∀ e, R e e)
    (hRs : ∀ e e', R e e' → R e' e) {Δ : ℕ} (hdeg : ∀ e, (Finset.univ.filter (R e)).card ≤ Δ)
    (hind : ∀ e e', ¬ R e e' → ∀ U u, Y e' (Function.update U e u) = Y e' U) :
    ∫ U, bare β U * (∑ e, Y e U) ^ 2 ∂prior SUtwo n ≤
      Δ * M * ∫ U, (∑ e, w e U) * bare β U ∂prior SUtwo n := by
  set A := fun U : Config SUtwo n => ∑ e, ∑ e', if R e e' then Y e U * Y e' U else 0
  set Nn := fun U : Config SUtwo n => ∑ e, ∑ e', if R e e' then 0 else Y e U * Y e' U
  have hsplit : ∀ U, (∑ e, Y e U) ^ 2 = A U + Nn U := fun U => by
    simp only [A, Nn]
    rw [pow_two, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e' _ => ?_
    split_ifs <;> ring
  have cA : Continuous A := continuous_finset_sum _ fun e _ => continuous_finset_sum _ fun e' _ => by
    split_ifs
    · exact (hYc e).mul (hYc e')
    · exact continuous_const
  have cN : Continuous Nn := continuous_finset_sum _ fun e _ => continuous_finset_sum _ fun e' _ => by
    split_ifs
    · exact continuous_const
    · exact (hYc e).mul (hYc e')
  have int : ∀ {f : Config SUtwo n → ℝ}, Continuous f → Integrable f (prior SUtwo n) := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcongr : ∫ U, bare β U * (∑ e, Y e U) ^ 2 ∂prior SUtwo n =
      ∫ U, (bare β U * A U + bare β U * Nn U) ∂prior SUtwo n :=
    integral_congr_ae (Filter.Eventually.of_forall fun U => by
      show bare β U * (∑ e, Y e U) ^ 2 = _
      rw [hsplit U, mul_add])
  rw [hcongr, integral_add (f := fun U => bare β U * A U) (g := fun U => bare β U * Nn U)
    (int ((bare_cont β).mul cA)) (int ((bare_cont β).mul cN))]
  have hN : ∫ U, bare β U * Nn U ∂prior SUtwo n = 0 := by
    set F : Edge (Site n) → Edge (Site n) → Config SUtwo n → ℝ :=
      fun e e' U => bare β U * (if R e e' then 0 else Y e U * Y e' U) with hFdef
    have cF : ∀ e e', Continuous (F e e') := fun e e' => by
      simp only [hFdef]
      by_cases h : R e e'
      · simp only [h, if_true, mul_zero]; exact continuous_const
      · simp only [h, if_false]; exact (bare_cont β).mul ((hYc e).mul (hYc e'))
    have e1 : ∫ U, bare β U * Nn U ∂prior SUtwo n = ∫ U, ∑ e, ∑ e', F e e' U ∂prior SUtwo n :=
      integral_congr_ae (Filter.Eventually.of_forall fun U => by
        show bare β U * (∑ e, ∑ e', if R e e' then 0 else Y e U * Y e' U) = _
        simp only [hFdef, Finset.mul_sum])
    rw [e1, integral_finset_sum (f := fun e U => ∑ e', F e e' U) _
      fun e _ => int (continuous_finset_sum _ fun e' _ => cF e e')]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [integral_finset_sum (f := fun e' U => F e e' U) _ fun e' _ => int (cF e e')]
    refine Finset.sum_eq_zero fun e' _ => ?_
    simp only [hFdef]
    by_cases h : R e e'
    · simp [h]
    · simp only [h, if_false]
      exact hzero e e' (fun he => h (he ▸ hRr e)) (hind e e' h)
  rw [hN, add_zero]
  have hA : ∀ U, A U ≤ Δ * M * ∑ e, w e U := fun U => by
    have h1 : A U ≤ ∑ e, ∑ e', if R e e' then (Y e U ^ 2 + Y e' U ^ 2) / 2 else 0 :=
      Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun e' _ => by
        split_ifs
        · nlinarith [sq_nonneg (Y e U - Y e' U)]
        · exact le_refl _
    have h2 : (∑ e, ∑ e', if R e e' then (Y e U ^ 2 + Y e' U ^ 2) / 2 else (0 : ℝ)) =
        (1 / 2) * ∑ e, ∑ e', (if R e e' then Y e U ^ 2 else 0) +
          (1 / 2) * ∑ e', ∑ e, (if R e e' then Y e' U ^ 2 else 0) := by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun e' e => if R e e' then Y e' U ^ 2 else (0 : ℝ)),
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e' _ => ?_
      split_ifs <;> ring
    have hdeg1 : ∀ e, ∑ e', (if R e e' then Y e U ^ 2 else 0) ≤ Δ * Y e U ^ 2 := fun e => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg e) (sq_nonneg _)
    have hdeg2 : ∀ e', ∑ e, (if R e e' then Y e' U ^ 2 else 0) ≤ Δ * Y e' U ^ 2 := fun e' => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hsub : Finset.univ.filter (fun e => R e e') ⊆ Finset.univ.filter (R e') := by
        intro e he; simp only [Finset.mem_filter] at he ⊢; exact ⟨he.1, hRs _ _ he.2⟩
      exact_mod_cast (Finset.card_le_card hsub).trans (hdeg e')
    have h3 : ∑ e, Y e U ^ 2 ≤ M * ∑ e, w e U := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun e _ => hsq e U
    calc A U ≤ _ := h1
      _ = _ := h2
      _ ≤ (1 / 2) * ∑ e, (Δ : ℝ) * Y e U ^ 2 + (1 / 2) * ∑ e', (Δ : ℝ) * Y e' U ^ 2 := by
          gcongr with e _ e' _
          · exact hdeg1 e
          · exact hdeg2 e'
      _ = Δ * ∑ e, Y e U ^ 2 := by rw [← Finset.mul_sum]; ring
      _ ≤ Δ * (M * ∑ e, w e U) := by gcongr
      _ = Δ * M * ∑ e, w e U := by ring
  calc ∫ U, bare β U * A U ∂prior SUtwo n
      ≤ ∫ U, Δ * M * ((∑ e, w e U) * bare β U) ∂prior SUtwo n :=
        integral_mono (int ((bare_cont β).mul cA))
          (int (continuous_const.mul ((continuous_finset_sum _ fun e _ => hwc e).mul (bare_cont β))))
          fun U => by
            have := mul_le_mul_of_nonneg_left (hA U) (bare_pos β U).le
            linarith [this]
    _ = _ := integral_const_mul _ _

/-! ### The block-local inequality -/

/-- The local energy `L_e = Σ_{p ∋ e} price_p`. -/
def Lloc (e : Edge (Site n)) (U : Config SUtwo n) : ℝ := ∑ p ∈ through e, SUtwo.price (faceValue U p)

lemma Lloc_cont (e : Edge (Site n)) : Continuous (Lloc e) :=
  continuous_finset_sum _ fun p _ => face_cont p

/-- **Block-local curvature inequality at running coupling**, independent of the torus size. -/
theorem block_local (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 1 ≤ β) (EB : Finset (Edge (Site n)))
    (Y : Edge (Site n) → Config SUtwo n → ℝ) (hYc : ∀ e, Continuous (Y e))
    (hzero : ∀ e e', ¬ (e' = e) → (∀ U u, Y e' (Function.update U e u) = Y e' U) →
      ∫ U, bare β U * (Y e U * Y e' U) ∂prior SUtwo n = 0)
    (hsupp : ∀ e, e ∉ EB → ∀ U, Y e U = 0)
    {M : ℝ} (hM : 0 ≤ M) (hsq : ∀ e U, Y e U ^ 2 ≤ M * Lloc e U)
    (R : Edge (Site n) → Edge (Site n) → Prop) [DecidableRel R] (hRr : ∀ e, R e e)
    (hRs : ∀ e e', R e e' → R e' e) {Δ : ℕ} (hdeg : ∀ e, (Finset.univ.filter (R e)).card ≤ Δ)
    (hind : ∀ e e', ¬ R e e' → ∀ U u, Y e' (Function.update U e u) = Y e' U) :
    (∫ U, bare β U * (∑ e, Y e U) ^ 2 ∂prior SUtwo n) / partition SUtwo n β ≤
      24 * Δ * M * EB.card * ((96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β) := by
  classical
  have hZ : 0 < partition SUtwo n β := partition_pos β
  have hβ0 : 0 < β := by linarith
  set w : Edge (Site n) → Config SUtwo n → ℝ := fun e U => if e ∈ EB then Lloc e U else 0 with hwdef
  have hwc : ∀ e, Continuous (w e) := fun e => by
    simp only [hwdef]; split_ifs
    · exact Lloc_cont e
    · exact continuous_const
  have hsqw : ∀ e U, Y e U ^ 2 ≤ M * w e U := fun e U => by
    simp only [hwdef]; split_ifs with h
    · exact hsq e U
    · rw [hsupp e h U]; simp
  have h1 := second_moment_w Y hYc β hzero w hwc hsqw R hRr hRs hdeg hind
  have int : ∀ {f : Config SUtwo n → ℝ}, Continuous f → Integrable f (prior SUtwo n) := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- the local weight against the average energy
  have hloc : ((n : ℕ) : ℝ) ^ 4 * ∫ U, (∑ e, w e U) * bare β U ∂prior SUtwo n ≤
      24 * EB.card * ∫ U, energy U * bare β U ∂prior SUtwo n := by
    have hsw : ∀ U, (∑ e, w e U) * bare β U = ∑ e ∈ EB, ∑ p ∈ through e,
        SUtwo.price (faceValue U p) * bare β U := fun U => by
      simp only [hwdef]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_mul]
      exact Finset.sum_congr rfl fun e _ => by unfold Lloc; rw [Finset.sum_mul]
    rw [integral_congr_ae (Filter.Eventually.of_forall hsw),
      integral_finset_sum (f := fun e U => ∑ p ∈ through e, SUtwo.price (faceValue U p) * bare β U) _
        fun e _ => int (continuous_finset_sum _ fun p _ => (face_cont p).mul (bare_cont β))]
    rw [Finset.mul_sum]
    have hE0 : 0 ≤ ∫ U, energy U * bare β U ∂prior SUtwo n :=
      integral_nonneg fun U => mul_nonneg (energy_nonneg U) (bare_pos β U).le
    calc ∑ e ∈ EB, ((n : ℕ) : ℝ) ^ 4 * ∫ U, ∑ p ∈ through e, SUtwo.price (faceValue U p) * bare β U
          ∂prior SUtwo n
        ≤ ∑ e ∈ EB, 24 * ∫ U, energy U * bare β U ∂prior SUtwo n := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [integral_finset_sum (f := fun p U => SUtwo.price (faceValue U p) * bare β U) _
            fun p _ => int ((face_cont p).mul (bare_cont β)), Finset.mul_sum]
          calc ∑ p ∈ through e, ((n : ℕ) : ℝ) ^ 4 * ∫ U, SUtwo.price (faceValue U p) * bare β U ∂prior SUtwo n
              ≤ ∑ p ∈ through e, ∫ U, energy U * bare β U ∂prior SUtwo n :=
                Finset.sum_le_sum fun p _ => price_mean_le β p
            _ = (through e).card * ∫ U, energy U * bare β U ∂prior SUtwo n := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 24 * ∫ U, energy U * bare β U ∂prior SUtwo n :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast card_through_le e) hE0
      _ = 24 * EB.card * ∫ U, energy U * bare β U ∂prior SUtwo n := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hE := wilson_energy_mean (n := n) hβ
  rw [card_face_n, card_edge_n] at hE
  push_cast at hE
  rw [div_le_iff₀ hZ] at hE
  have hn4 : (0 : ℝ) < ((n : ℕ) : ℝ) ^ 4 := by have : 0 < (n : ℕ) := n.pos; positivity
  rw [div_le_iff₀ hZ]
  have hlogβ : 0 ≤ Real.log β := Real.log_nonneg hβ
  have hw0 : 0 ≤ ∫ U, (∑ e, w e U) * bare β U ∂prior SUtwo n :=
    integral_nonneg fun U => mul_nonneg (Finset.sum_nonneg fun e _ => by
      simp only [hwdef]; split_ifs
      · exact Finset.sum_nonneg fun p _ => (Gauge.price_range SUtwo _).1
      · exact le_refl _) (bare_pos β U).le
  have hkey : ((n : ℕ) : ℝ) ^ 4 * ∫ U, (∑ e, w e U) * bare β U ∂prior SUtwo n ≤
      24 * EB.card * (((16 * (6 * ((n : ℕ) : ℝ) ^ 4) + 4 * ((n : ℕ) : ℝ) ^ 4 *
        (Real.log (8 * π) + 3 / 2 * Real.log β)) / β) * partition SUtwo n β) :=
    hloc.trans (mul_le_mul_of_nonneg_left hE (by positivity))
  have hsimp : (16 * (6 * ((n : ℕ) : ℝ) ^ 4) + 4 * ((n : ℕ) : ℝ) ^ 4 *
      (Real.log (8 * π) + 3 / 2 * Real.log β)) / β =
      ((n : ℕ) : ℝ) ^ 4 * ((96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β) := by
    field_simp; ring
  rw [hsimp] at hkey
  have hw : ∫ U, (∑ e, w e U) * bare β U ∂prior SUtwo n ≤
      24 * EB.card * (((96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β) * partition SUtwo n β) := by
    have : ((n : ℕ) : ℝ) ^ 4 * ∫ U, (∑ e, w e U) * bare β U ∂prior SUtwo n ≤
        ((n : ℕ) : ℝ) ^ 4 * (24 * EB.card * (((96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β) *
          partition SUtwo n β)) := by
      calc _ ≤ _ := hkey
        _ = _ := by ring
    exact le_of_mul_le_mul_left this hn4
  calc ∫ U, bare β U * (∑ e, Y e U) ^ 2 ∂prior SUtwo n
      ≤ Δ * M * ∫ U, (∑ e, w e U) * bare β U ∂prior SUtwo n := h1
    _ ≤ Δ * M * (24 * EB.card * (((96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β) *
          partition SUtwo n β)) := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by ring

end

end Foundations.Substitutions.WilsonTick.Orient
