import Foundations.Substitutions.WilsonTick.SingletSplit
import Foundations.Substitutions.WilsonTick.Tree

/-! Log-free Wilson energy mean from a gauge-fixed partition-function comparison.

The slow singlet frustration mean `Φ` (`SingletSplit`) was only controlled through the Gibbs-variational
`wilson_energy_mean`, whose partition-function lower bound loses `(3/2) log β` per link (gauge orbits
included). Here the comparison is changed at that term:

* `energy_ratio`: `(β/2) E_β energy ≤ log Z(β/2) - log Z(β)` (Jensen for the exact ratio
  `E_β e^{(β/2) S} = Z(β/2)/Z(β)`).
* `link_weight_int`: one link of a plaquette integrates exactly,
  `∫ e^{-β price_p(U[e ↦ u])} du = (2/π) A(β)` for every exterior.
* `ranked_int`, `Z_upper`: for a tree `T` (`Forest`) and a *ranked private-plaquette* assignment of the
  non-tree links (`π e ∋ e`, the other links of `π e` are tree links or of smaller rank),
  `Z(β) ≤ ((2/π) A(β))^M`, `M` = number of non-tree links.
* `Z_lower`: `Z(β) ≥ e^{-16 r β |F|} (∫ bump_r)^M` (tree disintegration; the gauge orbit is not paid).
* `energy_mean_tree`: `E_β energy ≤ (2/β)(M log 128 + 16 |F|)` for `β ≥ 1`, uniformly in the volume.
* `XF_plaq_tree`: the gauge-invariant plaquette replica pairing per plaquette is
  `≤ 4 ((8 log 128 + 192)/β)²`, log-free.

The existence of such a forest and ranked assignment on the periodic lattice is a hypothesis here.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge
open Foundations.Substitutions.WilsonTick.Sphere (σ)
open Foundations.Substitutions.WilsonTick.Radial (A A_upper)
open scoped Real

noncomputable section

set_option autoImplicit false

variable {n : Side}

local notation "Cf" => Config SUtwo n

/-! ### The exact ratio inequality -/

theorem energy_ratio {β : ℝ} (hβ : 0 < β) :
    β / 2 * ∫ U : Cf, energy U ∂wmeas β ≤
      Real.log (partition SUtwo n (β / 2)) - Real.log (partition SUtwo n β) := by
  haveI := wmeas_prob (n := n) β
  have hZ : 0 < partition SUtwo n β := partition_pos β
  have hZ2 : 0 < partition SUtwo n (β / 2) := partition_pos (β / 2)
  set m := ∫ U : Cf, energy U ∂wmeas β
  have hX : Continuous fun U : Cf => Real.exp (β / 2 * energy U) :=
    Real.continuous_exp.comp (continuous_const.mul energy_cont)
  -- exact ratio
  have hratio : ∫ U : Cf, Real.exp (β / 2 * energy U) ∂wmeas β =
      partition SUtwo n (β / 2) / partition SUtwo n β := by
    rw [integral_wmeas β hX]
    congr 1
    unfold partition
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    simp only [bare]
    rw [← Real.exp_add]; congr 1; ring
  -- Jensen through `e^x ≥ e^m (1 + x - m)`
  have hpt : ∀ U : Cf, Real.exp (β / 2 * m) * (1 + (β / 2 * energy U - β / 2 * m)) ≤
      Real.exp (β / 2 * energy U) := fun U => by
    have := Real.add_one_le_exp (β / 2 * energy U - β / 2 * m)
    have h2 : Real.exp (β / 2 * energy U) =
        Real.exp (β / 2 * m) * Real.exp (β / 2 * energy U - β / 2 * m) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have hlin : ∫ U : Cf, Real.exp (β / 2 * m) * (1 + (β / 2 * energy U - β / 2 * m)) ∂wmeas β =
      Real.exp (β / 2 * m) := by
    rw [integral_const_mul]
    have : ∫ U : Cf, (1 + (β / 2 * energy U - β / 2 * m)) ∂wmeas β = 1 := by
      rw [integral_add (f := fun _ => (1 : ℝ)) (g := fun U => β / 2 * energy U - β / 2 * m)
        (integrable_const _) (cf_int β ((continuous_const.mul energy_cont).sub continuous_const)),
        integral_sub (f := fun U => β / 2 * energy U) (g := fun _ => β / 2 * m)
        (cf_int β (continuous_const.mul energy_cont)) (integrable_const _), integral_const_mul]
      simp
      exact sub_self _
    rw [this, mul_one]
  have hJ : Real.exp (β / 2 * m) ≤ partition SUtwo n (β / 2) / partition SUtwo n β := by
    rw [← hratio, ← hlin]
    exact integral_mono (cf_int β (continuous_const.mul (continuous_const.add
      ((continuous_const.mul energy_cont).sub continuous_const)))) (cf_int β hX) hpt
  rw [← Real.log_div hZ2.ne' hZ.ne']
  have := Real.log_le_log (Real.exp_pos _) hJ
  rwa [Real.log_exp] at this

/-! ### One link of a plaquette integrates exactly -/

lemma re_rot (A' q C : ℍ[ℝ]) : (A' * q * C).re = (q * (C * A')).re := by
  rw [mul_assoc A', re_cyc, mul_assoc]

lemma fq_rot (p : Face (Per n)) (k : Fin 4) (U : Cf) :
    ∃ W : ℍ[ℝ], ‖W‖ = 1 ∧ ∀ V : Cf, (∀ j, j ≠ k → qread V p j = qread U p j) →
      (fq V p).re = (qread V p k * W).re := by
  have hn1 : ∀ j, ‖qread U p j‖ = 1 := fun j => qread_norm U p j
  fin_cases k
  · refine ⟨qread U p 1 * qread U p 2 * qread U p 3, by simp [norm_mul, hn1], fun V h => ?_⟩
    show (fq V p).re = (qread V p 0 * (qread U p 1 * qread U p 2 * qread U p 3)).re
    unfold fq; rw [h 1 (by decide), h 2 (by decide), h 3 (by decide)]; simp only [mul_assoc]
  · refine ⟨qread U p 2 * qread U p 3 * qread U p 0, by simp [norm_mul, hn1], fun V h => ?_⟩
    show (fq V p).re = (qread V p 1 * (qread U p 2 * qread U p 3 * qread U p 0)).re
    unfold fq; rw [h 0 (by decide), h 2 (by decide), h 3 (by decide)]
    rw [show qread U p 0 * qread V p 1 * qread U p 2 * qread U p 3 =
      qread U p 0 * qread V p 1 * (qread U p 2 * qread U p 3) by simp only [mul_assoc], re_rot]
  · refine ⟨qread U p 3 * (qread U p 0 * qread U p 1), by simp [norm_mul, hn1], fun V h => ?_⟩
    show (fq V p).re = (qread V p 2 * (qread U p 3 * (qread U p 0 * qread U p 1))).re
    unfold fq; rw [h 0 (by decide), h 1 (by decide), h 3 (by decide)]
    rw [show qread U p 0 * qread U p 1 * qread V p 2 * qread U p 3 =
      (qread U p 0 * qread U p 1) * qread V p 2 * qread U p 3 by simp only [mul_assoc], re_rot]
  · refine ⟨qread U p 0 * qread U p 1 * qread U p 2, by simp [norm_mul, hn1], fun V h => ?_⟩
    show (fq V p).re = (qread V p 3 * (qread U p 0 * qread U p 1 * qread U p 2)).re
    unfold fq; rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), re_cyc]

lemma price_one : SUtwo.price (1 : SUtwo.El) = 0 := by
  have h := price_Φ (lift 1)
  rw [Φ_lift, lift_one] at h
  simpa using h

theorem link_weight_int (hn : 2 ≤ (n : ℕ)) (β : ℝ) (U : Cf) (p : Face (Per n)) (k : Fin 4) :
    ∫ u, Real.exp (-β * SUtwo.price (faceValue (Function.update U (flink p k) u) p))
      ∂SUtwo.probHaar = 2 / π * A β := by
  obtain ⟨W, hW, hrot⟩ := fq_rot p k U
  have hq : ∀ u, ∀ j, j ≠ k → qread (Function.update U (flink p k) u) p j = qread U p j :=
    fun u j hj => qread_update U (flink p k) u p j (fun h => hj (flink_inj hn p h))
  have hre : ∀ u, SUtwo.price (faceValue (Function.update U (flink p k) u) p) =
      1 - (qread (Function.update U (flink p k) u) p k * W).re := fun u => by
    rw [price_fq, hrot _ (hq u)]
  simp_rw [hre]
  rw [haar_integral]
  set c : ℍ[ℝ] := if (fsteps p k).neg then W else star W with hcdef
  have hc : ‖c‖ = 1 := by rw [hcdef]; split_ifs <;> simp [hW]
  have hx : ∀ x : S3, (qread (Function.update U (flink p k) (Φ x)) p k * W).re =
      inner ℝ (x : ℍ[ℝ]) c := fun x => by
    unfold qread
    rw [Function.update_self, lift_Φ]
    by_cases h : (fsteps p k).neg
    · simp only [h, if_true, hcdef, inner_def]
      rw [← Quaternion.re_star, star_mul, star_star, re_cyc]
    · simp [h, hcdef, inner_def]
  have e1 : ∀ x : S3, Real.exp (-β * (1 - inner ℝ (x : ℍ[ℝ]) c)) =
      Real.exp (-β) * Real.exp (β * inner ℝ (x : ℍ[ℝ]) c) := fun x => by
    rw [← Real.exp_add]; congr 1; ring
  simp_rw [hx, e1]
  rw [integral_const_mul, cond_norm c hc β]
  have hσ := σ_univ_pos
  have hpi := Real.pi_pos
  rw [Real.exp_neg]
  field_simp

/-! ### Ranked private plaquettes: the upper bound -/

lemma fixT_update (T : Finset (Edge (Site n))) (U : Cf) (e : Edge (Site n)) (he : e ∉ T) (u : SUtwo.El) :
    fixT T (Function.update U e u) = Function.update (fixT T U) e u := by
  funext l
  by_cases hl : l = e
  · subst hl; simp [fixT, he]
  · simp [fixT, Function.update_of_ne hl]

lemma fixT_cont (T : Finset (Edge (Site n))) : Continuous (fixT (G := SUtwo) (n := n) T) :=
  continuous_pi fun l => by
    unfold fixT
    by_cases h : l ∈ T
    · simp only [h, if_true]; exact continuous_const
    · simp only [h, if_false]; exact continuous_apply l

/-- The private-plaquette weight of a non-tree link. -/
def gw (β : ℝ) (T : Finset (Edge (Site n))) (π' : Edge (Site n) → Face (Per n)) (e : Edge (Site n))
    (U : Cf) : ℝ :=
  Real.exp (-β * SUtwo.price (faceValue (fixT T U) (π' e)))

lemma gw_cont (β : ℝ) (T : Finset (Edge (Site n))) (π' : Edge (Site n) → Face (Per n)) (e : Edge (Site n)) :
    Continuous (gw (n := n) β T π' e) :=
  Real.continuous_exp.comp (continuous_const.mul ((face_cont (π' e)).comp (fixT_cont T)))

lemma prod_gw_cont (β : ℝ) (T N : Finset (Edge (Site n))) (π' : Edge (Site n) → Face (Per n)) :
    Continuous fun U : Cf => ∏ e ∈ N, gw β T π' e U :=
  continuous_finset_prod _ fun e _ => gw_cont β T π' e

lemma prod_gw_le_one {β : ℝ} (hβ : 0 ≤ β) (T N : Finset (Edge (Site n)))
    (π' : Edge (Site n) → Face (Per n)) (U : Cf) : |∏ e ∈ N, gw β T π' e U| ≤ 1 := by
  simp only [gw]
  rw [abs_of_nonneg (Finset.prod_nonneg fun e _ => (Real.exp_pos _).le)]
  refine Finset.prod_le_one (fun e _ => (Real.exp_pos _).le) fun e _ => ?_
  rw [Real.exp_le_one_iff]
  have := (Gauge.price_range SUtwo (faceValue (fixT T U) (π' e))).1
  nlinarith

/-- **Ranked private plaquettes integrate exactly.** -/
theorem ranked_int (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 0 ≤ β) (T : Finset (Edge (Site n)))
    (π' : Edge (Site n) → Face (Per n)) (kp : Edge (Site n) → Fin 4) (ρ : Edge (Site n) → ℕ) :
    ∀ (k : ℕ) (N : Finset (Edge (Site n))), (∀ e ∈ N, e ∉ T) →
      (∀ e ∈ N, flink (π' e) (kp e) = e) →
      (∀ e ∈ N, ∀ j, j ≠ kp e → flink (π' e) j ∈ T ∨ ρ (flink (π' e) j) < ρ e) →
      N.card = k →
      ∫ U, ∏ e ∈ N, gw β T π' e U ∂prior SUtwo n = (2 / π * A β) ^ k := by
  intro k
  induction k with
  | zero =>
    intro N _ _ _ hk
    rw [Finset.card_eq_zero.mp hk]
    simp
  | succ k ih =>
    intro N hNT hspec hrank hk
    have hne : N.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e0, he0, hmax⟩ := N.exists_max_image ρ hne
    have he0T := hNT e0 he0
    set N' := N.erase e0
    have hk' : N'.card = k := by rw [Finset.card_erase_of_mem he0]; omega
    have hind : ∀ e ∈ N', ∀ U u, gw β T π' e (Function.update U e0 u) = gw β T π' e U := by
      intro e he U u
      have heN : e ∈ N := Finset.mem_of_mem_erase he
      have hee0 : e ≠ e0 := Finset.ne_of_mem_erase he
      unfold gw
      rw [fixT_update T U e0 he0T, face_update_out]
      intro j hj
      by_cases hjk : j = kp e
      · rw [hjk, hspec e heN] at hj; exact hee0 hj
      · rcases hrank e heN j hjk with hT | hlt
        · rw [hj] at hT; exact he0T hT
        · rw [hj] at hlt; have := hmax e heN; omega
    have hsplit : ∀ U, ∏ e ∈ N, gw β T π' e U = gw β T π' e0 U * ∏ e ∈ N', gw β T π' e U :=
      fun U => (Finset.mul_prod_erase N (fun e => gw β T π' e U) he0).symm
    rw [prior_update e0 ((prod_gw_cont β T N π').measurable) (prod_gw_le_one hβ T N π')]
    have hinner : ∀ U : Cf, ∫ u, ∏ e ∈ N, gw β T π' e (Function.update U e0 u) ∂SUtwo.probHaar =
        (2 / π * A β) * ∏ e ∈ N', gw β T π' e U := fun U => by
      simp_rw [hsplit]
      have hrest : ∀ u, ∏ e ∈ N', gw β T π' e (Function.update U e0 u) = ∏ e ∈ N', gw β T π' e U :=
        fun u => Finset.prod_congr rfl fun e he => hind e he U u
      simp_rw [hrest]
      rw [integral_mul_const]
      congr 1
      have h := link_weight_int hn β (fixT T U) (π' e0) (kp e0)
      rw [hspec e0 he0] at h
      simp only [gw]
      simp_rw [fixT_update T U e0 he0T]
      exact h
    simp_rw [hinner]
    rw [integral_const_mul, ih N' (fun e he => hNT e (Finset.mem_of_mem_erase he))
      (fun e he => hspec e (Finset.mem_of_mem_erase he))
      (fun e he => hrank e (Finset.mem_of_mem_erase he)) hk', pow_succ]
    ring

/-- The private plaquettes are distinct. -/
lemma priv_inj (T N : Finset (Edge (Site n))) (π' : Edge (Site n) → Face (Per n))
    (kp : Edge (Site n) → Fin 4) (ρ : Edge (Site n) → ℕ) (hNT : ∀ e ∈ N, e ∉ T)
    (hspec : ∀ e ∈ N, flink (π' e) (kp e) = e)
    (hrank : ∀ e ∈ N, ∀ j, j ≠ kp e → flink (π' e) j ∈ T ∨ ρ (flink (π' e) j) < ρ e) :
    Set.InjOn π' N := by
  intro e he e' he' h
  by_contra hne
  have h1 : flink (π' e) (kp e') = e' := by rw [h]; exact hspec e' he'
  have h2 : flink (π' e') (kp e) = e := by rw [← h]; exact hspec e he
  have hk1 : kp e' ≠ kp e := fun hk => hne (by rw [← hspec e he, ← hk, h1])
  have hk2 : kp e ≠ kp e' := fun hk => hk1 hk.symm
  rcases hrank e he (kp e') hk1 with hT | hlt
  · rw [h1] at hT; exact hNT e' he' hT
  · rcases hrank e' he' (kp e) hk2 with hT' | hlt'
    · rw [h2] at hT'; exact hNT e he hT'
    · rw [h1] at hlt; rw [h2] at hlt'; omega

lemma bare_le_prod {β : ℝ} (hβ : 0 ≤ β) (T N : Finset (Edge (Site n))) (π' : Edge (Site n) → Face (Per n))
    (hinj : Set.InjOn π' N) (U : Cf) :
    bare β (fixT T U) ≤ ∏ e ∈ N, gw β T π' e U := by
  unfold gw bare
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  rw [← Finset.mul_sum]
  have hsum : ∑ e ∈ N, SUtwo.price (faceValue (fixT T U) (π' e)) ≤ energy (fixT T U) := by
    rw [← Finset.sum_image (f := fun p => SUtwo.price (faceValue (fixT T U) p)) hinj]
    unfold energy
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun p _ _ => (Gauge.price_range SUtwo _).1
  nlinarith

lemma Z_tree (R : Forest n) (β : ℝ) :
    partition SUtwo n β = ∫ U, bare β (fixT R.T U) ∂prior SUtwo n := by
  have h := wilson_tree (G := SUtwo) R β (fun _ => (1 : ℝ)) (fun _ _ => rfl) measurable_const (C := 1)
    (fun _ => by simp)
  simp only [one_mul] at h
  unfold partition
  exact h

/-- **Upper bound** on the partition function from ranked private plaquettes. -/
theorem Z_upper (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 0 ≤ β) (R : Forest n) (N : Finset (Edge (Site n)))
    (π' : Edge (Site n) → Face (Per n)) (kp : Edge (Site n) → Fin 4) (ρ : Edge (Site n) → ℕ)
    (hNT : ∀ e ∈ N, e ∉ R.T) (hspec : ∀ e ∈ N, flink (π' e) (kp e) = e)
    (hrank : ∀ e ∈ N, ∀ j, j ≠ kp e → flink (π' e) j ∈ R.T ∨ ρ (flink (π' e) j) < ρ e) :
    partition SUtwo n β ≤ (2 / π * A β) ^ N.card := by
  rw [Z_tree R β, ← ranked_int hn hβ R.T π' kp ρ N.card N hNT hspec hrank rfl]
  exact integral_mono (((bare_cont β).comp (fixT_cont R.T)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((prod_gw_cont β R.T N π').integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (bare_le_prod hβ R.T N π' (priv_inj R.T N π' kp ρ hNT hspec hrank))

/-! ### The tree lower bound -/

lemma bare_ge_bump {β r : ℝ} (hβ : 0 ≤ β) (hr0 : 0 < r) (U : Cf) :
    Real.exp (-β * (16 * r * (Fintype.card (Face (Per n))))) * ∏ l, bump r (U l) ≤ bare β U := by
  by_cases hall : ∀ l, SUtwo.price (U l) < r
  · have hE := energy_le U hr0.le fun l => (hall l).le
    have hP : ∏ l, bump r (U l) ≤ 1 :=
      Finset.prod_le_one (fun l _ => bump_nonneg r _) fun l _ => bump_le_one hr0 _
    have hexp : Real.exp (-β * (16 * r * (Fintype.card (Face (Per n))))) ≤ bare β U := by
      unfold bare; apply Real.exp_le_exp.mpr; nlinarith
    calc _ ≤ Real.exp (-β * (16 * r * (Fintype.card (Face (Per n))))) * 1 :=
          mul_le_mul_of_nonneg_left hP (Real.exp_pos _).le
      _ ≤ bare β U := by rw [mul_one]; exact hexp
  · simp only [not_forall, not_lt] at hall
    obtain ⟨l, hl⟩ := hall
    have h0 : ∏ l, bump r (U l) = 0 := Finset.prod_eq_zero (Finset.mem_univ l) (bump_zero hr0 _ hl)
    rw [h0, mul_zero]; exact (bare_pos β U).le

theorem Z_lower {β r : ℝ} (hβ : 0 ≤ β) (hr0 : 0 < r) (R : Forest n) (N : Finset (Edge (Site n)))
    (hN : ∀ e, e ∈ N ↔ e ∉ R.T) :
    Real.exp (-β * (16 * r * (Fintype.card (Face (Per n))))) *
        (∫ g, bump r g ∂SUtwo.probHaar) ^ N.card ≤ partition SUtwo n β := by
  rw [Z_tree R β]
  set f : Edge (Site n) → SUtwo.El → ℝ := fun l g => bump r (if l ∈ R.T then 1 else g)
  have hpt : ∀ U : Cf, Real.exp (-β * (16 * r * (Fintype.card (Face (Per n))))) * ∏ l, f l (U l) ≤
      bare β (fixT R.T U) := fun U => by
    have := bare_ge_bump hβ hr0 (fixT R.T U)
    simpa [f, fixT] using this
  have hfc : Continuous fun U : Cf => ∏ l, f l (U l) :=
    continuous_finset_prod _ fun l _ => by
      simp only [f]
      by_cases h : l ∈ R.T
      · simp only [h, if_true]; exact continuous_const
      · simp only [h, if_false]; exact (bump_cont r).comp (continuous_apply l)
  have hm : ∫ U : Cf, Real.exp (-β * (16 * r * (Fintype.card (Face (Per n))))) * ∏ l, f l (U l)
      ∂prior SUtwo n ≤ ∫ U : Cf, bare β (fixT R.T U) ∂prior SUtwo n :=
    integral_mono ((continuous_const.mul hfc).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (((bare_cont β).comp (fixT_cont R.T)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hpt
  rw [integral_const_mul] at hm
  refine le_trans (le_of_eq ?_) hm
  congr 1
  have hprod : ∫ U : Cf, ∏ l, f l (U l) ∂prior SUtwo n = ∏ l, ∫ g, f l g ∂SUtwo.probHaar := by
    unfold prior; exact integral_fintype_prod_eq_prod f
  rw [hprod]
  have hone : bump r 1 = 1 := by
    unfold bump; rw [price_one, sub_zero, div_self hr0.ne']; simp
  have hl : ∀ l, ∫ g, f l g ∂SUtwo.probHaar = if l ∈ R.T then 1 else ∫ g, bump r g ∂SUtwo.probHaar :=
    fun l => by
      by_cases h : l ∈ R.T
      · simp [f, h, hone]
      · simp [f, h]
  simp_rw [hl]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  congr 1
  ext e; simp [hN e]

/-! ### The log-free energy mean -/

lemma weight_vs_bump {β : ℝ} (hβ : 1 ≤ β) :
    2 / π * A (β / 2) ≤ 128 * ((1 / β) * √(1 / β) / (8 * π)) := by
  have hβ0 : 0 < β := by linarith
  have hA := A_upper (s := β / 2) (by positivity)
  have hpi := Real.pi_pos
  set s := √β with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hβ0
  have hβs : β = s ^ 2 := (Real.sq_sqrt hβ0.le).symm
  have h2 : √(β / 2) = s / √2 := by rw [Real.sqrt_div hβ0.le]
  have h1 : √(1 / β) = 1 / s := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2 : 0 < √2 := by positivity
  have hexp : Real.exp (-(1 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hepos := Real.exp_pos (-(1 / 2))
  rw [h2] at hA
  rw [h1]
  calc 2 / π * A (β / 2) ≤ 2 / π * (2 * √2 * Real.exp (-(1 / 2)) / (β / 2 * (s / √2))) :=
        mul_le_mul_of_nonneg_left hA (by positivity)
    _ = 16 * Real.exp (-(1 / 2)) / (π * s ^ 3) := by
        rw [hβs]; field_simp; rw [show √2 ^ 2 = 2 by rw [pow_two, hsq2]]; ring
    _ ≤ 16 / (π * s ^ 3) := by
        apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
    _ = 128 * ((1 / β) * (1 / s) / (8 * π)) := by rw [hβs]; field_simp; ring

/-- **Log-free Wilson energy mean** from a tree and a ranked private-plaquette assignment. -/
theorem energy_mean_tree (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 1 ≤ β) (R : Forest n)
    (N : Finset (Edge (Site n))) (hN : ∀ e, e ∈ N ↔ e ∉ R.T)
    (π' : Edge (Site n) → Face (Per n)) (kp : Edge (Site n) → Fin 4) (ρ : Edge (Site n) → ℕ)
    (hspec : ∀ e ∈ N, flink (π' e) (kp e) = e)
    (hrank : ∀ e ∈ N, ∀ j, j ≠ kp e → flink (π' e) j ∈ R.T ∨ ρ (flink (π' e) j) < ρ e) :
    ∫ U : Cf, energy U ∂wmeas β ≤
      2 / β * (N.card * Real.log 128 + 16 * (Fintype.card (Face (Per n)) : ℝ)) := by
  have hβ0 : 0 < β := by linarith
  have hNT : ∀ e ∈ N, e ∉ R.T := fun e he => (hN e).mp he
  have hZ := partition_pos (G := SUtwo) (n := n) β
  have hZ2 := partition_pos (G := SUtwo) (n := n) (β / 2)
  set r := 1 / β
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by rw [div_le_one hβ0]; exact hβ
  set b := ∫ g, bump r g ∂SUtwo.probHaar
  have hb : r * √r / (8 * π) ≤ b := bump_mean hr0 hr1
  have hbpos : 0 < b := lt_of_lt_of_le (by have := Real.pi_pos; positivity) hb
  have hup := Z_upper hn (by linarith : (0 : ℝ) ≤ β / 2) R N π' kp ρ hNT hspec hrank
  have hlow := Z_lower hβ0.le hr0 R N hN
  have hrβ : -β * (16 * r * (Fintype.card (Face (Per n)) : ℝ)) = -(16 * (Fintype.card (Face (Per n)) : ℝ)) := by
    simp only [r]; field_simp
  rw [hrβ] at hlow
  have hI : 2 / π * A (β / 2) ≤ 128 * b := (weight_vs_bump hβ).trans (by linarith)
  have hA0 : 0 ≤ 2 / π * A (β / 2) := by
    have := Real.pi_pos
    exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by norm_num)
      fun v _ => Radial.rad_nonneg _ v)
  -- ratio of partition functions
  have hratio : partition SUtwo n (β / 2) ≤
      (128 : ℝ) ^ N.card * Real.exp (16 * (Fintype.card (Face (Per n)) : ℝ)) * partition SUtwo n β := by
    calc partition SUtwo n (β / 2) ≤ (2 / π * A (β / 2)) ^ N.card := hup
      _ ≤ (128 * b) ^ N.card := pow_le_pow_left₀ hA0 hI _
      _ = (128 : ℝ) ^ N.card * Real.exp (16 * (Fintype.card (Face (Per n)) : ℝ)) *
            (Real.exp (-(16 * (Fintype.card (Face (Per n)) : ℝ))) * b ^ N.card) := by
          rw [mul_pow]
          have : Real.exp (16 * (Fintype.card (Face (Per n)) : ℝ)) *
              Real.exp (-(16 * (Fintype.card (Face (Per n)) : ℝ))) = 1 := by
            rw [← Real.exp_add]; simp
          linear_combination (-(128 : ℝ) ^ N.card * b ^ N.card) * this
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)
  have hlog : Real.log (partition SUtwo n (β / 2)) - Real.log (partition SUtwo n β) ≤
      N.card * Real.log 128 + 16 * (Fintype.card (Face (Per n)) : ℝ) := by
    have h1 := Real.log_le_log hZ2 hratio
    rw [Real.log_mul (by positivity) hZ.ne', Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_pow, Real.log_exp] at h1
    linarith
  have hJ := energy_ratio (n := n) hβ0
  rw [show 2 / β * (N.card * Real.log 128 + 16 * (Fintype.card (Face (Per n)) : ℝ)) =
    (N.card * Real.log 128 + 16 * (Fintype.card (Face (Per n)) : ℝ)) / (β / 2) by field_simp]
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **Plaquette replica pairing, log-free**, under the tree hypotheses. -/
theorem XF_plaq_tree (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 1 ≤ β) (R : Forest n)
    (N : Finset (Edge (Site n))) (hN : ∀ e, e ∈ N ↔ e ∉ R.T)
    (π' : Edge (Site n) → Face (Per n)) (kp : Edge (Site n) → Fin 4) (ρ : Edge (Site n) → ℕ)
    (hspec : ∀ e ∈ N, flink (π' e) (kp e) = e)
    (hrank : ∀ e ∈ N, ∀ j, j ≠ kp e → flink (π' e) j ∈ R.T ∨ ρ (flink (π' e) j) < ρ e) :
    (∫ V : Cf, (∫ U : Cf, XF U V ^ 2 ∂wmeas β) ∂wmeas β) / (Fintype.card (Face (Per n)) : ℝ) ≤
      4 * ((8 * Real.log 128 + 192) / β) ^ 2 := by
  have hβ0 : 0 < β := by linarith
  have hn4 : (0 : ℝ) < ((n : ℕ) : ℝ) ^ 4 := by have : 0 < (n : ℕ) := n.pos; positivity
  have hE := energy_mean_tree hn hβ R N hN π' kp ρ hspec hrank
  have hNc : (N.card : ℝ) ≤ 4 * ((n : ℕ) : ℝ) ^ 4 := by
    have : N.card ≤ Fintype.card (Edge (Site n)) := Finset.card_le_univ N
    have h2 : (N.card : ℝ) ≤ (Fintype.card (Edge (Site n)) : ℝ) := by exact_mod_cast this
    rw [card_edge_n] at h2; push_cast at h2; exact h2
  have hl : 0 ≤ Real.log 128 := Real.log_nonneg (by norm_num)
  have hE' : ∫ U : Cf, energy U ∂wmeas β ≤ ((n : ℕ) : ℝ) ^ 4 * ((8 * Real.log 128 + 192) / β) := by
    refine hE.trans ?_
    rw [card_face_n]; push_cast
    rw [show ((n : ℕ) : ℝ) ^ 4 * ((8 * Real.log 128 + 192) / β) =
      2 / β * (4 * ((n : ℕ) : ℝ) ^ 4 * Real.log 128 + 16 * (6 * ((n : ℕ) : ℝ) ^ 4)) by field_simp; ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  have h := XF_double_split β hE'
  rw [card_face_n]; push_cast
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ 24 * (((n : ℕ) : ℝ) ^ 4 * ((8 * Real.log 128 + 192) / β)) ^ 2 / ((n : ℕ) : ℝ) ^ 4 := h
    _ = 4 * ((8 * Real.log 128 + 192) / β) ^ 2 * (6 * ((n : ℕ) : ℝ) ^ 4) := by field_simp; ring

end

end Foundations.Substitutions.WilsonTick.Orient
