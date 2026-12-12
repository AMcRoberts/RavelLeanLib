import Foundations.Substitutions.WilsonTick.Nonlinear
import Foundations.Substitutions.WilsonTick.Replica

/-! The actual conditional one-link law of the Wilson measure, on the unit sphere.

* `prior_update`: one-link resampling of the product Haar prior,
  `∫ F dprior = ∫ (∫ F (U with U_e := u) dHaar(u)) dprior(U)` (exchange of all other links between two
  independent replicas, `Replica.exch_preserving`).
* `flink_inj`: for `n ≥ 2` the four links of a face are distinct, so a link occurs in a face at most
  once.
* `bare_update`: with `P` the faces through `e` and `S` the summed staple (independent of `U_e`),
  `bare β (U with U_e := u) = exp (-β E_out(U) - β |P|) · exp (β Re tr (u S) / r)`.
* `wilson_link`: `∫ bare · F dprior = ∫ exp(-β E_out - β|P|) ∫ exp(β Re tr(u S)/r) F(U_e := u) du dprior`.
* `wilson_link_sphere` (SU(2)): the inner Haar integral is
  `σ(S³)⁻¹ ∫_{S³} exp (β ⟪x, s̄⟫) F (U_e := Φ x) dσ(x)`, where `φ s = S`. So conditional on all
  other links, `U_e = Φ x` with `x` distributed as `exp (κ ⟪x, c⟫) dσ(x)`, `κ = β ‖s‖`,
  `c = s̄ / ‖s‖`: the radial form used in `Radial`.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations
open Foundations.Substitutions.WilsonTick.Bridge
open Foundations.Substitutions.WilsonTick.SU2 (φ φ_mul φ_star φ_trace φ_add φ_staple)
open scoped Quaternion

noncomputable section

set_option autoImplicit false

variable {G : Gauge} {n : Side}

/-! ### One-link resampling of the prior -/

lemma exch_update (e : Edge (Site n)) (q : Config G n × Config G n) :
    (Replica.exch (univ.erase e) q).1 = Function.update q.1 e (q.2 e) := by
  funext p
  by_cases h : p = e
  · subst h; simp [Replica.exch]
  · simp [Replica.exch, h]

/-- **One-link resampling** of the product Haar prior. -/
theorem prior_update (e : Edge (Site n)) {F : Config G n → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ U, |F U| ≤ C) :
    ∫ U, F U ∂prior G n = ∫ U, (∫ u, F (Function.update U e u) ∂G.probHaar) ∂prior G n := by
  set μ := prior G n
  have hmeas : Measurable fun q : Config G n × Config G n => F (Replica.exch (univ.erase e) q).1 :=
    hF.comp (measurable_fst.comp (Replica.exch_preserving G.probHaar (univ.erase e)).measurable)
  have hint1 : Integrable (fun q : Config G n × Config G n => F q.1) (μ.prod μ) :=
    Integrable.of_bound (hF.comp measurable_fst).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun q => by simpa using hC q.1)
  have h1 : ∫ U, F U ∂μ = ∫ q, F q.1 ∂(μ.prod μ) := by
    rw [integral_prod (fun q : Config G n × Config G n => F q.1) hint1]; simp
  have h2 : ∫ q, F q.1 ∂(μ.prod μ) = ∫ q, F (Replica.exch (univ.erase e) q).1 ∂(μ.prod μ) :=
    (Replica.integral_exch (univ.erase e) (F := fun q => F q.1) (hF.comp measurable_fst)).symm
  have hint : Integrable (fun q : Config G n × Config G n => F (Replica.exch (univ.erase e) q).1)
      (μ.prod μ) :=
    Integrable.of_bound hmeas.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun q => by simpa using hC _)
  rw [h1, h2, integral_prod _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only [exch_update]
  have hev := measurePreserving_eval (fun _ : Edge (Site n) => G.probHaar) e
  have key := integral_map (μ := Measure.pi fun _ : Edge (Site n) => G.probHaar)
    hev.measurable.aemeasurable (f := fun u => F (Function.update U e u))
    (hF.comp (measurable_update U)).aestronglyMeasurable
  rw [hev.map_eq] at key
  exact key.symm

/-! ### Face geometry: a link occurs in a face at most once -/

lemma flink_vals (p : Face (Per n)) :
    flink p 0 = (p.1, p.2.val.1) ∧ flink p 1 = (p.1 + step p.2.val.1, p.2.val.2) ∧
      flink p 2 = (p.1 + step p.2.val.2, p.2.val.1) ∧ flink p 3 = (p.1, p.2.val.2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp [flink, fsteps, fpos, Step.used, posDir, negDir, Step.vec] <;> abel

lemma step_ne_zero (hn : 2 ≤ (n : ℕ)) (i : Axis) : (step i : Site n) ≠ 0 := by
  intro h
  have h1 := congr_fun h i
  simp only [step_apply, if_true, Pi.zero_apply] at h1
  have : (1 : Per n).val = 1 := by
    rw [ZMod.val_one_eq_one_mod]; exact Nat.mod_eq_of_lt (by omega)
  rw [h1, ZMod.val_zero] at this; exact absurd this (by norm_num)

/-- **A face uses each link at most once** (`n ≥ 2`). -/
theorem flink_inj (hn : 2 ≤ (n : ℕ)) (p : Face (Per n)) : Function.Injective (flink p) := by
  obtain ⟨h0, h1, h2, h3⟩ := flink_vals p
  have hμν : p.2.val.1 ≠ p.2.val.2 := ne_of_lt p.2.property
  have hs : ∀ i, p.1 ≠ p.1 + step i := fun i h =>
    step_ne_zero hn i (by simpa using (add_eq_left.mp h.symm))
  intro k k' hk
  fin_cases k <;> fin_cases k' <;> simp_all [Prod.ext_iff]

/-! ### The Wilson weight as a function of one link -/

lemma read_update (U : Config G n) (e : Edge (Site n)) (u : G.El) (p : Face (Per n)) (k : Fin 4)
    (hk : flink p k ≠ e) :
    (fsteps p k).read (Function.update U e u) (fpos p k) = (fsteps p k).read U (fpos p k) := by
  unfold Step.read
  have : (fsteps p k).used (fpos p k) ≠ e := hk
  simp [Function.update_of_ne this]

lemma Xm_update (U : Config G n) (e : Edge (Site n)) (u : G.El) (p : Face (Per n)) (k : Fin 4)
    (hk : flink p k ≠ e) : Xm (Function.update U e u) p k = Xm U p k := by
  unfold Xm; rw [read_update U e u p k hk]

/-- Faces avoiding `e` do not see it. -/
lemma face_update_out (U : Config G n) (e : Edge (Site n)) (u : G.El) (p : Face (Per n))
    (hp : ∀ k, flink p k ≠ e) : faceValue (Function.update U e u) p = faceValue U p := by
  rw [face_list, face_list]
  congr 1
  exact List.ofFn_inj.mpr (funext fun k => read_update U e u p k (hp k))

/-- The staple at `e` does not depend on `U_e`. -/
lemma staple_update (hn : 2 ≤ (n : ℕ)) (U : Config G n) (e : Edge (Site n)) (u : G.El)
    (p : Face (Per n)) (k : Fin 4) (hk : flink p k = e) :
    staple (Function.update U e u) p k = staple U p k := by
  have hne : ∀ j : Fin 4, j ≠ 0 → flink p (k + j) ≠ e := fun j hj h =>
    hj (by have := flink_inj hn p (h.trans hk.symm); simpa using this)
  unfold staple
  rw [Xm_update U e u p _ (hne 1 (by decide)), Xm_update U e u p _ (hne 2 (by decide)),
    Xm_update U e u p _ (hne 3 (by decide))]

open Classical in
/-- Faces through `e`. -/
def through (e : Edge (Site n)) : Finset (Face (Per n)) := univ.filter fun p => ∃ k, flink p k = e

open Classical in
/-- The position of `e` in a face through it. -/
def pos (e : Edge (Site n)) (p : Face (Per n)) : Fin 4 :=
  if h : ∃ k, flink p k = e then h.choose else 0

lemma pos_spec (e : Edge (Site n)) (p : Face (Per n)) (hp : p ∈ through e) : flink p (pos e p) = e := by
  classical
  have h : ∃ k, flink p k = e := by simpa [through] using hp
  simp only [pos, dif_pos h]; exact h.choose_spec

/-- The summed staple at `e`. -/
def stapleSum (U : Config G n) (e : Edge (Site n)) : G.Mat := ∑ p ∈ through e, staple U p (pos e p)

open Classical in
/-- The action of the faces avoiding `e`. -/
def Eout (U : Config G n) (e : Edge (Site n)) : ℝ := ∑ p ∈ univ.filter (fun p => p ∉ through e),
  G.price (faceValue U p)

lemma stapleSum_update (hn : 2 ≤ (n : ℕ)) (U : Config G n) (e : Edge (Site n)) (u : G.El) :
    stapleSum (Function.update U e u) e = stapleSum U e :=
  Finset.sum_congr rfl fun p hp => staple_update hn U e u p _ (pos_spec e p hp)

lemma Eout_update (U : Config G n) (e : Edge (Site n)) (u : G.El) :
    Eout (Function.update U e u) e = Eout U e := by
  classical
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : p ∉ through e := (Finset.mem_filter.mp hp).2
  have : ∀ k, flink p k ≠ e := fun k hk => hp' (by simp [through]; exact ⟨k, hk⟩)
  rw [face_update_out U e u p this]

/-- **Energy as a function of one link**. -/
theorem energy_update (hn : 2 ≤ (n : ℕ)) (U : Config G n) (e : Edge (Site n)) (u : G.El) :
    energy (Function.update U e u) = Eout U e + (through e).card -
      (G.mat u * stapleSum U e).trace.re / G.repDim := by
  classical
  have hs := staple_sum (Function.update U e u) e (through e) (pos e) (fun p hp => pos_spec e p hp)
  rw [show (∑ p ∈ through e, staple (Function.update U e u) p (pos e p)) = stapleSum U e from
    Finset.sum_congr rfl fun p hp => staple_update hn U e u p _ (pos_spec e p hp)] at hs
  simp only [Function.update_self] at hs
  unfold energy
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun p => p ∈ through e)]
  have hf : univ.filter (fun p => p ∈ through e) = through e := by ext p; simp
  rw [hf, ← hs, ← Eout_update U e u]
  unfold Eout
  rw [Finset.sum_sub_distrib]
  simp; ring

/-- **Wilson weight as a function of one link**. -/
theorem bare_update (hn : 2 ≤ (n : ℕ)) (β : ℝ) (U : Config G n) (e : Edge (Site n)) (u : G.El) :
    bare β (Function.update U e u) = Real.exp (-β * (Eout U e + (through e).card)) *
      Real.exp (β * ((G.mat u * stapleSum U e).trace.re / G.repDim)) := by
  unfold bare
  rw [energy_update hn, ← Real.exp_add]; ring_nf

lemma bare_le_one {β : ℝ} (hβ : 0 ≤ β) (U : Config G n) : bare β U ≤ 1 := by
  unfold bare; rw [Real.exp_le_one_iff]; nlinarith [energy_nonneg U]

/-- **Actual conditional one-link law**: integrate the Wilson weight one link at a time. -/
theorem wilson_link (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 0 ≤ β) (e : Edge (Site n))
    {F : Config G n → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ U, |F U| ≤ C) :
    ∫ U, bare β U * F U ∂prior G n =
      ∫ U, Real.exp (-β * (Eout U e + (through e).card)) *
        ∫ u, Real.exp (β * ((G.mat u * stapleSum U e).trace.re / G.repDim)) *
          F (Function.update U e u) ∂G.probHaar ∂prior G n := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (fun _ => 1))
  rw [prior_update e (F := fun U => bare β U * F U) ((measurable_bare β).mul hF) (C := C) (fun U => by
    rw [abs_mul, abs_of_pos (bare_pos β U)]
    nlinarith [bare_le_one hβ U, bare_pos β U, hC U, abs_nonneg (F U)])]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only [bare_update hn β U e]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  ring

/-! ### SU(2): the conditional link law on the unit sphere -/

/-- The quaternion of the staple of face `p` at position `k`. -/
def squat (U : Config SUtwo n) (p : Face (Per n)) (k : Fin 4) : ℍ[ℝ] :=
  if (fsteps p k).neg then star (qread U p (k + 1) * qread U p (k + 2) * qread U p (k + 3))
  else qread U p (k + 1) * qread U p (k + 2) * qread U p (k + 3)

lemma staple_q (U : Config SUtwo n) (p : Face (Per n)) (k : Fin 4) :
    staple U p k = φ (squat U p k) := by
  unfold staple squat
  rw [Xm_q, Xm_q, Xm_q]
  split_ifs
  · rw [φ_star, φ_mul, φ_mul]; rfl
  · rw [φ_mul, φ_mul]; rfl

/-- The summed staple quaternion. -/
def sq (U : Config SUtwo n) (e : Edge (Site n)) : ℍ[ℝ] := ∑ p ∈ through e, squat U p (pos e p)

lemma φ_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ]) : φ (∑ i ∈ s, f i) = ∑ i ∈ s, φ (f i) :=
  map_sum φL f s

lemma stapleSum_q (U : Config SUtwo n) (e : Edge (Site n)) : stapleSum U e = φ (sq U e) := by
  unfold stapleSum sq
  rw [φ_sum]
  exact Finset.sum_congr rfl fun p _ => staple_q U p _

lemma pairing_Φ (x : S3) (s : ℍ[ℝ]) (S : SUtwo.Mat) (hS : S = φ s) :
    (SUtwo.mat (Φ x) * S).trace.re / SUtwo.repDim = inner ℝ (x : ℍ[ℝ]) (star s) := by
  rw [repDim_two, hS, ← φ_staple]; rfl

/-- **SU(2) conditional link law on `S³`**: conditional on the other links, the link is `Φ x` with
`x` weighted by `exp (β ⟪x, s̄⟫)` against the sphere measure. -/
theorem wilson_link_sphere (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 0 ≤ β) (e : Edge (Site n))
    {F : Config SUtwo n → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ U, |F U| ≤ C) :
    ∫ U, bare β U * F U ∂prior SUtwo n =
      ∫ U, Real.exp (-β * (Eout U e + (through e).card)) *
        ((Sphere.σ Set.univ).toReal⁻¹ *
          ∫ x, Real.exp (β * inner ℝ (x : ℍ[ℝ]) (star (sq U e))) *
            F (Function.update U e (Φ x)) ∂Sphere.σ) ∂prior SUtwo n := by
  rw [wilson_link hn hβ e hF hC]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  congr 1
  rw [haar_integral]
  congr 2
  funext x
  rw [pairing_Φ x (sq U e) _ (stapleSum_q U e)]

end

end Foundations.Substitutions.WilsonTick.Orient
