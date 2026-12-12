import Foundations.Spectral.UnifiedCarrierGap
import Foundations.Substitutions.WilsonTick.PairDirichlet

/-! Wilson's surviving squared distinction as an instance of the shared
blocked mass argument. -/

namespace Foundations.Substitutions.WilsonTick.Doeblin

open MeasureTheory Filter
open Foundations.Spectral.UnifiedCarrierGap

noncomputable section

variable {X : Type*} [MeasurableSpace X] [Nonempty X]
  {μ : Measure X} [IsProbabilityMeasure μ] {k : X → X → ℝ} {δ : ℝ}

/-- Weighted Schur estimate for the actual unmatched pair transfer.
Detailed balance is needed on the surviving kernel, not on a proposed
path distribution. -/
theorem Ground.pair_surviving_sq (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (ground : Ground μ k l h) (symm : ∀ x y, k x y = k y x)
    {q : ℝ} (hq : 0 ≤ q)
    (survive : ∀ p, pairStep μ k h (fun _ => 1) p ≤ q) {F : X × X → ℝ} (hF : BM F) :
    (∫ p, pairVacuumWeight h p * pairStep μ k h F p ^ 2 ∂(μ.prod μ)) ≤
      q ^ 2 * ∫ p, pairVacuumWeight h p * F p ^ 2 ∂(μ.prod μ) := by
  let m := μ.prod μ
  let W := pairVacuumWeight h
  let K := unmatchedPair μ k h
  let T := pairStep μ k h
  let S := T (fun _ => 1)
  have hw : BM W := (Replica.bm_comp ground.sq_bm measurable_fst).mul
    (Replica.bm_comp ground.sq_bm measurable_snd)
  have hh : ∀ p, 0 ≤ W p := fun p => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hFF : BM (fun p => F p ^ 2) := by simpa only [pow_two] using hF.mul hF
  have tsq : BM (fun p => (T F p) ^ 2) := by
    have bm := ground.pairStep_bm hk hF
    simpa only [pow_two] using bm.mul bm
  have row (p : X × X) : BM (K p) :=
    Replica.bm_comp (ground.unmatched_pair_bm hk) (measurable_const.prodMk measurable_id)
  have nonneg (p : X × X) : 0 ≤ T (fun y => F y ^ 2) p :=
    integral_nonneg fun y => mul_nonneg (unmatched_pair_nonneg h p y) (sq_nonneg _)
  have point (p : X × X) : (T F p) ^ 2 ≤ q * T (fun y => F y ^ 2) p := by
    have h0 : 0 ≤ S p := integral_nonneg fun y => mul_nonneg (unmatched_pair_nonneg h p y) zero_le_one
    have square (d : ℝ) : 0 ≤ T (fun y => F y ^ 2) p -
        (2 * d) * T F p + d ^ 2 * S p := by
      have eq (y : X × X) : K p y * (F y - d) ^ 2 =
          (K p y * F y ^ 2 - (2 * d) * (K p y * F y)) + d ^ 2 * K p y := by ring
      have h := integral_nonneg (μ := m) (f := fun y => K p y * (F y - d) ^ 2)
        (fun y => mul_nonneg (unmatched_pair_nonneg h p y) (sq_nonneg _))
      simp_rw [eq] at h
      rw [integral_add (f := fun y => K p y * F y ^ 2 - (2 * d) * (K p y * F y))
        (g := fun y => d ^ 2 * K p y)
        (((row p).mul hFF).int.sub (((row p).mul hF).int.const_mul _)) ((row p).int.const_mul _),
        integral_sub (((row p).mul hFF).int) (((row p).mul hF).int.const_mul _),
        integral_const_mul, integral_const_mul] at h
      simpa [S, T, pairStep] using h
    have cauchy : (T F p) ^ 2 ≤ S p * T (fun y => F y ^ 2) p := by
      by_cases hs : S p = 0
      · have kzero : K p =ᵐ[m] 0 := by
          have hS : (∫ y, K p y ∂m) = 0 := by simpa [S, T, pairStep] using hs
          exact (integral_eq_zero_iff_of_nonneg (fun y => unmatched_pair_nonneg h p y)
            (row p).int).mp hS
        have tzero : T F p = 0 := by
          unfold T pairStep
          exact (integral_congr_ae (kzero.mono fun y hy =>
            show K p y * F y = (0 : ℝ) by rw [show K p y = 0 from hy, zero_mul])).trans
              (by simp)
        rw [tzero, hs]
        simp
      · have calc0 := mul_nonneg h0 (square (T F p / S p))
        have eq : S p * (T (fun y => F y ^ 2) p -
            (2 * (T F p / S p)) * T F p + (T F p / S p) ^ 2 * S p) =
            S p * T (fun y => F y ^ 2) p - (T F p) ^ 2 := by
          field_simp [hs]
          ring
        rw [eq] at calc0
        exact sub_nonneg.mp calc0
    exact cauchy.trans (mul_le_mul_of_nonneg_right (survive p) (nonneg p))
  have A : BM (fun p => W p * T (fun y => F y ^ 2) p) :=
    hw.mul (ground.pairStep_bm hk hFF)
  have hpoint := integral_mono ((hw.mul tsq).int (μ := m)) ((A.int (μ := m)).const_mul q)
    (fun p => show W p * (T F p) ^ 2 ≤ q * (W p * T (fun y => F y ^ 2) p) from
      (mul_le_mul_of_nonneg_left (point p) (hh p)).trans_eq (by ring))
  rw [integral_const_mul] at hpoint
  let edge := fun z : (X × X) × (X × X) => W z.1 * K z.1 z.2 * F z.2 ^ 2
  have edgeBM : BM edge := ((Replica.bm_comp hw measurable_fst).mul
    (ground.unmatched_pair_bm hk)).mul (Replica.bm_comp hFF measurable_snd)
  have eq : (∫ p, W p * T (fun y => F y ^ 2) p ∂m) =
      ∫ p, (W p * F p ^ 2) * S p ∂m := by
    have hswap := integral_integral_swap (μ := m) (ν := m)
      (f := fun p y => W p * K p y * F y ^ 2) (edgeBM.int (μ := m.prod m))
    change (∫ p, ∫ y, W p * K p y * F y ^ 2 ∂m ∂m) =
      ∫ y, ∫ p, W p * K p y * F y ^ 2 ∂m ∂m at hswap
    calc
      _ = ∫ p, ∫ y, W p * K p y * F y ^ 2 ∂m ∂m := by
        apply integral_congr_ae
        refine Eventually.of_forall fun p => ?_
        change W p * (∫ y, K p y * F y ^ 2 ∂m) = _
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
      _ = _ := hswap
      _ = _ := by
        apply integral_congr_ae
        refine Eventually.of_forall fun y => ?_
        change (∫ p, W p * K p y * F y ^ 2 ∂m) = W y * F y ^ 2 * ∫ p, K y p * 1 ∂m
        rw [← integral_const_mul]
        apply integral_congr_ae
        refine Eventually.of_forall fun p => ?_
        change W p * K p y * F y ^ 2 = W y * F y ^ 2 * (K y p * 1)
        rw [show W p * K p y = W y * K y p from ground.pair_balance symm p y]
        ring
  have b := hw.mul hFF
  have hS : BM S := ground.pairStep_bm hk (BM.const 1)
  have second : (∫ p, (W p * F p ^ 2) * S p ∂m) ≤
      q * ∫ p, W p * F p ^ 2 ∂m := by
    rw [← integral_const_mul]
    exact integral_mono ((b.mul hS).int (μ := m)) ((b.int (μ := m)).const_mul q) fun p =>
      (mul_le_mul_of_nonneg_left (survive p) (mul_nonneg (hh p) (sq_nonneg _))).trans_eq (by ring)
  change (∫ p, W p * (T F p) ^ 2 ∂m) ≤ _
  refine hpoint.trans ?_
  rw [eq]
  have hs := mul_le_mul_of_nonneg_left second hq
  simpa only [pow_two, mul_assoc] using hs

/-- The exact signed embedding transports the Wilson two-copy survival
bound into the same blocked-scale system as the Pisot decay proof. -/
theorem Ground.blocked_system_from_pair_survival (hk : Bounds k δ) {l : ℝ} {h f : X → ℝ}
    (ground : Ground μ k l h) (symm : ∀ x y, k x y = k y x)
    {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (survive : ∀ p, pairStep μ k h (fun _ => 1) p ≤ q)
    (hf : BM f) (centered : vac μ h f = 0) :
    let P := ratio μ k h
    BlockedScaleSystem (fun j => vac μ h (fun x => ((P^[j]) f x) ^ 2)) 1 1 (q ^ 2) := by
  intro P
  have bm (j : ℕ) : BM ((P^[j]) f) := by
    induction j with
    | zero => exact hf
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact hk.ratio_bm ground.weight ih
  have means (j : ℕ) : vac μ h ((P^[j]) f) = 0 := by
    induction j with
    | zero => exact centered
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      change vac μ h (ratio μ k h ((P^[j]) f)) = 0
      unfold vac at ih ⊢
      rw [ground.stationary hk symm (bm j)]
      exact ih
  have normal : 0 < ∫ x, h x ^ 2 ∂μ := ground.sq_int_pos
  apply BlockedScaleSystem.of_one_step (fun _ => div_nonneg
    (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) normal.le)
    (sq_nonneg q) (by simpa using pow_le_pow_left₀ hq hq1 2)
  intro j
  let b := (P^[j]) f
  have bBM : BM b := bm j
  have bd : BM (replicaDifference b) := (Replica.bm_comp bBM measurable_fst).sub
    (Replica.bm_comp bBM measurable_snd)
  have energy := ground.pair_surviving_sq hk symm hq survive bd
  simp_rw [hk.pair_intertwining ground.weight bBM] at energy
  -- Both sides have the same positive product-vacuum normalization.
  change (∫ p : X × X, (h p.1 ^ 2 * h p.2 ^ 2) * replicaDifference (P b) p ^ 2 ∂(μ.prod μ)) ≤
    q ^ 2 * ∫ p : X × X, (h p.1 ^ 2 * h p.2 ^ 2) * replicaDifference b p ^ 2 ∂(μ.prod μ) at energy
  have meanNext : vac μ h (P b) = 0 := by
    have e := means (j+1)
    rw [Function.iterate_succ_apply'] at e
    exact e
  rw [ground.pair_difference_sq (hk.ratio_bm ground.weight bBM) meanNext,
    ground.pair_difference_sq bBM (means j)] at energy
  have hl := le_of_mul_le_mul_left (show (2 * ∫ x, h x ^ 2 ∂μ) *
      (∫ x, h x ^ 2 * P b x ^ 2 ∂μ) ≤
      (2 * ∫ x, h x ^ 2 ∂μ) * (q ^ 2 * ∫ x, h x ^ 2 * b x ^ 2 ∂μ) by
        convert energy using 1
        ring) (mul_pos (by norm_num) normal)
  rw [Function.iterate_succ_apply']
  change (∫ x, h x ^ 2 * P b x ^ 2 ∂μ) / (∫ x, h x ^ 2 ∂μ) ≤
    q ^ 2 * ((∫ x, h x ^ 2 * b x ^ 2 ∂μ) / (∫ x, h x ^ 2 ∂μ))
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hl normal.le

/-- The shared proof also accepts an averaged loss estimate. The
hypothesis measures actual descendant disagreement over a block in
the vacuum law, with no worst-case matching requirement on the rows. -/
theorem Ground.blocked_system_from_averaged_loss (hk : Bounds k δ) {l : ℝ} {h f : X → ℝ}
    (ground : Ground μ k l h) (symm : ∀ x y, k x y = k y x)
    {N : ℕ} (hN : 0 < N) {α : ℝ} (hα : α ≤ 1)
    (loss : ∀ g : X → ℝ, BM g → vac μ h g = 0 →
      α * vac μ h (fun x => g x * g x) ≤
        ∑ j ∈ Finset.range N, vac μ h (replicaLoss μ k h ((ratio μ k h)^[j] g)) / 2)
    (hf : BM f) (centered : vac μ h f = 0) :
    let P := ratio μ k h
    BlockedScaleSystem (fun j => vac μ h (fun x => ((P^[j]) f x) * ((P^[j]) f x))) 1 N (1 - α) := by
  intro P
  let V (j : ℕ) := vac μ h (fun x => ((P^[j]) f x) * ((P^[j]) f x))
  have bm (j : ℕ) : BM ((P^[j]) f) := by
    induction j with
    | zero => exact hf
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact hk.ratio_bm ground.weight ih
  have means (j : ℕ) : vac μ h ((P^[j]) f) = 0 := by
    induction j with
    | zero => exact centered
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      change vac μ h (ratio μ k h ((P^[j]) f)) = 0
      unfold vac at ih ⊢
      rw [ground.stationary hk symm (bm j)]
      exact ih
  have positive (j : ℕ) : 0 ≤ V j :=
    div_nonneg (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (mul_self_nonneg _))
      ground.sq_int_pos.le
  have mono : Antitone V := by
    apply antitone_nat_of_succ_le
    intro j
    have eq := ground.vacuum_replica_loss hk symm (bm j)
    have nonneg : 0 ≤ vac μ h (replicaLoss μ k h ((P^[j]) f)) := by
      unfold vac replicaLoss
      exact div_nonneg (integral_nonneg fun x => mul_nonneg (sq_nonneg _)
        (integral_nonneg fun y => integral_nonneg fun z =>
          mul_nonneg (mul_nonneg (hk.rowDensity_nonneg ground.weight x y)
            (hk.rowDensity_nonneg ground.weight x z)) (sq_nonneg _))) ground.sq_int_pos.le
    have e : (P^[j+1]) f = P ((P^[j]) f) := Function.iterate_succ_apply' P j f
    change (vac μ h (fun x => ((P^[j+1]) f x) * ((P^[j+1]) f x))) ≤ V j
    rw [e]
    simp only [pow_two] at eq
    change vac μ h (replicaLoss μ k h ((P^[j]) f)) =
      2 * (V j - vac μ h (fun x => P ((P^[j]) f) x * P ((P^[j]) f) x)) at eq
    linarith only [eq, nonneg]
  refine BlockedScaleSystem.of_antitone positive mono hN (sub_nonneg.mpr hα) ?_
  intro j
  let g := (P^[j]) f
  have lower := loss g (bm j) (means j)
  have balance := ground.vacuum_loss_over_cuts hk symm (bm j) N
  have step : (P^[N]) g = (P^[j+N]) f := by
    rw [show j+N = N+j by omega, Function.iterate_add_apply]
  change (∑ i ∈ Finset.range N, vac μ h (replicaLoss μ k h ((P^[i]) g)) / 2) +
    vac μ h (fun x => (P^[N]) g x * (P^[N]) g x) = V j at balance
  rw [step] at balance
  change _ + V (j+N) = V j at balance
  change α * V j ≤ (∑ i ∈ Finset.range N, vac μ h (replicaLoss μ k h ((P^[i]) g)) / 2) at lower
  linarith only [balance, lower]

/-- The Wilson application of the shared physical-time estimate.
`a` is the physical time between successive even-time correlations. -/
theorem Ground.even_correlation_from_averaged_loss
    (hk : Bounds k δ) {l : ℝ} {h f : X → ℝ}
    (ground : Ground μ k l h) (symm : ∀ x y, k x y = k y x)
    {N : ℕ} (hN : 0 < N) {α a T m : ℝ} (hα : α ≤ 1)
    (ha : 0 < a) (hm : 0 < m) (duration : a * N ≤ T) (rate : 1 - α ≤ Real.exp (-m * T))
    (loss : ∀ g : X → ℝ, BM g → vac μ h g = 0 →
      α * vac μ h (fun x => g x * g x) ≤
        ∑ j ∈ Finset.range N, vac μ h (replicaLoss μ k h ((ratio μ k h)^[j] g)) / 2)
    (hf : BM f) (centered : vac μ h f = 0) (j : ℕ) :
    vac μ h (fun x => f x * ((ratio μ k h)^[2*j]) f x) ≤
      vac μ h (fun x => f x * f x) * Real.exp (m * T - m * (a * j)) := by
  rw [ground.vacuum_even_moment hk symm hf j]
  exact (ground.blocked_system_from_averaged_loss hk symm hN hα loss hf centered).physical_exp_decay
    ha hm duration rate j

end

end Foundations.Substitutions.WilsonTick.Doeblin

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open Foundations.Spectral.UnifiedCarrierGap

noncomputable section

variable {n : Side} {a : Axis}

/-- The same blocked-scale theorem used for Pisot unmatched length
applies to the finite-cutoff Wilson squared norm. Its explicit loss
comes from the actual common part of the two Wilson rows. -/
theorem heat_blocked_scale_system {β : ℝ} (hβ : 0 ≤ β) {f : Leaf SUtwo a n → ℝ}
    (hf : BM f)
    (centered : vac (trans n SUtwo a) (top (trans n SUtwo a) (heatR a β)) f = 0) :
    let μ := trans n SUtwo a
    let k := heatR a β
    let h := top μ k
    let P := ratio μ k h
    BlockedScaleSystem (fun j => vac μ h (fun x => ((P^[j]) f x) ^ 2)) 1 1
      ((1 - Real.exp (-β * slabRange a n) ^ 2) ^ 2) := by
  intro μ k h P
  let δ := Real.exp (-β * slabRange a n)
  have hk : Bounds k δ := slab_bounds hβ
  have ground : Ground μ k (lam μ k) h := heat_ground hβ
  have hh : 0 < ∫ y, h y ∂μ := ground.weight.int_pos
  let w := fun y => h y / (∫ z, h z ∂μ)
  have hw : BM w := by
    simpa only [w, div_eq_mul_inv] using ground.bm.mul (BM.const ((∫ z, h z ∂μ)⁻¹))
  have w0 (y : Leaf SUtwo a n) : 0 ≤ w y := div_nonneg (ground.weight.pos y).le hh.le
  have w1 : ∫ y, w y ∂μ = 1 := by unfold w; rw [integral_div, div_self hh.ne']
  have minor (x y : Leaf SUtwo a n) : δ * w y ≤ rowDensity μ k h x y := by
    unfold rowDensity
    rw [ground.eigen]
    exact heat_minor hβ x y
  have survive (p : Leaf SUtwo a n × Leaf SUtwo a n) :
      pairStep μ k h (fun _ => 1) p ≤ 1 - δ ^ 2 :=
    hk.pair_uniform_minorization ground.weight hk.pos.le hw w0 w1 minor p
  have q0 : 0 ≤ 1 - δ ^ 2 := sub_nonneg.mpr (by
    simpa using pow_le_pow_left₀ hk.pos.le hk.le_one 2)
  exact ground.blocked_system_from_pair_survival hk (heatR_symm a β) q0
    (sub_le_self _ (sq_nonneg _)) survive hf centered

end

end Foundations.Substitutions.WilsonTick
