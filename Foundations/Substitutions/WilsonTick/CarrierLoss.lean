import Foundations.Substitutions.WilsonTick.BridgeExchangeLoss
import Foundations.Spectral.CutResponseBudget
import Foundations.Spectral.PhysicalTimeDecay
import Foundations.Spectral.UnifiedCarrierGap

/-! The physical observation of a linear distinction by two descendants
of the same Wilson parent. -/

namespace Foundations.Substitutions.WilsonTick.Doeblin

open MeasureTheory Filter

noncomputable section

variable {X : Type*} [MeasurableSpace X] [Nonempty X]
  {μ : Measure X} [IsProbabilityMeasure μ] {k : X → X → ℝ} {δ : ℝ}

/-- The actual linear readout on the two replicas, before taking its square. -/
def replicaDifference : (X → ℝ) →ₗ[ℝ] (X × X → ℝ) where
  toFun f q := f q.1 - f q.2
  map_add' f g := by funext q; simp only [Pi.add_apply]; ring
  map_smul' c f := by funext q; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma Bounds.nonneg_replicaLoss (hk : Bounds k δ) {h f : X → ℝ}
    (hh : Weight h) (x : X) : 0 ≤ replicaLoss μ k h f x := by
  unfold replicaLoss
  apply integral_nonneg
  intro y
  apply integral_nonneg
  intro z
  have w0 (y : X) : 0 ≤ rowDensity μ k h x y :=
    div_nonneg (mul_nonneg (hk.pos.le.trans (hk.low x y)) (hh.pos y).le)
      (hk.op_pos hh x).le
  exact mul_nonneg (mul_nonneg (w0 y) (w0 z)) (sq_nonneg _)

/-- Exact conservation of squared readout imposes constancy on the
descendants of one parent, for any full-support positive density. -/
theorem Bounds.ae_const_of_replica_loss_zero (hk : Bounds k δ) {h f : X → ℝ}
    (hh : Weight h) (hf : BM f) (x : X)
    (zero : replicaLoss μ k h f x = 0) :
    f =ᵐ[μ] fun _ => ratio μ k h f x := by
  let w := rowDensity μ k h x
  let c := ratio μ k h f x
  have wp (y : X) : 0 < w y :=
    div_pos (mul_pos (hk.pos.trans_le (hk.low x y)) (hh.pos y)) (hk.op_pos hh x)
  have hm : BM (fun y => f y - c) := hf.sub (BM.const _)
  have hi : Integrable (fun y => w y * (f y - c) ^ 2) μ := by
    simpa only [pow_two] using ((hk.rowDensity_bm (μ := μ) hh.bm x).mul (hm.mul hm)).int
  have h := hk.centered_row_loss (μ := μ) hh hf x
  rw [← integral_rowDensity_mul, zero, zero_div] at h
  have hz : ∀ᵐ y ∂μ, w y * (f y - c) ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg
      (fun y => mul_nonneg (wp y).le (sq_nonneg _)) hi).mp h
  filter_upwards [hz] with y hy
  have he : (f y - c) ^ 2 = 0 := (mul_eq_zero.mp hy).resolve_left (wp y).ne'
  change f y = c
  rw [pow_two, mul_self_eq_zero] at he
  exact sub_eq_zero.mp he

/-- Under the stationary law, an exactly conserved bounded readout is
constant almost everywhere. The proof uses descendant loss directly. -/
theorem Ground.vacuum_carrier_constant (hk : Bounds k δ) {l : ℝ} {h f : X → ℝ}
    (hh : Ground μ k l h) (symm : ∀ x y, k x y = k y x) (hf : BM f)
    (conserved : vac μ h (fun x => ratio μ k h f x ^ 2) =
      vac μ h (fun x => f x * f x)) :
    ∃ c : ℝ, f =ᵐ[μ] fun _ => c := by
  let P := ratio μ k h
  let loss := replicaLoss μ k h f
  have lossEq (x : X) : loss x = 2 * (P (fun y => f y * f y) x - (P f x) ^ 2) :=
    hk.replicaLoss_eq (μ := μ) hh.weight hf x
  have lossBM : BM loss := by
    simp_rw [show loss = _ from funext lossEq]
    have fb := hk.ratio_bm (μ := μ) hh.weight hf
    have fq := hk.ratio_bm (μ := μ) hh.weight (hf.mul hf)
    simpa only [pow_two] using (BM.const (X := X) (2 : ℝ)).mul (fq.sub (fb.mul fb))
  have loss0 (x : X) : 0 ≤ loss x := hk.nonneg_replicaLoss hh.weight x
  have hi : Integrable (fun x => h x ^ 2 * loss x) μ := (hh.sq_bm.mul lossBM).int
  have hweight : 0 < ∫ x, h x ^ 2 ∂μ := by
    obtain ⟨c, hc, hb⟩ := hh.low
    have cap : ∀ x, c ^ 2 ≤ h x ^ 2 := fun x => pow_le_pow_left₀ hc.le (hb x) 2
    have hp := integral_mono (integrable_const (c ^ 2)) (hh.sq_bm.int (μ := μ)) cap
    have hcp : 0 < c ^ 2 := sq_pos_of_pos hc
    exact hcp.trans_le (by simpa using hp)
  have vanished := hh.vacuum_replica_loss hk symm hf
  rw [conserved, sub_self, mul_zero] at vanished
  change (∫ x, h x ^ 2 * loss x ∂μ) / (∫ x, h x ^ 2 ∂μ) = 0 at vanished
  have hi0 := (div_eq_zero_iff.mp vanished).resolve_right hweight.ne'
  have ae := (integral_eq_zero_iff_of_nonneg
    (fun x => mul_nonneg (sq_nonneg _) (loss0 x)) hi).mp hi0
  obtain ⟨x, hx⟩ := ae.exists
  have zero := (mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ (hh.weight.pos x).ne')
  exact ⟨_, hk.ae_const_of_replica_loss_zero hh.weight hf x zero⟩

/-- Each cut in the same physical history charges its replica loss to the
original squared readout. -/
theorem Ground.vacuum_loss_over_cuts (hk : Bounds k δ) {l : ℝ} {h f : X → ℝ}
    (hh : Ground μ k l h) (symm : ∀ x y, k x y = k y x) (hf : BM f) (N : ℕ) :
    let P := ratio μ k h
    let a := fun j : ℕ => vac μ h (fun x => (P^[j]) f x * (P^[j]) f x)
    (∑ j ∈ Finset.range N, vac μ h (replicaLoss μ k h ((P^[j]) f)) / 2) + a N = a 0 := by
  intro P a
  have bm (j : ℕ) : BM ((P^[j]) f) := by
    induction j with
    | zero => exact hf
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact hk.ratio_bm (μ := μ) hh.weight ih
  apply Foundations.Spectral.CutResponseBudget.cut_losses_account a
  intro j
  have e := hh.vacuum_replica_loss hk symm (bm j)
  change _ / 2 = _ - _
  have step : (P^[j + 1]) f = P ((P^[j]) f) := Function.iterate_succ_apply' P j f
  rw [e]
  dsimp only [a]
  rw [step]
  simp only [pow_two, P]
  ring

/-- Reversibility in the physical pairing. -/
theorem Ground.vacuum_pair_reverse (hk : Bounds k δ) {l : ℝ} {h f g : X → ℝ}
    (hh : Ground μ k l h) (symm : ∀ x y, k x y = k y x) (hf : BM f) (hg : BM g) :
    vac μ h (fun x => f x * ratio μ k h g x) =
      vac μ h (fun x => g x * ratio μ k h f x) := by
  have e (u v : X → ℝ) (x : X) :
      h x ^ 2 * (u x * ratio μ k h v x) =
      (u x * h x * op μ k (fun y => v y * h y) x) / l := by
    rw [hh.op_eq]
    field_simp [hh.lam_pos.ne']
  unfold vac
  simp_rw [e, integral_div]
  rw [hk.op_symm_pair symm (hf.mul hh.bm) (hg.mul hh.bm)]

/-- The two translated Wilson bulk reads cancel exactly on their shared
interior. The primitive is a function on the retained ancestor. -/
theorem Ground.vacuum_shifted_primitive (hk : Bounds k δ) {l : ℝ} {h f b : X → ℝ}
    (hh : Ground μ k l h) (symm : ∀ x y, k x y = k y x) (hf : BM f) (hb : BM b)
    (d s N : ℕ) :
    let P := ratio μ k h
    let moment (j : ℕ) := vac μ h (fun x => b x * (P^[j]) f x)
    (∑ j ∈ Finset.range N, vac μ h (fun x => (b x - (P^[d]) b x) * (P^[s+j]) f x)) =
      (∑ j ∈ Finset.range d, moment (s+j)) -
        (∑ j ∈ Finset.range d, moment (s+N+j)) := by
  intro P moment
  have bm (g : X → ℝ) (hg : BM g) (j : ℕ) : BM ((P^[j]) g) := by
    induction j with
    | zero => exact hg
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact hk.ratio_bm hh.weight ih
  have move (j : ℕ) (u v : X → ℝ) (hu : BM u) (hv : BM v) :
      vac μ h (fun x => (P^[j]) u x * v x) =
        vac μ h (fun x => u x * (P^[j]) v x) := by
    induction j generalizing v with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have hrev := hh.vacuum_pair_reverse hk symm hv (bm u hu j)
      change vac μ h (fun x => v x * P ((P^[j]) u) x) =
        vac μ h (fun x => (P^[j]) u x * P v x) at hrev
      rw [show (fun x => P ((P^[j]) u) x * v x) =
          (fun x => v x * P ((P^[j]) u) x) from funext fun _ => mul_comm _ _,
        hrev, ih (P v) (hk.ratio_bm hh.weight hv), ← Function.iterate_succ_apply]
  have step (j : ℕ) :
      vac μ h (fun x => (b x - (P^[d]) b x) * (P^[s+j]) f x) =
        moment (s+j) - moment (s+j+d) := by
    let g := (P^[s+j]) f
    have hrev := move d b g hb (bm f hf _)
    have fcomp : (P^[d]) g = (P^[s+j+d]) f := by
      rw [show s+j+d = d+(s+j) by omega, Function.iterate_add_apply]
    rw [fcomp] at hrev
    have eq :
        vac μ h (fun x => (b x - (P^[d]) b x) * g x) =
          vac μ h (fun x => b x * g x) - vac μ h (fun x => (P^[d]) b x * g x) := by
      unfold vac
      simp_rw [sub_mul, mul_sub]
      rw [integral_sub (f := fun x => h x ^ 2 * (b x * g x))
        (g := fun x => h x ^ 2 * ((P^[d]) b x * g x))
        (hh.sq_bm.mul (hb.mul (bm f hf _))).int
        (hh.sq_bm.mul ((bm b hb d).mul (bm f hf _))).int, sub_div]
    rw [eq, hrev]
  simp_rw [step]
  exact Foundations.Spectral.UnifiedCarrierGap.discrete_collar_identity moment d s N

/-- The two collars are the only charges left. Their bound is
independent of the length of the strip and of the size of the lattice. -/
theorem Ground.vacuum_shifted_primitive_bound (hk : Bounds k δ) {l : ℝ} {h f b : X → ℝ}
    (hh : Ground μ k l h) (symm : ∀ x y, k x y = k y x) (hf : BM f) (hb : BM b)
    {F B : ℝ} (fBound : ∀ x, |f x| ≤ F) (bBound : ∀ x, |b x| ≤ B)
    (d s N : ℕ) :
    let P := ratio μ k h
    |∑ j ∈ Finset.range N, vac μ h (fun x => (b x - (P^[d]) b x) * (P^[s+j]) f x)| ≤
      2 * d * (B * F) := by
  intro P
  have bm (i : ℕ) : BM ((P^[i]) f) := by
    induction i with
    | zero => exact hf
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact hk.ratio_bm hh.weight ih
  have b0 : 0 ≤ B := (abs_nonneg _).trans (bBound (Classical.arbitrary X))
  have bound (i : ℕ) (x : X) : |(P^[i]) f x| ≤ F := by
    induction i generalizing x with
    | zero => exact fBound x
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have hm := hk.ratio_stays (μ := μ) hh.weight (bm i) (c := -F) (D := F + F)
        (fun y => (abs_le.mp (ih y)).1) (fun y => by linarith only [(abs_le.mp (ih y)).2]) x
      apply abs_le.mpr
      exact ⟨hm.1, by linarith only [hm.2]⟩
  let moment (j : ℕ) := vac μ h (fun x => b x * (P^[j]) f x)
  have mh (j : ℕ) : |moment j| ≤ B * F := by
    have weightBound (x : X) : |b x * (P^[j]) f x| ≤ B * F := by
      rw [abs_mul]
      exact mul_le_mul (bBound x) (bound _ _) (abs_nonneg _) b0
    have h := vac_mem hh (hb.mul (bm j)) (c := -(B * F)) (D := B * F + B * F)
      (fun x => (abs_le.mp (weightBound x)).1) (fun x => by linarith only [(abs_le.mp (weightBound x)).2])
    exact abs_le.mpr ⟨h.1, by linarith only [h.2]⟩
  have summ (k₀ : ℕ) : |∑ i ∈ Finset.range d, moment (k₀+i)| ≤ d * (B * F) := by
    exact (Finset.abs_sum_le_sum_abs _ _).trans (by
      calc
        _ ≤ ∑ _ ∈ Finset.range d, B * F := Finset.sum_le_sum fun i _ => mh (k₀+i)
        _ = _ := by simp)
  have e := hh.vacuum_shifted_primitive hk symm hf hb d s N
  change _ = (∑ j ∈ Finset.range d, moment (s+j)) -
    (∑ j ∈ Finset.range d, moment (s+N+j)) at e
  rw [e]
  calc
    _ ≤ |∑ j ∈ Finset.range d, moment (s+j)| + |∑ j ∈ Finset.range d, moment (s+N+j)| :=
      abs_sub _ _
    _ ≤ _ := by linarith only [summ s, summ (s+N)]

/-- The even-time covariance of a centered readout is its exact
squared surviving mass at the middle cut. -/
theorem Ground.vacuum_even_moment (hk : Bounds k δ) {l : ℝ} {h f : X → ℝ}
    (hh : Ground μ k l h) (symm : ∀ x y, k x y = k y x) (hf : BM f) (j : ℕ) :
    let P := ratio μ k h
    vac μ h (fun x => f x * (P^[2*j]) f x) =
      vac μ h (fun x => (P^[j]) f x * (P^[j]) f x) := by
  intro P
  have bm (g : X → ℝ) (hg : BM g) (j : ℕ) : BM ((P^[j]) g) := by
    induction j with
    | zero => exact hg
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact hk.ratio_bm hh.weight ih
  have move (j : ℕ) (u v : X → ℝ) (hu : BM u) (hv : BM v) :
      vac μ h (fun x => u x * (P^[j]) v x) =
        vac μ h (fun x => (P^[j]) u x * v x) := by
    induction j generalizing u with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have he := hh.vacuum_pair_reverse hk symm hu (bm v hv j)
      change vac μ h (fun x => u x * P ((P^[j]) v) x) =
        vac μ h (fun x => (P^[j]) v x * P u x) at he
      rw [he, show (fun x => (P^[j]) v x * P u x) = fun x => P u x * (P^[j]) v x
        from funext fun x => mul_comm _ _, ih (P u) (hk.ratio_bm hh.weight hu)]
      rw [← Function.iterate_succ_apply]
  have e : (P^[2*j]) f = (P^[j]) ((P^[j]) f) := by
    rw [two_mul, Function.iterate_add_apply]
  rw [e, move j f ((P^[j]) f) hf (bm f hf j)]

/-- A uniform linear bound on the physical strip covariance area gives
contraction of the actual reversible vacuum transfer. Here `a` is the
duration between adjacent samples of the even-time strip. -/
theorem Ground.vacuum_gap_from_strip_area (hk : Bounds k δ) {l : ℝ} {h f : X → ℝ}
    (hh : Ground μ k l h) (symm : ∀ x y, k x y = k y x) (hf : BM f)
    {a C : ℝ} (ha : 0 < a) {N : ℕ} (hN : 0 < N) :
    let P := ratio μ k h
    let cov := fun d : ℕ => vac μ h (fun x => f x * (P^[2*d]) f x)
    a ^ 2 * (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, cov (max (i-j) (j-i))) ≤
      C * (a * N) * cov 0 →
    cov (N-1) ≤ (C / (a * N)) * cov 0 := by
  intro P cov area
  apply Foundations.Spectral.PhysicalTimeDecay.blocked_loss_from_strip_area cov _ ha hN area
  apply antitone_nat_of_succ_le
  intro j
  have bm (i : ℕ) : BM ((P^[i]) f) := by
    induction i with
    | zero => exact hf
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact hk.ratio_bm hh.weight ih
  have loss := hh.vacuum_replica_loss hk symm (bm j)
  have nonneg : 0 ≤ vac μ h (replicaLoss μ k h ((P^[j]) f)) := by
    unfold vac
    exact div_nonneg (integral_nonneg fun x =>
      mul_nonneg (sq_nonneg _) (hk.nonneg_replicaLoss hh.weight x)) hh.sq_int_pos.le
  change (vac μ h (fun x => f x * (P^[2*(j+1)]) f x)) ≤
    (vac μ h (fun x => f x * (P^[2*j]) f x))
  have e (i : ℕ) :
      (vac μ h (fun x => f x * (P^[2*i]) f x)) =
        vac μ h (fun x => (P^[i]) f x * (P^[i]) f x) :=
    hh.vacuum_even_moment hk symm hf i
  rw [e, e, Function.iterate_succ_apply']
  dsimp only [P]
  simp only [pow_two] at loss
  linarith only [loss, nonneg]

end

end Foundations.Substitutions.WilsonTick.Doeblin

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice Doeblin

noncomputable section

variable {G : Gauge} {n : Side} {a : Axis} {β : ℝ}

/-- At a finite Wilson cutoff the exact conservation carrier on physical
bounded readouts is the constant direction. -/
theorem heat_carrier_constant (hβ : 0 ≤ β) {f : Leaf G a n → ℝ} (hf : BM f) :
    let μ := trans n G a
    let k := heatR a β
    let h := top μ k
    vac μ h (fun x => ratio μ k h f x ^ 2) = vac μ h (fun x => f x * f x) →
    ∃ c : ℝ, f =ᵐ[μ] fun _ => c :=
  (heat_ground hβ).vacuum_carrier_constant (slab_bounds hβ) (heatR_symm a β) hf

/-- The Wilson counterpart of removing the length direction. A readout
in the centered physical sector has no exactly conserved component. -/
theorem heat_centered_carrier_zero (hβ : 0 ≤ β) {f : Leaf G a n → ℝ} (hf : BM f) :
    let μ := trans n G a
    let k := heatR a β
    let h := top μ k
    vac μ h f = 0 →
    vac μ h (fun x => ratio μ k h f x ^ 2) = vac μ h (fun x => f x * f x) →
    f =ᵐ[μ] 0 := by
  intro μ k h centered conserved
  have hg : Ground μ k (lam μ k) h := heat_ground hβ
  obtain ⟨c, hc⟩ := hg.vacuum_carrier_constant (slab_bounds hβ) (heatR_symm a β) hf conserved
  have hw : 0 < ∫ x, h x ^ 2 ∂μ := by
    obtain ⟨d, hd, low⟩ := hg.low
    have hb := integral_mono (integrable_const (d ^ 2)) (hg.sq_bm.int (μ := μ))
      (fun x => pow_le_pow_left₀ hd.le (low x) 2)
    exact (sq_pos_of_pos hd).trans_le (by simpa using hb)
  have heq : vac μ h f = c := by
    unfold vac
    have eq : (∫ x, h x ^ 2 * f x ∂μ) = ∫ x, h x ^ 2 * c ∂μ :=
      integral_congr_ae (hc.mono fun x hx => congrArg (fun y : ℝ => h x ^ 2 * y) hx)
    rw [eq, integral_mul_const, mul_div_cancel_left₀ _ hw.ne']
  rw [centered] at heq
  simpa only [← heq, Pi.zero_def] using hc

end

end Foundations.Substitutions.WilsonTick
