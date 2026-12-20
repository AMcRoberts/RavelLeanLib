import Foundations.Substitutions.WilsonTick.RavelSlabSeparation

/-! # Finite differences of the actual Wilson slab correlation -/

namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
noncomputable section

/-- Positive sign for a decreasing sequence. -/
def traceDiff {E : Type*} [Sub E] (f : ℕ → E) : ℕ → ℕ → E
  | 0, n => f n
  | k+1, n => traceDiff f k n - traceDiff f k (n+1)

variable {g : GaugeGroup} {l : ℕ+} {h : ℕ} {β : ℝ}
    (haar : Measure g.image) [IsProbabilityMeasure haar] (w : SlabWeight l)

def slabProfile (μ : Measure (Configuration g l)) (n : ℕ) :=
  weightedSlabCorr w μ (n : ZMod l.val)

def forwardRead (μ : Measure (Configuration g l)) (n : ℕ) :=
  weightedSlabRead w μ (n : ZMod l.val)

def backwardRead (μ : Measure (Configuration g l)) (d n : ℕ) :=
  weightedSlabRead w μ (-(d : ZMod l.val) - n)

theorem diff_continuous {X : Type*} [TopologicalSpace X] {F : ℕ → X → ℝ}
    (hc : ∀ i, Continuous (F i)) (k n : ℕ) : Continuous (traceDiff F k n) := by
  induction k generalizing n with
  | zero => exact hc n
  | succ k ih => exact (ih n).sub (ih (n+1))

theorem diff_pair (μ : Measure (Configuration g l)) [IsProbabilityMeasure μ]
    (F G : ℕ → Configuration g l → ℝ)
    (hc : ∀ i, Continuous (F i)) (hd : ∀ j, Continuous (G j))
    (a : ℕ → ℝ) (eq : ∀ i j, (∫ U, F i U * G j U ∂μ) = a (i+j))
    (k m i j : ℕ) :
    (∫ U, traceDiff F k i U * traceDiff G m j U ∂μ) = traceDiff a (k+m) (i+j) := by
  have hi (k m i j) : Integrable (fun U => traceDiff F k i U * traceDiff G m j U) μ :=
    ((diff_continuous hc k i).mul (diff_continuous hd m j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  induction k generalizing i with
  | zero =>
    rw [zero_add]
    induction m generalizing j with
    | zero => exact eq i j
    | succ m ih =>
      simp only [traceDiff.eq_2,Pi.sub_apply,mul_sub]
      rw [integral_sub (hi 0 m i j) (hi 0 m i (j+1)),ih,ih,Nat.add_assoc]
  | succ k ih =>
    simp only [traceDiff.eq_2,Pi.sub_apply,sub_mul]
    rw [integral_sub (hi k m i j) (hi k m (i+1) j),ih,ih,show k+1+m=k+m+1 by omega,traceDiff.eq_2]
    rw [show i+1+j = i+j+1 by omega]

private theorem slab_diff_pair (d k i : ℕ) :
    let μ := wilsonLaw g l β haar
    (∫ U, traceDiff (forwardRead w μ) k i U * traceDiff (backwardRead w μ d) k i U ∂μ) =
      traceDiff (slabProfile w μ) (2*k) (2*i+d) := by
  let μ := wilsonLaw g l β haar
  have eq (i j : ℕ) : (∫ U, forwardRead w μ i U * backwardRead w μ d j U ∂μ) =
      slabProfile w μ (i+j+d) := by
    have e := weightedSlabCorr_pair w (β := β) haar (i : ZMod l.val) (-(d : ZMod l.val)-j)
    rw [show (i : ZMod l.val) - (-d-j) = ((i+j+d : ℕ) : ZMod l.val) by push_cast; ring] at e
    exact e
  have sh (m n : ℕ) : traceDiff (fun a => slabProfile w μ (a+d)) m n =
      traceDiff (slabProfile w μ) m (n+d) := by
    induction m generalizing n with
    | zero => rfl
    | succ m ih => rw [traceDiff.eq_2,traceDiff.eq_2,ih,ih,show n+1+d=n+d+1 by omega]
  have e := diff_pair μ (forwardRead w μ) (backwardRead w μ d)
    (fun _ => weightedSlabRead_continuous _ _ _) (fun _ => weightedSlabRead_continuous _ _ _)
    (fun a => slabProfile w μ (a+d)) eq k k i i
  rw [sh,← two_mul,← two_mul] at e
  exact e


theorem diff_eval {X Y : Type*} (F : ℕ → X → ℝ) (G : ℕ → Y → ℝ)
    (x : X) (y : Y) (i k : ℕ) (same : ∀ j, i ≤ j → j ≤ i+k → F j x = G j y) :
    traceDiff F k i x = traceDiff G k i y := by
  induction k generalizing i with
  | zero => exact same i le_rfl le_rfl
  | succ k ih =>
    simp only [traceDiff.eq_2,Pi.sub_apply]
    exact congrArg₂ (· - ·) (ih i (fun j a b => same j a (by omega)))
      (ih (i+1) (fun j a b => same j (by omega) (by omega)))

variable [haar.IsHaarMeasure] (hl : l.val = 2*h) (hh : 2 ≤ h) (hβ : 0 ≤ β)

include hl hh hβ in
private theorem diff_link {k i : ℕ} (hfit : i+k+1 < h) :
    0 ≤ traceDiff (slabProfile w (wilsonLaw g l β haar)) (2*k) (2*i+2) := by
  let μ := wilsonLaw g l β haar
  let A (j : ℕ) (X : PosLink (l := l) h → g.image) := forwardRead w μ j (recon X 1 1)
  have hc (j) : Continuous (A j) :=
    (weightedSlabRead_continuous w μ _).comp (recon_continuous.comp
      ((continuous_id.prodMk continuous_const).prodMk continuous_const))
  have pos := reflForm_self_nonneg hl hh hβ haar (diff_continuous hc k i)
  have eq (U : Configuration g l) :
      traceDiff A k i (posPart U) * traceDiff A k i (mirPart U) =
      traceDiff (forwardRead w μ) k i U * traceDiff (backwardRead w μ 2) k i U := by
    refine congrArg₂ (· * ·) (diff_eval _ _ _ _ _ _ ?_) (diff_eval _ _ _ _ _ _ ?_)
    · intro j _ hj
      have ht : (j : ZMod l.val).val+1 < h := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]; omega
      exact congrArg (· - ∫ V, weightedSlabEnergy w 0 V ∂μ) (slab_link_reads hl hh w ht U).1
    · intro j _ hj
      have ht : (j : ZMod l.val).val+1 < h := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]; omega
      unfold backwardRead
      rw [Nat.cast_ofNat]
      exact congrArg (· - ∫ V, weightedSlabEnergy w 0 V ∂μ) (slab_link_reads hl hh w ht U).2
  exact pos.trans_eq ((integral_congr_ae (Eventually.of_forall eq)).trans
    (slab_diff_pair haar w 2 k i))

include hl hh hβ in
private theorem diff_site {k i : ℕ} (hfit : i+k < h) :
    0 ≤ traceDiff (slabProfile w (wilsonLaw g l β haar)) (2*k) (2*i+1) := by
  let μ := wilsonLaw g l β haar
  let A := forwardRead w μ
  have hc (j) : Continuous (A j) := weightedSlabRead_continuous _ _ _
  have loc : PZLocal h (fun U => (traceDiff A k i U : ℂ)) := by
    intro U V same
    refine congrArg Complex.ofReal (diff_eval A A U V i k ?_)
    intro j _ hj
    have ht : (j : ZMod l.val).val < h := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]; omega
    have a : posPartS (h := h) U = posPartS V := funext fun e => same _ (Or.inl e.2)
    have b : planePart (h := h) U = planePart V := funext fun e => same _ (Or.inr e.2)
    unfold A forwardRead weightedSlabRead
    rw [← (slab_site_reads hl hh w ht U).1, ← (slab_site_reads hl hh w ht V).1,a,b]
  have pos := wilson_site_rp_conf hl (by omega) hβ haar
    (Complex.continuous_ofReal.comp (diff_continuous hc k i)) loc
  have e (U : Configuration g l) :
      traceDiff A k i (reflConf U) = traceDiff (backwardRead w μ 1) k i U := by
    refine diff_eval _ _ _ _ _ _ (fun j _ _ => ?_)
    unfold A forwardRead backwardRead
    rw [Nat.cast_one,weightedSlabRead_refl hl hh]
  simp only [Function.comp_apply,e,Complex.conj_ofReal,← Complex.ofReal_mul,
    integral_complex_ofReal,Complex.ofReal_re] at pos
  exact pos.trans_eq (slab_diff_pair haar w 1 k i)

include hl hh hβ in
theorem slab_even_diff_nonneg {k n : ℕ} (hn : 1 ≤ n) (hfit : n+2*k < l.val) :
    0 ≤ traceDiff (slabProfile w (wilsonLaw g l β haar)) (2*k) n := by
  let i := (n-1)/2
  by_cases he : n = 2*i+1
  · rw [he]
    exact diff_site haar w hl hh hβ (by omega)
  · have e : n = 2*i+2 := by unfold i at *; omega
    rw [e]
    exact diff_link haar w hl hh hβ (by omega)


omit [haar.IsHaarMeasure] in
private theorem diff_reflect (k : ℕ) :
    ∀ n m : ℕ, n+m+k = l.val →
      traceDiff (slabProfile w (wilsonLaw g l β haar)) k n =
        (-1 : ℝ)^k * traceDiff (slabProfile w (wilsonLaw g l β haar)) k m := by
  let μ := wilsonLaw g l β haar
  induction k with
  | zero =>
    intro n m hnm
    have e : -(m : ZMod l.val) = (n : ZMod l.val) := by
      have eq := congrArg (fun i : ℕ => (i : ZMod l.val)) hnm
      simp only [Nat.add_zero,Nat.cast_add,ZMod.natCast_self] at eq
      exact (eq_neg_of_add_eq_zero_left eq).symm
    have eq := weightedSlabCorr_pair w (β := β) haar 0 (m : ZMod l.val)
    rw [zero_sub,e] at eq
    rw [pow_zero,one_mul]
    exact eq.symm
  | succ k ih =>
    intro n m hnm
    rw [traceDiff.eq_2,traceDiff.eq_2,ih n (m+1) (by omega),ih (n+1) m (by omega),pow_succ]
    ring

private theorem diff_descends (a : ℕ → ℝ) (k : ℕ) {n m : ℕ} (hnm : n ≤ m)
    (pos : ∀ i, n ≤ i → i < m → 0 ≤ traceDiff a (k+1) i) :
    traceDiff a k m ≤ traceDiff a k n := by
  induction m,hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    exact (sub_nonneg.mp (pos i hi (by omega))).trans
      (ih fun j hj hj' => pos j hj (by omega))

include hl hh hβ in
theorem slab_diff_nonneg {k n : ℕ} (hn : 1 ≤ n) (hfit : n+k ≤ h) :
    0 ≤ traceDiff (slabProfile w (wilsonLaw g l β haar)) k n := by
  let m := l.val - n - k
  rcases Nat.even_or_odd k with ⟨a,ha⟩ | ⟨a,ha⟩
  · rw [show k = 2*a by omega]
    exact slab_even_diff_nonneg haar w hl hh hβ hn (by omega)
  · have neg := diff_reflect (β := β) haar w k n m (by unfold m; omega)
    rw [show (-1 : ℝ)^k = -1 by rw [ha,pow_succ,pow_mul]; norm_num] at neg
    have dec := diff_descends (slabProfile w (wilsonLaw g l β haar)) k
      (show n ≤ m by unfold m; omega) (fun i hi hj => by
        rw [show k+1 = 2*(a+1) by omega]
        exact slab_even_diff_nonneg haar w hl hh hβ (by omega) (by unfold m at hj; omega))
    linarith

/-- One further inverse block length for each difference. -/
private theorem diff_block_gain (a : ℕ → ℝ) (H : ℕ) (B : ℝ)
    (nonneg : ∀ n k, 1 ≤ n → n+k ≤ H → 0 ≤ traceDiff a k n)
    (base : ∀ n, 1 ≤ n → n ≤ H → (n : ℝ) * a n ≤ B)
    (r : ℕ) (hr : 1 ≤ r) (k : ℕ) :
    ∀ n : ℕ, (k+1)*r ≤ n → n+k ≤ H → (r : ℝ)^(k+1) * traceDiff a k n ≤ B := by
  induction k with
  | zero =>
    intro n hn hfit
    simp only [zero_add,one_mul] at hn
    rw [zero_add,pow_one,traceDiff]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (nonneg n 0 (by omega) (by omega))).trans
      (base n (by omega) (by omega))
  | succ k ih =>
    intro n hn hfit
    rw [Nat.succ_mul] at hn
    have hk : 1 ≤ (k+1)*r := Nat.mul_pos (by omega) hr
    have block : (r : ℝ) * traceDiff a (k+1) n ≤ traceDiff a k (n-r) := by
      calc
        _ = ∑ _i ∈ Finset.range r, traceDiff a (k+1) n := by simp
        _ ≤ ∑ i ∈ Finset.range r,
            (traceDiff a k (n-r+i) - traceDiff a k (n-r+(i+1))) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have := Finset.mem_range.mp hi
          rw [← Nat.add_assoc, ← traceDiff.eq_2]
          exact diff_descends a (k+1) (by omega) fun j hj hj' =>
            nonneg j (k+1+1) (by omega) (by omega)
        _ = traceDiff a k (n-r) - traceDiff a k n := by
          have e := Finset.sum_range_sub' (fun i => traceDiff a k (n-r+i)) r
          simpa only [Nat.add_zero,Nat.sub_add_cancel (by omega : r ≤ n)] using e
        _ ≤ _ := sub_le_self _ (nonneg n k (by omega) (by omega))
    rw [pow_succ (r : ℝ) (k+1),mul_assoc]
    exact (mul_le_mul_of_nonneg_left block (by positivity)).trans
      (ih (n-r) (by omega) (by omega))

include hl hh hβ in
theorem slab_diff_gain {n r k : ℕ} (hr : 1 ≤ r) (hn : (k+1)*r ≤ n) (hfit : n+k ≤ h) :
    let μ := wilsonLaw g l β haar
    (r : ℝ)^(k+1) * traceDiff (slabProfile w μ) k n ≤ ∑ j, weightedSlabCorr w μ j :=
  diff_block_gain (slabProfile w (wilsonLaw g l β haar)) h (∑ j, weightedSlabCorr w (wilsonLaw g l β haar) j) (fun _ _ hn hf => slab_diff_nonneg haar w hl hh hβ hn hf)
    (fun _ _ hle => slab_separation_gain haar hl hh hβ w hle) r hr k n hn hfit


include hl hh hβ in
/-- The difference budget for any local source on one slice. The source
may have either sign, and its squared norm is taken on the original lattice. -/
theorem cell_slice_diff_gain {f : Site l → ℝ} {t : ZMod l.val} (hf : OnSlice f t)
    {n r k : ℕ} (hr : 1 ≤ r) (hn : (k+1)*r ≤ n) (hfit : n+k ≤ h) :
    let μ := wilsonLaw g l β haar
    let D := traceDiff (slabProfile (cellSlice f t) μ) k n
    0 ≤ D ∧ (l.val : ℝ)^4 * ((r : ℝ)^(k+1) * D) ≤
      wilsonSusceptibility haar l β * ∑ x, f x ^ 2 := by
  have hnr : 1 ≤ n := (show 1 ≤ (k+1)*r from Nat.mul_pos (by omega) hr).trans hn
  refine ⟨slab_diff_nonneg haar _ hl hh hβ hnr hfit, ?_⟩
  have c := cellVariance_le_susceptibility haar hl hh hβ (copySlice timeAxis t f)
  have e : cellSlice (copySlice timeAxis t f) = fun _ => cellSlice f t :=
    funext fun s => cellSlice_copy t s f
  have mass : (∑ x, copySlice timeAxis t f x ^ 2) = (l.val : ℝ) * ∑ x, f x ^ 2 := by
    rw [← sum_copy_squares timeAxis, Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
    intro s _ ne
    exact Finset.sum_eq_zero fun x _ => by
      rw [copySlice,hf _ (by simp [ne]),zero_pow (by decide : (2:ℕ) ≠ 0)]
  rw [cellVariance_slices,e,slabVariance_const,mass,mul_left_comm,mul_left_comm
    (wilsonSusceptibility haar l β)] at c
  have hp : 0 < (l.val : ℝ) := by exact_mod_cast l.pos
  exact (mul_le_mul_of_nonneg_left (slab_diff_gain haar (cellSlice f t) hl hh hβ hr hn hfit)
    (pow_nonneg hp.le 4)).trans (le_of_mul_le_mul_left c hp)

end
end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.slab_even_diff_nonneg

#print axioms Foundations.Substitutions.WilsonTick.slab_diff_gain

#print axioms Foundations.Substitutions.WilsonTick.cell_slice_diff_gain
