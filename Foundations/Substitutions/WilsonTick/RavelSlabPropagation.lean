import Foundations.Substitutions.WilsonTick.RavelStrictSlab

/-! # Two reflection planes propagate the strict two-step signal -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
noncomputable section
variable {g : GaugeGroup} {l : ℕ+} {h : ℕ} {β : ℝ}
  (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
  (hl : l.val = 2*h) (hh : 2 ≤ h) (hb : 0 ≤ β) (w : SlabWeight l)

include hl hh hb in
theorem slab_link_cs {s t : ZMod l.val} (hs : s.val+1 < h) (ht : t.val+1 < h) :
    let C := weightedSlabCorr w (wilsonLaw g l β haar)
    C (s+t+2)^2 ≤ C (2*s+2) * C (2*t+2) := by
  let μ := wilsonLaw g l β haar
  let F (r : ZMod l.val) (X : PosLink (l := l) h → g.image) :=
    weightedSlabRead w μ r (recon X 1 1)
  have hc (r) : Continuous (F r) := (weightedSlabRead_continuous w μ _).comp
    (recon_continuous.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const))
  have a (r : ZMod l.val) (hr : r.val+1 < h) (U : Configuration g l) :
      F r (posPart U) = weightedSlabRead w μ r U :=
    congrArg (· - ∫ V, weightedSlabEnergy w 0 V ∂μ) (slab_link_reads hl hh w hr U).1
  have b (r : ZMod l.val) (hr : r.val+1 < h) (U : Configuration g l) :
      F r (mirPart U) = weightedSlabRead w μ (-2-r) U :=
    congrArg (· - ∫ V, weightedSlabEnergy w 0 V ∂μ) (slab_link_reads hl hh w hr U).2
  have eq (i j : ZMod l.val) (hi : i.val+1 < h) (hj : j.val+1 < h) :
      reflForm μ (F i) (F j) = weightedSlabCorr w μ (i+j+2) := by
    unfold reflForm
    simp_rw [a i hi,b j hj]
    have p := weightedSlabCorr_pair w (β := β) haar i (-2-j)
    rw [show i-(-2-j) = i+j+2 by ring] at p
    exact p
  have p := reflForm_cs hl hh hb haar (hc s) (hc t)
  change (reflForm μ (F s) (F t) + reflForm μ (F t) (F s)) ^ 2 ≤
    4 * reflForm μ (F t) (F t) * reflForm μ (F s) (F s) at p
  rw [eq s t hs ht,eq t s ht hs,eq t t ht ht,eq s s hs hs,add_comm t s,
    ← two_mul t,← two_mul s] at p
  change weightedSlabCorr w μ _ ^ 2 ≤ weightedSlabCorr w μ _ * weightedSlabCorr w μ _
  linarith

include hl hh hb in
theorem slab_site_cs {s t : ZMod l.val} (hs : s.val < h) (ht : t.val < h) :
    let C := weightedSlabCorr w (wilsonLaw g l β haar)
    C (s+t+1)^2 ≤ C (2*s+1) * C (2*t+1) := by
  let μ := wilsonLaw g l β haar
  let R := weightedSlabRead w μ
  let C := weightedSlabCorr w μ
  have hc (i) : Continuous (R i) := weightedSlabRead_continuous _ _ _
  have loc (r : ZMod l.val) (hr : r.val < h) (U V : Configuration g l)
      (same : ∀ e, PZ h e → U e = V e) : R r U = R r V := by
    have a : posPartS (h := h) U = posPartS V := funext fun e => same _ (Or.inl e.2)
    have b : planePart (h := h) U = planePart V := funext fun e => same _ (Or.inr e.2)
    unfold R weightedSlabRead
    rw [← (slab_site_reads hl hh w hr U).1,← (slab_site_reads hl hh w hr V).1,a,b]
  have pair (i j) : (∫ U, R i U * R (-1-j) U ∂μ) = C (i+j+1) := by
    have p := weightedSlabCorr_pair w (β := β) haar i (-1-j)
    rw [show i-(-1-j) = i+j+1 by abel] at p
    exact p
  have hi (i j) : Integrable (fun U => R i U * R (-1-j) U) μ :=
    ((hc i).mul (hc _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have q (a : ℝ) : 0 ≤ C (2*s+1)*(a*a) + (2*C (s+t+1))*a + C (2*t+1) := by
    let A (U : Configuration g l) := a * R s U + R t U
    have ca : Continuous A := ((hc s).const_mul a).add (hc t)
    have la : PZLocal h (fun U => (A U : ℂ)) := by
      intro U V same
      change ((a * R s U + R t U : ℝ) : ℂ) = ((a * R s V + R t V : ℝ) : ℂ)
      rw [loc s hs U V same,loc t ht U V same]
    have pos := wilson_site_rp_conf hl (by omega) hb haar
      (Complex.continuous_ofReal.comp ca) la
    have e (U : Configuration g l) :
        (A U : ℂ) * starRingEnd ℂ (A (reflConf U)) = Complex.ofReal
        ((a*a)*(R s U * R (-1-s) U) + a*(R s U * R (-1-t) U) +
          a*(R t U * R (-1-s) U) + R t U * R (-1-t) U) := by
      simp only [A,R,weightedSlabRead_refl hl hh,Complex.conj_ofReal,← Complex.ofReal_mul]
      congr 1
      ring
    simp only [Function.comp_apply,e,integral_complex_ofReal,Complex.ofReal_re] at pos
    have i1 := (hi s s).const_mul (a*a)
    have i2 := (hi s t).const_mul a
    have i3 := (hi t s).const_mul a
    have i12 : Integrable (fun U => (a*a)*(R s U * R (-1-s) U) + a*(R s U * R (-1-t) U)) μ :=
      i1.add i2
    have i123 : Integrable (fun U => (a*a)*(R s U * R (-1-s) U) + a*(R s U * R (-1-t) U) +
        a*(R t U * R (-1-s) U)) μ := i12.add i3
    change 0 ≤ ∫ U, (a*a)*(R s U * R (-1-s) U) + a*(R s U * R (-1-t) U) +
        a*(R t U * R (-1-s) U) + R t U * R (-1-t) U ∂μ at pos
    rw [integral_add i123 (hi t t),integral_add i12 i3,integral_add i1 i2,
      integral_const_mul,integral_const_mul,integral_const_mul,
      pair,pair,pair,pair,add_comm t s,← two_mul s,← two_mul t] at pos
    linarith
  have e := discrim_le_zero q
  unfold discrim at e
  change C (s+t+1)^2 ≤ C (2*s+1) * C (2*t+1)
  linarith

include hl hh hb in
theorem slab_adjacent {n : ℕ} (hn : 1 ≤ n) (fit : n+2 < l.val) :
    let C := slabProfile w (wilsonLaw g l β haar)
    C (n+1)^2 ≤ C n * C (n+2) := by
  let μ := wilsonLaw g l β haar
  let t := (n-1)/2
  have ht : (t : ZMod l.val).val = t := by
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by unfold t; omega)]
  have ht' : ((t+1:ℕ) : ZMod l.val).val = t+1 := by
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by unfold t; omega)]
  by_cases odd : n = 2*t+1
  · have a := slab_site_cs haar hl hh hb w
      (show (t : ZMod l.val).val < h by omega)
      (show ((t+1:ℕ) : ZMod l.val).val < h by omega)
    dsimp only [slabProfile]
    rw [odd]
    push_cast
    push_cast at a
    convert a using 2 <;> ring_nf
  · have even : n = 2*t+2 := by unfold t at *; omega
    have a := slab_link_cs haar hl hh hb w
      (show (t : ZMod l.val).val+1 < h by omega)
      (show ((t+1:ℕ) : ZMod l.val).val+1 < h by omega)
    dsimp only [slabProfile]
    rw [even]
    push_cast
    push_cast at a
    convert a using 2 <;> ring_nf

include hl hh hb in
theorem slab_propagate
    (seed : 0 < slabProfile w (wilsonLaw g l β haar) 2)
    {n : ℕ} (hn : 2 ≤ n) (fit : n < l.val) :
    0 < slabProfile w (wilsonLaw g l β haar) n := by
  induction n, hn using Nat.le_induction with
  | base => exact seed
  | succ n hn ih =>
    have p := ih (by omega)
    have e := slab_adjacent haar hl hh hb w (n := n-1) (by omega) (by omega)
    rw [show n-1+1 = n by omega,show n-1+2 = n+1 by omega] at e
    exact pos_of_mul_pos_right ((pow_pos p 2).trans_le e)
      (weightedSlabCorr_nonneg haar hl hh w hb _)

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.slab_propagate
