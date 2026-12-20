import Foundations.Substitutions.WilsonTick.RavelStrictSlice

/-! # Log convexity at both parities of the original Wilson trace -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
noncomputable section
variable {g : GaugeGroup} {l : ℕ+} {h : ℕ} {β : ℝ}
  (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
  (hl : l.val = 2*h) (hh : 2 ≤ h) (hb : 0 ≤ β)

set_option maxHeartbeats 500000 in
include hl hh in
theorem sym_site {x : Site l} (lo : 1 ≤ siteTime x) (hi : siteTime x < h)
    (U : Configuration g l) :
    (∀ V, (∀ e, PZ h e → U e = V e) → symE x U = symE x V) ∧
    symE x (reflConf U) = symE (reflS x) U := by
  have hc : siteTime (x-eT l) < h := by rw [siteTime_sub_eT hl lo (by omega)]; omega
  have m (d : Directions) : plaqPosS h (x,d) := by
    by_cases hd : d.val.2 = timeAxis
    · exact .inr ⟨hd,hi⟩
    · exact .inl ⟨hd,lo,hi⟩
  have b (d : Directions) (hd : d.val.2 = timeAxis) :
      plaqPosS h (x-eT l,d) := .inr ⟨hd,hc⟩
  constructor
  · intro V same
    have price (p : Site l × Directions) (hp : plaqPosS h p) :
        plaqEnergy p.1 p.2 U = plaqEnergy p.1 p.2 V := by
      obtain ⟨a,b',c,d⟩ := plaqPosS_links hl hp
      apply plaqEnergy_congr
      rw [plaquette, same _ a,same _ b',same _ c,same _ d]
      rfl
    have front (d) : plaqEnergy x d U = plaqEnergy x d V := price (x,d) (m d)
    have back : temporalE (x-eT l) U = temporalE (x-eT l) V := by
      unfold temporalE
      apply Finset.sum_congr rfl
      intro d _
      split_ifs with hd
      · exact price (x-eT l,d) (b d hd)
      · rfl
    rw [symE,symE,back]
    simp only [spatialE,temporalE,front]
  · have flip (p : Site l × Directions) (hp : plaqPosS h p) :
        plaqEnergy p.1 p.2 (reflConf U) = plaqEnergy (reflPlaqS p).1 (reflPlaqS p).2 U := by
      rw [reflConf_eq_reconS hl (by omega),plaqEnergyS_pos hl _ _ _ hp,
        ← plaqEnergyS_refl hl (by omega) (posPartS U) (mirPartS U) (planePart U) hp,
        reconS_coords hl (by omega)]
    have sp : spatialE x (reflConf U) = spatialE (reflS x) U := by
      unfold spatialE
      apply Finset.sum_congr rfl
      intro d _
      split_ifs with hd
      · rfl
      · simpa only [reflPlaqS,hd,if_false] using flip (x,d) (m d)
    have tm : temporalE x (reflConf U) = temporalE (reflS x-eT l) U := by
      unfold temporalE
      apply Finset.sum_congr rfl
      intro d _
      split_ifs with hd
      · simpa only [reflPlaqS,hd,if_true,eT] using flip (x,d) (m d)
      · rfl
    have bk : temporalE (x-eT l) (reflConf U) = temporalE (reflS x) U := by
      have eq : reflS (x-eT l) - Pi.single timeAxis 1 = reflS x := by
        rw [← reflS_add_time,sub_add_cancel]
      unfold temporalE
      apply Finset.sum_congr rfl
      intro d _
      split_ifs with hd
      · simpa only [reflPlaqS,hd,if_true,eq] using flip (x-eT l,d) (b d hd)
      · rfl
    rw [symE,symE,sp,tm,bk,add_comm (temporalE _ _)]

include hl hh hb in
theorem slice_site_cs {t s : ℕ} (lt : 1 ≤ t) (ht : t < h) (ls : 1 ≤ s) (hs : s < h) :
    let C := sliceF (wilsonLaw g l β haar)
    0 ≤ C (2*t) ∧ C (s+t)^2 ≤ C (2*s) * C (2*t) := by
  let μ := wilsonLaw g l β haar
  let R (i : ℕ) (U : Configuration g l) := symE (tsite l i) U - sliceMean μ
  let C := sliceF μ
  have hc (i) : Continuous (R i) := (symE_continuous _).sub continuous_const
  have pair (i j : ℕ) (lj : 1 ≤ j) (hj : j < h) :
      (∫ U, R i U * R j (reflConf U) ∂μ) = C (i+j) := by
    have z : siteTime (tsite l j) = j := siteTime_tsite (by omega)
    have eq : reflS (tsite l j) = Pi.single timeAxis (-(j : ZMod l.val)) := by
      funext k
      by_cases e : k = timeAxis <;> simp [tsite,reflS,e]
    have r (U : Configuration g l) := (sym_site hl hh (x := tsite l j)
      (by omega) (by omega) U).2
    simp only [R,r,eq]
    change sliceTwo μ (Pi.single timeAxis (i : ZMod l.val)) (Pi.single timeAxis (- (j:ZMod l.val))) = _
    rw [sliceTwo_time,show -(j:ZMod l.val)-i = -((i+j:ℕ) : ZMod l.val) by push_cast; ring,sliceCorr_neg]
    rfl
  have hi (i j) : Integrable (fun U => R i U * R j (reflConf U)) μ :=
    ((hc i).mul ((hc j).comp reflConf_continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have q (a : ℝ) : 0 ≤ C (2*s)*(a*a) + (2*C (s+t))*a + C (2*t) := by
    let A (U : Configuration g l) := a * R s U + R t U
    have ca : Continuous A := ((hc s).const_mul a).add (hc t)
    have la : PZLocal h (fun U => (A U : ℂ)) := by
      intro U V same
      have eq (i : ℕ) (li : 1 ≤ i) (hi : i < h) : R i U = R i V := by
        have z : siteTime (tsite l i) = i := siteTime_tsite (by omega)
        unfold R
        rw [(sym_site hl hh (x := tsite l i) (by omega) (by omega) U).1 V same]
      change ((a * R s U + R t U : ℝ) : ℂ) = ((a * R s V + R t V : ℝ) : ℂ)
      rw [eq s ls hs,eq t lt ht]
    have pos := wilson_site_rp_conf hl (by omega) hb haar (Complex.continuous_ofReal.comp ca) la
    have e (U : Configuration g l) :
        (A U : ℂ) * starRingEnd ℂ (A (reflConf U)) = Complex.ofReal
        ((a*a)*(R s U * R s (reflConf U)) + a*(R s U * R t (reflConf U)) +
          a*(R t U * R s (reflConf U)) + R t U * R t (reflConf U)) := by
      simp only [A,Complex.conj_ofReal,← Complex.ofReal_mul]
      congr 1
      ring
    simp only [Function.comp_apply,e,integral_complex_ofReal,Complex.ofReal_re] at pos
    have i1 := (hi s s).const_mul (a*a)
    have i2 := (hi s t).const_mul a
    have i3 := (hi t s).const_mul a
    have i12 : Integrable (fun U => (a*a)*(R s U * R s (reflConf U)) + a*(R s U * R t (reflConf U))) μ :=
      i1.add i2
    have i123 : Integrable (fun U => (a*a)*(R s U * R s (reflConf U)) + a*(R s U * R t (reflConf U)) +
        a*(R t U * R s (reflConf U))) μ := i12.add i3
    change 0 ≤ ∫ U, (a*a)*(R s U * R s (reflConf U)) + a*(R s U * R t (reflConf U)) +
        a*(R t U * R s (reflConf U)) + R t U * R t (reflConf U) ∂μ at pos
    rw [integral_add i123 (hi t t),integral_add i12 i3,integral_add i1 i2,
      integral_const_mul,integral_const_mul,integral_const_mul,
      pair s s ls hs,pair s t lt ht,pair t s ls hs,pair t t lt ht,add_comm t s,← two_mul s,← two_mul t] at pos
    linarith
  have e := discrim_le_zero q
  unfold discrim at e
  refine ⟨by simpa using q 0,?_⟩
  change C (s+t)^2 ≤ C (2*s) * C (2*t)
  linarith


include hl hh hb in
theorem slice_adjacent {n : ℕ} (hn : 2 ≤ n) (fit : n+4 ≤ l.val) :
    let C := sliceF (wilsonLaw g l β haar)
    C (n+1)^2 ≤ C n * C (n+2) := by
  let i := n/2
  by_cases even : n = 2*i
  · have p := (slice_site_cs haar hl hh hb (t := i+1) (s := i)
      (by omega) (by omega) (by omega) (by omega)).2
    rwa [show i+(i+1) = n+1 by omega,← even,show 2*(i+1) = n+2 by omega] at p
  · have odd : n = 2*i+1 := by unfold i at *; omega
    have p := sliceF_logconvex hl hh hb haar (t := i) (s := i+1)
      (by omega) (by omega) (by omega) (by omega)
    rwa [show i+(i+1)+1 = n+1 by omega,← odd,show 2*(i+1)+1 = n+2 by omega] at p

/-- A positive signal gives quantitative retention at every later cut. -/
theorem ratio_propagation {C : ℕ → ℝ} {L : ℕ}
    (conv : ∀ n, 2 ≤ n → n+4 ≤ L → C (n+1)^2 ≤ C n * C (n+2))
    (h2 : 0 < C 2) (h3 : 0 < C 3) :
    ∀ n : ℕ, 2 ≤ n → n+3 ≤ L →
      0 < C n ∧ C 3 / C 2 * C n ≤ C (n+1) ∧
        C 2 * (C 3 / C 2)^(n-2) ≤ C n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro _
    exact ⟨h2,le_of_eq (div_mul_cancel₀ _ h2.ne'),by simp⟩
  | succ n hn ih =>
    intro fit
    obtain ⟨hp,hr,hs⟩ := ih (by omega)
    have q := div_pos h3 h2
    have hn' := (mul_pos q hp).trans_le hr
    refine ⟨hn',?_,?_⟩
    · apply le_of_mul_le_mul_left _ hp
      apply le_trans _ (conv n hn (by omega))
      rw [← mul_assoc,mul_comm (C n),sq]
      exact mul_le_mul_of_nonneg_right hr hn'.le
    · rw [show n+1-2 = n-2+1 by omega,pow_succ,← mul_assoc,mul_comm _ (C 3 / C 2)]
      exact (mul_le_mul_of_nonneg_left hs q.le).trans hr

include hl hh hb in
theorem strict_slice_propagate (hh3 : 3 ≤ h)
    (seed : 0 < sliceF (wilsonLaw g l β haar) 3) {n : ℕ} (hn : 2 ≤ n) (fit : n+2 ≤ l.val) :
    let C := sliceF (wilsonLaw g l β haar)
    0 < C n ∧ C 2 * (C 3 / C 2)^(n-2) ≤ C n := by
  let C := sliceF (wilsonLaw g l β haar)
  have p := slice_site_cs haar hl hh hb (s := 2) (t := 1)
    (by decide) (by omega) (by decide) (by omega)
  have h2 : 0 < C 2 := by
    apply lt_of_le_of_ne p.1
    intro e
    have b : C 3 ^ 2 ≤ C 4 * C 2 := p.2
    change 0 = C 2 at e
    rw [← e,mul_zero] at b
    exact (not_le_of_gt (pow_pos seed 2)) b
  have prop := ratio_propagation (C := C) (L := l.val)
    (fun _ => slice_adjacent haar hl hh hb) h2 seed
  rcases hn.eq_or_lt with eq|lt
  · subst n
    exact ⟨h2,by simp⟩
  obtain ⟨hp,hr,hs⟩ := prop (n-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hr
  refine ⟨(mul_pos (div_pos seed h2) hp).trans_le hr,?_⟩
  change C 2 * (C 3 / C 2)^(n-2) ≤ _
  rw [show n-2 = n-1-2+1 by omega,pow_succ,← mul_assoc,mul_comm _ (C 3 / C 2)]
  exact (mul_le_mul_of_nonneg_left hs (div_pos seed h2).le).trans hr

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.strict_slice_propagate
