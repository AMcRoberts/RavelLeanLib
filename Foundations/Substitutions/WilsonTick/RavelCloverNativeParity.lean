import Foundations.Substitutions.WilsonTick.RavelCloverNativeSmear

/-! # Both parities of the axial clover correlation -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


variable {l : ℕ+} {h : ℕ} {β : ℝ}
open CloverSplit
theorem site_local_one (hl : l.val = 2*h) (hh : 3 ≤ h) {x : Site l} (hx : 1 ≤ siteTime x) (hi : siteTime x < h)
    (U : Configuration g l) :
    (∀ V, (∀ e, PZ h e → U e = V e) → cloverEnergy x U = cloverEnergy x V) ∧
    cloverEnergy x (reflConf U) = cloverEnergy (reflS x) U := by
  constructor
  · intro V same
    unfold cloverEnergy cornerAction
    refine congrArg (· / 16) (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_)
    have pos : plaqPosS h (cornerBase x d b,d) := by
      unfold plaqPosS
      dsimp only
      by_cases hb : (timeAxis = d.val.1 ∨ timeAxis = d.val.2) ∧ b timeAxis = true
      · have hd : d.val.2 = timeAxis := (hb.1.resolve_left (directions_fst_ne d).symm).symm
        have eq : siteTime (cornerBase x d b) = siteTime (x-eT l) := by
          simp only [siteTime,cornerBase,if_pos hb,eT,Pi.sub_apply,Pi.single_eq_same]
        exact .inr ⟨hd,by rw [eq,siteTime_sub_eT hl hx (by omega)]; omega⟩
      · have eq : siteTime (cornerBase x d b) = siteTime x := by
          simp only [siteTime,cornerBase,if_neg hb,sub_zero]
        rw [eq]
        by_cases hd : d.val.2 = timeAxis
        · exact .inr ⟨hd,hi⟩
        exact .inl ⟨hd,hx,hi⟩
    obtain ⟨a,b',c,d'⟩ := plaqPosS_links hl pos
    apply plaqEnergy_congr
    rw [plaquette,same _ a,same _ b',same _ c,same _ d']
    rfl
  · unfold cloverEnergy
    simp_rw [cornerAction_refl hl (by omega : 2 ≤ h)]
    exact congrArg (· / 16) (Equiv.sum_comp (turnBit_invol timeAxis).toPerm
      (fun b => cornerAction (reflS x) b U))

theorem site_local (hl : l.val = 2*h) (hh : 3 ≤ h) {x : Site l} (hx : 2 ≤ siteTime x) (hi : siteTime x < h)
    (U : Configuration g l) :
    (∀ V, (∀ e, PZ h e → U e = V e) → cloverEnergy x U = cloverEnergy x V) ∧
    cloverEnergy x (reflConf U) = cloverEnergy (reflS x) U :=
  site_local_one hl hh (by omega) hi U

variable (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
  (hl : l.val = 2*h) (hh : 3 ≤ h) (hb : 0 ≤ β)

include hl hh hb in
theorem site_cs_one {t s : ℕ} (lt : 1 ≤ t) (ht : t < h) (ls : 1 ≤ s) (hs : s < h) :
    let C := cloverF (wilsonLaw g l β haar)
    0 ≤ C (2*t) ∧ C (s+t)^2 ≤ C (2*s) * C (2*t) := by
  let μ := wilsonLaw g l β haar
  let R (i : ℕ) (U : Configuration g l) := cloverEnergy (tsite l i) U - sliceMean μ
  let C := cloverF μ
  have hc (i) : Continuous (R i) := (clover_cont _).sub continuous_const
  have pair (i j : ℕ) (lj : 1 ≤ j) (hj : j < h) :
      (∫ U, R i U * R j (reflConf U) ∂μ) = C (i+j) := by
    have z : siteTime (tsite l j) = j := siteTime_tsite (by omega)
    have eq : reflS (tsite l j) = Pi.single timeAxis (-(j : ZMod l.val)) := by
      funext k
      by_cases e : k = timeAxis <;> simp [tsite,reflS,e]
    have r (U : Configuration g l) := (site_local_one hl hh (x := tsite l j)
      (by omega) (by omega) U).2
    simp only [R,r,eq]
    let y : Site l := Pi.single timeAxis (-(j:ZMod l.val))
    have e : tsite l (i+j) + y = tsite l i := by
      funext k
      by_cases a : k = timeAxis
      · subst k
        simp [tsite,y]
      · simp [tsite,y,a]
    change cloverPair μ (tsite l i) y = _
    rw [clover_comm]
    simpa only [cloverF,C,μ,e,zero_add] using
      clover_pair_shift (β := β) haar 0 (tsite l (i+j)) y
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
        rw [(site_local_one hl hh (x := tsite l i) (by omega) (by omega) U).1 V same]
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
    exact pos.trans_eq (by ring)
  have e := discrim_le_zero q
  unfold discrim at e
  refine ⟨by simpa using q 0,?_⟩
  change C (s+t)^2 ≤ C (2*s) * C (2*t)
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 4)
  exact (show 4 * C (s+t)^2 = (2*C (s+t))^2 by ring).trans_le
    ((sub_nonpos.mp e).trans_eq (by ring))

include hl hh hb in
theorem site_cs {t s : ℕ} (lt : 2 ≤ t) (ht : t < h) (ls : 2 ≤ s) (hs : s < h) :
    let C := cloverF (wilsonLaw g l β haar)
    0 ≤ C (2*t) ∧ C (s+t)^2 ≤ C (2*s) * C (2*t) :=
  site_cs_one haar hl hh hb (by omega) ht (by omega) hs

include hl hh hb in
theorem adjacent {n : ℕ} (hn : 2 ≤ n) (fit : n+4 ≤ l.val) :
    let C := cloverF (wilsonLaw g l β haar)
    C (n+1)^2 ≤ C n * C (n+2) := by
  let i := n/2
  by_cases even : n = 2*i
  · have p := (site_cs_one haar hl hh hb (t := i+1) (s := i)
      (by omega) (by omega) (by omega) (by omega)).2
    rwa [show i+(i+1) = n+1 by omega,← even,show 2*(i+1) = n+2 by omega] at p
  · have odd : n = 2*i+1 := by unfold i at *; omega
    let C := cloverF (wilsonLaw g l β haar)
    have p : C (i+(i+1)+1)^2 ≤ C (2*i+1) * C (2*(i+1)+1) :=
      corr_convex true haar hl (by omega) hb (by omega) (by omega) (by omega) (by omega)
    rwa [show i+(i+1)+1 = n+1 by omega,← odd,show 2*(i+1)+1 = n+2 by omega] at p

/-- One cutoff, independent of the volume and of the moving address.
Both parities include the last reflected pair before the wrap. -/
theorem active_interval (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ N₀, ∀ N ≥ N₀, ∀ p i, 2 ≤ i → i + 2 ≤ (ravelLattice g slope N p).val →
      0 < read g slope N p i := by
  obtain ⟨M,seed⟩ := active_slot hg hs
  refine ⟨max 1 M,fun N hn p => ?_⟩
  obtain ⟨pos,active⟩ := seed N ((le_max_right _ _).trans hn) p
  let W := ravelWilsonFamily g slope
  let : IsProbabilityMeasure W.haar := W.probability
  let : W.haar.IsHaarMeasure := W.invariantHaar
  let L := ravelLattice g slope N p
  let H := (p+1)*(N+2)
  let C := raw g slope N p
  have length : L.val = 2*H := ravel_lattice_even slope N p
  have big : 3 ≤ H := (show 3 ≤ N+2 by omega).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos p))
  have hp : 0 ≤ W.beta N p := ravel_beta_nonneg hs.le N p
  have step {i : ℕ} (lo : 2 ≤ i) (hi : i+4 ≤ L.val) :
      C (i+1)^2 ≤ C i * C (i+2) := adjacent W.haar length big hp lo hi
  have pair (i : ℕ) (lo : 2 ≤ i) (hi : i+3 ≤ L.val) : 0 < C i ∧ 0 < C (i+1) := by
    induction i,lo using Nat.le_induction with
    | base =>
      have nn : 0 ≤ C 4 := (site_cs_one W.haar length big hp (t := 2) (s := 2)
        (by decide) (by omega) (by decide) (by omega)).1
      exact ⟨pos_of_mul_pos_left ((sq_pos_of_pos pos).trans_le (step le_rfl (by omega))) nn,pos⟩
    | succ i lo ih =>
      obtain ⟨left,right⟩ := ih (by omega)
      exact ⟨right,pos_of_mul_pos_right ((sq_pos_of_pos right).trans_le (step lo (by omega))) left.le⟩
  have sp : 0 < scale g slope N p := inv_pos.mpr (Real.sqrt_pos.mpr active)
  intro i lo hi
  apply mul_pos (sq_pos_of_pos sp)
  have ok : i+2 ≤ L.val := hi
  by_cases first : i = 2
  · exact (pair i lo (by omega)).1
  have last := (pair (i-1) (by omega) (by omega)).2
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)] at last


private theorem odd_even_odd {x y z : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x)
    (bound : y^2 ≤ x*z) (le : z ≤ x) : y ≤ x :=
  (sq_le_sq₀ hy hx).mp (bound.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left le hx))

include hl hh hb in
theorem parity {k : ℕ} (hk : 1 ≤ k) (fit : 2*k+5 ≤ h) :
    let C := cloverF (wilsonLaw g l β haar)
    C (2*k+3) ≤ C (2*k+2) ∧ C (2*k+2) ≤ C (2*k+1) := by
  intro C
  have nn (i : ℕ) (lo : 1 ≤ i) (hi : i+2 ≤ h) : 0 ≤ C (2*i+1) :=
    corr_nonneg true haar hl (by omega) hb lo hi
  have upper (i : ℕ) (lo : 1 ≤ i) (hi : 2*i+3 ≤ h) : C (2*i+2) ≤ C (2*i+1) := by
    have e : C (i+(i+1)+1)^2 ≤ C (2*i+1)*C (2*(i+1)+1) :=
      corr_convex true haar hl (by omega) hb lo (by omega) (by omega) (by omega)
    rw [show i+(i+1)+1 = 2*i+2 by omega] at e
    have q := (site_cs haar hl hh hb (t := i+1) (s := i+1)
      (by omega) (by omega) (by omega) (by omega)).1
    rw [show 2*(i+1) = 2*i+2 by omega] at q
    exact odd_even_odd q (nn _ lo (by omega)) e
      (corr_antitone true haar hl (by omega) hb lo (by omega) (by omega))
  have p := site_cs haar hl hh hb (t := k+1) (s := k+2)
    (by omega) (by omega) (by omega) (by omega)
  dsimp only at p
  rw [show k+2+(k+1) = 2*k+3 by omega,show 2*(k+1) = 2*k+2 by omega] at p
  have e : C (2*(k+2)) ≤ C (2*k+3) := by
    convert upper (k+1) (by omega) (by omega) using 2 <;> omega
  have a : 0 ≤ C (2*k+3) := by
    rw [show 2*k+3 = 2*(k+1)+1 by omega]
    exact nn _ (by omega) (by omega)
  have q : C (2*k+3)^2 ≤ C (2*k+3)*C (2*k+2) :=
    p.2.trans (mul_le_mul_of_nonneg_right e p.1)
  refine ⟨?_,upper k hk (by omega)⟩
  have b : 0 ≤ C (2*k+2) := p.1
  rcases a.eq_or_lt with h0|hp
  · exact h0.symm.trans_le b
  rw [pow_two] at q
  exact le_of_mul_le_mul_left q hp


end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.active_interval
