import research.CausalCylinderRay

namespace NativePisotInterface.Singular.Past.Wilson.Orbit
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative Bands Bands.Wordwise CloverNative.Assembly
open CloverNative.Recut (half cost stride stride_bound)
open scoped Classical
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {N p k b n d M i R K : ℕ}
local notation "Λ" => ravelLattice g slope N p

def placedAt (σ : Equiv.Perm Axis) (z : Site Λ) (w : Site Λ) :=
  (permuteSite σ).symm (permuteSite σ z + w)

theorem assign (hz : 0 < traceNormalization g slope N) {a : Letter} (ha : valid a)
    (σ : Equiv.Perm Axis) (z : Site Λ) :
    ∃ u : Letter, valid u ∧ ∃ sign : Bool, ∀ v w : Site Λ, ∀ U : Config g slope N p,
    (family g slope).insertion N p (basis a) (placedAt σ z v)
      (permuteConf σ (shiftConf w U)) = sample u sign (permuteSite σ z + v + w) U := by
  rcases ha with rfl|⟨dir,rfl⟩
  · refine ⟨none,Or.inl rfl,false,fun v w U => ?_⟩
    refine (rotated_anchor hz _ _ _ _).trans ?_
    unfold placedAt
    rw [Equiv.apply_symm_apply]
    rfl
  obtain ⟨s,f,h⟩ := oriented_shift (g := g) (slope := slope) (N := N) (p := p) σ dir z 0
  refine ⟨plaq f,Or.inr ⟨f,rfl⟩,s,fun v w U => ?_⟩
  have eq : plaqTrace dir (placedAt σ z v) (permuteConf σ (shiftConf w U)) =
      plaqTrace dir z (permuteConf σ (shiftConf 0 (shiftConf v (shiftConf w U)))) := by
    have move : permuteConf σ (shiftConf 0 (shiftConf v (shiftConf w U))) =
        shiftConf ((permuteSite σ).symm v) (permuteConf σ (shiftConf w U)) := by
      funext e
      have add : permuteSite σ (e.1 + (permuteSite σ).symm v) =
          permuteSite σ e.1 + v := by
        funext a
        change e.1 (σ.symm a) + v (σ (σ.symm a)) = e.1 (σ.symm a) + v a
        rw [Equiv.apply_symm_apply]
      simp only [permuteConf,shiftConf,add_zero,add]
    have site : placedAt σ z v = z + (permuteSite σ).symm v := by
      funext l
      change (permuteSite σ z + v) (σ l) = z l + v (σ l)
      change z (σ.symm (σ l)) + _ = _
      rw [Equiv.symm_apply_apply]
    rw [move,site]
    simp only [plaqTrace,plaquette_shift]
  refine (face_value dir _ _).trans (eq.trans ?_)
  refine (face_value dir z _).symm.trans ((h (shiftConf v (shiftConf w U))).trans ?_)
  unfold sample
  rw [face_value,add_zero]
  simp only [plaqTrace,plaquette_shift]

def pathSites {l : ℕ+} (σ : Equiv.Perm Axis) (z : Fin d → Site l) (P : Fin d → Prop)
    [DecidablePred P] (M j : ℕ) (i : Fin d) :=
  (permuteSite σ).symm (permuteSite σ (z i) +
    if P i then tsite l (2*j) - tsite l (2*M) else 0)

theorem path_start {l : ℕ+} (σ : Equiv.Perm Axis) (z : Fin d → Site l) (P : Fin d → Prop)
    [DecidablePred P] (M : ℕ) : pathSites σ z P M M = z := by
  funext i
  simp [pathSites]


/-- Every other moving slot shares the positive half with the
chosen slot, on a cut that leaves the second slot behind. -/
def KeepsOrder (z : Sites g slope N p d) (σ : Equiv.Perm Axis)
    (i j : Fin d) (S : Finset (Fin d)) :=
  ∀ l ∈ S, l ≠ i → ∃ w : Site Λ,
    siteTime (permuteSite σ (z i) + w) < half N p ∧
    half N p ≤ siteTime (permuteSite σ (z j) + w) ∧
    siteTime (permuteSite σ (z l) + w) < half N p

theorem divide_ordered (hs : 0 < slope) (hz : 0 < traceNormalization g slope N)
    {v : Letters (k+1)} (can : Canonical v)
    (z : Sites g slope N p (k+1)) (σ : Equiv.Perm Axis) {i j : Fin (k+1)}
    (gap : (k+1)*(4*(2*M+2)) < tickDistance (permuteSite σ (z i) - permuteSite σ (z j))) :
    ∃ n q, n+q = k+1 ∧ ∃ X : Panel g slope N p n, ∃ Y : Panel g slope N p q,
      ∃ S : Finset (Fin (k+1)), i ∈ S ∧ j ∉ S ∧ KeepsOrder z σ i j S ∧
      Room g slope N p X.site (4*M) ∧
      ∀ a ≤ 2*M, entry g slope v N p (pathSites σ z (· ∈ S) M a) =
        jointRead X.front Y.back a := by
  have len : (Λ).val = 2*half N p := ravel_lattice_even slope N p
  obtain ⟨w,ha,hc,all⟩ := specified_plane (b := 2*M) len (fun i => permuteSite σ (z i)) gap
  let u := fun i => permuteSite σ (z i) + w
  let P := fun i => siteTime (u i) < half N p
  let S := Finset.univ.filter P
  have member (j) : j ∈ S ↔ P j := by simp [S]
  let n := Fintype.card {i // P i}
  let q := Fintype.card {i // ¬ P i}
  have total : n+q = k+1 := by
    unfold n q
    rw [← Fintype.card_sum]
    exact (Fintype.card_congr (Equiv.sumCompl P)).trans (Fintype.card_fin _)
  let A : Fin n ≃ {i // P i} := (Fintype.equivFin _).symm
  let B : Fin q ≃ {i // ¬ P i} := (Fintype.equivFin _).symm
  choose label good rest using fun l => assign hz (can l) σ (z l)
  choose sign read using rest
  let sites := fun i => u (A i).val
  let X : Panel g slope N p n :=
    ⟨fun i => label (A i).val,fun i => good _,fun i => sign (A i).val,retreat sites (2*M)⟩
  let Y : Panel g slope N p q :=
    ⟨fun i => label (B i).val,fun i => good _,fun i => sign (B i).val,fun i => u (B i).val⟩
  have pad : Padded g slope N p (2*M) sites := by
    intro i
    have low : siteTime (u (A i).val) < half N p := (A i).property
    rcases all (A i).val with good|bad
    · exact good
    change middle (half N p) (2*M) (siteTime (reflSite (u (A i).val))) at bad
    rw [siteTime_refl] at bad
    unfold middle at bad
    omega
  have room : Room g slope N p X.site (4*M) := by
    rw [show 4*M = 2*(2*M) by omega]
    exact pad.room
  have fy : ∀ j, Interior (half N p) (reflSite (Y.site j)) := by
    intro j
    have high : ¬ siteTime (u (B j).val) < half N p := (B j).property
    have far : middle (half N p) (2*M) (siteTime (reflSite (Y.site j))) := by
      apply (all (B j).val).resolve_left
      change ¬ middle (half N p) (2*M) (siteTime (u (B j).val))
      unfold middle
      omega
    unfold middle at far
    unfold Interior
    omega
  refine ⟨n,q,total,X,Y,S,(member i).mpr ha,(fun h => (not_lt.mpr hc) ((member j).mp h)),
    (fun l hl _ => ⟨w,ha,hc,(member l).mp hl⟩),room,fun j hj => ?_⟩
  rw [moved_entry hs _ _ σ w,jointRead]
  apply integral_congr_ae
  filter_upwards with U
  rw [X.front_value hz room (by omega : 2*j ≤ 4*M),Y.back_value hz fy]
  let f := fun l => (family g slope).insertion N p (basis (v l))
    (pathSites σ z (· ∈ S) M j l) (permuteConf σ (shiftConf w U))
  change (∏ l, f l) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype P f,← Equiv.prod_comp A (fun l => f l.val),
    ← Equiv.prod_comp B (fun l => f l.val)]
  apply congrArg₂ (· * ·)
  · unfold Panel.read
    refine Finset.prod_congr rfl fun l _ => ?_
    have e := read (A l).val (tsite Λ (2*j) - tsite Λ (2*M)) w U
    unfold f pathSites
    rw [if_pos ((member _).mpr (A l).property)]
    refine e.trans ?_
    apply congrArg (fun t => sample (label (A l).val) (sign (A l).val) t U)
    change _ = (permuteSite σ (z (A l).val) + w - tsite Λ (2*M)) + tsite Λ (2*j)
    abel
  · unfold Panel.read
    refine Finset.prod_congr rfl fun l _ => ?_
    have e := read (B l).val 0 w U
    unfold f pathSites
    rw [if_neg (fun h => (B l).property ((member _).mp h))]
    refine e.trans ?_
    rw [add_zero]


def lineSites {l : ℕ+} (σ : Equiv.Perm Axis) (z : Fin d → Site l)
    (S : Finset (Fin d)) (u : ℕ) (j : Fin d) :=
  (permuteSite σ).symm (permuteSite σ (z j) + if j ∈ S then tsite l (2*u) else 0)

theorem divide_specified (hs : 0 < slope) (hz : 0 < traceNormalization g slope N)
    {v : Letters (k+1)} (can : Canonical v)
    (z : Sites g slope N p (k+1)) (σ : Equiv.Perm Axis) {i j : Fin (k+1)}
    (gap : (k+1)*(4*(2*M+2)) < tickDistance (permuteSite σ (z i) - permuteSite σ (z j))) :
    ∃ n q, n+q = k+1 ∧ ∃ X : Panel g slope N p n, ∃ Y : Panel g slope N p q,
      ∃ S : Finset (Fin (k+1)), i ∈ S ∧ j ∉ S ∧
      Room g slope N p X.site (4*M) ∧
      ∀ a ≤ 2*M, entry g slope v N p (pathSites σ z (· ∈ S) M a) =
        jointRead X.front Y.back a := by
  obtain ⟨n,q,eq,X,Y,S,mem,out,_,room,read⟩ := divide_ordered hs hz can z σ gap
  exact ⟨n,q,eq,X,Y,S,mem,out,room,read⟩

theorem divide_mixed (hs : 0 < slope) (hz : 0 < traceNormalization g slope N)
    {v : Letters (k+1)} (can : Canonical v)
    (z : Sites g slope N p (k+1)) (σ : Equiv.Perm Axis) {i j : Fin (k+1)}
    (gap : (k+1)*(4*(2*M+2)) < tickDistance (permuteSite σ (z i) - permuteSite σ (z j))) :
    ∃ n q, n+q = k+1 ∧ ∃ X : Panel g slope N p n, ∃ Y : Panel g slope N p q,
      ∃ S : Finset (Fin (k+1)), S.Nonempty ∧ (∃ l, l ∉ S) ∧
      Room g slope N p X.site (4*M) ∧
      ∀ a ≤ 2*M, entry g slope v N p (pathSites σ z (· ∈ S) M a) =
        jointRead X.front Y.back a := by
  obtain ⟨n,q,eq,X,Y,S,mem,out,room,read⟩ := divide_specified hs hz can z σ gap
  exact ⟨n,q,eq,X,Y,S,⟨i,mem⟩,⟨j,out⟩,room,read⟩

theorem line_shift {l : ℕ+} (σ : Equiv.Perm Axis) (z : Fin d → Site l)
    (S : Finset (Fin d)) (M u : ℕ) :
    pathSites σ z (· ∈ S) M (M+u) = lineSites σ z S u := by
  have h : tsite l (2*(M+u)) - tsite l (2*M) = tsite l (2*u) := by
    rw [Nat.mul_add,tsite,tsite,tsite,Nat.cast_add,Pi.single_add,add_sub_cancel_left]
  funext j
  unfold pathSites lineSites
  rw [h]

def heavyLine (v : Letters d) (z : Sites g slope N p d)
    (σ : Equiv.Perm Axis) (S : Finset (Fin d)) (K : ℕ) :=
  (Finset.range (half N p)).filter fun u =>
    (K:ℝ) < ‖entry g slope v N p (lineSites σ z S u)‖

theorem recover_complex (f : ℕ → ℂ) (J : Finset ℕ)
    {W : ℕ} (few : d*J.card < W)
    (outside : ∀ u ≤ d*W, u ∉ J → ‖f (M+u)‖ ≤ (K:ℝ))
    {B : ℝ} (bn : 0 ≤ B) (cost : (W:ℝ)^d*B ≤ 1)
    (diff : ∀ u ≤ d*W, |traceDiff (fun i => (f i).re) d (M+u)| ≤ B ∧
      |traceDiff (fun i => (f i).im) d (M+u)| ≤ B) :
    ‖f M‖ ≤ 2*(1+2^d*(K:ℝ)) := by
  obtain ⟨a,mem,safe⟩ := free_stride J id (fun _ _ _ _ eq => eq) few
  have le := (Finset.mem_Icc.mp mem).2
  have part (π : ℂ → ℝ) (p : ∀ z, |π z| ≤ ‖z‖)
      (bound : ∀ u ≤ d*W, |traceDiff (fun i => π (f i)) d (M+u)| ≤ B) :
      |π (f M)| ≤ 1+2^d*(K:ℝ) := by
    have low (j : ℕ) (jp : 1 ≤ j) (jd : j ≤ d) :
        |π (f (M+j*a))| ≤ (K:ℝ) :=
      (p _).trans (outside _ (Nat.mul_le_mul jd le) (safe j jp jd))
    refine (stride_recover (π ∘ f) a d M (Nat.cast_nonneg K) low).trans (add_le_add_left ?_ _)
    refine (stride_bound a d M fun j hj => bound j
      (hj.trans (Nat.mul_le_mul_left d le))).trans ?_
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr le) d) bn).trans cost
  rw [two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (part _ Complex.abs_re_le_norm fun u h => (diff u h).1)
      (part _ Complex.abs_im_le_norm fun u h => (diff u h).2))

variable {m o : ℕ → ℕ} {s : ℕ}

def SparseLines (g : GaugeGroup) (slope : ℝ) (m : ℕ → ℕ) (v : Letters (k+1))
    (t : WilsonFamily.SeparatedTest (k+1)) (K s p : ℕ) :=
  let d := 4*(k+1)+s
  ∃ W : ℕ → ℕ, (∃ A > (0:ℝ), ∀ᶠ j in atTop,
    (W j : ℝ)^d * ((m j:ℝ)+2) ≤ A * ((m j:ℝ)+2)^s) ∧
    ∀ᶠ j in atTop, ∀ z : Sites g slope (m j) p (k+1),
      t (locate (family g slope) (m j) p z) ≠ 0 →
      ∀ σ : Equiv.Perm Axis, ∀ S : Finset (Fin (k+1)), S.Nonempty → (∃ l, l ∉ S) →
      d*(heavyLine v z σ S K).card < W j

theorem mixed_cap (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (kp : 0 < k) {v : Letters (k+1)} (can : Canonical v)
    {t : WilsonFamily.SeparatedTest (k+1)} (box : (family g slope).suitable p t)
    (thin : SparseLines g slope m v t K s p) :
    ∀ᶠ j in atTop, ∀ z : Sites g slope (m j) p (k+1),
      t (locate (family g slope) (m j) p z) ≠ 0 →
      ‖entry g slope v (m j) p z‖ ≤ 2*(1+2^(4*(k+1)+s)*(K:ℝ)) := by
  let e := Fin.castLE (show 2 ≤ k+1 by omega)
  obtain ⟨a,ap,separation⟩ := pair_clearance e
    (fun eq => one_ne_zero (congrArg Fin.val eq : (1:ℕ) = 0)) box
  let d := 4*(k+1)+s
  let δ := a / paddingFactor k (2*d)
  have pos : 0 < paddingFactor k (2*d) := by unfold paddingFactor; positivity
  have dp : 0 < δ := div_pos ap pos
  have far : Tendsto (fun j : ℕ => (m j:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hm.tendsto_atTop)
  obtain ⟨W,width,lines⟩ := thin
  obtain ⟨C,cp,gain⟩ := panel_gain hg hs
  let A := 2*Real.sqrt 2*C^(k+1)/δ^d
  have price : 0 < A := by unfold A; positivity
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  filter_upwards [(far.const_mul_atTop dp).eventually_ge_atTop 1,
    hm.tendsto_atTop.eventually env,hm.tendsto_atTop.eventually gain,
    width_limit (k := k) (s := s) hm width δ A dp price,lines] with j wide ready cap size line z live
  obtain ⟨σ,dist⟩ := separation (m j) z live
  let D := (m j:ℝ)+2
  let l := ⌈δ*D⌉₊
  let H := l*d
  let M := 4*H
  have gap : (k+1)*(4*(2*M+2)) < tickDistance
      (permuteSite σ (z (e 1)) - permuteSite σ (z (e 0))) := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    rw [show 2*M = 4*(l*(2*d)) by unfold M H; ring]
    refine (pad_width wide k (2*d)).trans_lt (lt_of_lt_of_le ?_ dist)
    rw [← mul_assoc,show paddingFactor k (2*d) * δ = a from mul_div_cancel₀ _ pos.ne']
    exact mul_lt_mul_of_pos_left (lt_mul_of_one_lt_left (by positivity) one_lt_two) ap
  obtain ⟨n,q,eq,X,Y,S,non,proper,room,read⟩ := divide_mixed hs ready.2.2.1 can z σ gap
  have hp : 0 < H := Nat.mul_pos (Nat.ceil_pos.mpr (zero_lt_one.trans_le wide))
    (by unfold d; omega)
  have reach : d*W j ≤ H := (Nat.mul_comm d _).trans_le (Nat.mul_le_mul_right d size.1)
  have inside : H < half (m j) p := by
    have len : (ravelLattice g slope (m j) p).val = 2 * ((p+1)*(m j+2)) := ravel_lattice_even slope (m j) p
    have up := gap.trans_le (min_le_left _ _)
    have lim := siteTime_lt (permuteSite σ (z (e 1)) - permuteSite σ (z (e 0)))
    have enough := (Nat.le_mul_of_pos_left (4*(2*M+2)) (show 0 < k+1 from Nat.succ_pos k)).trans_lt (up.trans lim)
    unfold half
    unfold M at *
    omega
  have atStart := read M (by omega)
  rw [path_start] at atStart
  rw [atStart]
  refine recover_complex _ _ (line z live σ S non proper) ?_ ?_ size.2 ?_
  · intro u le miss
    have lu : u ≤ H := le.trans reach
    have placed := read (M+u) (by unfold M; omega)
    rw [line_shift] at placed
    rw [← placed]
    exact le_of_not_gt fun h => miss (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (le.trans_lt (reach.trans_lt inside)),h⟩)
  · exact mul_nonneg price.le (pow_nonneg (by unfold WilsonFamily.mesh; positivity) _)
  intro u le
  have lu : u ≤ H := le.trans reach
  have rm : Room g slope (m j) p X.site (2*(2*M-1)+2) := by
    rw [show 2*(2*M-1)+2=4*M by unfold M; omega]
    exact room
  have step := cap p n q X Y (2*M-1) rm δ dp s
  simp only [eq] at step
  apply step (M+u)
  · change H < M+u
    unfold M
    omega
  change M+u+H ≤ 2*M-1
  unfold M
  omega

theorem mixed_tight (hg : g.IsSimple) (hs : 0 < slope)
    (hm : StrictMono m) (ho : StrictMono o)
    (kp : 0 < k) {v : Letters (k+1)} (can : Canonical v) (t : WilsonFamily.SeparatedTest (k+1))
    (thin : ∀ p, (family g slope).suitable p t → SparseLines g slope m v t K s p) :
    Tight g slope m o v t := by
  let C := 2*(1+2^(4*(k+1)+s)*(K:ℝ))
  have zero (p : ℕ) (box : (family g slope).suitable p t) (J : ℕ) (hi : C ≤ J) :
      ∀ᶠ j in atTop, tailMass g slope v t J (m j) p = 0 := by
    filter_upwards [mixed_cap hg hs hm kp can box (thin p box)] with j cap
    refine Finset.sum_eq_zero fun z _ => ?_
    split
    · next hot =>
      have vanish : t (locate (family g slope) (m j) p z) = 0 :=
        Classical.byContradiction fun nz => hot.not_ge ((cap z nz).trans hi)
      rw [contribution,Recut.testWeights]
      change ‖_ * t (locate (family g slope) (m j) p z) * _‖ = 0
      rw [vanish,mul_zero,zero_mul,norm_zero]
    rfl
  have high := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop C
  constructor
  · exact fun p box ε ep => high.mono fun J hi =>
      (zero p box J hi).mono fun _ h => h.trans_le ep.le
  intro ε ep
  filter_upwards [high] with J hi
  filter_upwards [box_eventually (Bands.probe t) ho] with l box
  exact (zero _ ((box_iff g slope t _).mpr box) J hi).mono fun _ h => h.trans_le ep.le

theorem mixed_bands (hg : g.IsSimple) (hs : 0 < slope)
    (hm : StrictMono m) (ho : StrictMono o)
    (kp : 0 < k) {v : Letters (k+1)} (can : Canonical v) (t : WilsonFamily.SeparatedTest (k+1))
    (thin : ∀ p, (family g slope).suitable p t → SparseLines g slope m v t K s p) :
    WordBudget.ScalarTails g slope m o v t ∧
    WordBudget.GroupedBands g slope m o v t :=
  tight_bands (mixed_tight hg hs hm ho kp can t thin)


theorem active_mixed_line (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (ho : StrictMono o) {v : Letters (k+1)} {t : WilsonFamily.SeparatedTest (k+1)}
    (h : Active g slope m o v t) (K s : ℕ) :
    ∃ p, (family g slope).suitable p t ∧ ¬ SparseLines g slope m v t K s p := by
  have miss := (lose_iff hm (Nat.succ_pos k)).mpr h.2.2.2.2.1
  have kp : 0 < k := by have := h.1; omega
  by_contra! all
  exact miss (mixed_tight hg hs hm ho kp h.2.1 t all)

end
end NativePisotInterface.Singular.Past.Wilson.Orbit

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.divide_mixed
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.recover_complex
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.mixed_cap
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.mixed_tight
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.mixed_bands
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.active_mixed_line
