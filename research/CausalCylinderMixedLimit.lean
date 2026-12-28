import research.CausalCylinderThermal

namespace NativePisotInterface.Singular.Past.Wilson
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative Bands Bands.Wordwise
open Recut (half cost)
open scoped ComplexConjugate
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {N p k : ℕ}
local notation "L" => ravelLattice g slope N p

theorem mixed_time_zero (hg : g.IsSimple) (hs : 0 < slope) {r ε : ℝ}
    (rp : 0 < r) (fit : r ≤ traceRadius) (ep : 0 < ε) :
    ∀ᶠ N in atTop, ∀ p (v : Directions) (b : Letter), Scaled b →
      ∀ u w : Site (ravelLattice g slope N p), Gap N r u w →
        ‖duo g slope N p (plaq v) b u w‖ ≤ ε := by
  obtain ⟨B,bp,cap⟩ := plane_cap hg hs
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  have far : Tendsto (fun N : ℕ => (N:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have cp := div_pos bp (pow_pos (half_pos rp) 8)
  filter_upwards [cap,env,(far.atTop_mul_const rp).eventually_ge_atTop 2,
    thermal_pair hs g 1 (div_pos (pow_pos ep 2) cp)] with N plane ready many pair p v b sb u w gap
  have wide : 4 ≤ tickDistance (u-w) := by
    have le : (4:ℝ) ≤ (tickDistance (u-w):ℝ) := by
      refine le_trans ?_ gap
      rw [mul_assoc]
      exact (by norm_num : (4:ℝ) ≤ 2*2).trans (mul_le_mul_of_nonneg_left many zero_le_two)
    exact_mod_cast le
  obtain ⟨z,x,y,hx,hy,ix,iy,_,dy⟩ := cut_sites (ravel_lattice_even (g := g) slope N p) u w wide
  have dist : r/2 ≤ (tickDistance (y-reflSite y):ℝ)/(2*((N:ℝ)+2)) := by
    have h : (tickDistance (u-w):ℝ) ≤ (tickDistance (y-reflSite y):ℝ)+1 := by exact_mod_cast dy
    have sum := (show 2*((N:ℝ)+2)*r ≤ _ from gap).trans h
    rw [mul_assoc,two_mul] at sum
    rw [le_div_iff₀ (by positivity),show r/2 * (2*((N:ℝ)+2)) = ((N:ℝ)+2)*r by ring]
    exact le_of_add_le_add_right ((add_le_add le_rfl
      ((by norm_num : (1:ℝ) ≤ 2).trans many)).trans sum)
  have single : SingleScale ![plaq v,b] 1 := by
    refine ⟨sb,fun j ne => ⟨v,?_⟩⟩
    fin_cases j
    · rfl
    · exact (ne rfl).elim
  have rest : ∀ l : Fin 2, l ≠ 1 → Interior (half N p) (![x,reflSite y] l) := by
    intro l ne
    fin_cases l
    · exact ix
    · exact (ne rfl).elim
  obtain ⟨a,sites,inside,eq⟩ := centered_split hs ready.2.2.1 1 ![plaq v,b] single
    ![x,reflSite y] y iy rfl rest
  rw [← shift_duo hs _ _ _ _ z,hx,hy,duo,eq]
  apply le_of_sq_le_sq _ ep.le
  have pay := plane p y iy b sb _ (half_pos rp) ((half_lt_self rp).le.trans fit) dist
  exact (pair p (fun _ => false) a sites inside _ (real_cont _ _ _ _ b y)).trans
    ((mul_le_mul_of_nonneg_left pay (div_pos (pow_pos ep 2) cp).le).trans_eq
      (div_mul_cancel₀ _ cp.ne'))

theorem mixed_axis_zero (hg : g.IsSimple) (hs : 0 < slope) {r ε : ℝ}
    (rp : 0 < r) (fit : r ≤ traceRadius) (ep : 0 < ε) :
    ∀ᶠ N in atTop, ∀ p (v : Directions) (x y : Site (ravelLattice g slope N p)) (i : Axis),
      r ≤ (axisTicks (x-y) i : ℝ)/(2*((N:ℝ)+2)) →
        ‖duo g slope N p (plaq v) none x y‖ ≤ ε := by
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  filter_upwards [mixed_time_zero hg hs rp fit ep,env] with N bound e p v x y i lo
  let σ := Equiv.swap timeAxis i
  obtain ⟨u,eq⟩ := reorient e.2.2.1 σ v x y
  rw [eq]
  refine bound p u none (Or.inl rfl) _ _ ?_
  have rot : (permuteSite σ x - permuteSite σ y) timeAxis = (x-y) i := by
    change x (σ.symm timeAxis) - y (σ.symm timeAxis) = x i - y i
    simp [σ]
  simp only [Gap,tickDistance,siteTime,rot]
  exact (le_div_iff₀' (by positivity : 0 < 2*((N:ℝ)+2))).mp lo


variable {m o : ℕ → ℕ} {d : ℕ}

/-- The finite volume is fixed before the mesh limit. Only nonzero
test sites have to be controlled. -/
theorem zero_read (hm : StrictMono m) (ho : StrictMono o)
    (v : Letters d) (t : WilsonFamily.SeparatedTest d)
    (small : ∀ p, (family g slope).suitable p t → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N in atTop, ∀ x : Sites g slope N p d,
        t (locate (family g slope) N p x) ≠ 0 → ‖entry g slope v N p x‖ ≤ ε) :
    ReadLimit g slope m o (basis ∘ v) 0 t := by
  refine ⟨by simp, (box_eventually (Bands.probe t) ho).mono
    (fun p h => (box_iff g slope t _).mpr h), fun _ => 0,?_,by simp⟩
  intro p fit
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨B,bn,bt⟩ := Recut.test_bounded t
  let Z := (2*((p:ℝ)+1))^(4*d) * (B+1)
  have zp : 0 < Z := by unfold Z; positivity
  let δ := ε/2/Z
  have dp : 0 < δ := div_pos (half_pos ep) zp
  filter_upwards [hm.tendsto_atTop.eventually (small p fit δ dp)] with j paid
  let N := m j
  let W := ‖((family g slope).mesh N : ℂ)^(4*d)‖
  rw [dist_zero_right,full_sum]
  refine lt_of_le_of_lt ((norm_sum_le _ _).trans ?_) (half_lt_self ep)
  calc
    _ ≤ ∑ _ : Sites g slope N p d, W * (B+1) * δ := by
      refine Finset.sum_le_sum fun x _ => ?_
      let z := locate (family g slope) N p x
      change ‖(((family g slope).mesh N : ℂ)^(4*d) * t z) *
        entry g slope v N p x‖ ≤ _
      by_cases nz : t z = 0
      · rw [nz,mul_zero,zero_mul,norm_zero]
        exact mul_nonneg (mul_nonneg (norm_nonneg _) (by positivity)) dp.le
      rw [norm_mul,norm_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left ((bt z).trans (le_add_of_nonneg_right one_pos.le))
        (norm_nonneg _)) (paid x nz) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (by positivity))
    _ = ε/2 := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,← mul_assoc]
      unfold W
      rw [rectangle_cost]
      exact mul_div_cancel₀ _ zp.ne'

theorem arc_read_zero (hg : g.IsSimple) (hs : 0 < slope)
    (hm : StrictMono m) (ho : StrictMono o)
    {v : Letters (k+1)} {i : Fin (k+1)} {t : WilsonFamily.SeparatedTest (k+1)}
    (single : SingleScale v i)
    (placement : ∀ p, (family g slope).suitable p t →
      ∃ r : ℝ, 0 < r ∧ r ≤ traceRadius ∧ InArc i t p r) :
    ReadLimit g slope m o (basis ∘ v) 0 t := by
  refine zero_read hm ho v t fun p fit ε ep => ?_
  obtain ⟨r,rp,rs,arc⟩ := placement p fit
  filter_upwards [arc_vanish hg hs k rp rs ep] with N h x nz
  exact h p i v single x (arc _ (subset_tsupport _ nz))

theorem mixed_read_zero (hg : g.IsSimple) (hs : 0 < slope)
    (hm : StrictMono m) (ho : StrictMono o)
    (v : Directions) (t : WilsonFamily.SeparatedTest 2)
    (a : Letters 2) (order : a = ![plaq v,none] ∨ a = ![none,plaq v]) :
    ReadLimit g slope m o (basis ∘ a) 0 t := by
  refine zero_read hm ho a t fun p fit ε ep => ?_
  obtain ⟨r,rp,rs,low⟩ := axis_floor fit
  filter_upwards [mixed_axis_zero hg hs rp rs ep] with N h z nz
  obtain ⟨l,hl⟩ := support_axis (g := g) (slope := slope) (N := N) (p := p) z
    (low _ (subset_tsupport _ nz))
  have rewriteSites : ![z 0,z 1] = z := by funext j; fin_cases j <;> rfl
  rcases order with left|right
  · rw [left,← rewriteSites]
    rw [axis_swap] at hl
    exact h p v _ _ _ hl
  rw [right,← rewriteSites]
  change ‖duo g slope N p none (plaq v) (z 0) (z 1)‖ ≤ ε
  rw [duo_swap]
  exact h p v _ _ _ hl


theorem read_integral_unique {v : Fin d → Token} {t : WilsonFamily.SeparatedTest d}
    {G H : Points d → ℂ} (left : ReadLimit g slope m o v G t)
    (right : ReadLimit g slope m o v H t) :
    (∫ x, t x * G x) = ∫ x, t x * H x := by
  obtain ⟨_,fits,r,atMesh,outer⟩ := left
  obtain ⟨_,_,s,atMesh',outer'⟩ := right
  apply tendsto_nhds_unique_of_eventuallyEq outer outer'
  filter_upwards [fits] with l hl
  exact tendsto_nhds_unique (atMesh _ hl) (atMesh' _ hl)

open CloverNative.Assembly
variable {F : ℕ → ℝ → ℝ} {hm : StrictMono m} (S : Row g slope m o hm F)

theorem mixed_selected (hg : g.IsSimple) (hs : 0 < slope)
    (v : Directions) (t : WilsonFamily.SeparatedTest 2)
    (a : Letters 2) (order : a = ![plaq v,none] ∨ a = ![none,plaq v]) :
    (∫ x, t x * S.answers 2 a x) = 0 := by
  have safe : ∀ j, promote (a j) ≠ traceLetter := by
    intro j
    rcases order with h|h <;> rw [h] <;> fin_cases j <;> simp [promote,traceLetter,plaq]
  have law := (S.recover 2 a).2 t (tight_quiet (axis_tight hg hs hm S.order a t safe))
  simpa only [Pi.zero_apply,mul_zero,integral_zero] using
    read_integral_unique law (mixed_read_zero hg hs hm S.order v t a order)

theorem arc_selected (hg : g.IsSimple) (hs : 0 < slope)
    {v : Letters (k+1)} {i : Fin (k+1)} {t : WilsonFamily.SeparatedTest (k+1)}
    (single : SingleScale v i) (cover : ArcCover g slope o i t) :
    (∫ x, t x * S.answers (k+1) v x) = 0 := by
  have law := (S.recover _ v).2 t (tight_quiet (arc_tight hg hs hm single cover))
  simpa only [Pi.zero_apply,mul_zero,integral_zero] using
    read_integral_unique law (arc_read_zero hg hs hm S.order single cover.1)

end
end NativePisotInterface.Singular.Past.Wilson
#print axioms NativePisotInterface.Singular.Past.Wilson.mixed_time_zero
#print axioms NativePisotInterface.Singular.Past.Wilson.mixed_axis_zero
#print axioms NativePisotInterface.Singular.Past.Wilson.zero_read
#print axioms NativePisotInterface.Singular.Past.Wilson.arc_read_zero
#print axioms NativePisotInterface.Singular.Past.Wilson.mixed_read_zero
#print axioms NativePisotInterface.Singular.Past.Wilson.mixed_selected
#print axioms NativePisotInterface.Singular.Past.Wilson.arc_selected
