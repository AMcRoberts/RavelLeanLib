import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonDimension

/-! # Projected trace mass on disjoint native windows

The selector uses the actual unpaid suffix. Its intervals are disjoint
before any comparison of Gram matrices. A missed phase exposes an
expansion of the coefficient of projection on the finer trace leg.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
open MeasureTheory Filter Topology YangMills Set
open UV.Recut UV.Recut.SpectralBalance
open scoped InnerProductSpace Classical
noncomputable section

def projected (ρ : Measure ℝ) (j n : ℕ) :=
  logDrop ρ j n - logOverlapLoss ρ j n

theorem projected_gram {ρ : Measure ℝ} (cut : HasEnergyCutoffs ρ)
    (nz : ρ ≠ 0) {j n : ℕ} (fit : radius j ≤ traceRadius) (le : j ≤ n) :
    let x := uvState cut (radius_positive j)
    let y := uvState cut (radius_positive n)
    projected ρ j n = 2 * Real.log ((⟪x,y⟫_ℂ).re / ‖y‖^2) := by
  have p := radius_positive j
  have q := radius_positive n
  have w := zoomWeight_pos p (fit.trans_lt radius_lt)
  have z := zoomWeight_pos q ((radius_anti le).trans_lt (fit.trans_lt radius_lt))
  have a := read_pos cut nz p
  have b := read_pos cut nz q
  have c := read_pos cut nz (add_pos (half_pos p) (half_pos q))
  dsimp only
  rw [uvState_norm,uvState,uvState,inner_smul_left,inner_smul_right,traceState_gram]
  simp only [Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re]
  unfold projected logDrop tilt logOverlapLoss
  rw [Real.log_div (by positivity) (mul_pos z b).ne',
    Real.log_mul (Real.sqrt_pos.mpr w).ne' (by positivity),
    Real.log_mul (Real.sqrt_pos.mpr z).ne' c.ne',
    Real.log_sqrt w.le, Real.log_sqrt z.le,Real.log_mul w.ne' a.ne',Real.log_mul z.ne' b.ne']
  ring

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {X : ℕ → ℝ → ℝ} {S : Row g slope m o hm X} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {i a d : ℕ}

/-- The missed native edge is at a+d-2, since cut a+d-1 sees
the comparisons strictly before it. -/
theorem missed_window (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) (nz : S.spectrum ≠ 0)
    (win : window C.law i a d) (long : 8 ≤ d)
    (visible : radius (a+d-2) < size C.law (i+(a+d-2))) :
    let j := i+a+1
    let n := i+(a+d-2)
    3*((n:ℝ)-j)*((n:ℝ)-j-1)*tick n ≤ projected S.spectrum j n := by
  obtain ⟨cut,hn,_,_,law,_⟩ := S.pair.spectral
  let n := i+(a+d-2)
  have no := (free_iff.mp win.2.2).2
  rw [show a+d-1 = (a+d-2)+1 by omega,last_edge C hs fit,observed,if_pos visible] at no
  have upper : secant C.law n ≤ threshold (i+a+1) :=
    le_of_not_gt (fun h => no ⟨by omega,h⟩)
  have lower : mean S.spectrum (radius n) ≤ secant C.law n := by
    rw [secant,size_eq C,size_eq C,law _ (radius_positive _),law _ (radius_positive _),
      le_div_iff₀ (tick_pos _),mul_comm]
    exact tangent cut hn nz (radius_positive _) (radius_positive _)
  have small := (radius_anti (show i ≤ i+a+1 by omega)).trans fit
  dsimp only
  apply le_sub_iff_add_le.mpr
  apply loss_of_miss cut hn nz small (by omega)
  rw [phase_iff cut hn (radius_positive _)]
  exact not_lt_of_ge ((div_le_iff₀ (read_pos cut nz (radius_positive n))).mp
    (lower.trans upper))

theorem width_price (long : 8 ≤ d) (cap : d ≤ i+a+1) :
    let j := i+a+1
    let n := i+(a+d-2)
    3 * width i a d ^ 2 ≤ 16 * (3*((n:ℝ)-j)*((n:ℝ)-j-1)*tick n) := by
  let j := i+a+1
  let n := i+(a+d-2)
  have size : radius (i+a) ≤ 2 * radius (n+1) := by
    have cmp : ((n+1:ℕ):ℝ)+1 ≤ 2*(((i+a:ℕ):ℝ)+1) := by
      exact_mod_cast (show n+1+1 ≤ 2*(i+a+1) by unfold n; omega)
    unfold radius
    rw [← one_div,← div_eq_mul_inv]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using cmp)
  have h : (d:ℝ) + 2*(j:ℝ) + 2 ≤ 2*(n:ℝ) := by
    exact_mod_cast (show d+2*j+2 ≤ 2*n by unfold j n; omega)
  have x : (d:ℝ)/2 ≤ (n:ℝ)-j-1 := by linarith
  have y : (d:ℝ)/2 ≤ (n:ℝ)-j := by linarith
  have z := size.trans (mul_le_mul_of_nonneg_left (radius_anti (Nat.le_succ _)) (by norm_num))
  change 3 * width i a d ^ 2 ≤ 16 * (3*((n:ℝ)-j)*((n:ℝ)-j-1)*tick n)
  rw [tick_eq,width]
  have u := mul_le_mul y x (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have v := mul_le_mul z size (radius_positive _).le (by have := radius_positive n; positivity)
  have w := mul_le_mul u (show radius (i+a)*radius (i+a)/4 ≤ radius n*radius (n+1) by
    linarith only [v]) (by have := radius_positive (i+a); positivity) (by exact (by positivity : (0:ℝ) ≤ d/2*(d/2)).trans u)
  linarith only [w]

def projectionSum (ρ : Measure ℝ) (i : ℕ) (L : List (ℕ × ℕ)) :=
  (L.map fun w => projected ρ (i+w.1+1) (i+(w.1+w.2-2))).sum

theorem selected_price (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) (nz : S.spectrum ≠ 0)
    (L : List (ℕ × ℕ))
    (ok : ∀ w ∈ L, window C.law i w.1 w.2 ∧ 8 ≤ w.2 ∧
      radius (w.1+w.2-2) < size C.law (i+(w.1+w.2-2))) :
    3 * bill i L ≤ 16 * projectionSum S.spectrum i L := by
  induction L with
  | nil => simp [bill,projectionSum]
  | cons w L ih =>
    have rest := ih (fun z hz => ok z (List.mem_cons_of_mem _ hz))
    obtain ⟨win,long,vis⟩ := ok w List.mem_cons_self
    have step := (width_price long win.2.1).trans
      (mul_le_mul_of_nonneg_left (missed_window C hs fit nz win long vis) (by norm_num))
    change 3 * (width i w.1 w.2 ^ 2 + bill i L) ≤
      16 * (projected S.spectrum (i+w.1+1) (i+(w.1+w.2-2)) + projectionSum S.spectrum i L)
    rw [mul_add,mul_add]
    exact add_le_add step rest

/-- A single delay covers every initially invisible comparison. The
bound on the selected family is independent of the final horizon. -/
theorem selected_family (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) (nz : S.spectrum ≠ 0) :
    ∃ B : ℝ, ∀ K : ℕ, ∃ L : List (ℕ × ℕ), Ordered L ∧
      (∀ w ∈ L, w.1+w.2 ≤ K ∧ window C.law i w.1 w.2 ∧ 8 ≤ w.2) ∧
      3 * bill i L ≤ 16 * projectionSum S.spectrum i L ∧
      costAt C.law i K ≤ B + 6 * bill i L := by
  obtain ⟨cut,_,_,_,law,_⟩ := S.pair.spectral
  have p : 0 < S.timeRead (radius i) := by
    rw [law _ (radius_positive _)]
    exact read_pos cut nz (radius_positive _)
  obtain ⟨N,small⟩ := (radius_small.eventually (gt_mem_nhds p)).exists
  let M := (N:ℝ)+8
  have mp : 0 ≤ M := by unfold M; positivity
  refine ⟨Waiting.potential C.law i 0 + 24*M*Real.sqrt (radius i),fun K => ?_⟩
  obtain ⟨L,mem,ord,cost⟩ := disjoint_payment C fit mp K 0 (Nat.zero_le _)
  have len (w) (hw : w ∈ L) : N+8 < w.2 := by
    have one : 1 ≤ Real.sqrt ((↑(i+w.1:ℕ):ℝ)+1) :=
      Real.one_le_sqrt.mpr (by simp; positivity)
    have e := (le_mul_of_one_le_right mp one).trans_lt (mem w hw).2.2.2
    unfold M at e
    exact_mod_cast e
  refine ⟨L,ord,fun w h => ⟨(mem w h).2.1,(mem w h).2.2.1,by have := len w h; omega⟩,?_⟩
  have price := selected_price C hs fit nz L (fun w hw => by
    have e := len w hw
    refine ⟨(mem w hw).2.2.1,by omega,?_⟩
    rw [size_eq C]
    exact ((radius_anti (show N ≤ w.1+w.2-2 by omega)).trans_lt small).trans_le
      (limit_order S.pair.axial hs (radius_positive _)
        (radius_anti (Nat.le_add_right i _))).2)
  refine ⟨price,?_⟩
  have z : costAt C.law i 0 = 0 := by simp [costAt]
  rw [z,sub_zero,Nat.add_zero] at cost
  change costAt C.law i K ≤ Waiting.potential C.law i 0 +
    24*M*(Real.sqrt (radius i) - Real.sqrt (radius (i+K))) + 6 * bill i L at cost
  linarith only [cost,mul_nonneg (show 0 ≤ 24*M by positivity)
    (Real.sqrt_nonneg (radius (i+K)))]

theorem disjoint_projection (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) (nz : S.spectrum ≠ 0) :
    ∃ B : ℝ, ∀ K : ℕ, ∃ L : List (ℕ × ℕ), Ordered L ∧
      (∀ w ∈ L, w.1+w.2 ≤ K ∧ window C.law i w.1 w.2 ∧ 8 ≤ w.2) ∧
      costAt C.law i K ≤ B + 32 * projectionSum S.spectrum i L := by
  obtain ⟨B,fam⟩ := selected_family C hs fit nz
  refine ⟨B,fun K => ?_⟩
  obtain ⟨L,ord,ok,price,cost⟩ := fam K
  exact ⟨L,ord,ok,by linarith only [price,cost]⟩

theorem projection_transfer (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    (nz : S.spectrum ≠ 0) {D : ℝ}
    (cap : ∀ L : List (ℕ × ℕ), Ordered L →
      (∀ w ∈ L, window C.law i w.1 w.2 ∧ 8 ≤ w.2) → projectionSum S.spectrum i L ≤ D) :
    Summable (fun k => tick (i+k)*count C.law i k) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ c, S.Calibrated c) := by
  obtain ⟨B,fam⟩ := disjoint_projection C hs fit nz
  apply (Transport.adaptive_complete hg hs C fit).mp
  apply (Transport.adaptive_iff C fit).mp
  refine ⟨B+32*D,?_⟩
  rintro _ ⟨K,rfl⟩
  obtain ⟨L,ord,ok,price⟩ := fam K
  exact price.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (cap L ord fun w h => (ok w h).2) (by norm_num)))

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
