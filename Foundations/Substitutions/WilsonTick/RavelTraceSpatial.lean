import Foundations.Substitutions.WilsonTick.RavelReflectionTiling
import Foundations.Substitutions.WilsonTick.RavelTraceSmear

/-! # Spatial translates of the renormalized trace at positive time -/

namespace Foundations.Substitutions.WilsonTick
open YangMills MeasureTheory Filter
noncomputable section

variable {g : GaugeGroup} {l : ℕ+} {h : ℕ}

def placedRead (μ : Measure (Configuration g l)) (x : Site l)
    (X : PosLink (l := l) h → g.image) : ℝ :=
  symE x (recon X 1 1) - sliceMean μ

theorem placedRead_continuous (μ : Measure (Configuration g l)) (x : Site l) :
    Continuous (placedRead (h := h) μ x) :=
  ((symE_continuous _).comp (recon_continuous.comp
    ((continuous_id.prodMk continuous_const).prodMk continuous_const))).sub continuous_const

variable (hl : (l : ℕ) = 2 * h) (hh : 2 ≤ h) {β : ℝ}
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

omit [IsProbabilityMeasure haar] [haar.IsHaarMeasure] in
include hl hh in
theorem reflect_placed {x y : Site l}
    (hx : 1 ≤ siteTime x) (hx' : siteTime x + 2 ≤ h)
    (hy : 1 ≤ siteTime y) (hy' : siteTime y + 2 ≤ h) :
    let μ := wilsonLaw g l β haar
    reflForm μ (placedRead (h := h) μ x) (placedRead μ y) = sliceTwo μ x (reflSite y) := by
  dsimp only [reflForm, placedRead, sliceTwo]
  simp_rw [symE_posPart hl (by omega) hx hx', symE_mirPart hl (by omega) hy hy']

omit [haar.IsHaarMeasure] in
theorem diagonal_placed (x : Site l) :
    sliceTwo (wilsonLaw g l β haar) x (reflSite x) =
      sliceF (wilsonLaw g l β haar) (2 * siteTime x + 1) := by
  let u := x timeAxis
  let z := x - Pi.single timeAxis u
  have e : Pi.single timeAxis (-1 - u) + z = reflSite x := by
    funext i
    by_cases hi : i = timeAxis
    · subst i
      simp [z, u, reflSite]
    · simp [z,hi,reflSite]
  have e' : Pi.single timeAxis u + z = x := by unfold z; abel
  have shift := sliceTwo_shift (β := β) haar (Pi.single timeAxis u) (Pi.single timeAxis (-1-u)) z
  rw [e,e',sliceTwo_time] at shift
  rw [shift,sliceF,show -1 - u - u = -(((2 * siteTime x + 1 : ℕ) : ZMod l.val)) by
    unfold siteTime u
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring, sliceCorr_neg]

include hl hh in
/-- Exact spatial Cauchy–Schwarz inequality. Splitting the time coordinate
as t+s+1 covers odd and even separations on the same periodic lattice. -/
theorem sliceTwo_spatial_sq_le (hβ : 0 ≤ β) (d : Site l) {t s : ℕ}
    (ht : 1 ≤ t) (ht' : t + 2 ≤ h) (hs : 1 ≤ s) (hs' : s + 2 ≤ h)
    (hd : d timeAxis = ((t + s + 1 : ℕ) : ZMod l.val)) :
    let μ := wilsonLaw g l β haar
    sliceTwo μ 0 d ^ 2 ≤ sliceF μ (2*t+1) * sliceF μ (2*s+1) := by
  let μ := wilsonLaw g l β haar
  let y := tsite l s
  let x := d + reflSite y
  have hyt : siteTime y = s := siteTime_tsite (by omega)
  have hxt : siteTime x = t := by
    have e : x timeAxis = (t : ZMod l.val) := by
      unfold x y
      rw [Pi.add_apply, hd, reflSite_tsite, Pi.single_eq_same]
      push_cast
      ring
    rw [siteTime,e,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have hx := placedRead_continuous (h := h) μ x
  have hy := placedRead_continuous (h := h) μ y
  have cs := reflForm_cs hl hh hβ haar hx hy
  rw [wilson_reflForm_symm (β := β) hl hh haar hy hx,
    reflect_placed (β := β) hl hh haar (x := x) (y := y) (by omega) (by omega) (by omega) (by omega),
    reflect_placed (β := β) hl hh haar (x := x) (y := x) (by omega) (by omega) (by omega) (by omega),
    reflect_placed (β := β) hl hh haar (x := y) (y := y) (by omega) (by omega) (by omega) (by omega),
    diagonal_placed, diagonal_placed,hxt,hyt] at cs
  have e : sliceTwo μ x (reflSite y) = sliceTwo μ 0 d := by
    rw [sliceTwo_comm]
    simpa only [zero_add] using sliceTwo_shift (β := β) haar 0 d (reflSite y)
  change sliceTwo μ 0 d ^ 2 ≤ sliceF μ (2*t+1) * sliceF μ (2*s+1)
  change (sliceTwo μ x (reflSite y) + sliceTwo μ x (reflSite y)) ^ 2 ≤
    4 * sliceF μ (2*s+1) * sliceF μ (2*t+1) at cs
  rw [e] at cs
  nlinarith


section Family

variable {slope : ℝ} (hslope : 0 ≤ slope) (Z : ℕ → ℝ) (N p : ℕ)
local notation "L" => ravelLattice g slope N p

include hslope in
private theorem trace_half_strip_le {k : ℕ} (hk : 1 ≤ k) (d : Site L)
    (lo : 2*k + 1 ≤ siteTime d) (hi : siteTime d ≤ (p+1)*(N+2)) :
    |traceDisplacement g slope Z N p d| ≤ Z N ^ 2 * ravelTwoPoint g slope N p (2*k+1) := by
  let H := (p+1)*(N+2)
  let t := (siteTime d - 1) / 2
  let s := siteTime d / 2
  have hl' : (L).val = 2*H := ravel_lattice_even slope N p
  have ht : k ≤ t := by unfold t; omega
  have hs : k ≤ s := by unfold s; omega
  have ht' : 2*t+1 ≤ H := by unfold t H; omega
  have hs' : 2*s+1 ≤ H+1 := by unfold s H; omega
  have htH : t+2 ≤ H := by omega
  have hsH : s+2 ≤ H := by omega
  have hd : d timeAxis = ((t+s+1 : ℕ) : ZMod (L).val) := by
    rw [show t+s+1 = siteTime d by unfold t s; omega, siteTime, ZMod.natCast_zmod_val]
  let C := ravelWilsonFamily g slope
  have : IsProbabilityMeasure C.haar := C.probability
  have : C.haar.IsHaarMeasure := C.invariantHaar
  let μ := wilsonLaw g L (C.beta N p) C.haar
  let f := ravelTwoPoint g slope N p
  have cs : sliceTwo μ 0 d ^ 2 ≤ f (2*t+1) * f (2*s+1) :=
    sliceTwo_spatial_sq_le hl' (ravel_h_ge N p) C.haar (ravel_beta_nonneg hslope N p)
      d (by omega) htH (by omega) hsH hd
  have a : f (2*t+1) ≤ f (2*k+1) := ravel_trace_antitone hslope N p k t hk ht ht'
  have b : f (2*s+1) ≤ f (2*k+1) := by
    by_cases hb : 2*s+1 ≤ H
    · exact ravel_trace_antitone hslope N p k s hk hs hb
    · have ee : (L).val - (2*t+1) = 2*s+1 := by unfold s t H at *; omega
      have eq : f (2*s+1) = f (2*t+1) := by
        have he := sliceF_symm (n := 2*t+1) (β := C.beta N p) (l := L) C.haar (by omega)
        rw [ee] at he
        exact he
      exact eq.trans_le a
  have hc : 0 ≤ f (2*k+1) := ravel_trace_positive hslope N p k hk (by unfold H at *; omega)
  have hb : 0 ≤ f (2*s+1) := ravel_trace_positive hslope N p s (by omega) hsH
  have he := cs.trans (mul_le_mul a b hb hc)
  change |Z N ^ 2 * sliceTwo μ 0 d| ≤ Z N ^ 2 * f (2*k+1)
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (sq_le_sq₀ (abs_nonneg _) hc).mp (by rw [sq_abs, pow_two (f _)]; exact he)

include hslope in
/-- The exact extremum of the absolute connected two-point function on
the periodic strip is attained at its first axial displacement. -/
theorem trace_strip_max {k : ℕ} (hk : 1 ≤ k) (hkh : 2*k+1 ≤ (p+1)*(N+2)) :
    IsGreatest
      ((fun d : Site L => |traceDisplacement g slope Z N p d|) ''
        {d | 2*k+1 ≤ siteTime d ∧ 2*k+1 ≤ (L).val - siteTime d})
      (Z N ^ 2 * ravelTwoPoint g slope N p (2*k+1)) := by
  have hl' : (L).val = 2 * ((p+1)*(N+2)) := ravel_lattice_even slope N p
  constructor
  · refine ⟨tsite L (2*k+1), ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, siteTime_tsite (show 2*k+1 < (L).val by omega)]
      omega
    · exact abs_of_nonneg (mul_nonneg (sq_nonneg _) (ravel_trace_positive (g := g)
        hslope N p k hk (by omega)))
  · rintro _ ⟨d,⟨ha,hb⟩,rfl⟩
    by_cases h : siteTime d ≤ (p+1)*(N+2)
    · exact trace_half_strip_le hslope Z N p hk d ha h
    have ht : siteTime (-d) = (L).val - siteTime d := by
      simp only [siteTime,Pi.neg_apply]
      have : NeZero (d timeAxis) := ⟨by
        intro hz
        have z : siteTime d = 0 := by rw [siteTime,hz,ZMod.val_zero]
        omega⟩
      rw [ZMod.val_neg_of_ne_zero]
    have he : traceDisplacement g slope Z N p d = traceDisplacement g slope Z N p (-d) := by
      have : IsProbabilityMeasure (ravelWilsonFamily g slope).haar :=
        (ravelWilsonFamily g slope).probability
      unfold traceDisplacement
      dsimp only
      congr 1
      rw [sliceTwo_comm]
      simpa using (sliceTwo_shift (β := (ravelWilsonFamily g slope).beta N p)
        (ravelWilsonFamily g slope).haar d 0 (-d)).symm
    dsimp only
    rw [he]
    exact trace_half_strip_le hslope Z N p hk (-d) (by omega) (by omega)

end Family

end
end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.sliceTwo_spatial_sq_le

#print axioms Foundations.Substitutions.WilsonTick.trace_strip_max
