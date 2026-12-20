import Foundations.Substitutions.WilsonTick.RavelCloverNativeRetention

/-! # Off-axis bounds from the reflected clover vector itself -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Set Topology YangMills
open CloverSplit
noncomputable section
variable {g : GaugeGroup} {l : ℕ+} {h : ℕ} {β : ℝ}

def placed (μ : Measure (Configuration g l)) (x : Site l) (X : PosLink (l := l) h → g.image) :=
  cloverEnergy x (recon X 1 1) - sliceMean μ

theorem placed_cont (μ : Measure (Configuration g l)) (x : Site l) :
    Continuous (placed (h := h) μ x) :=
  ((clover_cont _).comp (recon_continuous.comp
    ((continuous_id.prodMk continuous_const).prodMk continuous_const))).sub continuous_const

theorem placed_pair (hl : l.val = 2*h) (μ : Measure (Configuration g l))
    (x y : Site l) (hx : 1 ≤ siteTime x) (hx' : siteTime x+2 ≤ h)
    (hy : 1 ≤ siteTime y) (hy' : siteTime y+2 ≤ h) :
    reflForm μ (placed (h := h) μ x) (placed μ y) = cloverPair μ x (reflSite y) := by
  simp only [reflForm,placed,clover_pos hl hx hx',clover_mir hl hy hy',cloverPair]

theorem placed_diagonal (haar : Measure g.image) [IsProbabilityMeasure haar] (x : Site l) :
    cloverPair (wilsonLaw g l β haar) x (reflSite x) =
      cloverF (wilsonLaw g l β haar) (2*siteTime x+1) := by
  have e : tsite l (2*siteTime x+1) + reflSite x = x := by
    funext i
    by_cases hi : i = timeAxis
    · subst i
      simp only [tsite,Pi.add_apply,Pi.single_eq_same,reflSite,Function.update_self,siteTime]
      push_cast
      simp only [ZMod.natCast_zmod_val]
      ring
    · simp [tsite,reflSite,hi]
  rw [clover_comm]
  simpa only [zero_add,e,cloverF] using
    clover_pair_shift (β := β) haar 0 (tsite l (2*siteTime x+1)) (reflSite x)

section
variable (hl : l.val = 2*h) (hh : 2 ≤ h)
  (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
include hl hh in
theorem placed_sq (hβ : 0 ≤ β) (d : Site l) {t s : ℕ}
    (ht : 1 ≤ t) (ht' : t + 2 ≤ h) (hs : 1 ≤ s) (hs' : s + 2 ≤ h)
    (hd : d timeAxis = ((t + s + 1 : ℕ) : ZMod l.val)) :
    let μ := wilsonLaw g l β haar
    cloverPair μ d 0 ^ 2 ≤ cloverF μ (2*t+1) * cloverF μ (2*s+1) := by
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
  have hx := placed_cont (h := h) μ x
  have hy := placed_cont (h := h) μ y
  have cs := reflForm_cs hl hh hβ haar hx hy
  rw [wilson_reflForm_symm (β := β) hl hh haar hy hx,
    placed_pair hl μ x y (by omega) (by omega) (by omega) (by omega),
    placed_pair hl μ x x (by omega) (by omega) (by omega) (by omega),
    placed_pair hl μ y y (by omega) (by omega) (by omega) (by omega),
    placed_diagonal haar,placed_diagonal haar,hxt,hyt] at cs
  have e : cloverPair μ x (reflSite y) = cloverPair μ d 0 := by
    simpa only [zero_add] using clover_pair_shift (β := β) haar d 0 (reflSite y)
  change cloverPair μ d 0 ^ 2 ≤ cloverF μ (2*t+1) * cloverF μ (2*s+1)
  change (cloverPair μ x (reflSite y) + cloverPair μ x (reflSite y)) ^ 2 ≤
    4 * cloverF μ (2*s+1) * cloverF μ (2*t+1) at cs
  rw [e] at cs
  nlinarith


end
section Family

variable {slope : ℝ} (hslope : 0 ≤ slope) (N p : ℕ)
local notation "L" => ravelLattice g slope N p

include hslope in
theorem placed_half {k : ℕ} (hk : 1 ≤ k) (d : Site L)
    (lo : 2*k + 1 ≤ siteTime d) (hi : siteTime d ≤ (p+1)*(N+2)) :
    let W := ravelWilsonFamily g slope
    |scale g slope N p ^ 2 * cloverPair (wilsonLaw g L (W.beta N p) W.haar) d 0| ≤ scale g slope N p ^ 2 * raw g slope N p (2*k+1) := by
  let H := (p+1)*(N+2)
  let t := (siteTime d - 1) / 2
  let s := siteTime d / 2
  intro W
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
  let f := raw g slope N p
  have cs : cloverPair μ d 0 ^ 2 ≤ f (2*t+1) * f (2*s+1) :=
    placed_sq hl' (ravel_h_ge N p) C.haar (ravel_beta_nonneg hslope N p)
      d (by omega) htH (by omega) hsH hd
  have a : f (2*t+1) ≤ f (2*k+1) := corr_antitone true C.haar hl' (ravel_h_ge N p) (ravel_beta_nonneg (g := g) hslope N p) hk ht ht'
  have bs : f (2*s+1) ≤ f (2*k+1) := by
    by_cases hb : 2*s+1 ≤ H
    · exact corr_antitone true C.haar hl' (ravel_h_ge N p) (ravel_beta_nonneg (g := g) hslope N p) hk hs hb
    · have ee : (L).val - (2*t+1) = 2*s+1 := by unfold s t H at *; omega
      have eq : f (2*s+1) = f (2*t+1) := by
        have he := corr_symm true (n := 2*t+1) (β := C.beta N p) (l := L) C.haar (by omega)
        rw [ee] at he
        exact he
      exact eq.trans_le a
  have hc : 0 ≤ f (2*k+1) := corr_nonneg true C.haar hl' (ravel_h_ge N p) (ravel_beta_nonneg (g := g) hslope N p) hk (by unfold H at *; omega)
  have hb : 0 ≤ f (2*s+1) := corr_nonneg true C.haar hl' (ravel_h_ge N p) (ravel_beta_nonneg (g := g) hslope N p) (j := s) (by omega) hsH
  have he := cs.trans (mul_le_mul a bs hb hc)
  change |scale g slope N p ^ 2 * cloverPair μ d 0| ≤ scale g slope N p ^ 2 * f (2*k+1)
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (sq_le_sq₀ (abs_nonneg _) hc).mp (by rw [sq_abs, pow_two (f _)]; exact he)


end Family
end
end Foundations.Substitutions.WilsonTick.CloverNative
