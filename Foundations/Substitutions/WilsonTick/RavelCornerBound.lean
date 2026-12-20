import Foundations.Substitutions.WilsonTick.RavelCornerReflection

/-! # The axial trace controls every mixed pair of spatial reflections -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {l : ℕ+} {h : ℕ} {β : ℝ}

section
variable (hl : l.val = 2*h) (hh : 2 ≤ h)
  (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
include hl hh in
theorem signedPair_sq (hβ : 0 ≤ β) (b c : AxisBits) (d : Site l) {t s : ℕ}
    (ht : 1 ≤ t) (ht' : t + 2 ≤ h) (hs : 1 ≤ s) (hs' : s + 2 ≤ h)
    (hd : d timeAxis = ((t + s + 1 : ℕ) : ZMod l.val)) :
    let μ := wilsonLaw g l β haar
    signedPair μ b c d 0 ^ 2 ≤ sliceF μ (2*t+1) * sliceF μ (2*s+1) := by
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
  have hx := signedRead_cont (h := h) μ b x
  have hy := signedRead_cont (h := h) μ c y
  have cs := reflForm_cs hl hh hβ haar hx hy
  rw [wilson_reflForm_symm (β := β) hl hh haar hy hx,
    signed_pair_refl hl μ b c x y (by omega) (by omega) (by omega) (by omega),
    signed_pair_refl hl μ b b x x (by omega) (by omega) (by omega) (by omega),
    signed_pair_refl hl μ c c y y (by omega) (by omega) (by omega) (by omega),
    signed_diagonal haar hl hh,signed_diagonal haar hl hh,hxt,hyt] at cs
  have e : signedPair μ b c x (reflSite y) = signedPair μ b c d 0 := by
    simpa only [zero_add] using signed_pair_shift (β := β) haar b c d 0 (reflSite y)
  change signedPair μ b c d 0 ^ 2 ≤ sliceF μ (2*t+1) * sliceF μ (2*s+1)
  change (signedPair μ b c x (reflSite y) + signedPair μ b c x (reflSite y)) ^ 2 ≤
    4 * sliceF μ (2*s+1) * sliceF μ (2*t+1) at cs
  rw [e] at cs
  nlinarith


end
section Family

variable {slope : ℝ} (hslope : 0 ≤ slope) (Z : ℕ → ℝ) (N p : ℕ)
local notation "L" => ravelLattice g slope N p

include hslope in
theorem signed_half_strip_le (b c : AxisBits) {k : ℕ} (hk : 1 ≤ k) (d : Site L)
    (lo : 2*k + 1 ≤ siteTime d) (hi : siteTime d ≤ (p+1)*(N+2)) :
    let W := ravelWilsonFamily g slope
    |Z N ^ 2 * signedPair (wilsonLaw g L (W.beta N p) W.haar) b c d 0| ≤ Z N ^ 2 * ravelTwoPoint g slope N p (2*k+1) := by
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
  let f := ravelTwoPoint g slope N p
  have cs : signedPair μ b c d 0 ^ 2 ≤ f (2*t+1) * f (2*s+1) :=
    signedPair_sq hl' (ravel_h_ge N p) C.haar (ravel_beta_nonneg hslope N p) b c
      d (by omega) htH (by omega) hsH hd
  have a : f (2*t+1) ≤ f (2*k+1) := ravel_trace_antitone hslope N p k t hk ht ht'
  have bs : f (2*s+1) ≤ f (2*k+1) := by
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
  have he := cs.trans (mul_le_mul a bs hb hc)
  change |Z N ^ 2 * signedPair μ b c d 0| ≤ Z N ^ 2 * f (2*k+1)
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (sq_le_sq₀ (abs_nonneg _) hc).mp (by rw [sq_abs, pow_two (f _)]; exact he)


end Family
end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.signed_half_strip_le
