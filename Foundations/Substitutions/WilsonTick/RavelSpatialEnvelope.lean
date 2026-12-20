import Foundations.Substitutions.WilsonTick.RavelSpatialModulus

/-! # Full spatial translations with the original common Wilson normalization -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} (Z : ℕ → ℝ) (N p : ℕ)
local notation "L" => ravelLattice g slope N p

abbrev spatialSite (l : ℕ+) := {d : Site l // d timeAxis = 0}

def spatialEntry (g : GaugeGroup) (slope : ℝ) (Z : ℕ → ℝ) (N p : ℕ)
    (d : spatialSite (ravelLattice g slope N p)) (k : ℕ) :=
  traceDisplacement g slope Z N p (d.val + tsite _ (2*k+1))

theorem spatialEntry_bound (hs : 0 ≤ slope) (d : spatialSite L)
    {k : ℕ} (hk : 1 ≤ k) (fit : 2*k+1 ≤ (p+1)*(N+2)) :
    |spatialEntry g slope Z N p d k| ≤ Z N^2 * ravelTwoPoint g slope N p (2*k+1) := by
  have hl : (L).val = 2*((p+1)*(N+2)) := ravel_lattice_even slope N p
  have e : siteTime (d.val + tsite L (2*k+1)) = 2*k+1 := by
    unfold siteTime
    rw [Pi.add_apply,d.property,zero_add]
    exact siteTime_tsite (by omega)
  apply (trace_strip_max (g := g) hs Z N p hk fit).2
  exact ⟨_,⟨e.ge,by omega⟩,rfl⟩

theorem spatialEntry_drop (hs : 0 ≤ slope) (d : spatialSite L)
    {k m : ℕ} (hk : 1 ≤ k) (le : k ≤ m) (fit : 2*m+1 ≤ (p+1)*(N+2)) :
    |spatialEntry g slope Z N p d k - spatialEntry g slope Z N p d m| ≤
      Z N^2 * ravelTwoPoint g slope N p (2*k+1) - Z N^2 * ravelTwoPoint g slope N p (2*m+1) := by
  let C := ravelWilsonFamily g slope
  have : IsProbabilityMeasure C.haar := C.probability
  have : C.haar.IsHaarMeasure := C.invariantHaar
  unfold spatialEntry traceDisplacement
  dsimp only
  rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),← mul_sub]
  exact mul_le_mul_of_nonneg_left (spatial_modulus C.haar (ravel_lattice_even slope N p)
    (ravel_h_ge N p) (ravel_beta_nonneg hs N p) d.val d.property hk le fit) (sq_nonneg _)

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.spatialEntry_drop
