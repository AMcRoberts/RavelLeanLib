import Foundations.Substitutions.WilsonTick.RavelSpatialPacket

/-! # Monotonicity for every signed spatial packet -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {l : ℕ+} {h : ℕ} {β : ℝ}
  {ι : Type*} [Fintype ι]

namespace SlicePacket
variable (P : SlicePacket l ι) (haar : Measure g.image)
  [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
  (hl : l.val = 2*h) (hh : 2 ≤ h) (hb : 0 ≤ β)

include hl hh hb in
theorem corr_nonneg {j : ℕ} (hj : 1 ≤ j) (hj' : j+2 ≤ h) :
    0 ≤ P.corr (wilsonLaw g l β haar) (2*j+1) := by
  rw [two_mul,← P.obs_pair haar hl hh hj hj' hj hj']
  exact reflForm_self_nonneg hl hh hb haar (P.obs_cont _ _)

include hl hh hb in
theorem corr_convex {i j : ℕ} (hi : 1 ≤ i) (hi' : i+2 ≤ h) (hj : 1 ≤ j) (hj' : j+2 ≤ h) :
    let A := P.corr (wilsonLaw g l β haar)
    A (i+j+1)^2 ≤ A (2*i+1) * A (2*j+1) := by
  let μ := wilsonLaw g l β haar
  have a := P.obs_cont (h := h) μ i
  have b := P.obs_cont (h := h) μ j
  have e := reflForm_cs hl hh hb haar a b
  rw [wilson_reflForm_symm (β := β) hl hh haar b a,P.obs_pair haar hl hh hi hi' hj hj',
    P.obs_pair haar hl hh hj hj' hj hj',P.obs_pair haar hl hh hi hi' hi hi'] at e
  dsimp only
  rw [two_mul,two_mul]
  linarith

include hl hh hb in
theorem corr_antitone {k m : ℕ} (hk : 1 ≤ k) (le : k ≤ m) (fit : 2*m+1 ≤ h) :
    let A := P.corr (wilsonLaw g l β haar)
    A (2*m+1) ≤ A (2*k+1) := by
  let a := fun j => P.corr (wilsonLaw g l β haar) (2*j+1)
  have step := logconvex_symm_antitone a (h-2)
    (fun j hj hf => P.corr_nonneg haar hl hh hb hj (by omega))
    (fun j hj hf => by
      have e := P.corr_convex haar hl hh hb (i := j-1) (j := j+1)
        (by omega) (by omega) (by omega) (by omega)
      rw [show j-1+(j+1)+1=2*j+1 by omega] at e
      exact e)
    (fun j hj hf => by
      unfold a
      rw [← P.corr_symm (β := β) haar (n := 2*j+1) (by omega)]
      congr 1
      omega)
  have chain : ∀ n, k+n ≤ m → a (k+n) ≤ a k := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      exact (step (k+n) (by omega) (by omega)).trans (ih (by omega))
  simpa only [Nat.add_sub_of_le le] using chain (m-k) (by omega)

end SlicePacket
end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.SlicePacket.corr_antitone
