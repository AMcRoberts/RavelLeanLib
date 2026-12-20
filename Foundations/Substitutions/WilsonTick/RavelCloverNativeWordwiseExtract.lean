import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordwiseOrbit

/-! # A signed witness supported on complete orbits of distinct relative placements -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Bands
open CompactlySupported
open scoped InnerProductSpace
variable {d : ℕ}

namespace Wordwise
variable {m o : ℕ → ℕ} {r : Rows} {H : Densities}
variable {N p K : ℕ}

variable {n : ℕ}

def signalAt (g : GaugeGroup) (slope : ℝ) (v : Letters (n+1))
    (t : WilsonFamily.SeparatedTest (n+1)) (N p : ℕ) (z : Sites g slope N p n) :=
  (orbitWeight g slope t N p z : ℂ) * entry g slope v N p (traceOffsets z)

theorem signal_eq (hs : 0 < slope) (v : Letters (n+1)) (t : WilsonFamily.SeparatedTest (n+1))
    (N p : ℕ) (z : Sites g slope N p n) :
    signalAt g slope v t N p z =
      ∑ x : Site (ravelLattice g slope N p),
        (‖Recut.testWeights g slope t N p (tracePlacement _ n (z,x))‖ : ℂ) *
          entry g slope v N p (tracePlacement _ n (z,x)) := by
  rw [signalAt,orbitWeight,Complex.ofReal_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  exact congrArg (_ * ·) (moment_translate hs N p (basis ∘ v) (traceOffsets z) x).symm

def OrbitBite (g : GaugeGroup) (slope : ℝ) (v : Letters (n+1))
    (t : WilsonFamily.SeparatedTest (n+1)) (ε δ : ℝ) (k N p : ℕ) :=
  ∃ S : Finset (Sites g slope N p n),
    (∀ z ∈ S, (k:ℝ) < ‖entry g slope v N p (traceOffsets z)‖ ∧
      Function.Injective (traceOffsets z) ∧
      ∃ x : Site (ravelLattice g slope N p),
        t (locate (family g slope) N p (fun i => traceOffsets z i + x)) ≠ 0) ∧
    (∑ z ∈ S, orbitWeight g slope t N p z) ≤ δ ∧
    ε < ‖∑ z ∈ S, signalAt g slope v t N p z‖

theorem extract_orbit (hs : 0 < slope) {v : Letters (n+1)} {t : WilsonFamily.SeparatedTest (n+1)}
    {ε δ : ℝ} (ep : 0 < ε) (dp : 0 < δ) {k : ℕ} (hk : k ≤ K)
    (tiny : ∀ z, orbitWeight g slope t N p z ≤ δ/2) (high : 2*ε/δ ≤ K)
    (bad : ε < tailMass g slope v t K N p) :
    OrbitBite g slope v t (ε/4) δ k N p := by
  classical
  let S := Finset.univ.filter fun z : Sites g slope N p n =>
    (K:ℝ) < ‖entry g slope v N p (traceOffsets z)‖ ∧ orbitWeight g slope t N p z ≠ 0
  have mag (z) : ‖signalAt g slope v t N p z‖ =
      orbitWeight g slope t N p z * ‖entry g slope v N p (traceOffsets z)‖ := by
    rw [signalAt,norm_mul,Complex.norm_real,Real.norm_of_nonneg (orbit_nn _ _ _ _ _ _)]
  have eq : tailMass g slope v t K N p = ∑ z ∈ S, ‖signalAt g slope v t N p z‖ := by
    unfold S
    rw [orbit_formula hs,Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : orbitWeight g slope t N p z = 0 <;> simp [mag,h]
  rw [eq] at bad
  have cost (z) (hz : z ∈ S) : 2*ε/δ * orbitWeight g slope t N p z ≤
      ‖signalAt g slope v t N p z‖ := by
    rw [mag,mul_comm]
    exact mul_le_mul_of_nonneg_left (high.trans (Finset.mem_filter.mp hz).2.1.le)
      (orbit_nn _ _ _ _ _ _)
  obtain ⟨T,sub,sz,pay⟩ := small_piece S _ _ ep dp (orbit_nn _ _ _ _ _) tiny cost bad
  refine ⟨T,fun z hz => ?_,sz,pay⟩
  obtain ⟨large,nonzero⟩ := (Finset.mem_filter.mp (sub hz)).2
  exact ⟨lt_of_le_of_lt (Nat.cast_le.mpr hk) large,supported nonzero⟩

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
