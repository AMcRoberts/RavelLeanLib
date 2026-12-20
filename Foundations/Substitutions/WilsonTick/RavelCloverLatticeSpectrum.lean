import Foundations.Substitutions.WilsonTick.RavelCloverLatticeSeed

/-! # Nonzero compact transfer measure on the retained component
Here the time coordinate is in lattice units and the price is multiplied
by the square of the coupling. No continuum trace law enters.
-/
namespace Foundations.Substitutions.WilsonTick.CloverSplit
open MeasureTheory Filter Set Topology YangMills
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {N : ℕ → ℕ}

theorem lattice_reflect (hs : 0 ≤ slope) (N p n k : ℕ) (v : Fin k → ℝ)
    (big : n + 2*k + 3 ≤ N) :
    0 ≤ ∑ i, ∑ j, v i*v j*lattice g slope N p (n+i.val+j.val) := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  let t := fun i : Fin k => n + 2*i.val + 1
  have fit : N+2 ≤ (p+1)*(N+2) := le_mul_of_one_le_left (by omega) (by omega)
  have h := (clover_gram_order W.haar (ravel_lattice_even (g := g) slope N p)
    (ravel_h_ge N p) (ravel_beta_nonneg (g := g) hs N p) t v
    (fun i => by unfold t; omega) (fun i => by unfold t; omega)).1
  refine (mul_nonneg (sq_nonneg (slope * Real.log ((N:ℝ)+2))) h).trans_eq ?_
  simp only [reflectedSum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show t i + t j + 1 = 2*(n+i.val+j.val)+3 by unfold t; omega,mul_left_comm]
  rfl

def moment (ν : FiniteMeasure TraceEnergyCoordinate) (j : ℕ) :=
  ∫ x, (x:ℝ)^j ∂(ν : Measure TraceEnergyCoordinate)

structure LatticeLimit (g : GaugeGroup) (slope : ℝ) (N p : ℕ → ℕ)
    (ν : FiniteMeasure TraceEnergyCoordinate) : Prop where
  mesh : Tendsto N atTop atTop
  reads : ∀ j : ℕ, Tendsto (fun i => lattice g slope (N i) (p i) j) atTop (𝓝 (moment ν j))

theorem lattice_spectrum (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ K > 0, ∃ b > 0, ∀ (N p : ℕ → ℕ), Tendsto N atTop atTop →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ν : FiniteMeasure TraceEnergyCoordinate,
        LatticeLimit g slope (N ∘ φ) (p ∘ φ) ν ∧ moment ν 0 ≤ K ∧
        ∀ j : ℕ, b*(b/K)^j ≤ moment ν (j+1) ∧ b/K*moment ν j ≤ moment ν (j+1) := by
  obtain ⟨K,hK,b,hb,bounds⟩ := lattice_bounds hg hs
  refine ⟨K,hK,b,hb,fun N p hn => ?_⟩
  let f (i j : ℕ) := lattice g slope (N i) (p i) j
  have bound (j : ℕ) : ∀ᶠ i in atTop, f i j ∈ Icc (0:ℝ) K := by
    filter_upwards [hn.eventually bounds,hn.eventually_ge_atTop (j+1)] with i hi hi'
    exact (hi (p i)).1 j (by omega)
  let clip (i j : ℕ) : Icc (0:ℝ) K := if h : f i j ∈ Icc (0:ℝ) K then ⟨_,h⟩ else ⟨0,le_rfl,hK.le⟩
  obtain ⟨A,φ,hφ,h⟩ := CompactSpace.tendsto_subseq clip
  let a := fun j => (A j : ℝ)
  have lim (j : ℕ) : Tendsto (fun i => f (φ i) j) atTop (𝓝 (a j)) := by
    have hc : Continuous (fun x : ℕ → Icc (0:ℝ) K => (x j : ℝ)) :=
      continuous_subtype_val.comp (continuous_apply j)
    apply ((hc.tendsto A).comp h).congr'
    filter_upwards [hφ.tendsto_atTop.eventually (bound j)] with i hi
    simp only [Function.comp_apply,clip,dif_pos hi]
  have m := hn.comp hφ.tendsto_atTop
  have H : HankelPositive a := by
    intro n k v
    apply ge_of_tendsto (tendsto_finsetSum _ fun i _ =>
      tendsto_finsetSum _ fun j _ => (lim (n+i.val+j.val)).const_mul (v i*v j))
    filter_upwards [m.eventually_ge_atTop (n+2*k+3)] with i hi
    exact lattice_reflect (g := g) hs.le _ _ _ _ _ hi
  obtain ⟨ν,hν⟩ := measure_of_trace_hankel a H K (fun j => by
    rw [abs_of_nonneg (show 0 ≤ a j from (A j).property.1)]
    exact (A j).property.2)
  have read (j : ℕ) : Tendsto (fun i => f (φ i) j) atTop (𝓝 (moment ν j)) := by
    rw [moment,hν]; exact lim j
  refine ⟨φ,hφ,ν,⟨m,read⟩,?_,fun j => ?_⟩
  · rw [moment,hν]; exact (A 0).property.2
  have ev : ∀ᶠ i in atTop, b*(b/K)^j ≤ f (φ i) (j+1) ∧ b/K*f (φ i) j ≤ f (φ i) (j+1) := by
    filter_upwards [m.eventually bounds,m.eventually_ge_atTop (j+2)] with i hi hi'
    exact (hi (p (φ i))).2 j (by simp only [Function.comp_apply] at hi' ⊢; omega)
  exact ⟨ge_of_tendsto (read _) (ev.mono fun _ e => e.1),
    le_of_tendsto_of_tendsto ((read j).const_mul _) (read _) (ev.mono fun _ e => e.2)⟩

end
end Foundations.Substitutions.WilsonTick.CloverSplit

#print axioms Foundations.Substitutions.WilsonTick.CloverSplit.lattice_spectrum
