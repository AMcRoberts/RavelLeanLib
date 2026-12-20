import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVPhysical

/-! # A physical tangent at every approach to zero and uniqueness from integer observations -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {ρ : Measure ℝ}

open CloverSplit (nested nested_limit nested_mesh)

variable {U : Ultrafilter ℝ} {ν τ : Measure ℝ}


theorem physical_measure (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (fine : (U : Filter ℝ) ≤ 𝓝[>] 0) :
    ∃ ν : Measure ℝ, Physical G U ν := by
  obtain ⟨H,lim,down,bd⟩ := physical_profile (trace_shape hg hs L R) fine
  have gram {k : ℕ} (t : Fin k → ℝ) (v : Fin k → ℝ) (pos : ∀ i, 0 < t i) :
      0 ≤ ∑ i, ∑ j, v i*v j*H (t i+t j) := by
    apply ge_of_tendsto (tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum Finset.univ fun j _ =>
        (lim _ (add_pos (pos i) (pos j))).const_mul (v i*v j))
    filter_upwards [fine self_mem_nhdsWithin] with r rp
    change 0 < r at rp
    have h := hankel_limit (g := g) (G := G) (Gp := F)
      hs.le L.meshMono.tendsto_atTop L.volumeMono.tendsto_atTop
      (fun p t ht fit => L.mesh p t ⟨ht,fit⟩) L.volume
      (fun i => t i*r) v (fun i => mul_pos (pos i) rp)
    refine (mul_nonneg (by unfold zoomWeight; positivity : 0 ≤ zoomWeight r) h).trans_eq ?_
    simp only [Finset.mul_sum,blowup,add_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hh (s a : ℝ) (sp : 0 < s) (ap : 0 < a) :
      HankelPositive (fun n => H (s+(n:ℝ)*a)) := by
    intro n k v
    let t := fun i : Fin k => (s+(n:ℝ)*a)/2 + i.val*a
    have pos (i) : 0 < t i := by unfold t; positivity
    have eq (i j : Fin k) : t i + t j = s + ((n + i.val + j.val:ℕ):ℝ)*a := by
      unfold t
      push_cast
      ring
    simpa only [eq] using gram t v pos
  obtain ⟨ν,vc,vn,eq⟩ := trace_kernel_laplace_measure H (fun t ht => (bd t ht).1) down hh
  have cut : HasEnergyCutoffs ν := by
    intro t ht
    rw [eq t ht]
    exact ENNReal.ofReal_lt_top
  have read (t : ℝ) (ht : 0 < t) : H t = energyRead ν t := by
    rw [energyRead_eq cut ht,eq t ht,ENNReal.toReal_ofReal (bd t ht).1]
  refine ⟨ν,vc,vn,cut,fun t ht => ?_,fun t ht => ?_⟩
  · rw [← read t ht]
    exact (bd t ht).2
  rw [← read t ht]
  exact lim t ht

theorem physical_unique (a : Physical G U ν) (b : Physical G U τ) : ν = τ := by
  apply CloverSplit.energy_ext a.2.2.1 b.2.2.1 a.2.1 b.2.1
  intro n
  exact tendsto_nhds_unique (a.2.2.2.2 _ (by positivity)) (b.2.2.2.2 _ (by positivity))

theorem universal_law (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) {A : ℝ} :
    UVRead G A ↔ ∀ V : Ultrafilter ℝ, (V : Filter ℝ) ≤ 𝓝[>] 0 →
      ∀ μ : Measure ℝ, Physical G V μ → ∀ t : ℝ, 0 < t → energyRead μ t = A/t^8 := by
  constructor
  · intro h V fine μ law t tp
    exact tendsto_nhds_unique (law.2.2.2.2 t tp) ((uv_dilate h tp).mono_left fine)
  intro h
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro V fine
  obtain ⟨μ,law⟩ := physical_measure hg hs L R fine
  have e := law.2.2.2.2 1 one_pos
  rw [h V fine μ law 1 one_pos,one_pow,div_one] at e
  exact e.congr fun r => by simp only [blowup,one_mul]

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
