import Foundations.Substitutions.WilsonTick.RavelCloverNativeHistoryWilson

/-! # One Wilson observation measure on the spectral and smeared refinement -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

namespace History

theorem submesh (hg : g.IsSimple) (hs : 0 < slope) {r : ℕ → ℕ}
    (hm : StrictMono m) (hr : StrictMono r) (h : Mesh g slope m F) :
    Mesh g slope (m ∘ r) F := by
  apply moving hg hs (hm.comp hr)
  intro p t ht
  exact (h p t ht _ ((oddScale_tendsto ht.1.le).comp hm.tendsto_atTop)).comp hr.tendsto_atTop

theorem refine_pair {hm : StrictMono m} {K : Points 2 → ℂ}
    (h : TwoPoint g slope m o hm F K G ρ) {r s : ℕ → ℕ}
    (hr : StrictMono r) (hs : StrictMono s) (mesh : Mesh g slope (m ∘ r) F) :
    TwoPoint g slope (m ∘ r) (o ∘ s) (hm.comp hr) F K G ρ := by
  refine ⟨⟨h.smeared.1,fun t => ?_⟩,
    ⟨h.localRead.cont,?_,h.localRead.localized⟩,
    ⟨hm.comp hr,h.axial.volumeMono.comp hs,mesh,
      fun t ht => (h.axial.volume t ht).comp hs.tendsto_atTop⟩,
    h.spectral,h.real,h.symmetry,h.variation⟩
  · obtain ⟨hi,ok,row,co,vol⟩ := h.smeared.2 t
    exact ⟨hi,hs.tendsto_atTop.eventually ok,row,
      fun p hp => (co p hp).comp hr.tendsto_atTop,vol.comp hs.tendsto_atTop⟩
  · intro x hx ε he
    obtain ⟨a,ap,close⟩ := h.localRead.lattice x hx ε he
    refine ⟨a,ap,?_⟩
    unfold Close at *
    rw [eventually_curry_iff] at close ⊢
    filter_upwards [hs.tendsto_atTop.eventually close] with i hi
    exact hr.tendsto_atTop.eventually hi

theorem joint_law (hg : g.IsSimple) (hs : 0 < slope) (A : Schedule g slope) :
    ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ F : ℕ → ℝ → ℝ, ∃ row : ℕ → Law,
      WilsonRegularity (refineWilsonMesh (family g slope) m hm) ∧ Mesh g slope m F ∧
      (∀ p, Tendsto (fun k => wilson A (m k) p) atTop (𝓝 (row p))) ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ (K : Points 2 → ℂ) (G : ℝ → ℝ) (ρ : Measure ℝ) (ν : Law),
          TwoPoint g slope m (p ∘ q) hm F K G ρ ∧ Ordered (wilson A) m (p ∘ q) row ν := by
  obtain ⟨m,hm,F,reg,mesh,vol⟩ := two_point_exists hg hs
  obtain ⟨r,hr,row,lim⟩ := mesh_laws (wilson A) m
  have fine := submesh hg hs hm hr mesh
  refine ⟨m ∘ r,hm.comp hr,F,row,refineWilsonMesh_regular reg hr,fine,lim,fun p hp => ?_⟩
  obtain ⟨q,hq,K,G,ρ,h⟩ := vol p hp
  obtain ⟨s,hS,ν,v⟩ := volume_law (A := wilson A) (m := m ∘ r) lim (p ∘ q)
  exact ⟨q ∘ s,hq.comp hS,K,G,ρ,ν,refine_pair h hr hS fine,v⟩

end History

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.History.joint_law
