import Foundations.Substitutions.WilsonTick.RavelCloverNativeCommonBlock

/-! # Ordered Wilson recovery or a common signed block obstruction -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {T : Family g slope} {i n : ℕ}


structure Forced (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (r : ℕ) : Prop where
  positive : 1 ≤ r
  lower : ∀ j ≤ r, ControlledArity g slope m o j
  spectrum : SpectralGrowth g slope m o r
  separation : PreObstruction g slope m o r
  shared : SharedGrowth g slope m o r
  signed : SignedGrowth g slope m o r

theorem loss_forces_signed (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) {row base : ℕ → Law} {ν P : Law}
    (v : Built T m o row base ν P) (sep : Function.Injective (T i).time)
    (lost : slack ν (i+1) = 0) :
    ∃ r, 1+r ≤ (T i).arity ∧ Forced g slope m o r := by
  obtain ⟨r,rp,sz,lower,col⟩ := history_column hg hs L v sep lost
  have high := amplify_column hg hs L lower col
  have sh := force_shared hg hs L (lower r le_rfl) col
  exact ⟨r,sz,rp,lower,high,obstructed hg hs L lower high,sh,
    force_signed hg hs L (lower r le_rfl) sh⟩

/-- The same measure and the same two refinements work for the entire family.
The alternative is joint, so failure of a single margin forces a single least
order with all four restrictions. -/
theorem history_law (hg : g.IsSimple) (hs : 0 < slope) (T : Family g slope) :
    ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ F : ℕ → ℝ → ℝ, ∃ row base : ℕ → Law,
      WilsonRegularity (refineWilsonMesh (family g slope) m hm) ∧ Mesh g slope m F ∧
      (∀ p, Tendsto (fun k => actual T (m k) p) atTop (𝓝 (base p))) ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ (K : Points 2 → ℂ) (G : ℝ → ℝ) (ρ : Measure ℝ) (ν P : Law),
          TwoPoint g slope m (p ∘ q) hm F K G ρ ∧ Built T m (p ∘ q) row base ν P ∧
          ((∀ i j, Function.Injective (T i).time → Function.Injective (T j).time →
            Iterated m (p ∘ q) (fun N p => readWord T N p i j)
              ((∫ x, readout ν (i+1) x * readout ν (j+1) x ∂(ν : Measure Cube) : ℝ) : ℂ)) ∨
          ∃ i r, Function.Injective (T i).time ∧ slack ν (i+1) = 0 ∧
            1+r ≤ (T i).arity ∧ Forced g slope m (p ∘ q) r) := by
  classical
  obtain ⟨m,hm,F,row,base,reg,mesh,lim,vol⟩ := History.construct hg hs T
  refine ⟨m,hm,F,row,base,reg,mesh,lim,fun p hp => ?_⟩
  obtain ⟨q,hq,K,G,ρ,ν,P,spec,v⟩ := vol p hp
  refine ⟨q,hq,K,G,ρ,ν,P,spec,v,?_⟩
  by_cases all : ∀ i, Function.Injective (T i).time → 0 < slack ν (i+1)
  · exact .inl (fun i j hi hj => v.iterated hg hs spec.axial (all i hi) (all j hj))
  push Not at all
  obtain ⟨i,sep,bad⟩ := all
  have zero := ((v.alternative i).resolve_left (not_lt.mpr bad)).1
  obtain ⟨r,sz,h⟩ := loss_forces_signed hg hs spec.axial v sep zero
  exact .inr ⟨i,r,sep,zero,sz,h⟩

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.history_law
