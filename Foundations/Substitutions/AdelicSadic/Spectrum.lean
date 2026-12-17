/- Ravel Project, various models
Pure discrete spectrum for the actual ℤ shift by compact orbits
and the project's unitary pullback along the almost-everywhere conjugacy. -/
import Foundations.Substitutions.AdelicSadic.UniqueMeasure
import Foundations.Substitutions.Geometry.SpectralUnitaryTransfer
import Foundations.Substitutions.SpectralBridge.CompactOrbits
namespace PisotSpec.AdelicSadic.SadicGeomContext
open Subst Filter Topology MeasureTheory TopologicalSpace
open Foundations.Substitutions.Geometry
noncomputable section
attribute [local instance] discrete_residue
variable {d : ℕ} [NeZero d] {F : Family d} (ctx : SadicGeomContext d F)
variable (σ : ℕ → F.ι) (hd : 2 ≤ d) (j : Fin d) (hv : ctx.v = F.ell)
local notation "G" => ctx.GroupSpace
local notation "X" => ShiftSpace F σ
local notation "ν" => ctx.symbolicLaw σ hd j hv

def shiftProfile (hd : 2 ≤ d) (j : Fin d) (hv : ctx.v = F.ell) :
    SpectralProfile (Multiplicative ℤ) (Lp ℂ 2 (ctx.symbolicLaw σ hd j hv)) where
  action t := Lp.compMeasurePreservingₗ ℂ _ (ctx.measure_shift σ hd j hv t.toAdd)
  action_one := by
    apply LinearMap.ext
    intro v
    change Lp.compMeasurePreserving (iterateShift σ 0) _ v = v
    have e : iterateShift σ 0 = id := funext fun x => Subtype.ext (funext fun i =>
      congrArg x.val (add_zero i))
    simp only [e,Lp.compMeasurePreserving_id_apply]
  action_mul := by
    intro s t
    apply LinearMap.ext
    intro v
    change Lp.compMeasurePreserving (iterateShift σ (s*t).toAdd) _ v =
      Lp.compMeasurePreserving (iterateShift σ s.toAdd) _
        (Lp.compMeasurePreserving (iterateShift σ t.toAdd) _ v)
    rw [← Lp.compMeasurePreserving_comp_apply]
    have e : iterateShift σ (s*t).toAdd = iterateShift σ t.toAdd ∘ iterateShift σ s.toAdd := by
      funext x
      apply Subtype.ext
      funext i
      exact congrArg x.val ((add_assoc i s.toAdd t.toAdd).symm.trans (add_right_comm i s.toAdd t.toAdd))
    simp only [e]
  norm_preserving := fun _ v => Lp.norm_compMeasurePreserving v _

def phaseUnitary (hd : 2 ≤ d) (j : Fin d) (hv : ctx.v = F.ell) :
    Lp ℂ 2 ctx.haar ≃ₗᵢ[ℂ] Lp ℂ 2 (ctx.symbolicLaw σ hd j hv) :=
  measureUnitaryPullbackAE _ _ _ _ (ctx.coding_preserves σ hd j hv)
    (ctx.decode_preserves σ hd j hv)
    (ctx.inverse_left σ hd j hv (ctx.coding_preserves σ hd j hv).map_eq)

theorem shift_pure_discrete : PureDiscreteSpectra (ctx.shiftProfile σ hd j hv) := by
  apply SpectralBridge.CompactOrbits.pureDiscrete_of_compact_orbits
  let U := ctx.phaseUnitary σ hd j hv
  let A := ContinuousMap.toLp 2 ctx.haar ℂ (E := ℂ)
  have dense : DenseRange (U ∘ A) :=
    U.surjective.denseRange.comp (ContinuousMap.toLp_denseRange ℂ ctx.haar ℂ
      (p := 2) (by norm_num)) U.continuous
  refine (show Dense (Set.range (U ∘ A)) from dense).mono ?_
  rintro _ ⟨b,rfl⟩
  apply Submodule.subset_span
  let m : C((G) × (G),ℂ) := ⟨fun p => b (p.2+p.1), b.continuous.comp
    (show Continuous (fun p : (G) × (G) => p.2+p.1) by fun_prop)⟩
  have cp := isCompact_range (U.continuous.comp (A.continuous.comp m.curry.continuous))
  apply cp.totallyBounded.subset
  rintro _ ⟨t,rfl⟩
  refine ⟨t.toAdd • ctx.project (ctx.tick j),?_⟩
  let f := ctx.codingMap σ hd j
  let h := ctx.coding_preserves σ hd j hv
  let g := ctx.orbit j t.toAdd
  have eq : A (m.curry (t.toAdd • ctx.project (ctx.tick j))) =
      Lp.compMeasurePreserving g (ctx.move_haar j _) (A b) := by
    apply Lp.ext
    have e := (ctx.move_haar j t.toAdd).quasiMeasurePreserving.ae_eq_comp
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ctx.haar b)
    exact (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ctx.haar _).trans
      ((Lp.coeFn_compMeasurePreserving (A b) (ctx.move_haar j _)).trans e).symm
  change Lp.compMeasurePreserving f h (A (m.curry _)) =
    Lp.compMeasurePreserving (iterateShift σ t.toAdd) _ (Lp.compMeasurePreserving f h (A b))
  rw [eq,← Lp.compMeasurePreserving_comp_apply,← Lp.compMeasurePreserving_comp_apply]
  have he : f ∘ iterateShift σ t.toAdd = g ∘ f := funext fun x => ctx.coding_equiv σ hd j x _
  simp only [he]
end
end PisotSpec.AdelicSadic.SadicGeomContext
