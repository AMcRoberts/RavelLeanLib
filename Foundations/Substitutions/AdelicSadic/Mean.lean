/- Ravel Project, various models
A unit fundamental cube and the height-prism partition give weighted
volume one in Dan Rust's normalization, including finite residues. -/
import Foundations.Substitutions.AdelicSadic.Street
namespace PisotSpec.AdelicSadic.SadicGeomContext
open Matrix MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
attribute [local instance] discrete_residue
variable {d : ℕ} [NeZero d] {F : Family d} (ctx : SadicGeomContext d F)
local notation "E" => Ambient F.mat
local notation "Z" => Fin d → ℤ
local notation "law" => adelicVolume F.mat F.nonsingular

def part (σ : ℕ → F.ι) (p : (Z) × Fin d) :=
  {x ∈ cube F | x - lat F p.1 ∈ ctx.streetTile σ p.2}

theorem part_meas (σ : ℕ → F.ι) (p : (Z) × Fin d) :
    MeasurableSet (ctx.part σ p) :=
  (cube_meas F).inter ((ctx.streetTile_meas σ p.2).preimage (by fun_prop))

theorem part_total (σ : ℕ → F.ι) (i : Fin d) :
    ∑' p : Z, (law) (ctx.part σ (p,i)) = (law) (ctx.streetTile σ i) := by
  have : (law).IsAddLeftInvariant := by unfold adelicVolume; infer_instance
  let g (p : Z) := {y ∈ ctx.streetTile σ i | lat F p + y ∈ cube F}
  have eq (p : Z) : (law) (ctx.part σ (p,i)) = (law) (g p) := by
    rw [← measure_preimage_add (law) (lat F p) (ctx.part σ (p,i))]
    congr 1
    ext x
    simp [part,g,add_sub_cancel_left,and_comm]
  have dis : Pairwise (Function.onFun Disjoint g) := by
    intro x y ne
    exact Set.disjoint_left.mpr fun z hx hy =>
      ne (((cube_spec z x).mp hx.2).trans ((cube_spec z y).mp hy.2).symm)
  have all : ⋃ p, g p = ctx.streetTile σ i := by
    ext x
    exact ⟨fun h => by obtain ⟨_,t⟩ := Set.mem_iUnion.mp h; exact t.1,
      fun h => Set.mem_iUnion.mpr ⟨_,h,(cube_spec x _).mpr rfl⟩⟩
  have ms (p) : MeasurableSet (g p) :=
    (ctx.streetTile_meas σ i).inter ((cube_meas F).preimage (by fun_prop))
  simp_rw [eq]
  rw [← measure_iUnion dis ms,all]

theorem mean_one (hd : 2 ≤ d) (hv : ctx.v = F.ell) (σ : ℕ → F.ι) :
    ∑ i, ctx.v i * ctx.area (ctx.subtile σ i) = 1 := by
  have all : ⋃ p, ctx.part σ p = cube F := by
    ext x
    constructor
    · intro h
      obtain ⟨_,t⟩ := Set.mem_iUnion.mp h
      exact t.1
    · intro h
      obtain ⟨z,i,g,t⟩ := ctx.covering σ (psiR ctx.v x.1) (ctx.phase x) (ctx.phase_plane x)
      exact Set.mem_iUnion.mpr ⟨(z,i),h,(ctx.street_cover σ x z i).mpr ⟨g,t⟩⟩
  have dis : Pairwise (Function.onFun (AEDisjoint (law)) (ctx.part σ)) := by
    intro p q ne
    change (law) (ctx.part σ p ∩ ctx.part σ q) = 0
    apply measure_mono_null _ (ae_iff.mp (ctx.unique_ae hd hv σ))
    intro y hy u
    have t := u (psiR ctx.v y.1)
    exact ne (t.unique ((ctx.street_cover σ y p.1 p.2).mp hy.1.2)
      ((ctx.street_cover σ y q.1 q.2).mp hy.2.2))
  have eq := measure_iUnion₀ dis (fun p => (ctx.part_meas σ p).nullMeasurableSet)
  rw [all,cube_mass,ENNReal.tsum_prod (f := fun p i => (law) (ctx.part σ (p,i))),ENNReal.tsum_comm,tsum_fintype] at eq
  have m (i) : (∑' p : Z, (law) (ctx.part σ (p,i))) =
      ENNReal.ofReal (ctx.v i) * (law) (ctx.prism (ctx.subtile σ i) 0 1) :=
    (ctx.part_total σ i).trans (ctx.street_volume (ctx.compact_subtile σ i).measurableSet
      (ctx.prism_finite (ctx.compact_subtile σ i)) _)
  simp_rw [m] at eq
  have r := congrArg ENNReal.toReal eq.symm
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ctx.prism_finite (ctx.compact_subtile σ i))), ENNReal.toReal_one] at r
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) r
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (ctx.hv_pos i).le]
  rfl
end
end PisotSpec.AdelicSadic.SadicGeomContext
