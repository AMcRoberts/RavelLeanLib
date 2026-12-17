/- Ravel Project, various models
Intrinsic Haar measure on the contracting hyperplane times the matrix
completion. The unit-height normalization is the prism convention of
the common-matrix manuscript of Dan Rust and Claude. -/
import Foundations.Substitutions.AdelicSadic.TheoremB
namespace PisotSpec.AdelicSadic.SadicGeomContext
open MeasureTheory Topology TopologicalSpace Filter
open scoped ENNReal
noncomputable section
attribute [local instance] discrete_residue
variable {d : ℕ} [NeZero d] {F : Family d} (ctx : SadicGeomContext d F)
local notation "E" => Ambient F.mat
local notation "law" => adelicVolume F.mat F.nonsingular

def plane : AddSubgroup (E) where
  carrier := {x | psiR ctx.v x.1 = 0}
  zero_mem' := by simp [psiR]
  add_mem' := by
    intro x y hx hy
    change psiR ctx.v x.1 = 0 at hx
    change psiR ctx.v y.1 = 0 at hy
    change psiR ctx.v (x.1+y.1) = 0
    rw [psiR_add',hx,hy,add_zero]
  neg_mem' := by
    intro x hx
    change psiR ctx.v x.1 = 0 at hx
    change psiR ctx.v (-x.1) = 0
    simpa [psiR,Finset.sum_neg_distrib] using hx

abbrev Plane := ↥ctx.plane
local notation "P" => ctx.Plane

def foot (x : E) : P := ⟨ctx.phase x,ctx.phase_plane x⟩

theorem foot_cont : Continuous ctx.foot := Continuous.subtype_mk ctx.phase_cont _
theorem foot_id (x : P) : ctx.foot x.val = x := Subtype.ext (ctx.phase_id x.property)

theorem foot_open : IsOpenMap ctx.foot := by
  intro s hs
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  let z := x - ctx.phase x
  have zz : ctx.phase z = 0 := by
    have e := ctx.phase_add z (ctx.phase x)
    rw [show z+ctx.phase x=x from sub_add_cancel _ _,ctx.phase_id (ctx.phase_plane x)] at e
    exact add_right_cancel (e.symm.trans (zero_add _).symm)
  have h : Continuous (fun y : P => z+y.val) := continuous_const.add continuous_subtype_val
  have t := (h.tendsto (ctx.foot x)).eventually
    (hs.mem_nhds (show z + (ctx.foot x).val ∈ s by
      change x - ctx.phase x + ctx.phase x ∈ s; rwa [sub_add_cancel]))
  filter_upwards [t] with y hy
  exact ⟨_,hy,Subtype.ext (show ctx.phase (z+y.val) = y.val by
    rw [ctx.phase_add,zz,zero_add,ctx.phase_id y.property])⟩

instance plane_closed : IsClosed (ctx.plane : Set (E)) :=
  isClosed_eq (ctx.psiR_continuous.comp continuous_fst) continuous_const

instance planeMeas : MeasurableSpace (P) := borel _
instance planeBorel : BorelSpace (P) := ⟨rfl⟩

def strip := {x : E | 0 ≤ psiR ctx.v x.1 ∧ psiR ctx.v x.1 < 1}

def horizontal : Measure (P) := ((law).restrict ctx.strip).map ctx.foot

theorem foot_meas : Measurable ctx.foot := by
  have := internal_sc F.mat F.nonsingular
  exact ctx.foot_cont.measurable

theorem horizontal_eq {s : Set (P)} (ms : MeasurableSet s) :
    ctx.horizontal s = (law) (ctx.prism (Subtype.val '' s) 0 1) := by
  rw [horizontal,Measure.map_apply ctx.foot_meas ms,Measure.restrict_apply (ms.preimage ctx.foot_meas)]
  congr 1
  ext x
  change (ctx.foot x ∈ s ∧ 0 ≤ psiR ctx.v x.1 ∧ psiR ctx.v x.1 < 1) ↔
    0 ≤ psiR ctx.v x.1 ∧ psiR ctx.v x.1 < 1 ∧ (ctx.foot x).val ∈ Subtype.val '' s
  have e : (ctx.foot x).val ∈ Subtype.val '' s ↔ ctx.foot x ∈ s := by
    exact ⟨fun ⟨y,h,e⟩ => (Subtype.ext e : y = ctx.foot x) ▸ h,fun t => ⟨_,t,rfl⟩⟩
  rw [e]
  tauto

instance horizontal_finite_compacts : IsFiniteMeasureOnCompacts ctx.horizontal := by
  constructor
  intro s hs
  rw [ctx.horizontal_eq hs.isClosed.measurableSet]
  exact (ctx.prism_finite (hs.image continuous_subtype_val)).lt_top

instance horizontal_invariant : ctx.horizontal.IsAddLeftInvariant := by
  have sc := internal_sc F.mat F.nonsingular
  have : (law).IsAddLeftInvariant := by unfold adelicVolume; infer_instance
  constructor
  intro z
  ext s hs
  have a : Measurable (fun x : P => z+x) := by fun_prop
  rw [Measure.map_apply a hs,horizontal,Measure.map_apply ctx.foot_meas (hs.preimage a),
    Measure.map_apply ctx.foot_meas hs,Measure.restrict_apply ((hs.preimage a).preimage ctx.foot_meas),
    Measure.restrict_apply (hs.preimage ctx.foot_meas)]
  rw [← measure_preimage_add (law) z.val (ctx.foot ⁻¹' s ∩ ctx.strip)]
  congr 1
  ext x
  have e : ctx.foot (z.val+x) = z+ctx.foot x :=
    Subtype.ext ((ctx.phase_add _ _).trans (by rw [ctx.phase_id z.property]; rfl))
  have h : psiR ctx.v (z.val+x).1 = psiR ctx.v x.1 := by
    rw [Prod.fst_add,psiR_add',show psiR ctx.v z.val.1 = 0 from z.property,zero_add]
  simp only [Set.mem_preimage,Set.mem_inter_iff,strip,Set.mem_ofPred_eq,e,h]

instance horizontal_positive : ctx.horizontal.IsOpenPosMeasure := by
  have sc := internal_sc F.mat F.nonsingular
  have : (law).IsOpenPosMeasure := by unfold adelicVolume; infer_instance
  constructor
  rintro U hu ⟨x,hx⟩
  rw [horizontal,Measure.map_apply ctx.foot_meas hu.measurableSet,
    Measure.restrict_apply (hu.measurableSet.preimage ctx.foot_meas)]
  let A := ctx.foot ⁻¹' U ∩ {z : E | psiR ctx.v z.1 ∈ Set.Ioo 0 1}
  have op : IsOpen A := (hu.preimage ctx.foot_cont).inter
    (isOpen_Ioo.preimage (ctx.psiR_continuous.comp continuous_fst))
  let z : E := (x.val.1 + (1/2:ℝ) • ctx.ubar,x.val.2)
  have eq : ctx.foot z = x := by
    rw [← ctx.foot_id x]
    exact Subtype.ext (Prod.ext (ctx.proj_add_smul_ubar _ _) rfl)
  have mem : A.Nonempty := by
    refine ⟨z,show ctx.foot z ∈ U by rwa [eq],?_⟩
    change psiR ctx.v (x.val.1 + (1/2:ℝ) • ctx.ubar) ∈ Set.Ioo (0:ℝ) 1
    rw [ctx.psiR_add_smul_ubar,show psiR ctx.v x.val.1 = 0 from x.property]
    norm_num
  refine ne_of_gt ((op.measure_pos (law) mem).trans_le (measure_mono ?_))
  intro y hy
  exact ⟨hy.1,hy.2.1.le,hy.2.2⟩

instance horizontal_haar : ctx.horizontal.IsAddHaarMeasure := ⟨⟩

def tile (σ : ℕ → F.ι) (i : Fin d) : Set (P) := Subtype.val ⁻¹' ctx.subtile σ i

theorem tile_compact (σ : ℕ → F.ι) (i : Fin d) : IsCompact (ctx.tile σ i) :=
  by
    have emb : IsClosedEmbedding (Subtype.val : (P) → (E)) := IsClosedEmbedding.subtypeVal ctx.plane_closed
    exact emb.isCompact_preimage (ctx.compact_subtile σ i)

theorem tile_measure (hd : 2 ≤ d) (hv : ctx.v = F.ell) (σ : ℕ → F.ι) (i : Fin d) :
    ctx.horizontal.real (ctx.tile σ i) = ctx.u i / (∑ j, ctx.v j * ctx.u j) := by
  rw [measureReal_def,ctx.horizontal_eq (ctx.tile_compact σ i).isClosed.measurableSet,
    show Subtype.val '' ctx.tile σ i = ctx.subtile σ i from Set.image_preimage_eq_of_subset
      (fun x hx => ⟨⟨x,(ctx.subtile_bound σ i hx).2⟩,rfl⟩)]
  exact ctx.subtile_volume hd hv σ i

theorem tile_boundary (hd : 2 ≤ d) (hv : ctx.v = F.ell) (σ : ℕ → F.ι) (i : Fin d) :
    ctx.horizontal (frontier (ctx.tile σ i)) = 0 := by
  have ms := (isClosed_frontier (s := ctx.tile σ i)).measurableSet
  rw [horizontal,Measure.map_apply ctx.foot_meas ms,Measure.restrict_apply (ms.preimage ctx.foot_meas),
    ctx.foot_open.preimage_frontier_eq_frontier_preimage ctx.foot_cont]
  exact measure_mono_null Set.inter_subset_left (ctx.phase_boundary_null hd hv σ i)
end
end PisotSpec.AdelicSadic.SadicGeomContext
