/- Ravel Project, various models
Intrinsic form of Theorem A of the Dan Rust and Claude manuscript.
Combined with theorem_B, this is the common-matrix adelic extension. -/
import Foundations.Substitutions.AdelicSadic.HorizontalTiling
namespace PisotSpec.AdelicSadic
open MeasureTheory Filter Topology SadicGeomContext Subst
open scoped ENNReal
noncomputable section
attribute [local instance] discrete_residue
variable {d : ℕ} [NeZero d]
namespace SadicGeomContext
variable {F : Family d} (ctx : SadicGeomContext d F)
local notation "Z" => Fin d → ℤ
local notation "P" => ctx.Plane

theorem ranked_tiling (hd : 2 ≤ d) (hv : ctx.v = F.ell) (σ : ℕ → F.ι) :
    ∀ᵐ z ∂ctx.horizontal, ∀ r : ℤ, ∃! a : (Z) × Fin d,
      indexSum a.1 = r ∧ z - ctx.intrinsic a.1 ∈ ctx.tile σ a.2 := by
  filter_upwards [ctx.reg_plane hd hv σ] with z reg
  intro r
  obtain ⟨x,i,h,t⟩ := ctx.all_ranks σ z.val z.property r
  refine ⟨(x,i),⟨t,h⟩,?_⟩
  rintro ⟨a,j⟩ ⟨q,b⟩
  exact ctx.rank_unique σ reg (a := a) (i := j) b h (q.trans t.symm)

def stepImage (σ : ℕ → F.ι) (i : Fin d) : Set (P) :=
  (fun x => x+ctx.intrinsic (Pi.single i 1)) '' ctx.tile σ i

theorem exchange_intrinsic (σ : ℕ → F.ι) :
    (⋃ i, ctx.stepImage σ i) = ⋃ i, ctx.tile σ i := by
  ext x
  constructor
  · intro h
    obtain ⟨i,y,t,rfl⟩ := Set.mem_iUnion.mp h
    have m : y.val + ctx.tick i ∈ ctx.moved σ := Set.mem_iUnion.mpr ⟨i,y.val,t,rfl⟩
    rw [ctx.exchange] at m
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp m
    exact Set.mem_iUnion.mpr ⟨j,hj⟩
  · intro h
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
    have q : x.val ∈ ctx.region σ := Set.mem_iUnion.mpr ⟨j,hj⟩
    rw [← ctx.exchange] at q
    obtain ⟨i,y,t,e⟩ := Set.mem_iUnion.mp q
    exact Set.mem_iUnion.mpr
      ⟨i,⟨y,(ctx.subtile_bound σ i t).2⟩,t,Subtype.ext e⟩

theorem exchange_disjoint (hd : 2 ≤ d) (hv : ctx.v = F.ell) (σ : ℕ → F.ι)
    {i j : Fin d} (ne : i ≠ j) : ctx.horizontal (ctx.stepImage σ i ∩ ctx.stepImage σ j) = 0 := by
  refine measure_mono_null ?_ (ae_iff.mp (ctx.ranked_tiling hd hv σ))
  intro z h all
  have read (l : Fin d) (m : z ∈ ctx.stepImage σ l) :
      z - ctx.intrinsic (Pi.single l 1) ∈ ctx.tile σ l := by
    obtain ⟨w,t,e⟩ := m
    rwa [← e,add_sub_cancel_right]
  have rank (l : Fin d) : indexSum (Pi.single l 1) = 1 := by simp [indexSum,Pi.single_apply]
  exact ne (congrArg Prod.snd ((all 1).unique (y₁ := (Pi.single i 1,i)) (y₂ := (Pi.single j 1,j))
    ⟨rank i,read i h.1⟩ ⟨rank j,read j h.2⟩))

theorem intrinsic_local (σ : ℕ → F.ι) (h : ℝ) (z : P) (R : ℝ) :
    {a : (Z) × Fin d | Gamma ctx.v h a.1 a.2 ∧ ∃ x ∈ ctx.tile σ a.2,
      ctx.normH ((ctx.intrinsic a.1 + x).val.1-z.val.1) ≤ R}.Finite := by
  apply (ctx.locally_finite σ h z.val.1 R).subset
  exact fun _ ⟨g,x,t,b⟩ => ⟨g,x.val,t,b⟩

end SadicGeomContext

theorem theorem_A_haar (F : Family d) (hd : 2 ≤ d) (σ : ℕ → F.ι) :
    let C := canonicalCtx F
    let haarH := C.horizontal
    haarH.IsAddHaarMeasure ∧
    (∀ i, IsCompact (C.tile σ i) ∧ 0 < haarH.real (C.tile σ i) ∧
      haarH.real (C.tile σ i) = C.u i / (∑ j, F.ell j * C.u j) ∧
      haarH (frontier (C.tile σ i)) = 0) ∧
    (∀ h, ∀ z : C.Plane, ∃ x : Fin d → ℤ, ∃ i, Gamma F.ell h x i ∧
      z - C.intrinsic x ∈ C.tile σ i) ∧
    (∀ (h : ℝ) (z : C.Plane) (R : ℝ),
      {p : (Fin d → ℤ) × Fin d | Gamma F.ell h p.1 p.2 ∧ ∃ x ∈ C.tile σ p.2,
        C.normH ((C.intrinsic p.1+x).val.1-z.val.1) ≤ R}.Finite) ∧
    (∀ᵐ z ∂haarH, ∀ h : ℝ, ∃! p : (Fin d → ℤ) × Fin d,
      Gamma F.ell h p.1 p.2 ∧ z - C.intrinsic p.1 ∈ C.tile σ p.2) ∧
    (∀ n i, C.subtile σ i = ⋃ o, C.fragment σ n i o) ∧
    (∀ n i, ∀ r t : Occ F σ n, r ≠ t →
      haarH {z : C.Plane | z.val ∈ C.fragment σ n i r ∩ C.fragment σ n i t} = 0) ∧
    (∀ᵐ z ∂haarH, ∀ r : ℤ, ∃! a : (Fin d → ℤ) × Fin d,
      indexSum a.1 = r ∧ z - C.intrinsic a.1 ∈ C.tile σ a.2) ∧
    (⋃ i, C.stepImage σ i) = (⋃ i, C.tile σ i) ∧
    (∀ i j, i ≠ j → haarH (C.stepImage σ i ∩ C.stepImage σ j) = 0) := by
  intro C haarH
  refine ⟨C.horizontal_haar,fun i => ⟨C.tile_compact σ i,?_,C.tile_measure hd rfl σ i,
    C.tile_boundary hd rfl σ i⟩,C.intrinsic_coverage σ,C.intrinsic_local σ,
    C.reg_plane hd rfl σ,C.fragments σ,fun n i _ _ h => C.horizontal_disjoint hd rfl σ n i h,
    C.ranked_tiling hd rfl σ,C.exchange_intrinsic σ,fun _ _ h => C.exchange_disjoint hd rfl σ h⟩
  change 0 < C.horizontal.real (C.tile σ i)
  rw [C.tile_measure hd rfl,← C.subtile_volume hd rfl]
  exact C.subtile_positive hd rfl σ i
end
end PisotSpec.AdelicSadic
