/- Ravel Project, various models
Dan Rust and Claude, Theorem A(1), in the adelic representation space.
One exceptional null set suffices for all heights simultaneously.
The internal Haar law is normalized by the unit-height prism. -/
import Foundations.Substitutions.AdelicSadic.ContactDecay
namespace PisotSpec.AdelicSadic
open Matrix MeasureTheory Subst Filter Topology
open scoped ENNReal
noncomputable section
attribute [local instance] discrete_residue
variable {d : ℕ} [NeZero d] {F : Family d}
local notation "E" => Ambient F.mat
local notation "Z" => Fin d → ℤ
local notation "μ" => adelicVolume F.mat F.nonsingular
namespace SadicGeomContext
variable (ctx : SadicGeomContext d F)

theorem phase_plane (x : E) : psiR ctx.v (ctx.phase x).1 = 0 := psiR_proj _ _ _ ctx.huv

theorem phase_lattice (z : Z) (x : E) :
    ctx.phase ((-((fun i => (z i : ℝ)),diagonal F.mat z) : E) + x) =
      ctx.phase x - ctx.liftAddress z := by
  rw [phase_add]
  change ctx.phase (-((fun i => (z i : ℝ)),diagonal F.mat z)) + _ =
    ctx.phase x - ctx.phase ((fun i => (z i : ℝ)),diagonal F.mat z)
  have neg (a : E) : ctx.phase (-a) = -ctx.phase a := by
    apply eq_neg_of_add_eq_zero_left
    rw [← phase_add,neg_add_cancel]
    exact Prod.ext (by simp [phase,proj,psiR]) rfl
  rw [neg,sub_eq_add_neg,add_comm]

theorem contact_ae (hd : 2 ≤ d) (hv : ctx.v = F.ell) (σ : ℕ → F.ι)
    (o : Contact d) (ov : IsOverlap ctx.v (geom ctx.v o)) (bad : ¬ coincident (geom ctx.v o))
    (z : Z) :
    ∀ᵐ y ∂(μ), ctx.phase y - ctx.liftAddress z ∉ ctx.meet σ o := by
  have c (n) : Countable (Residue F.mat n) := by
    have : Finite (Residue F.mat n) := Nat.finite_of_card_ne_zero
      (by rw [residue_card F.mat F.nonsingular]; exact pow_ne_zero _ (Int.natAbs_ne_zero.mpr F.nonsingular))
    infer_instance
  have sc (n) : SecondCountableTopology (Residue F.mat n) := by have := c n; infer_instance
  have sc2 : SecondCountableTopology (Internal F.mat) := Topology.IsInducing.subtypeVal.secondCountableTopology
  have : (μ).IsAddLeftInvariant := by unfold adelicVolume; infer_instance
  have null (n : ℕ) : (μ) (ctx.prism (ctx.meet σ o) (-(n:ℝ)) n) = 0 := by
    rw [ctx.prism_scale (ctx.meet_compact σ o).measurableSet,ctx.contact_null hd hv σ o ov bad,mul_zero]
  have zero : (μ) {x | ctx.phase x ∈ ctx.meet σ o} = 0 := by
    refine measure_mono_null ?_ (measure_iUnion_null null)
    intro x hx
    obtain ⟨n,hn⟩ := exists_nat_gt |psiR ctx.v x.1|
    exact Set.mem_iUnion.mpr ⟨n,(abs_lt.mp hn).1.le,(abs_lt.mp hn).2,hx⟩
  rw [ae_iff]
  simp only [not_not,← ctx.phase_lattice]
  exact (measure_preimage_add (μ) (-((fun i => (z i : ℝ)),diagonal F.mat z))
    {x | ctx.phase x ∈ ctx.meet σ o}).trans zero

def coversAt (σ : ℕ → F.ι) (h : ℝ) (x : E) (p : (Z) × Fin d) : Prop :=
  Gamma ctx.v h p.1 p.2 ∧ x - ctx.liftAddress p.1 ∈ ctx.subtile σ p.2

theorem unique_ae (hd : 2 ≤ d) (hv : ctx.v = F.ell) (σ : ℕ → F.ι) :
    ∀ᵐ y ∂(μ), ∀ h : ℝ, ∃! p : (Z) × Fin d, ctx.coversAt σ h (ctx.phase y) p := by
  have clear : ∀ᵐ y ∂(μ), ∀ (z : Z) (o : Contact d), IsOverlap ctx.v (geom ctx.v o) →
      ¬ coincident (geom ctx.v o) → ctx.phase y - ctx.liftAddress z ∉ ctx.meet σ o := by
    refine ae_all_iff.mpr fun z => ae_all_iff.mpr fun o => ?_
    by_cases ov : IsOverlap ctx.v (geom ctx.v o)
    · by_cases bad : ¬ coincident (geom ctx.v o)
      · exact (ctx.contact_ae hd hv σ o ov bad z).mono fun _ a _ _ => a
      · exact Eventually.of_forall fun _ _ c => (bad c).elim
    · exact Eventually.of_forall fun _ t => (ov t).elim
  filter_upwards [clear] with y hy
  intro h
  obtain ⟨z,i,hz,hx⟩ := ctx.covering σ h _ (ctx.phase_plane y)
  refine ⟨(z,i),⟨hz,hx⟩,?_⟩
  rintro ⟨w,j⟩ ⟨hw,ht⟩
  let o : Contact d := (i,j,z-w)
  have ov : IsOverlap ctx.v (geom ctx.v o) := by
    change psi ctx.v (z-w) < ctx.v i ∧ -ctx.v j < psi ctx.v (z-w)
    change Gamma ctx.v h w j at hw
    rw [psi_sub]
    constructor <;> linarith [hz.1,hz.2,hw.1,hw.2]
  have co : coincident (geom ctx.v o) := by
    by_contra bad
    apply hy z o ov bad
    refine ⟨hx,?_⟩
    change ctx.phase y - ctx.liftAddress z + ctx.liftAddress (z-w) ∈ ctx.subtile σ j
    rw [ctx.lift_sub,sub_add_sub_cancel]
    exact ht
  have eq : o = (i,i,0) := by
    apply ctx.geom_inj
    exact Prod.ext rfl (Prod.ext co.1.symm (co.2.trans (by simp [geom,psi])))
  exact Prod.ext (sub_eq_zero.mp (congrArg (fun t : Contact d => t.2.2) eq)).symm co.1.symm
end SadicGeomContext

theorem theorem_A1 (F : Family d) (hd : 2 ≤ d) (σ : ℕ → F.ι) :
    let ctx := canonicalCtx F
    (∀ i, IsCompact (ctx.subtile σ i) ∧ (ctx.subtile σ i).Nonempty) ∧
    (∀ h : ℝ, ∀ x : Ambient F.mat, psiR F.ell x.1 = 0 → ∃ p, ctx.coversAt σ h x p) ∧
    (∀ (h : ℝ) (z : Fin d → ℝ) (R : ℝ),
      {p : (Z) × Fin d | Gamma F.ell h p.1 p.2 ∧ ∃ q ∈ ctx.subtile σ p.2,
        ctx.normH ((ctx.liftAddress p.1 + q).1-z) ≤ R}.Finite) ∧
    (∀ᵐ y ∂(adelicVolume F.mat F.nonsingular), ∀ h : ℝ, ∃! p, ctx.coversAt σ h (ctx.phase y) p) := by
  intro ctx
  refine ⟨fun i => ⟨ctx.compact_subtile σ i,ctx.subtile_nonempty σ i⟩,?_,
    ctx.locally_finite σ,ctx.unique_ae hd rfl σ⟩
  intro h x hx
  obtain ⟨z,i,hz,hi⟩ := ctx.covering σ h x hx
  exact ⟨(z,i),hz,hi⟩
end
end PisotSpec.AdelicSadic
