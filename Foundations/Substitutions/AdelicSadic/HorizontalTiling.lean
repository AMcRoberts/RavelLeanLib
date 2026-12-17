/- Ravel Project, various models
The intrinsic form of the height and rank tilings for Dan Rust and
Claude's common-matrix family. -/
import Foundations.Substitutions.AdelicSadic.HorizontalHaar
namespace PisotSpec.AdelicSadic
open MeasureTheory TopologicalSpace Filter Topology SadicGeomContext
open scoped ENNReal
noncomputable section
attribute [local instance] discrete_residue
variable {d : ℕ} [NeZero d] {F : Family d}
namespace SadicGeomContext
variable (ctx : SadicGeomContext d F)
local notation "E" => Ambient F.mat
local notation "P" => ctx.Plane
local notation "law" => adelicVolume F.mat F.nonsingular
local notation "Z" => Fin d → ℤ

theorem horizontal_ae {p : (P) → Prop} (ms : MeasurableSet {z | p z}) (h : ∀ᵐ x ∂(law), p (ctx.foot x)) :
    ∀ᵐ z ∂ctx.horizontal, p z := by
  have hh : ∀ᵐ x ∂(law).restrict ctx.strip, p (ctx.foot x) := ae_restrict_of_ae h
  exact (ae_map_iff ctx.foot_meas.aemeasurable ms).mpr hh

def intrinsic (z : Z) : P := ⟨ctx.liftAddress z,psiR_proj _ _ _ ctx.huv⟩

theorem intrinsic_coverage (σ : ℕ → F.ι) (h : ℝ) (z : P) :
    ∃ (x : Z) (i : Fin d), Gamma ctx.v h x i ∧ z - ctx.intrinsic x ∈ ctx.tile σ i :=
  ctx.covering σ h z.val z.property

theorem reg_plane (hd : 2 ≤ d) (hv : ctx.v = F.ell) (σ : ℕ → F.ι) :
    ∀ᵐ z ∂ctx.horizontal, ctx.regular σ z.val := by
  let ok (z : P) (a b : (Z) × Fin d) :=
    z - ctx.intrinsic a.1 ∈ ctx.tile σ a.2 →
    z - ctx.intrinsic b.1 ∈ ctx.tile σ b.2 →
    (∃ h, Gamma ctx.v h a.1 a.2 ∧ Gamma ctx.v h b.1 b.2) → a = b
  have all : ∀ᵐ z ∂ctx.horizontal, ∀ a b, ok z a b := by
    apply ae_all_iff.mpr
    intro a
    apply ae_all_iff.mpr
    intro b
    by_cases e : a = b
    · exact Eventually.of_forall fun _ _ _ _ => e
    by_cases h : ∃ h, Gamma ctx.v h a.1 a.2 ∧ Gamma ctx.v h b.1 b.2
    · obtain ⟨t,ha,hb⟩ := h
      have hA : MeasurableSet {z : P | z - ctx.intrinsic a.1 ∈ ctx.tile σ a.2} :=
        (ctx.tile_compact σ a.2).isClosed.measurableSet.preimage
          (show Measurable (fun z : P => z - ctx.intrinsic a.1) by
            have := internal_sc F.mat F.nonsingular
            fun_prop)
      have hB : MeasurableSet {z : P | z - ctx.intrinsic b.1 ∈ ctx.tile σ b.2} :=
        (ctx.tile_compact σ b.2).isClosed.measurableSet.preimage
          (show Measurable (fun z : P => z - ctx.intrinsic b.1) by
            have := internal_sc F.mat F.nonsingular
            fun_prop)
      apply ctx.horizontal_ae (p := fun z => ok z a b)
      · have eq : {z : P | ok z a b} =
            ({z : P | z - ctx.intrinsic a.1 ∈ ctx.tile σ a.2} ∩
              {z : P | z - ctx.intrinsic b.1 ∈ ctx.tile σ b.2})ᶜ := by
          have w : ∃ h, Gamma ctx.v h a.1 a.2 ∧ Gamma ctx.v h b.1 b.2 := ⟨t,ha,hb⟩
          ext z
          constructor
          · exact fun t u => e (t u.1 u.2 w)
          · exact fun t u v _ => (t ⟨u,v⟩).elim
        rw [eq]
        exact (hA.inter hB).compl
      · filter_upwards [ctx.unique_ae hd hv σ] with x hx
        exact fun u v _ => (hx t).unique (y₁ := a) (y₂ := b) ⟨ha,u⟩ ⟨hb,v⟩
    · exact Eventually.of_forall fun _ _ _ t => (h t).elim
  filter_upwards [all] with z hz
  intro h
  obtain ⟨x,i,ha,hx⟩ := ctx.intrinsic_coverage σ h z
  exact ⟨(x,i),⟨ha,hx⟩,fun q hq => hz q (x,i) hq.2 hx ⟨h,hq.1,ha⟩⟩

theorem horizontal_disjoint (hd : 2 ≤ d) (hv : ctx.v = F.ell) (σ : ℕ → F.ι)
    (n : ℕ) (i : Fin d) {r t : Occ F σ n} (ne : r ≠ t) :
    ctx.horizontal {z : P | z.val ∈ ctx.fragment σ n i r ∩ ctx.fragment σ n i t} = 0 := by
  have := internal_sc F.mat F.nonsingular
  let S := ctx.fragment σ n i r ∩ ctx.fragment σ n i t
  have ms : MeasurableSet S := ((ctx.fragment_compact σ n i r).isClosed.inter
    (ctx.fragment_compact σ n i t).isClosed).measurableSet
  change ctx.horizontal ((Subtype.val : (P) → (E)) ⁻¹' S) = 0
  rw [ctx.horizontal_eq (ms.preimage continuous_subtype_val.measurable)]
  apply measure_mono_null _ (ctx.fragments_disjoint hd hv σ n i ne)
  intro x h
  exact ⟨h.1,h.2.1,Set.image_preimage_subset (Subtype.val : (P) → (E)) S h.2.2⟩
end SadicGeomContext
end
end PisotSpec.AdelicSadic
