/- Ravel Project, various models
Normalized prism measure for arithmetic contacts. -/
import Foundations.Substitutions.AdelicSadic.ContactLift
namespace PisotSpec.AdelicSadic.SadicGeomContext
open Matrix MeasureTheory Subst
open scoped ENNReal
noncomputable section
attribute [local instance] discrete_residue
variable {d : ℕ} [NeZero d] {F : Family d} (ctx : SadicGeomContext d F)
local notation "E" => Ambient F.mat
local notation "μ" => adelicVolume F.mat F.nonsingular

def area (s : Set (E)) := (μ).real (ctx.prism s 0 1)

theorem prism_finite {s : Set (E)} (hc : IsCompact s) :
    (μ) (ctx.prism s 0 1) ≠ ⊤ := by
  have hf : IsFiniteMeasureOnCompacts (μ) := by unfold adelicVolume; infer_instance
  let add (p : (E) × ℝ) : E := p.1 + (p.2 • ctx.ubar,0)
  have cc := (hc.prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).image
    (show Continuous add by unfold add; fun_prop)
  have hf' : (μ) (add '' (s ×ˢ Set.Icc 0 1)) < ⊤ := cc.measure_lt_top
  refine ((measure_mono ?_).trans_lt hf').ne
  rintro x ⟨a,b,h⟩
  refine ⟨(ctx.phase x,psiR ctx.v x.1),⟨h,a,b.le⟩,?_⟩
  apply Prod.ext
  · change proj ctx.u ctx.v x.1 + psiR ctx.v x.1 • ctx.ubar = x.1
    rw [proj,ubar,smul_smul,div_eq_mul_inv,sub_add_cancel]
  · exact add_zero _

theorem area_mono {s t : Set (E)} (h : s ⊆ t) (ht : IsCompact t) : ctx.area s ≤ ctx.area t :=
  measureReal_mono (fun _ hx => ⟨hx.1,hx.2.1,h hx.2.2⟩) (ctx.prism_finite ht)

theorem area_nonneg (s : Set (E)) : 0 ≤ ctx.area s := measureReal_nonneg

theorem area_uniform : ∃ B : ℝ, ∀ (σ : ℕ → F.ι) (i : Fin d), ctx.area (ctx.subtile σ i) ≤ B := by
  have := compact_internal F.mat F.nonsingular
  obtain ⟨C,hc,le⟩ := ctx.hnorm_coercive
  let S := Metric.closedBall (0 : Fin d → ℝ) (C*ctx.radius) ×ˢ (Set.univ : Set (Internal F.mat))
  refine ⟨ctx.area S, fun σ i => ctx.area_mono ?_ ((isCompact_closedBall _ _).prod isCompact_univ)⟩
  intro z hz
  refine ⟨?_,Set.mem_univ _⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (le _).trans (mul_le_mul_of_nonneg_left (ctx.subtile_bound σ i hz).1 hc)

theorem phase_add (x y : E) : ctx.phase (x+y) = ctx.phase x + ctx.phase y :=
  Prod.ext (proj_add _ _ _ _) rfl

theorem area_translate (s : Set (E)) (z : E) (hz : psiR ctx.v z.1 = 0) :
    ctx.area ((fun x => x + z) '' s) = ctx.area s := by
  have e : ctx.prism ((fun x => x+z) '' s) 0 1 =
      (fun x => -z + x) ⁻¹' ctx.prism s 0 1 := by
    have e : psiR ctx.v (-z).1 = 0 := by
      have q := psiR_add' ctx.v (-z.1) z.1
      rw [neg_add_cancel,hz,add_zero] at q
      exact q.symm.trans (by simp [psiR])
    have same : ctx.phase (-z) = -z := by
      refine Prod.ext ?_ rfl
      change proj ctx.u ctx.v (-z).1 = (-z).1
      simp only [proj,e,zero_div,zero_smul,sub_zero]
    ext x
    simp only [prism,Set.mem_ofPred_eq,Set.mem_preimage,Prod.fst_add,psiR_add',e,
      zero_add,phase_add,same,Set.mem_image]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨y,hy,eq⟩
      rw [← eq,add_comm y,neg_add_cancel_left]
      exact hy
    · exact fun h => ⟨_,h,by abel⟩
  have : (μ).IsAddLeftInvariant := by unfold adelicVolume; infer_instance
  rw [area,area,measureReal_def,measureReal_def,e,measure_preimage_add]

theorem area_branch (n : ℕ) (p : List (Fin d)) {s : Set (E)} (hs : IsCompact s) :
    ctx.area (ctx.branch n p '' s) = (F.beta^n)⁻¹ * ctx.area s := by
  have c (n) : Countable (Residue F.mat n) := by
    have : Finite (Residue F.mat n) := Nat.finite_of_card_ne_zero
      (by rw [residue_card F.mat F.nonsingular]; exact pow_ne_zero _ (Int.natAbs_ne_zero.mpr F.nonsingular))
    infer_instance
  have sc (n) : SecondCountableTopology (Residue F.mat n) := by have := c n; infer_instance
  have sc2 : SecondCountableTopology (Internal F.mat) := Topology.IsInducing.subtypeVal.secondCountableTopology
  rw [show ctx.branch n p = (fun x => x + ctx.liftAddress (ab p)) ∘ expand F.mat n from rfl,
    Set.image_comp,ctx.area_translate _ _ (psiR_proj _ _ _ ctx.huv)]
  rw [area,measureReal_def,ctx.prism_inflation n hs.measurableSet,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_pos ctx.hβ_pos n).le)]
  rfl

theorem area_union {ι : Type*} (s : Finset ι) (g : ι → Set (E)) :
    ctx.area (⋃ i ∈ s, g i) ≤ ∑ i ∈ s, ctx.area (g i) := by
  have e : ctx.prism (⋃ i ∈ s, g i) 0 1 = ⋃ i ∈ s, ctx.prism (g i) 0 1 := by
    ext x
    simp only [prism,Set.mem_ofPred_eq,Set.mem_iUnion]
    aesop
  rw [area,e]
  exact measureReal_biUnion_finset_le s _
end
end PisotSpec.AdelicSadic.SadicGeomContext
