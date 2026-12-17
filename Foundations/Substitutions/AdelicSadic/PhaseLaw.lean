/- Ravel Project, various models
Haar-typical points of the compact translation group have unique
letter readings at all integer times. -/
import Foundations.Substitutions.AdelicSadic.TheoremA
namespace PisotSpec.AdelicSadic.SadicGeomContext
open MeasureTheory TopologicalSpace Filter Topology
noncomputable section
attribute [local instance] discrete_residue
variable {d : ℕ} [NeZero d] {F : Family d} (ctx : SadicGeomContext d F)
local notation "E" => Ambient F.mat
local notation "G" => ctx.GroupSpace
local notation "law" => adelicVolume F.mat F.nonsingular

instance quotientSC : SecondCountableTopology ctx.GroupSpace := by
  have := internal_sc F.mat F.nonsingular
  infer_instance

instance quotientMeasurable : MeasurableSpace ctx.GroupSpace := borel _
instance quotientBorel : BorelSpace ctx.GroupSpace := ⟨rfl⟩

def groupWhole : PositiveCompacts (G) := ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
def haar : Measure (G) := Measure.addHaarMeasure ctx.groupWhole
instance haarInvariant : ctx.haar.IsAddHaarMeasure := Measure.isAddHaarMeasure_addHaarMeasure _
instance haarProb : IsProbabilityMeasure ctx.haar :=
  ⟨Measure.addHaarMeasure_self (K₀ := ctx.groupWhole)⟩

theorem ae_project {P : (G) → Prop} (ms : MeasurableSet {g | P g})
    (h : ∀ᵐ y ∂(law), P (ctx.project y)) : ∀ᵐ g ∂ctx.haar, P g := by
  have sc := internal_sc F.mat F.nonsingular
  have sf : SigmaFinite (law) := by unfold adelicVolume; infer_instance
  have inv : (law).IsAddLeftInvariant := by unfold adelicVolume; infer_instance
  have pos : NeZero (law) := ⟨fun e => by
    have t := cube_mass F
    rw [e,Measure.coe_zero,Pi.zero_apply] at t
    exact zero_ne_one t⟩
  have a : ∀ᵐ z ∂ctx.haar.prod (law), P (z.1 + ctx.project z.2) := by
    apply (Measure.ae_prod_iff_ae_ae (ms.preimage
      (measurable_fst.add (ctx.project_cont.measurable.comp measurable_snd)))).mpr
    apply Eventually.of_forall
    intro g
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective ctx.periods g
    filter_upwards [(measurePreserving_add_left (law) x).quasiMeasurePreserving.ae h] with y hy
    rw [map_add] at hy
    exact hy
  have t : ∀ᵐ y ∂(law), ∀ᵐ g ∂ctx.haar, P (g + ctx.project y) :=
    Measure.ae_ae_of_ae_prod (p := fun z => P (z.2 + ctx.project z.1))
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae a)
  obtain ⟨y,hy⟩ := t.exists
  filter_upwards [(measurePreserving_add_right ctx.haar (-(ctx.project y))).quasiMeasurePreserving.ae hy]
    with g hg
  change P (g + -ctx.project y + ctx.project y) at hg
  simpa using hg

theorem same_domain_label (σ : ℕ → F.ι) (x : E) (reg : ctx.regular σ (ctx.phase x))
    (i j : Fin d) (hi : ctx.project x ∈ ctx.domain σ i) (hj : ctx.project x ∈ ctx.domain σ j) :
    i = j := by
  have get (l : Fin d) (e : ctx.project x ∈ ctx.domain σ l) :
      ∃ a, indexSum a = 0 ∧ ctx.placed σ (ctx.phase x) a l := by
    obtain ⟨u,t,r⟩ := e
    obtain ⟨a,ha,f⟩ := (ctx.project_eq x u).mp r.symm
    rw [ctx.phase_id (ctx.subtile_bound σ l t).2] at f
    exact ⟨a,ha,by rw [placed,f,sub_sub_cancel]; exact t⟩
  obtain ⟨a,ha,pa⟩ := get i hi
  obtain ⟨b,hb,pb⟩ := get j hj
  exact congrArg Prod.snd (ctx.rank_unique σ reg pa pb (ha.trans hb.symm))

theorem label_exists (σ : ℕ → F.ι) (g : G) : ∃ i, g ∈ ctx.domain σ i := by
  obtain ⟨x,t,e⟩ := (Set.eq_univ_iff_forall.mp (ctx.project_onto σ)) g
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp t
  exact ⟨i,x,hi,e⟩

def clear (σ : ℕ → F.ι) (g : G) :=
  ∀ i j, g ∈ ctx.domain σ i → g ∈ ctx.domain σ j → i = j

theorem clear_ae (hd : 2 ≤ d) (hv : ctx.v = F.ell) (σ : ℕ → F.ι) :
    ∀ᵐ g ∂ctx.haar, ctx.clear σ g := by
  apply ctx.ae_project
  · unfold clear
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    by_cases e : i = j
    · simp [e]
    · have r : {g | g ∈ ctx.domain σ i → g ∈ ctx.domain σ j → i = j} =
          (ctx.domain σ i ∩ ctx.domain σ j)ᶜ := by ext; simp [e]
      rw [r]
      exact ((ctx.domain_compact σ i).measurableSet.inter (ctx.domain_compact σ j).measurableSet).compl
  · exact (ctx.unique_ae hd hv σ).mono fun x h => ctx.same_domain_label σ x h

def orbit (j : Fin d) (t : ℤ) (g : G) := g + t • ctx.project (ctx.tick j)

theorem orbit_clear (hd : 2 ≤ d) (hv : ctx.v = F.ell) (σ : ℕ → F.ι) (j : Fin d) :
    ∀ᵐ g ∂ctx.haar, ∀ t : ℤ, ctx.clear σ (ctx.orbit j t g) :=
  ae_all_iff.mpr fun t => (measurePreserving_add_right ctx.haar
    (t • ctx.project (ctx.tick j))).quasiMeasurePreserving.ae (ctx.clear_ae hd hv σ)

end
end PisotSpec.AdelicSadic.SadicGeomContext
