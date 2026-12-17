/- Ravel Project, various models
The compact translation group for the common-matrix extension.
Use the graph of the rank-zero lattice in both coordinates. -/
import Foundations.Substitutions.AdelicSadic.Coding
namespace PisotSpec.AdelicSadic.SadicGeomContext
open Filter Topology Subst TopologicalSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] discrete_residue
variable {d : ℕ} [NeZero d] {F : Family d} (ctx : SadicGeomContext d F)
local notation "E" => Ambient F.mat
local notation "Z" => Fin d → ℤ

def lattice : AddSubgroup (E) where
  carrier := {x | ∃ z : Z, indexSum z = 0 ∧ ctx.liftAddress z = x}
  zero_mem' := ⟨0,by simp [indexSum],ctx.lift_zero⟩
  add_mem' := by
    rintro _ _ ⟨z,hz,rfl⟩ ⟨w,hw,rfl⟩
    exact ⟨z+w,by rw [indexSum,Pi.add_def,Finset.sum_add_distrib]; exact (congrArg₂ (·+·) hz hw).trans (zero_add 0),ctx.lift_add _ _⟩
  neg_mem' := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨-z,by simpa [indexSum,Finset.sum_neg_distrib] using hz,ctx.lift_neg z⟩

def straighten (x : E) : Fin d → ℝ :=
  x.1 - ((∑ i, x.1 i) / ∑ i, ctx.u i) • ctx.u

theorem straighten_lift (z : Z) (hz : indexSum z = 0) :
    ctx.straighten (ctx.liftAddress z) = fun i => (z i : ℝ) := by
  let a := (psi ctx.v z / psiR ctx.v ctx.u)
  have t : (∑ i, (ctx.liftAddress z).1 i) / (∑ i, ctx.u i) = -a := by
    apply (div_eq_iff ctx.u_sum_ne_zero).mpr
    have q : ∑ i, (z i : ℝ) = 0 := by exact_mod_cast (show ∑ i, z i = 0 from hz)
    change (∑ i, ((z i : ℝ) - a * ctx.u i)) = _
    rw [Finset.sum_sub_distrib,q,← Finset.mul_sum,neg_mul,zero_sub]
  rw [straighten,t,neg_smul,sub_neg_eq_add]
  exact sub_add_cancel _ _

theorem lattice_closed : IsClosed (ctx.lattice : Set (E)) := by
  choose f h e using fun x : ctx.lattice => (show ∃ z : Z, indexSum z = 0 ∧ ctx.liftAddress z = x.val
    from x.property)
  have embed : IsClosedEmbedding (fun z : Z => fun i => (z i : ℝ)) :=
    IsClosedEmbedding.piMap (fun _ => Int.isClosedEmbedding_coe_real)
  have cont : Continuous f := by
    apply embed.isInducing.continuous_iff.mpr
    have a : (fun z : Z => fun i => (z i : ℝ)) ∘ f = ctx.straighten ∘ Subtype.val := by
      funext z
      exact (ctx.straighten_lift _ (h z)).symm.trans (congrArg ctx.straighten (e z))
    rw [a]
    have c : Continuous ctx.straighten := by unfold straighten; fun_prop
    exact c.comp continuous_subtype_val
  have i : Function.Injective f := by
    intro x y eq
    exact Subtype.ext ((e x).symm.trans ((congrArg ctx.liftAddress eq).trans (e y)))
  have : DiscreteTopology ctx.lattice := DiscreteTopology.of_continuous_injective cont i
  exact AddSubgroup.isClosed_of_discrete

theorem phase_neg (x : E) : ctx.phase (-x) = -ctx.phase x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← phase_add,neg_add_cancel]
  exact Prod.ext (by simp [phase,proj,psiR]) rfl

def periods : AddSubgroup (E) where
  carrier := ctx.phase ⁻¹' (ctx.lattice : Set (E))
  zero_mem' := by
    change ctx.phase 0 ∈ ctx.lattice
    rw [ctx.phase_id (by simp [psiR])]
    exact ctx.lattice.zero_mem
  add_mem' := fun {x y} hx hy => show ctx.phase (x+y) ∈ ctx.lattice by
    rw [phase_add]; exact ctx.lattice.add_mem hx hy
  neg_mem' := fun {x} hx => show ctx.phase (-x) ∈ ctx.lattice by
    rw [phase_neg]; exact ctx.lattice.neg_mem hx

instance closed_periods : IsClosed (ctx.periods : Set (E)) := ctx.lattice_closed.preimage ctx.phase_cont

abbrev GroupSpace := (E) ⧸ ctx.periods
def project : (E) →+ ctx.GroupSpace := QuotientAddGroup.mk' ctx.periods
theorem project_cont : Continuous ctx.project := QuotientAddGroup.continuous_mk

theorem project_eq (x y : E) :
    ctx.project x = ctx.project y ↔ ∃ z : Z, indexSum z = 0 ∧
      ctx.liftAddress z = ctx.phase x - ctx.phase y := by
  rw [← sub_eq_zero,← map_sub ctx.project x y]
  change QuotientAddGroup.mk' ctx.periods (x-y) = 0 ↔ _
  rw [← AddMonoidHom.mem_ker,QuotientAddGroup.ker_mk']
  change ctx.phase (x-y) ∈ ctx.lattice ↔ _
  rw [sub_eq_add_neg,phase_add,phase_neg,← sub_eq_add_neg]
  rfl

theorem tick_same (i j : Fin d) : ctx.project (ctx.tick i) = ctx.project (ctx.tick j) := by
  apply (ctx.project_eq _ _).mpr
  refine ⟨Pi.single i 1 - Pi.single j 1,by simp [indexSum,Finset.sum_sub_distrib,Pi.single_apply],?_⟩
  rw [lift_sub,ctx.phase_id (psiR_proj _ _ _ ctx.huv),ctx.phase_id (psiR_proj _ _ _ ctx.huv)]
  rfl

theorem project_lift (z : Z) (j : Fin d) :
    ctx.project (ctx.liftAddress z) = indexSum z • ctx.project (ctx.tick j) := by
  have mul (m : ℤ) : ctx.liftAddress (m • (Pi.single j 1 : Z)) = m • ctx.tick j := by
    let f : (Z) →+ (E) := ⟨⟨ctx.liftAddress,ctx.lift_zero⟩,ctx.lift_add⟩
    exact map_zsmul f m _
  rw [← map_zsmul ctx.project (indexSum z) (ctx.tick j),← mul,project_eq]
  refine ⟨z - indexSum z • (Pi.single j 1 : Z),?_,?_⟩
  · simp [indexSum,Finset.sum_sub_distrib,Pi.single_apply,mul_ite]
  · rw [lift_sub,ctx.phase_id (psiR_proj _ _ _ ctx.huv),ctx.phase_id (psiR_proj _ _ _ ctx.huv)]

theorem project_phase (x : E) : ctx.project (ctx.phase x) = ctx.project x :=
  (ctx.project_eq _ _).mpr ⟨0,by simp [indexSum],by rw [ctx.phase_id (ctx.phase_plane x),sub_self,ctx.lift_zero]⟩

theorem project_onto (σ : ℕ → F.ι) : ctx.project '' ctx.region σ = Set.univ := by
  apply Set.eq_univ_of_forall
  intro g
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective ctx.periods g
  obtain ⟨a,i,t,r⟩ := ctx.all_ranks σ _ (ctx.phase_plane x) 0
  refine ⟨_,Set.mem_iUnion.mpr ⟨i,t⟩,?_⟩
  change ctx.project (ctx.phase x - ctx.liftAddress a) = ctx.project x
  rw [map_sub,project_phase,project_lift _ _ i,r,zero_smul ℤ (ctx.project (ctx.tick i)),sub_zero]

instance compact_groupSpace : CompactSpace ctx.GroupSpace := by
  let σ : ℕ → F.ι := fun _ => Classical.arbitrary _
  have c : IsCompact (ctx.region σ) := isCompact_iUnion (fun i => ctx.compact_subtile σ i)
  exact ⟨ctx.project_onto σ ▸ (c.image ctx.project_cont)⟩

theorem dense_translation (j : Fin d) :
    DenseRange (fun m : ℤ => m • ctx.project (ctx.tick j)) := by
  intro g
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective ctx.periods g
  let σ : ℕ → F.ι := fun _ => Classical.arbitrary _
  obtain ⟨B,_,bound⟩ := ctx.approximate_cover
  choose a i q h using bound σ 0 (ctx.phase x) (ctx.phase_plane x)
  let y (n : ℕ) := ctx.liftAddress (a n) + q n
  have lim : Tendsto y atTop (𝓝 (ctx.phase x)) := by
    change Tendsto (fun n => ((y n).1,(y n).2)) atTop (𝓝 ((ctx.phase x).1,(ctx.phase x).2))
    apply Tendsto.prodMk_nhds
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      obtain ⟨C,hc,le⟩ := ctx.hnorm_coercive
      have t := ((tendsto_pow_atTop_nhds_zero_of_lt_one ctx.hnu0 ctx.hnu1).mul_const B).const_mul C
      rw [zero_mul,mul_zero] at t
      exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
        (le _).trans (mul_le_mul_of_nonneg_left (h n).2.2.2 hc)) t
    · exact read_converges F.mat (fun n => (h n).2.2.1)
  change ctx.project x ∈ _
  rw [← ctx.project_phase x]
  refine mem_closure_of_tendsto ((ctx.project_cont.tendsto (ctx.phase x)).comp lim)
    (Eventually.of_forall fun n => ?_)
  obtain ⟨w,_,e⟩ := (h n).2.1
  exact ⟨indexSum (a n+w),by change _ = ctx.project (ctx.liftAddress (a n) + q n)
                             rw [← e,← lift_add,ctx.project_lift _ j]⟩
end
end PisotSpec.AdelicSadic.SadicGeomContext
