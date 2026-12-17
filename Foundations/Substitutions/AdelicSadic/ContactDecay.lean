/- Ravel Project, various models
Sum the overlap-volume inequality over all contacts. Keep each pair of
occurrence indices, including when other pairs give the same contact. -/
import Foundations.Substitutions.AdelicSadic.ContactLoss
namespace PisotSpec.AdelicSadic.SadicGeomContext
open Matrix MeasureTheory Subst Filter Topology
noncomputable section
attribute [local instance] discrete_residue
variable {d : ℕ} [NeZero d] {F : Family d} (ctx : SadicGeomContext d F)
local notation "E" => Ambient F.mat

open Classical in
def contribution (σ : ℕ → F.ι) (n : ℕ) (p : Contact d) (r : ℕ × ℕ) (o : Contact d) : Set (E) :=
  if ctx.childGeom σ n p r.1 r.2 = geom ctx.v o then ctx.piece σ n p r.1 else ∅

theorem contribution_compact (σ : ℕ → F.ι) (n : ℕ) (p : Contact d) (r : ℕ × ℕ) (o : Contact d) :
    IsCompact (ctx.contribution σ n p r o) := by
  unfold contribution
  split
  · exact (ctx.meet_compact _ _).image (ctx.branch_cont _ _)
  · exact isCompact_empty

theorem meet_bound (σ : ℕ → F.ι) (n : ℕ) (o : Contact d) (ho : o ∈ ctx.contacts) :
    ctx.area (ctx.meet σ o) ≤
      ∑ p ∈ ctx.contacts, ∑ r ∈ pairs F σ n p, ctx.area (ctx.contribution σ n p r o) := by
  let U p := ⋃ r ∈ pairs F σ n p, ctx.contribution σ n p r o
  have comp (p) : IsCompact (U p) :=
    (pairs F σ n p).finite_toSet.isCompact_biUnion (fun r _ => ctx.contribution_compact σ n p r o)
  have sub : ctx.meet σ o ⊆ ⋃ p ∈ ctx.contacts, U p := by
    intro x hx
    obtain ⟨p,hp,j,hj,k,hk,e,t⟩ := ctx.lift_contact σ n o ho x hx
    exact Set.mem_iUnion₂.mpr ⟨p,hp,Set.mem_iUnion₂.mpr
      ⟨(j,k),Finset.mem_product.mpr ⟨hj,hk⟩,by simpa [contribution,e] using t⟩⟩
  refine (ctx.area_mono sub (ctx.contacts.finite_toSet.isCompact_biUnion
    (fun p _ => comp p))).trans ?_
  exact (ctx.area_union ctx.contacts U).trans (Finset.sum_le_sum fun p _ => ctx.area_union _ _)

theorem cost_per_pair (σ : ℕ → F.ι) (n : ℕ) (p : Contact d) (r : ℕ × ℕ) :
    (∑ o ∈ ctx.contacts, ctx.wt o * ctx.area (ctx.contribution σ n p r o)) ≤
      ctx.unpaid (ctx.childGeom σ n p r.1 r.2) *
        ((F.beta^n)⁻¹ * ctx.area (ctx.meet (fun k => σ (n+k)) p)) := by
  classical
  let c := ctx.childGeom σ n p r.1 r.2
  have miss (o) (e : c ≠ geom ctx.v o) : ctx.area (ctx.contribution σ n p r o) = 0 := by
    rw [contribution,if_neg e,area,show ctx.prism ∅ 0 1 = ∅ by ext; simp [prism]]
    simp
  by_cases hit : ∃ o ∈ ctx.contacts, c = geom ctx.v o
  · obtain ⟨o,ho,e⟩ := hit
    rw [Finset.sum_eq_single_of_mem o ho]
    · have nc := (ctx.mem_contacts.mp ho).2.1
      change _ ≤ ctx.unpaid c * _
      rw [contribution,if_pos e,e,unpaid,if_neg nc,piece,ctx.area_branch _ _ (ctx.meet_compact _ _)]
      exact le_rfl
    · intro q _ ne
      rw [miss q (fun h => ne (ctx.geom_inj (h.symm.trans e))),mul_zero]
  · rw [Finset.sum_eq_zero (fun o ho => by rw [miss o (fun h => hit ⟨o,ho,h⟩),mul_zero])]
    exact mul_nonneg (ctx.unpaid_nonneg _) (mul_nonneg (inv_nonneg.mpr
      (pow_pos ctx.hβ_pos n).le) (ctx.area_nonneg _))

def doubleMass (σ : ℕ → F.ι) :=
  ∑ o ∈ ctx.contacts, ctx.wt o * ctx.area (ctx.meet σ o)

theorem doubleMass_nonneg (σ : ℕ → F.ι) : 0 ≤ ctx.doubleMass σ :=
  Finset.sum_nonneg fun _ ho => mul_nonneg (ctx.wt_pos ho).le (ctx.area_nonneg _)

theorem doubleMass_bound : ∃ C : ℝ, ∀ σ : ℕ → F.ι, ctx.doubleMass σ ≤ C := by
  obtain ⟨B,h⟩ := ctx.area_uniform
  refine ⟨∑ o ∈ ctx.contacts, ctx.wt o * B, fun σ => Finset.sum_le_sum fun o ho => ?_⟩
  exact mul_le_mul_of_nonneg_left
    ((ctx.area_mono (fun _ hx => hx.1) (ctx.compact_subtile σ o.1)).trans (h σ o.1))
    (ctx.wt_pos ho).le

theorem doubleMass_contracts (hd : 2 ≤ d) (hv : ctx.v = F.ell) :
    ∃ N : ℕ, ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ σ : ℕ → F.ι,
      ctx.doubleMass σ ≤ q * ctx.doubleMass (fun k => σ (N+k)) := by
  obtain ⟨N,q,hq,lt,loss⟩ := ctx.uniform_loss hd hv
  refine ⟨N,q,hq,lt,fun σ => ?_⟩
  unfold doubleMass
  refine (Finset.sum_le_sum (s := ctx.contacts) fun o ho =>
    mul_le_mul_of_nonneg_left (ctx.meet_bound σ N o ho) (ctx.wt_pos ho).le).trans ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun r _ => ctx.cost_per_pair σ N p r).trans ?_
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (loss σ p hp) (mul_nonneg
    (inv_nonneg.mpr (pow_pos ctx.hβ_pos N).le) (ctx.area_nonneg _))).trans ?_
  have hb := (pow_pos ctx.hβ_pos N).ne'
  apply le_of_eq
  field_simp

theorem doubleMass_zero (hd : 2 ≤ d) (hv : ctx.v = F.ell) (σ : ℕ → F.ι) :
    ctx.doubleMass σ = 0 := by
  obtain ⟨N,q,hq,lt,loss⟩ := ctx.doubleMass_contracts hd hv
  obtain ⟨C,b⟩ := ctx.doubleMass_bound
  have ub (j : ℕ) (τ : ℕ → F.ι) : ctx.doubleMass τ ≤ q^j*C := by
    induction j generalizing τ with
    | zero => simpa using b τ
    | succ j ih =>
      rw [pow_succ',mul_assoc]
      exact (loss τ).trans (mul_le_mul_of_nonneg_left (ih _) hq)
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one hq lt).mul_const C
  rw [zero_mul] at lim
  exact le_antisymm (ge_of_tendsto' lim (fun j => ub j σ)) (ctx.doubleMass_nonneg σ)

theorem contact_null (hd : 2 ≤ d) (hv : ctx.v = F.ell) (σ : ℕ → F.ι)
    (o : Contact d) (ov : IsOverlap ctx.v (geom ctx.v o))
    (bad : ¬ coincident (geom ctx.v o)) :
    adelicVolume F.mat F.nonsingular (ctx.prism (ctx.meet σ o) 0 1) = 0 := by
  by_cases h : (ctx.meet σ o).Nonempty
  · have ho := (ctx.mem_contacts (o := o)).mpr ⟨ov,bad,σ,h⟩
    have le := Finset.single_le_sum (s := ctx.contacts)
      (f := fun r => ctx.wt r * ctx.area (ctx.meet σ r))
      (fun _ h => mul_nonneg (ctx.wt_pos h).le (ctx.area_nonneg _)) ho
    change _ ≤ ctx.doubleMass σ at le
    rw [ctx.doubleMass_zero hd hv] at le
    exact (measureReal_eq_zero_iff (ctx.prism_finite (ctx.meet_compact σ o))).mp
      (le_antisymm (nonpos_of_mul_nonpos_right le (ctx.wt_pos ho)) (ctx.area_nonneg _))
  · rw [Set.not_nonempty_iff_eq_empty.mp h,show ctx.prism ∅ 0 1 = ∅ by ext; simp [prism],measure_empty]
end
end PisotSpec.AdelicSadic.SadicGeomContext
