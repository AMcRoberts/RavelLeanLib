/- Ravel Project, various models
Dan Rust and Claude, Theorem A(3). A point covered by exactly one
closed tile lies in its relative interior by local finiteness. -/
import Foundations.Substitutions.AdelicSadic.Volumes
namespace PisotSpec.AdelicSadic.SadicGeomContext
open Matrix MeasureTheory Filter Topology Subst
open scoped ENNReal
noncomputable section
attribute [local instance] discrete_residue
variable {d : ℕ} [NeZero d] {F : Family d} (ctx : SadicGeomContext d F)
local notation "E" => Ambient F.mat
local notation "Z" => Fin d → ℤ
local notation "law" => adelicVolume F.mat F.nonsingular

theorem phase_cont : Continuous ctx.phase :=
  (ctx.proj_continuous.comp continuous_fst).prodMk continuous_snd

theorem phase_zero : ctx.liftAddress 0 = 0 := ctx.lift_zero

theorem phase_id {x : E} (hx : psiR ctx.v x.1 = 0) : ctx.phase x = x := by
  refine Prod.ext ?_ rfl
  change proj _ _ _ = _
  simp only [proj,hx,zero_div,zero_smul,sub_zero]

theorem unique_interior (σ : ℕ → F.ι) (h : ℝ) (x : E) (p : (Z) × Fin d)
    (only : ∀ q, ctx.coversAt σ h (ctx.phase x) q → q = p) :
    ∀ᶠ y in 𝓝 x, ctx.coversAt σ h (ctx.phase y) p := by
  let S := {q : (Z) × Fin d | Gamma ctx.v h q.1 q.2 ∧ ∃ w ∈ ctx.subtile σ q.2,
        ctx.normH ((ctx.liftAddress q.1 + w).1 - (ctx.phase x).1) ≤ 1}
  have finite : S.Finite := ctx.locally_finite σ h _ _
  have close : ∀ᶠ y in 𝓝 x, ctx.normH ((ctx.phase y).1 - (ctx.phase x).1) < 1 := by
    have c := ctx.hnorm_cont.comp ((continuous_fst.comp ctx.phase_cont).sub
      (continuous_const (y := (ctx.phase x).1)))
    exact c.continuousAt.eventually (gt_mem_nhds (by simp [ctx.hnorm_zero]))
  have other : ∀ᶠ y in 𝓝 x, ∀ q ∈ S, ctx.coversAt σ h (ctx.phase y) q → q = p := by
    apply (eventually_all_finite finite).mpr
    intro q hq
    by_cases eq : q = p
    · exact Eventually.of_forall fun _ _ => eq
    have miss : ctx.phase x - ctx.liftAddress q.1 ∉ ctx.subtile σ q.2 :=
      fun a => eq (only q ⟨hq.1,a⟩)
    have c := ctx.phase_cont.sub (continuous_const (y := ctx.liftAddress q.1))
    have t := c.continuousAt.eventually ((ctx.compact_subtile σ q.2).isClosed.isOpen_compl.mem_nhds miss)
    exact t.mono fun _ a b => (a b.2).elim
  filter_upwards [close,other] with y hy ho
  obtain ⟨z,i,g,t⟩ := ctx.covering σ h _ (ctx.phase_plane y)
  have mem : (z,i) ∈ S := by
    refine ⟨g,_,t,?_⟩
    change ctx.normH ((ctx.liftAddress z + (ctx.phase y - ctx.liftAddress z)).1 - _) ≤ _
    rw [add_sub_cancel]
    exact hy.le
  have e := ho _ mem ⟨g,t⟩
  exact e ▸ (show ctx.coversAt σ h (ctx.phase y) (z,i) from ⟨g,t⟩)

theorem phase_boundary_null (hd : 2 ≤ d) (hv : ctx.v = F.ell) (σ : ℕ → F.ι)
    (i : Fin d) : (law) (frontier (ctx.phase ⁻¹' ctx.subtile σ i)) = 0 := by
  refine measure_mono_null ?_ (ae_iff.mp (ctx.unique_ae hd hv σ))
  intro x hx unique
  have closed := (ctx.compact_subtile σ i).isClosed.preimage ctx.phase_cont
  have mem := hx.1
  rw [closed.closure_eq] at mem
  have g : Gamma ctx.v 0 0 i := by simp [Gamma,psi,ctx.hv_pos i]
  have h : ctx.coversAt σ 0 (ctx.phase x) (0,i) := ⟨g, by
    change ctx.phase x - ctx.liftAddress 0 ∈ ctx.subtile σ i
    simpa [ctx.lift_zero] using (show ctx.phase x ∈ ctx.subtile σ i from mem)⟩
  apply hx.2
  rw [mem_interior_iff_mem_nhds]
  have t := ctx.unique_interior σ 0 x (0,i) (fun q e => (unique 0).unique e h)
  filter_upwards [t] with y hy
  simpa [ctx.lift_zero] using (show ctx.phase y - ctx.liftAddress 0 ∈ ctx.subtile σ i from hy.2)

/-- Relative boundary inside the contracting plane times the completion. -/
def internalBoundary (s : Set (E)) :=
  {x : E | psiR ctx.v x.1 = 0 ∧ x ∈ frontier (ctx.phase ⁻¹' s)}

theorem boundary_null (hd : 2 ≤ d) (hv : ctx.v = F.ell) (σ : ℕ → F.ι) (i : Fin d) :
    (law) (ctx.prism (ctx.internalBoundary (ctx.subtile σ i)) 0 1) = 0 := by
  apply measure_mono_null _ (ctx.phase_boundary_null hd hv σ i)
  intro x h
  have closed := (ctx.compact_subtile σ i).isClosed.preimage ctx.phase_cont
  have t := h.2.2.2
  have mem := t.1
  rw [closed.closure_eq,Set.mem_preimage,ctx.phase_id (ctx.phase_plane x)] at mem
  refine ⟨closed.closure_eq.symm ▸ (show x ∈ ctx.phase ⁻¹' ctx.subtile σ i from mem),?_⟩
  intro hx
  apply t.2
  rw [mem_interior_iff_mem_nhds] at hx ⊢
  let z := x - ctx.phase x
  have ez : z + ctx.phase x = x := sub_add_cancel _ _
  have zero : ctx.phase z = 0 := by
    have e := ctx.phase_add z (ctx.phase x)
    rw [ez,ctx.phase_id (ctx.phase_plane x)] at e
    exact add_right_cancel (e.symm.trans (zero_add _).symm)
  have cont : Continuous (fun y : E => z + y) := continuous_const.add continuous_id
  have ev := cont.continuousAt (x := ctx.phase x) (show ctx.phase ⁻¹' ctx.subtile σ i ∈ 𝓝 (z+ctx.phase x)
    by rwa [ez])
  filter_upwards [ev] with y hy
  change ctx.phase (z+y) ∈ ctx.subtile σ i at hy
  rwa [ctx.phase_add,zero,zero_add] at hy

end
end PisotSpec.AdelicSadic.SadicGeomContext
