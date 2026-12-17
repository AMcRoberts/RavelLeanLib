/- Ravel Project, various models
The covering and local finiteness clauses of Dan Rust and Claude's
Theorem A(1) on the real contracting plane times the integral completion. -/
import Foundations.Substitutions.AdelicSadic.ApproxCover
namespace PisotSpec.AdelicSadic.SadicGeomContext
open Matrix Subst Filter Topology
noncomputable section
attribute [local instance] discrete_residue
variable {d : ℕ} [NeZero d] {F : Family d} (ctx : SadicGeomContext d F)
local notation "Z" => Fin d → ℤ
local notation "E" => Ambient F.mat

def radius : ℝ := ctx.c₁ / (1-ctx.nu) + ctx.letterBound

theorem subtile_bound (σ : ℕ → F.ι) (i : Fin d) {x : E} (hx : x ∈ ctx.subtile σ i) :
    ctx.normH x.1 ≤ ctx.radius ∧ psiR ctx.v x.1 = 0 := by
  have ht : IsClosed {z : E | ctx.normH z.1 ≤ ctx.radius ∧ psiR ctx.v z.1 = 0} := by
    have hc : Continuous (psiR ctx.v) := by unfold psiR; fun_prop
    exact (isClosed_le (ctx.hnorm_cont.comp continuous_fst) continuous_const).inter
      (isClosed_eq (hc.comp continuous_fst) continuous_const)
  refine closure_minimal (s := ctx.tailSet σ i 0) ?_ ht (Set.mem_iInter.mp hx 0)
  intro z hz
  obtain ⟨N,_,hn⟩ := Set.mem_iUnion₂.mp hz
  exact ctx.finiteTile_bound σ N i hn

def nearby (h : ℝ) (z : Fin d → ℝ) (R : ℝ) :=
  {e : (Z) × Fin d | Gamma ctx.v h e.1 e.2 ∧
    ctx.normH ((ctx.liftAddress e.1).1 - z) ≤ R}

theorem finite_nearby (h : ℝ) (z : Fin d → ℝ) (R : ℝ) :
    (ctx.nearby h z R).Finite :=
  gamma_local_finite ctx.u ctx.v ctx.huv ctx.normH ctx.hnorm_coercive h z R

theorem nearby_of_sum (h : ℝ) (z : Fin d → ℝ) (R : ℝ) (x : Z) (i : Fin d) (q : E)
    (hx : Gamma ctx.v h x i) (hq : ctx.normH q.1 ≤ ctx.radius)
    (close : ctx.normH ((ctx.liftAddress x + q).1 - z) ≤ R) :
    (x,i) ∈ ctx.nearby h z (R + ctx.radius) := by
  refine ⟨hx,?_⟩
  change ctx.normH ((ctx.liftAddress x).1-z) ≤ _
  have e : (ctx.liftAddress x).1-z = ((ctx.liftAddress x+q).1-z) + -q.1 := by
    rw [Prod.fst_add]; abel
  rw [e]
  exact (ctx.hnorm_add _ _).trans (add_le_add close ((ctx.hnorm_neg _).le.trans hq))

theorem locally_finite (σ : ℕ → F.ι) (h : ℝ) (z : Fin d → ℝ) (R : ℝ) :
    {e : (Z) × Fin d | Gamma ctx.v h e.1 e.2 ∧ ∃ q ∈ ctx.subtile σ e.2,
      ctx.normH ((ctx.liftAddress e.1 + q).1-z) ≤ R}.Finite := by
  apply (ctx.finite_nearby h z (R+ctx.radius)).subset
  rintro ⟨x,i⟩ ⟨hx,q,hq,b⟩
  exact ctx.nearby_of_sum h z R x i q hx (ctx.subtile_bound σ i hq).1 b

theorem covering (σ : ℕ → F.ι) (h : ℝ) (z : E) (hz : psiR ctx.v z.1 = 0) :
    ∃ (x : Z) (i : Fin d), Gamma ctx.v h x i ∧ z - ctx.liftAddress x ∈ ctx.subtile σ i := by
  obtain ⟨B,hB,app⟩ := ctx.approximate_cover
  choose x i q good using app σ h z hz
  let y (n : ℕ) := ctx.liftAddress (x n) + q n
  have lim : Tendsto y atTop (𝓝 z) := by
    change Tendsto (fun n => ((y n).1,(y n).2)) atTop (𝓝 (z.1,z.2))
    apply Filter.Tendsto.prodMk_nhds
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      obtain ⟨C,hC,le⟩ := ctx.hnorm_coercive
      have t := ((tendsto_pow_atTop_nhds_zero_of_lt_one ctx.hnu0 ctx.hnu1).mul_const B).const_mul C
      rw [zero_mul,mul_zero] at t
      exact squeeze_zero (fun n => norm_nonneg _) (fun n =>
        (le _).trans (mul_le_mul_of_nonneg_left (good n).2.2.2 hC)) t
    · exact read_converges F.mat (fun n => (good n).2.2.1)
  let S := ctx.nearby h z.1 (B + ctx.radius)
  have fin : Finite S := ctx.finite_nearby h z.1 _
  have hit (n : ℕ) : (x n,i n) ∈ S := by
    obtain ⟨g,u,_,r⟩ := good n
    apply ctx.nearby_of_sum h z.1 B _ _ (q n) g (ctx.finiteTile_bound σ n _ u).1
    exact r.trans (mul_le_of_le_one_left hB (pow_le_one₀ ctx.hnu0 ctx.hnu1.le))
  have f : ∃ᶠ n : ℕ in atTop, ∃ e : S, (x n,i n) = e.val :=
    Frequently.of_forall fun n => ⟨⟨_,hit n⟩,rfl⟩
  obtain ⟨e,he⟩ := frequently_exists.mp f
  refine ⟨e.val.1,e.val.2,e.property.1,Set.mem_iInter.mpr fun m => ?_⟩
  let u := ctx.liftAddress e.val.1
  have l : Tendsto (fun n => y n - u) atTop (𝓝 (z-u)) := lim.sub_const u
  apply mem_closure_iff.mpr
  intro U hu hzU
  have near := l.eventually (hu.mem_nhds hzU)
  obtain ⟨n,hn⟩ := (he.and_eventually ((eventually_ge_atTop m).and near)).exists
  refine ⟨y n-u,hn.2.2,?_⟩
  have ex := congrArg Prod.fst hn.1
  have ei := congrArg Prod.snd hn.1
  change x n = e.val.1 at ex
  change i n = e.val.2 at ei
  change ctx.liftAddress (x n) + q n - ctx.liftAddress e.val.1 ∈ ctx.tailSet σ e.val.2 m
  rw [ex,add_sub_cancel_left,← ei]
  exact Set.mem_iUnion₂.mpr ⟨n,hn.2.1,(good n).2.1⟩

end
end PisotSpec.AdelicSadic.SadicGeomContext
