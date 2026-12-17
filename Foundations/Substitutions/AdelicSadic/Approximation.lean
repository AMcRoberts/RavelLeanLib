/- Ravel Project, various models
Uniform two-sided Hausdorff control in joint real and residue coordinates.
Thus the tail-closure definition gives the actual prefix limit. -/
import Foundations.Substitutions.AdelicSadic.HorizontalTiling
namespace PisotSpec.AdelicSadic.SadicGeomContext
open Filter Topology Subst Matrix
noncomputable section
attribute [local instance] discrete_residue
variable {d : ℕ} [NeZero d] {F : Family d} (ctx : SadicGeomContext d F)
local notation "E" => Ambient F.mat

theorem finite_nonempty (σ : ℕ → F.ι) (i : Fin d) {m : ℕ} (hm : ctx.n₀ ≤ m) :
    (ctx.finiteTile σ m i).Nonempty := by
  obtain ⟨p,r,h⟩ := List.append_of_mem (ctx.hprim σ m hm i i)
  exact ⟨_,ab p,⟨i,p,⟨r,by rw [h]; simp⟩,rfl⟩,rfl⟩

theorem branch_pair (n : ℕ) (p : List (Fin d)) (x y : E)
    (hx : ctx.normH x.1 ≤ ctx.radius ∧ psiR ctx.v x.1 = 0)
    (hy : ctx.normH y.1 ≤ ctx.radius ∧ psiR ctx.v y.1 = 0) :
    ctx.normH ((ctx.branch n p x).1-(ctx.branch n p y).1) ≤
      ctx.nu^n * (2*ctx.radius) ∧
    read F.mat n (ctx.branch n p x).2 = read F.mat n (ctx.branch n p y).2 := by
  constructor
  · rw [branch,branch,Prod.fst_add,Prod.fst_add,add_sub_add_right_eq_sub]
    change ctx.normH (realPower F.mat n *ᵥ x.1 - realPower F.mat n *ᵥ y.1) ≤ _
    rw [← Matrix.mulVec_sub]
    refine (ctx.shrink_plane n _ (by rw [psiR_sub,hx.2,hy.2,sub_self])).trans ?_
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg ctx.hnu0 n)
    rw [sub_eq_add_neg,two_mul]
    exact (ctx.hnorm_add _ _).trans (add_le_add hx.1 ((ctx.hnorm_neg _).le.trans hy.1))
  · have a (w : Internal F.mat) := (act_range F.mat F.nonsingular n (act F.mat n w)).mp ⟨_,rfl⟩
    simp only [branch,Prod.snd_add,expand,Prod.map_snd,map_add,a]

theorem prefix_limit (σ : ℕ → F.ι) (i : Fin d) (n m : ℕ) (hm : ctx.n₀ ≤ m) :
    let near := fun x y : E =>
      ctx.normH (x.1-y.1) ≤ ctx.nu^n * (2*ctx.radius) ∧ read F.mat n x.2 = read F.mat n y.2
    (∀ x ∈ ctx.subtile σ i, ∃ y ∈ ctx.finiteTile σ (n+m) i, near x y) ∧
    (∀ y ∈ ctx.finiteTile σ (n+m) i, ∃ x ∈ ctx.subtile σ i, near x y) := by
  intro near
  constructor
  · intro x hx
    rw [ctx.set_equation σ n i] at hx
    obtain ⟨e,u,hu,rfl⟩ := Set.mem_iUnion.mp hx
    obtain ⟨v,hv⟩ := ctx.finite_nonempty (fun k => σ (n+k)) e.val.1 hm
    exact ⟨_,(ctx.finiteTile_add σ n m i _).mpr ⟨_,_,e.property,v,hv,rfl⟩,
      ctx.branch_pair n e.val.2 u v (ctx.subtile_bound _ _ hu) (ctx.finiteTile_bound _ _ _ hv)⟩
  · intro y hy
    obtain ⟨j,p,hp,v,hv,rfl⟩ := (ctx.finiteTile_add σ n m i y).mp hy
    obtain ⟨u,hu⟩ := ctx.subtile_nonempty (fun k => σ (n+k)) j
    refine ⟨ctx.branch n p u,?_,ctx.branch_pair n p u v (ctx.subtile_bound _ _ hu)
      (ctx.finiteTile_bound _ _ _ hv)⟩
    rw [ctx.set_equation σ n i]
    exact Set.mem_iUnion.mpr ⟨⟨(j,p),hp⟩,u,hu,rfl⟩

theorem uniform_precision (ε : ℝ) (he : 0 < ε) (j : ℕ) :
    ∃ N : ℕ, ∀ σ : ℕ → F.ι, ∀ i, ∀ m ≥ N,
      let near := fun x y : E => ‖x.1-y.1‖ < ε ∧ read F.mat j x.2 = read F.mat j y.2
      (∀ x ∈ ctx.subtile σ i, ∃ y ∈ ctx.finiteTile σ m i, near x y) ∧
      (∀ y ∈ ctx.finiteTile σ m i, ∃ x ∈ ctx.subtile σ i, near x y) := by
  obtain ⟨C,hc,b⟩ := ctx.hnorm_coercive
  have lim := ((tendsto_pow_atTop_nhds_zero_of_lt_one ctx.hnu0 ctx.hnu1).mul_const
    (2*ctx.radius)).const_mul C
  rw [zero_mul,mul_zero] at lim
  obtain ⟨n,hn,lt⟩ := ((eventually_ge_atTop j).and (lim.eventually (gt_mem_nhds he))).exists
  refine ⟨n+ctx.n₀,?_⟩
  intro σ i m hm near
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_assoc]
  have t := ctx.prefix_limit σ i n (ctx.n₀+k) (by omega)
  have close (x y : E) (q : ctx.normH (x.1-y.1) ≤ ctx.nu^n * (2*ctx.radius) ∧
      read F.mat n x.2 = read F.mat n y.2) : near x y :=
    ⟨((b _).trans (mul_le_mul_of_nonneg_left q.1 hc)).trans_lt lt,agrees_below F.mat hn q.2⟩
  constructor
  · intro x hx
    obtain ⟨y,hy,q⟩ := t.1 x hx
    exact ⟨y,hy,close x y q⟩
  · intro y hy
    obtain ⟨x,hx,q⟩ := t.2 y hy
    exact ⟨x,hx,close x y q⟩
end
end PisotSpec.AdelicSadic.SadicGeomContext
