/- Ravel Project, various models
All-level set equation for Dan Rust's windows on the joint adelic space.
The prefix in both coordinates is the same occurrence. -/
import Foundations.Substitutions.AdelicSadic.Windows
namespace PisotSpec.AdelicSadic
open Filter Topology Matrix Subst
noncomputable section
attribute [local instance] discrete_residue
variable {d : ℕ} [NeZero d] {F : Family d}

def Step (F : Family d) (σ : ℕ → F.ι) (n : ℕ) (i : Fin d) :=
  {e : Fin d × List (Fin d) // e.2 ++ [i] <+: segWord F σ 0 n e.1}

instance finiteStep (σ : ℕ → F.ι) (n : ℕ) (i : Fin d) : Finite (Step F σ n i) := by
  let f (j : Fin d) (r : Fin (segWord F σ 0 n j).length) := (j,(segWord F σ 0 n j).take r)
  have h : Set.Finite {e : Fin d × List (Fin d) | e.2 ++ [i] <+: segWord F σ 0 n e.1} := by
    apply (Set.finite_iUnion (fun j => Set.finite_range (f j))).subset
    rintro ⟨j,p⟩ (hp : p ++ [i] <+: segWord F σ 0 n j)
    have l := hp.length_le
    simp at l
    have t := List.prefix_iff_eq_take.mp ((List.prefix_append p [i]).trans hp)
    exact Set.mem_iUnion.mpr ⟨j,⟨⟨p.length,by omega⟩,Prod.ext rfl t.symm⟩⟩
  exact h

namespace SadicGeomContext
variable (ctx : SadicGeomContext d F)

theorem branch_cont (n : ℕ) (p : List (Fin d)) : Continuous (ctx.branch n p) := by
  have h : Continuous (expand F.mat n) :=
    (LinearMap.continuous_of_finiteDimensional _).prodMap (continuous_act F.mat n)
  exact h.add continuous_const

theorem branch_inj (n : ℕ) (p : List (Fin d)) : Function.Injective (ctx.branch n p) := by
  intro x y h
  have e := add_right_cancel h
  exact (expand_embedding F.mat F.nonsingular n).injective e

theorem tail_split (σ : ℕ → F.ι) (n m : ℕ) (i : Fin d) :
    ctx.tailSet σ i (n+m) =
    ⋃ e : Step F σ n i, ctx.branch n e.val.2 ''
      ctx.tailSet (fun k => σ (n+k)) e.val.1 m := by
  ext x
  constructor
  · intro h
    obtain ⟨j,hj,hx⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.add_assoc] at hx
    obtain ⟨a,p,hp,y,hy,e⟩ := (ctx.finiteTile_add σ n (m+t) i x).mp hx
    exact Set.mem_iUnion.mpr ⟨⟨(a,p),hp⟩,y,Set.mem_iUnion₂.mpr
      ⟨m+t,Nat.le_add_right _ _,hy⟩,e⟩
  · intro h
    obtain ⟨e,y,hy,rfl⟩ := Set.mem_iUnion.mp h
    obtain ⟨t,ht,h⟩ := Set.mem_iUnion₂.mp hy
    exact Set.mem_iUnion₂.mpr ⟨n+t,Nat.add_le_add_left ht _,
      (ctx.finiteTile_add σ n t i _).mpr ⟨e.val.1,e.val.2,e.property,y,h,rfl⟩⟩

theorem closed_tail_split (σ : ℕ → F.ι) (n m : ℕ) (i : Fin d) :
    closure (ctx.tailSet σ i (n+m)) =
    ⋃ e : Step F σ n i, ctx.branch n e.val.2 ''
      closure (ctx.tailSet (fun k => σ (n+k)) e.val.1 m) := by
  rw [ctx.tail_split,closure_iUnion_of_finite]
  refine Set.iUnion_congr fun e => ?_
  apply Set.Subset.antisymm
  · exact closure_minimal (Set.image_mono subset_closure)
      ((ctx.compact_tail _ _ _).image (ctx.branch_cont _ _)).isClosed
  · rintro _ ⟨x,hx,rfl⟩; exact mem_closure_image (ctx.branch_cont _ _).continuousAt hx

theorem set_equation (σ : ℕ → F.ι) (n : ℕ) (i : Fin d) :
    ctx.subtile σ i =
    ⋃ e : Step F σ n i, ctx.branch n e.val.2 ''
      ctx.subtile (fun k => σ (n+k)) e.val.1 := by
  ext x
  let T (e : Step F σ n i) (m : ℕ) := closure (ctx.tailSet (fun k => σ (n+k)) e.val.1 m)
  constructor
  · intro h
    have often : ∃ᶠ m : ℕ in atTop, ∃ e : Step F σ n i, x ∈ ctx.branch n e.val.2 '' T e m := by
      apply Frequently.of_forall
      intro m
      have hm := Set.mem_iInter.mp h (n+m)
      rw [ctx.closed_tail_split] at hm
      exact Set.mem_iUnion.mp hm
    obtain ⟨e,he⟩ := frequently_exists.mp often
    refine Set.mem_iUnion.mpr ⟨e,?_⟩
    change x ∈ ctx.branch n e.val.2 '' ⋂ m, T e m
    rw [Set.InjOn.image_iInter_eq (ctx.branch_inj n e.val.2).injOn]
    apply Set.mem_iInter.mpr
    intro m
    obtain ⟨t,ht,hx⟩ := frequently_atTop.mp he m
    exact Set.image_mono (closure_mono (ctx.tail_anti _ _ ht)) hx
  · intro h
    obtain ⟨e,y,hy,rfl⟩ := Set.mem_iUnion.mp h
    apply Set.mem_iInter.mpr
    intro m
    apply closure_mono (ctx.tail_anti σ i (Nat.le_add_left m n))
    rw [ctx.closed_tail_split]
    exact Set.mem_iUnion.mpr ⟨e,y,Set.mem_iInter.mp hy m,rfl⟩

theorem subtile_residue (σ : ℕ → F.ι) (n : ℕ) (i : Fin d)
    {x : Ambient F.mat} (hx : x ∈ ctx.subtile σ i) :
    ∃ e : Step F σ n i, read F.mat n x.2 = residue F.mat n (ab e.val.2) := by
  rw [ctx.set_equation σ n i] at hx
  obtain ⟨e,y,_,rfl⟩ := Set.mem_iUnion.mp hx
  have z := (act_range F.mat F.nonsingular n (act F.mat n y.2)).mp ⟨_,rfl⟩
  refine ⟨e,?_⟩
  change read F.mat n (act F.mat n y.2 + diagonal F.mat (ab e.val.2)) = _
  rw [map_add,z,zero_add,read_diag]
end SadicGeomContext
end
end PisotSpec.AdelicSadic
