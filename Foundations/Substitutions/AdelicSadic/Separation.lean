/- Ravel Project, various models
Nonunit separation by factor complexity. A persistent ambiguity would
give an arithmetic progression of residues over every allowed block.
Two consecutive supertiles have insufficiently many starting positions. -/
import Foundations.Substitutions.AdelicSadic.Minimal
namespace PisotSpec.AdelicSadic.SadicGeomContext
open Matrix Subst Filter Topology
noncomputable section
attribute [local instance] discrete_residue
variable {d : ℕ} [NeZero d] {F : Family d} (ctx : SadicGeomContext d F)
local notation "E" => Ambient F.mat
local notation "Seq" => ℤ → Fin d
local notation "T" => Tracks F

omit [NeZero d] in
theorem distinguish {v : Internal F.mat} (h : v ≠ 0) (C : ℕ) :
    ∃ n : ℕ, Function.Injective (fun i : Fin (C+1) => read F.mat n (i.val • v)) := by
  classical
  have inj : Function.Injective (fun i : ℕ => i • v) := by
    intro i j e
    change i • v = j • v at e
    have strict (a b : ℕ) (lt : a < b) (eq : a • v = b • v) : False := by
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le lt.le
      rw [add_smul] at eq
      exact h (internal_no_torsion F.mat F.nonsingular l (by omega) v
        (add_left_cancel (eq.symm.trans (add_zero _).symm)))
    exact le_antisymm (le_of_not_gt fun t => strict j i t e.symm)
      (le_of_not_gt fun t => strict i j t e)
  let I := Fin (C+1)
  have existsN (p : I × I) : ∃ n, read F.mat n (p.1.val • v) = read F.mat n (p.2.val • v) → p.1 = p.2 := by
    by_contra! bad
    exact (bad 0).2 (Fin.ext (inj (internal_ext F.mat fun n => (bad n).1)))
  choose N hN using existsN
  refine ⟨Finset.univ.sup N,fun i j e => ?_⟩
  exact hN (i,j) (agrees_below F.mat (Finset.le_sup (f := N) (Finset.mem_univ (i,j))) e)

theorem phase_separation (hd : 2 ≤ d) {σ : ℕ → F.ι} {S : Set (T)}
    (mini : Minimal (ctx.subsystem σ) S) (v : E) (hit : ∃ x ∈ S, translate v x ∈ S) :
    v = 0 := by
  classical
  obtain ⟨x,hx,hxv⟩ := hit
  have member := ctx.minimal_translate mini v ⟨x,hx,hxv⟩ x hx
  have placed (k : ℕ) : x.2 0 + k • v ∈ ctx.subtile σ (x.1 0) :=
    ((mini.1.1 (member k)).2.1 0).1
  have realZero : v.1 = 0 := by
    have cp := ctx.compact_subtile σ (x.1 0)
    obtain ⟨z,_,hz⟩ := cp.exists_isMaxOn (ctx.subtile_nonempty σ _) (f := fun z : E => ‖z.1‖)
      continuous_fst.norm.continuousOn
    by_contra ne
    obtain ⟨k,hk⟩ := exists_nat_gt ((‖z.1‖+‖(x.2 0).1‖) / ‖v.1‖)
    rw [div_lt_iff₀ (norm_pos_iff.mpr ne)] at hk
    have t := hz (placed k)
    change ‖(x.2 0).1 + k • v.1‖ ≤ ‖z.1‖ at t
    have b := norm_sub_le ((x.2 0).1 + k • v.1) (x.2 0).1
    rw [add_sub_cancel_left,← Nat.cast_smul_eq_nsmul ℝ k v.1,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at b
    rw [Nat.cast_smul_eq_nsmul] at b
    linarith
  refine Prod.ext realZero ?_
  change v.2 = 0
  by_contra ne
  obtain ⟨C,hC⟩ := ctx.ratios σ
  obtain ⟨n,hn⟩ := distinguish ne C
  obtain ⟨L,pl,hL,bound⟩ := hC n
  let W := Factors x.1 L
  choose t ht using fun u : W => (show ∃ s, blockAt x.1 L s = u.val from u.property)
  have find (u : W) (i : Fin (C+1)) := (mini.1.1 (member i.val)).2.2 (t u) n L hL
  unfold fits at find
  choose r hr using fun a : W × Fin (C+1) => find a.1 a.2
  have inj : Function.Injective r := by
    rintro ⟨u,i⟩ ⟨w,j⟩ e
    have eq := (hr (u,i)).symm.trans ((congrArg (recordAt F σ n L) e).trans (hr (w,j)))
    obtain ⟨fw,fr⟩ := Prod.mk.inj eq
    change List.ofFn (blockAt x.1 L (t u)) = List.ofFn (blockAt x.1 L (t w)) at fw
    rw [ht,ht] at fw
    have uw : u = w := Subtype.ext (List.ofFn_injective fw)
    subst w
    change read F.mat n ((x.2 (t u)).2 + i.val • v.2) =
      read F.mat n ((x.2 (t u)).2 + j.val • v.2) at fr
    rw [map_add,map_add] at fr
    exact Prod.ext rfl (hn (add_left_cancel fr))
  have lower : L < Nat.card W := complexity x.1
    (ctx.subshift_aperiodic hd σ x.1 (mini.1.1 hx).1) L
  have count := (Nat.card_le_card_of_injective r inj).trans bound
  rw [Nat.card_prod,Nat.card_fin] at count
  nlinarith

theorem same_word (hd : 2 ≤ d) {σ : ℕ → F.ι} {S : Set (T)}
    (mini : Minimal (ctx.subsystem σ) S) {x y : T} (hx : x ∈ S) (hy : y ∈ S)
    (e : x.1 = y.1) : x = y := by
  have a := (mini.1.1 hx).2.1
  have b := (mini.1.1 hy).2.1
  rw [← e] at b
  let v := y.2 0 - x.2 0
  have h (t : ℤ) : y.2 t - x.2 t = v := ctx.constant_difference σ x.1 _ _ a b t
  have eq : translate v x = y := Prod.ext e (funext fun t => by
    change x.2 t + v = y.2 t
    rw [← h t,add_sub_cancel])
  have z := ctx.phase_separation hd mini v ⟨x,hx,eq.symm ▸ hy⟩
  rw [z] at eq
  simpa [translate] using eq
end
end PisotSpec.AdelicSadic.SadicGeomContext
