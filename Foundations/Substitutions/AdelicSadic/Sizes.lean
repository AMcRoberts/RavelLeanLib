/- Ravel Project, various models
Dan Rust and Claude, Theorem A(2). Occurrence-indexed equations and
the common Perron recurrence in adelic volume. -/
import Foundations.Substitutions.AdelicSadic.Mean
namespace PisotSpec.AdelicSadic.SadicGeomContext
open Matrix MeasureTheory Filter Topology Subst
open scoped ENNReal
noncomputable section
attribute [local instance] discrete_residue
variable {d : ℕ} [NeZero d] {F : Family d} (ctx : SadicGeomContext d F)
local notation "E" => Ambient F.mat
local notation "law" => adelicVolume F.mat F.nonsingular
lemma sum_fin_count_eq_count {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    (∑ k : Fin l.length, if l[k] = a then (1 : ℝ) else 0) = (l.count a : ℝ) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    dsimp only [List.length_cons]
    rw [Fin.sum_univ_succ, List.count_cons]
    have hsum : (∑ i : Fin xs.length, if (x :: xs)[i.succ] = a then (1 : ℝ) else 0) =
        (xs.count a : ℝ) :=
      (Finset.sum_congr rfl (fun _ _ => rfl)).trans ih
    rw [hsum]
    change (if x = a then (1 : ℝ) else 0) + (xs.count a : ℝ) =
      ((xs.count a + if x == a then 1 else 0 : ℕ) : ℝ)
    by_cases hxa : x = a
    · simp [hxa]; ring
    · simp [hxa]

abbrev Occ (F : Family d) (σ : ℕ → F.ι) (n : ℕ) :=
  Σ j : Fin d, Fin (segWord F σ 0 n j).length

def fragment (σ : ℕ → F.ι) (n : ℕ) (i : Fin d) (o : Occ F σ n) : Set (E) :=
  let W := segWord F σ 0 n o.1
  if W[o.2] = i then
    ctx.branch n (W.take o.2) '' ctx.subtile (fun k => σ (n+k)) o.1
  else ∅

theorem fragment_compact (σ : ℕ → F.ι) (n : ℕ) (i : Fin d) (o : Occ F σ n) :
    IsCompact (ctx.fragment σ n i o) := by
  simp only [fragment]
  split
  · exact (ctx.compact_subtile _ _).image (ctx.branch_cont _ _)
  · exact isCompact_empty

theorem fragments (σ : ℕ → F.ι) (n : ℕ) (i : Fin d) :
    ctx.subtile σ i = ⋃ o, ctx.fragment σ n i o := by
  rw [ctx.set_equation σ n i]
  ext x
  constructor
  · intro h
    obtain ⟨⟨⟨j,p⟩,hp⟩,hx⟩ := Set.mem_iUnion.mp h
    obtain ⟨t,ht,e,f⟩ := step_position (w := segWord F σ 0 n j) (p := p) (a := i) hp
    refine Set.mem_iUnion.mpr ⟨⟨j,⟨t,ht⟩⟩,?_⟩
    simp only [fragment,Fin.getElem_fin,e,if_true,f]
    exact hx
  · intro h
    obtain ⟨⟨j,t⟩,hx⟩ := Set.mem_iUnion.mp h
    simp only [fragment] at hx
    split at hx
    · rename_i he
      have h : (segWord F σ 0 n j).take t.val ++ [i] <+: segWord F σ 0 n j := by
        subst i
        simpa only [List.take_succ_eq_append_getElem t.isLt,Fin.getElem_fin] using
          List.take_prefix (t.val+1) (segWord F σ 0 n j)
      exact Set.mem_iUnion.mpr ⟨⟨(j,_),h⟩,hx⟩
    · exact hx.elim

def sizes (σ : ℕ → F.ι) (i : Fin d) := ctx.area (ctx.subtile σ i)

theorem sum_fragments (σ : ℕ → F.ι) (n : ℕ) (i : Fin d) :
    (∑ o, ctx.area (ctx.fragment σ n i o)) =
      (F.beta^n)⁻¹ * (realPower F.mat n *ᵥ ctx.sizes (fun k => σ (n+k))) i := by
  rw [Fintype.sum_sigma,Matrix.mulVec,dotProduct,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  let W := segWord F σ 0 n j
  let t := ctx.sizes (fun k => σ (n+k)) j
  have cnt : (realPower F.mat n) i j = (W.count i : ℝ) := by
    have e := congrFun (segWord_ab F σ 0 n j) i
    have a : (W.count i : ℤ) = (F.mat^n) i j := by
      change ab W i = _
      rw [show ab W i = _ from e]
      simp [Matrix.mulVec,dotProduct,Pi.single_apply]
    change (((F.mat^n) i j : ℤ) : ℝ) = _
    exact_mod_cast a.symm
  rw [cnt,← sum_fin_count_eq_count,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases e : W[r] = i
  · simp only [fragment,W] at e ⊢
    rw [if_pos e,if_pos e,one_mul,ctx.area_branch _ _ (ctx.compact_subtile _ _)]
    rfl
  · simp only [fragment,W] at e ⊢
    rw [if_neg e,if_neg e,zero_mul,mul_zero,area,show ctx.prism ∅ 0 1 = ∅ by ext; simp [prism]]
    simp

theorem sizes_relation (hd : 2 ≤ d) (hv : ctx.v = F.ell) (σ : ℕ → F.ι) (n : ℕ) :
    ctx.sizes σ = (F.beta^n)⁻¹ • (realPower F.mat n *ᵥ ctx.sizes (fun k => σ (n+k))) := by
  let y := ctx.sizes (fun k => σ (n+k))
  have le (i : Fin d) : ctx.sizes σ i ≤ (F.beta^n)⁻¹ * (realPower F.mat n *ᵥ y) i := by
    unfold y; rw [← ctx.sum_fragments σ n i,sizes,ctx.fragments σ n i]
    simpa using ctx.area_union Finset.univ (ctx.fragment σ n i)
  have ht : (∑ i, ctx.v i * ((F.beta^n)⁻¹ * (realPower F.mat n *ᵥ y) i)) = 1 := by
    simp_rw [← mul_assoc,mul_comm (ctx.v _) ((F.beta^n)⁻¹),mul_assoc]
    rw [← Finset.mul_sum]
    change (F.beta^n)⁻¹ * psiR ctx.v _ = _
    rw [ctx.real_height_power,← mul_assoc,inv_mul_cancel₀ (pow_pos ctx.hβ_pos _).ne',one_mul]
    exact ctx.mean_one hd hv _
  funext i
  change ctx.sizes σ i = (F.beta^n)⁻¹ * (realPower F.mat n *ᵥ y) i
  by_contra ne
  have lt := Finset.sum_lt_sum (s := Finset.univ)
    (fun j _ => mul_le_mul_of_nonneg_left (le j) (ctx.hv_pos j).le)
    ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left ((le i).lt_of_ne ne) (ctx.hv_pos i)⟩
  exact (lt.ne ((ctx.mean_one hd hv σ).trans ht.symm))
end
end PisotSpec.AdelicSadic.SadicGeomContext
