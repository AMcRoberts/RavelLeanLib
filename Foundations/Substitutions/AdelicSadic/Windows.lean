/- Ravel Project, various models
Dan Rust and Claude, common-matrix S-adic manuscript. Generalized
from the project proof for nonsingular incidence matrices. -/
import Foundations.Substitutions.AdelicSadic.Language
import Foundations.Substitutions.AdelicSadic.AdelicVolume

namespace PisotSpec.AdelicSadic
open Matrix Subst
noncomputable section
attribute [local instance] discrete_residue
variable {d : ℕ} (F : Family d)
local notation "Z" => Fin d → ℤ

def addresses (σ : ℕ → F.ι) (N : ℕ) (i : Fin d) : Set (Z) :=
  {z | ∃ k p, p ++ [i] <+: segWord F σ 0 N k ∧ z = ab p}

theorem flat_ab (σ : ℕ → F.ι) (n : ℕ) (q : List (Fin d)) :
    ab (q.flatMap (segWord F σ 0 n)) = F.mat ^ n *ᵥ ab q := by
  induction q with
  | nil => simp [ab_nil]
  | cons b bs ih => rw [List.flatMap_cons,ab_append,segWord_ab,ih,ab_cons,mulVec_add]

theorem addresses_add (σ : ℕ → F.ι) (n N : ℕ) (i : Fin d) (z : Z) :
    z ∈ addresses F σ (n+N) i ↔
      ∃ j p w, p ++ [i] <+: segWord F σ 0 n j ∧
        w ∈ addresses F (fun k => σ (n+k)) N j ∧ z = F.mat^n *ᵥ w + ab p := by
  constructor
  · rintro ⟨k, p, hp, rfl⟩
    rw [segWord_add, zero_add] at hp
    obtain ⟨r_idx, p', hp'pref, hpeq⟩ :=
      flatMap_prefix_letter (segWord F σ n N k) (segWord F σ 0 n) p i hp
    let q := (segWord F σ n N k).take r_idx.val
    let j := (segWord F σ n N k)[r_idx.val]
    have hq_pref : q ++ [j] <+: segWord F σ n N k := by
      refine ⟨(segWord F σ n N k).drop (r_idx.val + 1), ?_⟩
      conv_rhs => rw [← List.take_append_drop r_idx.val (segWord F σ n N k)]
      rw [List.drop_eq_getElem_cons r_idx.isLt]
      simp [q, j]
    rw [segWord_shift] at hq_pref
    exact ⟨j,p',ab q,hp'pref,⟨k,q,hq_pref,rfl⟩,by rw [hpeq,ab_append,flat_ab]⟩
  · rintro ⟨j, p', w_N, hp'pref, ⟨k, q, hq_pref, rfl⟩, rfl⟩
    rw [← segWord_shift] at hq_pref
    obtain ⟨tail_q, htail_q⟩ := hq_pref
    obtain ⟨tail_p', htail_p'⟩ := hp'pref
    let p := q.flatMap (segWord F σ 0 n) ++ p'
    refine ⟨k, p, ?_, ?_⟩
    · rw [segWord_add, zero_add]
      refine ⟨tail_p' ++ tail_q.flatMap (segWord F σ 0 n), ?_⟩
      calc (p ++ [i]) ++ (tail_p' ++ tail_q.flatMap (segWord F σ 0 n))
          = q.flatMap (segWord F σ 0 n) ++ ((p' ++ [i]) ++ tail_p') ++
              tail_q.flatMap (segWord F σ 0 n) := by simp [p, List.append_assoc]
        _ = q.flatMap (segWord F σ 0 n) ++ segWord F σ 0 n j ++
              tail_q.flatMap (segWord F σ 0 n) := by rw [htail_p']
        _ = (q ++ [j] ++ tail_q).flatMap (segWord F σ 0 n) := by
            simp [List.flatMap_append, List.flatMap_cons]
        _ = (segWord F σ n N k).flatMap (segWord F σ 0 n) := by rw [htail_q]
    · rw [show p = q.flatMap (segWord F σ 0 n) ++ p' from rfl,ab_append,flat_ab]

namespace SadicGeomContext
variable [NeZero d] {F : Family d} (ctx : SadicGeomContext d F)
def liftAddress (z : Z) : Ambient F.mat :=
  (proj ctx.u ctx.v (fun i => (z i : ℝ)), diagonal F.mat z)

theorem lift_add (x y : Z) : ctx.liftAddress (x+y) = ctx.liftAddress x + ctx.liftAddress y := by
  apply Prod.ext
  · simp only [liftAddress,Pi.add_apply,Int.cast_add,Prod.fst_add]
    exact proj_add ctx.u ctx.v _ _
  · exact map_add (diagonal F.mat) x y

theorem lift_matrix (n : ℕ) (z : Z) :
    ctx.liftAddress (F.mat^n *ᵥ z) = expand F.mat n (ctx.liftAddress z) := by
  let u := ctx.u
  let v := ctx.v
  have hcomm := ctx.hcomm
  have hcomm_pow : ∀ (m : ℕ) (x : Fin d → ℤ),
      proj u v (fun r => (((F.mat ^ m) *ᵥ x) r : ℝ)) =
        fun r => ∑ c : Fin d, (((F.mat ^ m) r c : ℝ)) * proj u v (fun k => (x k : ℝ)) c := by
    intro m x
    induction m generalizing x with
    | zero =>
      simp only [pow_zero, Matrix.one_mulVec, Matrix.one_apply]
      ext r
      rw [Finset.sum_eq_single r]
      · simp
      · intro c _ hcr; simp [Ne.symm hcr]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    | succ m ih =>
      have h1 : (F.mat ^ (m + 1)) *ᵥ x = F.mat *ᵥ ((F.mat ^ m) *ᵥ x) := by
        rw [pow_succ', Matrix.mulVec_mulVec]
      rw [h1, hcomm, ih]
      ext r
      simp only [pow_succ', Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
  exact Prod.ext (hcomm_pow n z) (act_diag F.mat n z).symm

def finiteTile (σ : ℕ → F.ι) (N : ℕ) (i : Fin d) :=
  ctx.liftAddress '' addresses F σ N i

def branch (n : ℕ) (p : List (Fin d)) (x : Ambient F.mat) :=
  expand F.mat n x + ctx.liftAddress (ab p)

theorem finiteTile_add (σ : ℕ → F.ι) (n N : ℕ) (i : Fin d) (z : Ambient F.mat) :
    z ∈ ctx.finiteTile σ (n+N) i ↔
      ∃ j p, p ++ [i] <+: segWord F σ 0 n j ∧
        z ∈ ctx.branch n p '' ctx.finiteTile (fun k => σ (n+k)) N j := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨j,p,w,hp,hw,rfl⟩ := (addresses_add F σ n N i v).mp hv
    exact ⟨j,p,hp,_,⟨w,hw,rfl⟩,by rw [lift_add,lift_matrix]; rfl⟩
  · rintro ⟨j,p,hp,_,⟨w,hw,rfl⟩,rfl⟩
    exact ⟨_,(addresses_add F σ n N i _).mpr ⟨j,p,w,hp,hw,rfl⟩,by rw [lift_add,lift_matrix]; rfl⟩

theorem finiteTile_bound (σ : ℕ → F.ι) (N : ℕ) (i : Fin d) {x : Ambient F.mat}
    (hx : x ∈ ctx.finiteTile σ N i) :
    ctx.normH x.1 ≤ ctx.c₁ / (1-ctx.nu) + ctx.letterBound ∧ psiR ctx.v x.1 = 0 := by
  obtain ⟨_,⟨j,p,hp,rfl⟩,rfl⟩ := hx
  exact ⟨ctx.prefix_bound_all σ N j p ((List.prefix_append _ _).trans hp),psiR_proj _ _ _ ctx.huv⟩

def tailSet (σ : ℕ → F.ι) (i : Fin d) (m : ℕ) :=
  ⋃ N ≥ m, ctx.finiteTile σ N i

def subtile (σ : ℕ → F.ι) (i : Fin d) :=
  ⋂ m : ℕ, closure (ctx.tailSet σ i m)

theorem tail_anti (σ : ℕ → F.ι) (i : Fin d) : Antitone (ctx.tailSet σ i) := by
  intro a b h x hx
  obtain ⟨N,hn,tx⟩ := Set.mem_iUnion₂.mp hx
  exact Set.mem_iUnion₂.mpr ⟨N,h.trans hn,tx⟩

theorem compact_tail (σ : ℕ → F.ι) (i : Fin d) (m : ℕ) :
    IsCompact (closure (ctx.tailSet σ i m)) := by
  have := compact_internal F.mat F.nonsingular
  obtain ⟨C,hc,le⟩ := ctx.hnorm_coercive
  have sub : ctx.tailSet σ i m ⊆
      Metric.closedBall (0 : Fin d → ℝ) (C*(ctx.c₁ / (1-ctx.nu) + ctx.letterBound)) ×ˢ
        (Set.univ : Set (Internal F.mat)) := by
    intro x hx
    obtain ⟨N,_,h⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨by rw [Metric.mem_closedBall,dist_zero_right]
              exact (le _).trans (mul_le_mul_of_nonneg_left (ctx.finiteTile_bound σ N i h).1 hc),
            Set.mem_univ _⟩
  have comp := (isCompact_closedBall (0 : Fin d → ℝ) (C*(ctx.c₁ / (1-ctx.nu) + ctx.letterBound))).prod (isCompact_univ (X := Internal F.mat))
  exact comp.of_isClosed_subset isClosed_closure (closure_minimal sub comp.isClosed)

theorem compact_subtile (σ : ℕ → F.ι) (i : Fin d) : IsCompact (ctx.subtile σ i) :=
  (ctx.compact_tail σ i 0).of_isClosed_subset (isClosed_iInter fun _ => isClosed_closure)
    (Set.iInter_subset _ 0)

theorem subtile_nonempty (σ : ℕ → F.ι) (i : Fin d) : (ctx.subtile σ i).Nonempty := by
  apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
  · intro n; exact closure_mono (ctx.tail_anti σ i (Nat.le_succ n))
  · intro n
    let N := ctx.n₀+n
    obtain ⟨p,r,h⟩ := List.append_of_mem (ctx.hprim σ N (by unfold N; omega) i i)
    exact ⟨_,subset_closure (Set.mem_iUnion₂.mpr ⟨N,Nat.le_add_left _ _,
      ab p,⟨i,p,⟨r,by rw [h]; simp⟩,rfl⟩,rfl⟩)⟩
  · exact ctx.compact_tail σ i 0
  · intro n; exact isClosed_closure
end SadicGeomContext
end
end PisotSpec.AdelicSadic
