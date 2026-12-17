/- Ravel Project, various models
The uniform block for possible contacts and its loss of physical length.
Both occurrence indices count in every row. -/
import Foundations.Substitutions.AdelicSadic.ContactVolume
namespace PisotSpec.AdelicSadic.SadicGeomContext
open Matrix Subst NonunitReturnSeparation
noncomputable section
variable {d : ℕ} [NeZero d] {F : Family d} (ctx : SadicGeomContext d F)
def pairs (F : Family d) (σ : ℕ → F.ι) (n : ℕ) (p : Contact d) :=
  Finset.range (segWord F σ 0 n p.1).length ×ˢ Finset.range (segWord F σ 0 n p.2.1).length

def wt (p : Contact d) := olen ctx.v (geom ctx.v p)

theorem wt_pos {p : Contact d} (hp : p ∈ ctx.contacts) : 0 < ctx.wt p :=
  olen_pos_of_isOverlap ctx.hv_pos (ctx.mem_contacts.mp hp).1

theorem wt_le (p : Contact d) : ctx.wt p ≤ ∑ i, ctx.v i := by
  have h : ctx.v p.1 ≤ ∑ i, ctx.v i :=
    Finset.single_le_sum (f := ctx.v) (fun i _ => (ctx.hv_pos i).le) (Finset.mem_univ _)
  apply max_le ((ctx.hv_pos _).le.trans h)
  exact (sub_le_self _ (le_max_left _ _)).trans ((min_le_left _ _).trans h)

open Classical in
def unpaid (o : Overlap d) := if coincident o then 0 else olen ctx.v o

theorem unpaid_nonneg (o : Overlap d) : 0 ≤ ctx.unpaid o := by
  unfold unpaid
  split
  · exact le_rfl
  · exact le_max_left _ _

theorem block_hits (hd : 2 ≤ d) (hv : ctx.v = F.ell) :
    ∃ N : ℕ, ∀ σ : ℕ → F.ι, ∀ p ∈ ctx.contacts,
      ∃ r ∈ pairs F σ N p, coincident (ctx.childGeom σ N p r.1 r.2) := by
  classical
  obtain ⟨N,h⟩ := F.uniform_coincidence hd (ctx.contacts.image fun p => p.2.2)
  refine ⟨N,fun σ p hp => ?_⟩
  let w := SAdicCommonMatrix.segment σ 0 N
  have ln : w.length = N := by simp [w,SAdicCommonMatrix.segment]
  have ov := (ctx.mem_contacts.mp hp).1
  unfold geom at ov
  rw [hv] at ov
  obtain ⟨c,hc,co⟩ := h w ln.ge p.1 p.2.1 p.2.2 (Finset.mem_image_of_mem _ hp) ov
  have eq : F.block w = wordBlock F σ N := by
    cases e : F.block w with
    | mk t => exact congrArg Subst.mk (show t = _ by simpa [e] using
        (show (F.block w).img = segWord F σ 0 N from segment_eq F σ 0 N))
  rw [eq,ln] at hc
  obtain ⟨i,j,hi,hj,rfl,_⟩ := hc
  refine ⟨(i,j),Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi,Finset.mem_range.mpr hj⟩,?_⟩
  unfold childGeom geom
  rw [hv]
  change coincident ((wordBlock F σ N).childAt _ _ _ i j)
  rw [childAt,List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj]
  exact co

theorem row_total (σ : ℕ → F.ι) (N : ℕ) (p : Contact d) :
    ∑ r ∈ pairs F σ N p, olen ctx.v (ctx.childGeom σ N p r.1 r.2) =
      F.beta^N * ctx.wt p := by
  rw [pairs,Finset.sum_product]
  exact (wordBlock F σ N).sum_olen_childAt (ctx.block_lengths σ N)
    (pow_pos ctx.hβ_pos _) (geom ctx.v p)

theorem uniform_loss (hd : 2 ≤ d) (hv : ctx.v = F.ell) :
    ∃ (N : ℕ) (q : ℝ), 0 ≤ q ∧ q < 1 ∧ ∀ σ : ℕ → F.ι, ∀ p ∈ ctx.contacts,
      (∑ r ∈ pairs F σ N p, ctx.unpaid (ctx.childGeom σ N p r.1 r.2)) ≤
        q * (F.beta^N * ctx.wt p) := by
  classical
  obtain ⟨N,hN⟩ := ctx.block_hits hd hv
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ ctx.v Finset.univ_nonempty
  let B := F.beta^N * (∑ j, ctx.v j) + ctx.v i
  have bs := pow_pos ctx.hβ_pos N
  have ts := Finset.sum_pos (s := Finset.univ) (f := ctx.v) (fun j _ => ctx.hv_pos j) Finset.univ_nonempty
  have vi := ctx.hv_pos i
  have bp : 0 < B := add_pos (mul_pos bs ts) vi
  have qb : ctx.v i / B ≤ 1 := (div_le_one bp).mpr (le_add_of_nonneg_left (mul_pos bs ts).le)
  refine ⟨N,1-ctx.v i/B,sub_nonneg.mpr qb,sub_lt_self _ (div_pos vi bp),fun σ p hp => ?_⟩
  obtain ⟨r,hr,co⟩ := hN σ p hp
  let g (t : ℕ × ℕ) := ctx.childGeom σ N p t.1 t.2
  have point (t : ℕ × ℕ) : ctx.unpaid (g t) + (if r = t then ctx.v i else 0) ≤ olen ctx.v (g t) := by
    by_cases h : r = t
    · subst t
      have c : coincident (g r) := co
      obtain ⟨e,z⟩ := c
      rw [unpaid,if_pos (show coincident (g r) from co),if_pos rfl,zero_add,olen,ovl,z,zero_add,e,
        min_self,max_self,sub_zero,max_eq_right (ctx.hv_pos _).le]
      exact hi _ (Finset.mem_univ _)
    · rw [if_neg h,add_zero,unpaid]
      split
      · exact le_max_left _ _
      · exact le_rfl
  have sum := Finset.sum_le_sum (s := pairs F σ N p) (fun t _ => point t)
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos hr] at sum
  have cap : ctx.v i / B * (F.beta^N * ctx.wt p) ≤ ctx.v i := by
    calc
      _ ≤ ctx.v i / B * B := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (ctx.wt_le p) bs.le).trans (le_add_of_nonneg_right vi.le)) (div_pos vi bp).le
      _ = _ := div_mul_cancel₀ _ bp.ne'
  change (∑ t ∈ pairs F σ N p, ctx.unpaid (g t)) ≤ _
  have total : (∑ t ∈ pairs F σ N p, olen ctx.v (g t)) = _ := ctx.row_total σ N p
  rw [sub_mul,one_mul]
  linarith only [sum,cap,total]
end
end PisotSpec.AdelicSadic.SadicGeomContext
