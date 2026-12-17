/- Ravel Project, various models
The adelic domain exchange in the common-matrix theorem of Dan Rust
and Claude. At the ends of superwords the entire address tends to zero. -/
import Foundations.Substitutions.AdelicSadic.Boundary
namespace PisotSpec.AdelicSadic.SadicGeomContext
open Matrix MeasureTheory Filter Topology Subst
noncomputable section
attribute [local instance] discrete_residue
variable {d : ℕ} [NeZero d] {F : Family d} (ctx : SadicGeomContext d F)
local notation "E" => Ambient F.mat
local notation "Z" => Fin d → ℤ

def tick (i : Fin d) := ctx.liftAddress (Pi.single i 1)
def region (σ : ℕ → F.ι) := ⋃ i, ctx.subtile σ i
def moved (σ : ℕ → F.ι) := ⋃ i, (fun x => x + ctx.tick i) '' ctx.subtile σ i

theorem expand_zero {x : E} (hx : psiR ctx.v x.1 = 0) :
    Tendsto (fun n : ℕ => expand F.mat n x) atTop (𝓝 0) := by
  change Tendsto (fun n => (realPower F.mat n *ᵥ x.1, act F.mat n x.2)) atTop (𝓝 (0,0))
  apply Tendsto.prodMk_nhds
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    obtain ⟨C,hc,le⟩ := ctx.hnorm_coercive
    have t := ((tendsto_pow_atTop_nhds_zero_of_lt_one ctx.hnu0 ctx.hnu1).mul_const
      (ctx.normH x.1)).const_mul C
    rw [zero_mul,mul_zero] at t
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
      by rw [sub_zero]; exact (le _).trans (mul_le_mul_of_nonneg_left (ctx.shrink_plane n _ hx) hc)) t
  · apply read_converges
    intro n
    rw [map_zero]
    exact (act_range F.mat F.nonsingular n _).mp ⟨_,rfl⟩

theorem end_zero (σ : ℕ → F.ι) (j : Fin d) :
    Tendsto (fun n : ℕ => ctx.liftAddress (ab (segWord F σ 0 n j))) atTop (𝓝 0) := by
  simp_rw [segWord_ab,ctx.lift_matrix]
  exact ctx.expand_zero (psiR_proj _ _ _ ctx.huv)

theorem frequent_subtile (σ : ℕ → F.ι) (x : E) (i : Fin d) :
    x ∈ ctx.subtile σ i ↔ ∀ U ∈ 𝓝 x, ∃ᶠ n : ℕ in atTop, (U ∩ ctx.finiteTile σ n i).Nonempty := by
  constructor
  · intro hx U hU
    rw [frequently_atTop]
    intro n
    obtain ⟨y,hy,t⟩ := mem_closure_iff_nhds.mp (Set.mem_iInter.mp hx n) U hU
    obtain ⟨k,hk,h⟩ := Set.mem_iUnion₂.mp t
    exact ⟨k,hk,y,hy,h⟩
  · intro h
    refine Set.mem_iInter.mpr fun n => mem_closure_iff_nhds.mpr fun U hU => ?_
    obtain ⟨k,hk,y,hy,t⟩ := frequently_atTop.mp (h U hU) n
    exact ⟨y,hy,Set.mem_iUnion₂.mpr ⟨k,hk,t⟩⟩

theorem region_mem (σ : ℕ → F.ι) (x : E) :
    x ∈ ctx.region σ ↔ ∀ U ∈ 𝓝 x, ∃ᶠ n : ℕ in atTop, ∃ i, (U ∩ ctx.finiteTile σ n i).Nonempty := by
  constructor
  · intro h U hu
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    exact ((ctx.frequent_subtile σ x i).mp hi U hu).mono fun n hn => ⟨i,hn⟩
  · intro h
    by_contra no
    have avoid (i) : ∃ m, x ∉ closure (ctx.tailSet σ i m) := by
      by_contra! w
      exact no (Set.mem_iUnion.mpr ⟨i,Set.mem_iInter.mpr w⟩)
    choose m hm using avoid
    let U := ⋂ i, (closure (ctx.tailSet σ i (m i)))ᶜ
    have hu : U ∈ 𝓝 x := (isOpen_iInter_of_finite fun _ =>
      isClosed_closure.isOpen_compl).mem_nhds (Set.mem_iInter.mpr hm)
    obtain ⟨n,hn,i,y,hy,t⟩ := frequently_atTop.mp (h U hu) (Finset.univ.sup m)
    exact Set.mem_iInter.mp hy i (subset_closure (Set.mem_iUnion₂.mpr
      ⟨n,(Finset.le_sup (Finset.mem_univ i)).trans hn,t⟩))

theorem moved_mem (σ : ℕ → F.ι) (x : E) :
    x ∈ ctx.moved σ ↔ ∀ U ∈ 𝓝 x, ∃ᶠ n : ℕ in atTop,
      ∃ i, ∃ y ∈ ctx.finiteTile σ n i, y + ctx.tick i ∈ U := by
  constructor
  · intro h U hu
    obtain ⟨i,y,hy,rfl⟩ := Set.mem_iUnion.mp h
    have t := (ctx.frequent_subtile σ y i).mp hy ((fun z => z + ctx.tick i) ⁻¹' U)
      ((continuous_id.add continuous_const).continuousAt hu)
    exact t.mono fun n ⟨w,hw,t⟩ => ⟨i,w,t,hw⟩
  · intro h
    by_contra no
    have avoid (i) : ∃ m, x - ctx.tick i ∉ closure (ctx.tailSet σ i m) := by
      by_contra! w
      exact no (Set.mem_iUnion.mpr ⟨i,_,Set.mem_iInter.mpr w,sub_add_cancel _ _⟩)
    choose m hm using avoid
    let U := ⋂ i, (fun z => z - ctx.tick i) ⁻¹' (closure (ctx.tailSet σ i (m i)))ᶜ
    have hu : U ∈ 𝓝 x := (isOpen_iInter_of_finite fun i =>
      isClosed_closure.isOpen_compl.preimage (continuous_id.sub continuous_const)).mem_nhds
        (Set.mem_iInter.mpr hm)
    obtain ⟨n,hn,i,y,t,hy⟩ := frequently_atTop.mp (h U hu) (Finset.univ.sup m)
    have a : y + ctx.tick i - ctx.tick i ∉ closure (ctx.tailSet σ i (m i)) := Set.mem_iInter.mp hy i
    rw [add_sub_cancel_right] at a
    exact a (subset_closure (Set.mem_iUnion₂.mpr
      ⟨n,(Finset.le_sup (Finset.mem_univ i)).trans hn,t⟩))

theorem end_tick (p : List (Fin d)) (i : Fin d) :
    ctx.liftAddress (ab p) + ctx.tick i = ctx.liftAddress (ab (p ++ [i])) := by
  rw [tick,← ctx.lift_add,ab_append,ab_cons,ab_nil,add_zero]

include ctx in
theorem word_nonempty (σ : ℕ → F.ι) (n : ℕ) (j : Fin d) : segWord F σ 0 n j ≠ [] := by
  intro h
  have e := ctx.height_word σ n j
  rw [h,List.map_nil,List.sum_nil] at e
  exact (mul_pos (pow_pos ctx.hβ_pos _) (ctx.hv_pos _)).ne e

theorem zero_region (σ : ℕ → F.ι) : 0 ∈ ctx.region σ := by
  rw [region_mem]
  intro U h
  apply Frequently.of_forall
  intro n
  let j := Classical.arbitrary (Fin d)
  obtain ⟨i,t,he⟩ := List.exists_cons_of_ne_nil (ctx.word_nonempty σ n j)
  exact ⟨i,0,mem_of_mem_nhds h,0,⟨j,[],by simp [he],ab_nil.symm⟩,ctx.lift_zero⟩

theorem zero_moved (σ : ℕ → F.ι) : 0 ∈ ctx.moved σ := by
  rw [moved_mem]
  intro U h
  let j := Classical.arbitrary (Fin d)
  apply ((ctx.end_zero σ j).eventually h).frequently.mono
  intro n hn
  let W := segWord F σ 0 n j
  let i := W.getLast (ctx.word_nonempty σ n j)
  have e : W.dropLast ++ [i] = W := W.dropLast_append_getLast _
  exact ⟨i,_,⟨_,⟨j,W.dropLast,by rw [e],rfl⟩,rfl⟩,
    by rw [ctx.end_tick,e]; exact hn⟩

theorem exchange (σ : ℕ → F.ι) : ctx.moved σ = ctx.region σ := by
  ext x
  by_cases z : x = 0
  · rw [z]; exact iff_of_true (ctx.zero_moved σ) (ctx.zero_region σ)
  constructor
  · intro hx
    rw [region_mem]
    intro U hu
    obtain ⟨s,t,hs,ht,hxs,hzt,dis⟩ := t2_separation z
    have out : ∀ᶠ n in atTop, ∀ j, ctx.liftAddress (ab (segWord F σ 0 n j)) ∈ t :=
      eventually_all.mpr fun j => (ctx.end_zero σ j).eventually (ht.mem_nhds hzt)
    have h := (ctx.moved_mem σ x).mp hx (U ∩ s) (inter_mem hu (hs.mem_nhds hxs))
    refine (h.and_eventually out).mono ?_
    rintro n ⟨⟨i,_,⟨_,⟨j,p,⟨l,e⟩,rfl⟩,rfl⟩,a,b⟩,h⟩
    rw [ctx.end_tick] at a b
    cases l with
    | nil =>
      rw [List.append_nil] at e
      rw [e] at b
      exact (Set.disjoint_left.mp dis b (h j)).elim
    | cons r l =>
      exact ⟨r,_,a,_,⟨j,p++[i],⟨l,by simpa using e⟩,rfl⟩,rfl⟩
  · intro hx
    rw [moved_mem]
    intro U hu
    have h := (ctx.region_mem σ x).mp hx (U ∩ {0}ᶜ)
      (inter_mem hu (isClosed_singleton.isOpen_compl.mem_nhds z))
    refine h.mono ?_
    rintro n ⟨i,_,⟨a,b⟩,_,⟨j,p,hp,rfl⟩,rfl⟩
    have ne : p ≠ [] := by
      rintro rfl; apply b; simp [ab_nil,ctx.lift_zero]
    let r := p.getLast ne
    have e : p.dropLast ++ [r] = p := p.dropLast_append_getLast ne
    exact ⟨r,_,⟨_,⟨j,p.dropLast,by rw [e]; exact (List.prefix_append _ _).trans hp,rfl⟩,rfl⟩,
      by rw [ctx.end_tick,e]; exact a⟩
end
end PisotSpec.AdelicSadic.SadicGeomContext
