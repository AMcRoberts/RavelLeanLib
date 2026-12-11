import Foundations.Substitutions.Geometry.CompactModelBridge

/-! # The ambient covering count

For an ambient point `x = (z, s)` the **closed prism set** is
`{(q, b) | z - γ q ∈ tile b, s ≤ v q ≤ s + w b}`: the labelled translates whose closed tile interval
`[s - v q, s - v q + w b]` contains the origin of the line.  Its cardinality `cC x` is

* invariant under return-lattice translation (so it lives on the compact model);
* bounded, and **upper semicontinuous**, so every superlevel set `{cC ≥ j}` is closed;
* equal, for a suitable small negative height `-ε`, to the covering degree of `z`.

No substitution data is used here. -/
namespace Foundations.Substitutions.Geometry
open Foundations.FiniteAdelicCarrier.Executable Filter Topology

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B] [DecidableEq B] [Fintype E]
  [AddCommGroup Q] (S : SelfReplicatingTiling T B E Q)

namespace SelfReplicatingTiling

/-- The closed prism set of an ambient point. -/
def prismC (x : T × ℝ) : Set (Q × B) :=
  {p | x.1 - S.γ p.1 ∈ S.tile p.2 ∧ x.2 ≤ S.v p.1 ∧ S.v p.1 ≤ x.2 + S.w p.2}

/-- The closed covering count. -/
noncomputable def cC (x : T × ℝ) : ℕ := (S.prismC x).ncard

/-- Uniform local finiteness: all prism sets of points in a bounded region lie in one finite set. -/
theorem prismC_uniform_finite (K : ℝ) : ∃ F : Set (Q × B), F.Finite ∧
    ∀ x : T × ℝ, ‖x.1‖ ≤ K → |x.2| ≤ K → S.prismC x ⊆ F := by
  obtain ⟨R, hR⟩ := S.tile_bound
  set W : ℝ := ∑ c, S.w c
  have hW : ∀ b, S.w b ≤ W := S.w_le_sum
  refine ⟨{q | ‖S.γ q‖ ≤ K + R ∧ |S.v q| ≤ K + W} ×ˢ (Set.univ : Set B), ?_, ?_⟩
  · exact (S.slab (max (K + R) (K + W)) |>.subset (fun q hq =>
      ⟨hq.1.trans (le_max_left _ _), hq.2.trans (le_max_right _ _)⟩)).prod Set.finite_univ
  · intro x hx1 hx2 p hp
    obtain ⟨h1, h2, h3⟩ := hp
    refine ⟨⟨?_, ?_⟩, trivial⟩
    · have := hR _ _ h1
      calc ‖S.γ p.1‖ = ‖x.1 - (x.1 - S.γ p.1)‖ := by simp
        _ ≤ ‖x.1‖ + ‖x.1 - S.γ p.1‖ := norm_sub_le _ _
        _ ≤ K + R := by linarith
    · have := hW p.2
      rw [abs_le] at hx2 ⊢
      constructor <;> linarith [hx2.1, hx2.2]

theorem prismC_finite (x : T × ℝ) : (S.prismC x).Finite := by
  obtain ⟨F, hF, hsub⟩ := S.prismC_uniform_finite (max ‖x.1‖ |x.2|)
  exact hF.subset (hsub x (le_max_left _ _) (le_max_right _ _))

/-- Lattice translation reindexes the prisms. -/
theorem prismC_add_lattice (x : T × ℝ) (q₀ : Q) :
    S.prismC (x + S.g q₀) = (fun p : Q × B => (p.1 + q₀, p.2)) '' S.prismC x := by
  ext p
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(p.1 - q₀, p.2), ⟨?_, ?_, ?_⟩, by simp⟩
    · have : x.1 - S.γ (p.1 - q₀) = (x + S.g q₀).1 - S.γ p.1 := by
        simp only [g, Prod.fst_add, AddMonoidHom.prod_apply, map_sub]; abel
      rw [this]; exact h1
    · simp only [g, Prod.snd_add, AddMonoidHom.prod_apply] at h2
      rw [map_sub]; linarith
    · simp only [g, Prod.snd_add, AddMonoidHom.prod_apply] at h3
      rw [map_sub]; linarith
  · rintro ⟨u, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · have : (x + S.g q₀).1 - S.γ (u.1 + q₀) = x.1 - S.γ u.1 := by
        simp only [g, Prod.fst_add, AddMonoidHom.prod_apply, map_add]; abel
      rw [this]; exact h1
    · simp only [g, Prod.snd_add, AddMonoidHom.prod_apply, map_add]; linarith
    · simp only [g, Prod.snd_add, AddMonoidHom.prod_apply, map_add]; linarith

theorem cC_add_lattice (x : T × ℝ) (q₀ : Q) : S.cC (x + S.g q₀) = S.cC x := by
  unfold cC
  rw [S.prismC_add_lattice, Set.ncard_image_of_injective]
  intro a b hab
  have hab' : (a.1 + q₀, a.2) = (b.1 + q₀, b.2) := hab
  obtain ⟨h1, h2⟩ := Prod.mk.inj hab'
  exact Prod.ext (add_right_cancel h1) h2

theorem cC_eq_of_sub_mem (x y : T × ℝ) (h : y - x ∈ S.returnLattice) : S.cC y = S.cC x := by
  obtain ⟨q, hq⟩ := h
  have : y = x + S.g q := by rw [hq]; abel
  rw [this, S.cC_add_lattice]

/-- The count is bounded. -/
theorem cC_bounded : ∃ N : ℕ, ∀ x, S.cC x ≤ N := by
  obtain ⟨C, hC, hcov⟩ := S.exists_cocompact
  obtain ⟨K, hK⟩ := hC.isBounded.exists_norm_le
  obtain ⟨F, hF, hsub⟩ := S.prismC_uniform_finite K
  refine ⟨hF.toFinset.card, fun x => ?_⟩
  obtain ⟨q, hq⟩ := hcov x
  have hx : S.cC x = S.cC (x - S.g q) := by
    have := S.cC_add_lattice (x - S.g q) q
    rw [sub_add_cancel] at this
    exact this
  rw [hx]
  have hn := hK _ hq
  have h1 : ‖(x - S.g q).1‖ ≤ K :=
    (norm_fst_le (x - S.g q)).trans hn
  have h2 : |(x - S.g q).2| ≤ K := by
    have := (norm_snd_le (x - S.g q)).trans hn
    simpa using this
  unfold cC
  calc (S.prismC (x - S.g q)).ncard ≤ F.ncard :=
        Set.ncard_le_ncard (hsub _ h1 h2) hF
    _ = hF.toFinset.card := (Set.ncard_eq_toFinset_card F hF)

/-- **Upper semicontinuity.** -/
theorem cC_usc (x₀ : T × ℝ) : ∀ᶠ y in 𝓝 x₀, S.cC y ≤ S.cC x₀ := by
  obtain ⟨F, hF, hsub⟩ := S.prismC_uniform_finite (max ‖x₀.1‖ |x₀.2| + 1)
  have hball : ∀ᶠ y in 𝓝 x₀, ‖y.1‖ ≤ max ‖x₀.1‖ |x₀.2| + 1 ∧ |y.2| ≤ max ‖x₀.1‖ |x₀.2| + 1 := by
    have h1 : ∀ᶠ y : T × ℝ in 𝓝 x₀, ‖y.1‖ < ‖x₀.1‖ + 1 :=
      (continuous_fst.norm.continuousAt (x := x₀)).eventually (gt_mem_nhds (by linarith))
    have h2 : ∀ᶠ y : T × ℝ in 𝓝 x₀, |y.2| < |x₀.2| + 1 :=
      ((continuous_snd.abs).continuousAt (x := x₀)).eventually (gt_mem_nhds (by linarith))
    filter_upwards [h1, h2] with y hy1 hy2
    exact ⟨by have := le_max_left ‖x₀.1‖ |x₀.2|; linarith,
      by have := le_max_right ‖x₀.1‖ |x₀.2|; linarith⟩
  have hclosed : ∀ p : Q × B, IsClosed {y : T × ℝ | p ∈ S.prismC y} := by
    intro p
    have e : {y : T × ℝ | p ∈ S.prismC y} =
        {y | y.1 - S.γ p.1 ∈ S.tile p.2} ∩ {y | y.2 ≤ S.v p.1} ∩ {y | S.v p.1 ≤ y.2 + S.w p.2} := by
      ext y; simp [prismC, and_assoc]
    rw [e]
    refine ((( S.tile_compact p.2).isClosed.preimage
      (continuous_fst.sub continuous_const)).inter ?_).inter ?_
    · exact isClosed_le continuous_snd continuous_const
    · exact isClosed_le continuous_const (continuous_snd.add continuous_const)
  have hall : ∀ᶠ y in 𝓝 x₀, ∀ p ∈ F, p ∈ S.prismC y → p ∈ S.prismC x₀ := by
    rw [Filter.eventually_all_finite hF]
    intro p _
    by_cases hp : p ∈ S.prismC x₀
    · exact Filter.Eventually.of_forall fun _ _ => hp
    · filter_upwards [(hclosed p).isOpen_compl.mem_nhds hp] with y hy hpy
      exact absurd hpy hy
  filter_upwards [hball, hall] with y hy hy2
  unfold cC
  exact Set.ncard_le_ncard (fun p hp => hy2 p (hsub y hy.1 hy.2 hp) hp) (S.prismC_finite x₀)

/-- Superlevel sets of the count are closed. -/
theorem isClosed_cC_ge (j : ℕ) : IsClosed {x : T × ℝ | j ≤ S.cC x} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hx' : S.cC x < j := by simpa using hx
  filter_upwards [S.cC_usc x] with y hy
  simpa using lt_of_le_of_lt hy hx'

/-- A point's prism set at a small negative height is exactly its covering set. -/
theorem exists_prismC_eq_cov (z : T) : ∃ ε : ℝ, 0 < ε ∧ S.prismC (z, -ε) = S.cov z := by
  classical
  obtain ⟨K, hK⟩ := S.tile_bound
  set W : ℝ := ∑ c, S.w c with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun c _ => (S.w_pos c).le
  have hWb : ∀ b, S.w b ≤ W := S.w_le_sum
  set G : Set (Q × B) := {p | z - S.γ p.1 ∈ S.tile p.2 ∧ ‖S.γ p.1‖ ≤ ‖z‖ + K ∧ |S.v p.1| ≤ W + 1}
    with hG
  have hGfin : G.Finite := by
    refine ((S.slab (max (‖z‖ + K) (W + 1))).prod Set.finite_univ).subset ?_
    intro p hp
    exact ⟨⟨hp.2.1.trans (le_max_left _ _), hp.2.2.trans (le_max_right _ _)⟩, trivial⟩
  set marg : Q × B → ℝ := fun p =>
    if S.v p.1 < 0 then -S.v p.1 else if S.v p.1 < S.w p.2 then S.w p.2 - S.v p.1 else 1 with hmarg
  have hmpos : ∀ p, 0 < marg p := by
    intro p
    simp only [hmarg]
    split_ifs with h1 h2
    · linarith
    · linarith
    · norm_num
  obtain ⟨ε, hε, hε1, hεle⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ p ∈ G, ε ≤ marg p / 2 := by
    by_cases hne : G.Nonempty
    · obtain ⟨p0, hp0, hmin⟩ := Set.exists_min_image _ marg hGfin hne
      refine ⟨min 1 (marg p0 / 2), lt_min one_pos (half_pos (hmpos p0)), min_le_left _ _,
        fun p hp => (min_le_right _ _).trans ?_⟩
      linarith [hmin p hp]
    · exact ⟨1, one_pos, le_rfl, fun p hp => absurd ⟨p, hp⟩ hne⟩
  refine ⟨ε, hε, ?_⟩
  ext p
  constructor
  · rintro ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    have hw := hWb p.2
    have hpG : p ∈ G := by
      refine ⟨by simpa using h1, ?_, ?_⟩
      · have := hK _ _ h1
        calc ‖S.γ p.1‖ = ‖z - (z - S.γ p.1)‖ := by simp
          _ ≤ ‖z‖ + ‖z - S.γ p.1‖ := norm_sub_le _ _
          _ ≤ ‖z‖ + K := by linarith
      · rw [abs_le]; constructor <;> linarith
    have hm := hεle p hpG
    have hv0 : 0 ≤ S.v p.1 := by
      by_contra hneg
      push Not at hneg
      have : marg p = -S.v p.1 := by simp only [hmarg]; rw [if_pos hneg]
      rw [this] at hm
      linarith
    exact ⟨⟨hv0, by linarith⟩, by simpa using h1⟩
  · rintro ⟨⟨h0, h1⟩, hmem⟩
    have hw := hWb p.2
    have hpG : p ∈ G := by
      refine ⟨hmem, ?_, ?_⟩
      · have := hK _ _ hmem
        calc ‖S.γ p.1‖ = ‖z - (z - S.γ p.1)‖ := by simp
          _ ≤ ‖z‖ + ‖z - S.γ p.1‖ := norm_sub_le _ _
          _ ≤ ‖z‖ + K := by linarith
      · rw [abs_of_nonneg h0]; linarith
    have hm := hεle p hpG
    have : marg p = S.w p.2 - S.v p.1 := by
      simp only [hmarg]; rw [if_neg (not_lt.2 h0), if_pos h1]
    rw [this] at hm
    refine ⟨by simpa using hmem, ?_, ?_⟩
    · show -ε ≤ S.v p.1
      linarith
    · show S.v p.1 ≤ -ε + S.w p.2
      linarith

end SelfReplicatingTiling

end Foundations.Substitutions.Geometry
