import Foundations.Substitutions.Geometry.CompactModel
import Foundations.Substitutions.Geometry.NeighborGraph

/-! # Tile frontiers are null; almost every point is regular

For an arbitrary self-replicating tiling, every frontier point of a tile lies in a *different*
translated window tile (covering plus local finiteness), so the frontier is contained in a
countable union of pairwise intersections of distinct window tiles.  Whenever those
intersections are Haar-null (for instance from an accepted neighbor certificate,
`NeighborCertificate.tile_inter_null`), every tile frontier is null and almost every point of `T`
is regular: all of its return-lattice translates lie off every tile frontier. -/
namespace Foundations.Substitutions.Geometry
open MeasureTheory Topology

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B] [DecidableEq B] [Fintype E]
  [AddCommGroup Q] (S : SelfReplicatingTiling T B E Q)

namespace SelfReplicatingTiling

/-- The translated window tile `γ q + tile b`. -/
def gamTile (p : Q × B) : Set T := {z | z - S.γ p.1 ∈ S.tile p.2}

theorem zero_mem_Gam (b : B) : ((0 : Q), b) ∈ S.Gam := by
  refine ⟨by simp, by simpa using S.w_pos b⟩

theorem gamTile_zero (b : B) : S.gamTile ((0 : Q), b) = S.tile b := by
  ext z; simp [gamTile]

theorem gamTile_isClosed (p : Q × B) : IsClosed (S.gamTile p) :=
  (S.tile_compact p.2).isClosed.preimage (continuous_id.sub continuous_const)

/-- **Every frontier point of a tile lies in a different window tile.** -/
theorem frontier_subset_other (b : B) :
    frontier (S.tile b) ⊆
      ⋃ p ∈ {p : Q × B | p ∈ S.Gam ∧ p ≠ ((0 : Q), b)}, (S.tile b ∩ S.gamTile p) := by
  classical
  intro x hx
  have hxt : x ∈ S.tile b := (S.tile_compact b).isClosed.frontier_subset hx
  obtain ⟨K, hK⟩ := S.tile_bound
  set M : ℝ := max (‖x‖ + 1 + K) (∑ c, S.w c) with hM
  set F : Set (Q × B) :=
    {p | p ∈ S.Gam ∧ p ≠ ((0 : Q), b) ∧ ‖S.γ p.1‖ ≤ ‖x‖ + 1 + K} with hF
  have hFfin : F.Finite := by
    refine ((S.slab M).prod (Set.finite_univ (α := B))).subset ?_
    rintro ⟨q, c⟩ ⟨⟨h0, h1⟩, -, hq⟩
    refine ⟨⟨le_trans hq (le_max_left _ _), ?_⟩, Set.mem_univ _⟩
    rw [abs_of_nonneg h0]
    exact le_trans (le_trans h1.le (S.w_le_sum c)) (le_max_right _ _)
  set U : Set T := ⋃ p ∈ F, S.gamTile p with hU
  have hUclosed : IsClosed U := hFfin.isClosed_biUnion fun p _ => S.gamTile_isClosed p
  have hsub : (S.tile b)ᶜ ∩ Metric.ball x 1 ⊆ U := by
    rintro y ⟨hyb, hyx⟩
    obtain ⟨q, c, h0, h1, hy⟩ := S.cover y
    refine Set.mem_biUnion (x := (q, c)) ⟨⟨h0, h1⟩, ?_, ?_⟩ hy
    · intro heq
      apply hyb
      have hq : q = 0 := (Prod.mk.inj heq).1
      have hc : c = b := (Prod.mk.inj heq).2
      rw [hq, hc] at hy
      simpa using hy
    · have h1' : ‖y - S.γ q‖ ≤ K := hK c _ hy
      have h2 : ‖y‖ ≤ ‖x‖ + 1 := by
        have := mem_ball_iff_norm.mp hyx
        calc ‖y‖ = ‖x + (y - x)‖ := by congr 1; abel
          _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
          _ ≤ ‖x‖ + 1 := by linarith
      calc ‖S.γ q‖ = ‖y - (y - S.γ q)‖ := by congr 1; abel
        _ ≤ ‖y‖ + ‖y - S.γ q‖ := norm_sub_le _ _
        _ ≤ ‖x‖ + 1 + K := by linarith
  have hcl : x ∈ closure ((S.tile b)ᶜ ∩ Metric.ball x 1) := by
    have hxc : x ∈ closure (S.tile b)ᶜ := by
      rw [frontier_eq_closure_inter_closure] at hx; exact hx.2
    rw [Metric.mem_closure_iff] at hxc ⊢
    intro ε hε
    obtain ⟨y, hy, hxy⟩ := hxc (min ε 1) (lt_min hε one_pos)
    refine ⟨y, ⟨hy, ?_⟩, lt_of_lt_of_le hxy (min_le_left _ _)⟩
    rw [Metric.mem_ball, dist_comm]
    exact lt_of_lt_of_le hxy (min_le_right _ _)
  have hxU : x ∈ U := hUclosed.closure_subset_iff.mpr hsub hcl
  obtain ⟨p, hpF, hxp⟩ := Set.mem_iUnion₂.mp hxU
  exact Set.mem_biUnion (x := p) ⟨hpF.1, hpF.2.1⟩ ⟨hxt, hxp⟩

section measureSide

variable [MeasurableSpace T] [BorelSpace T] [Countable Q] (μ : Measure T) [μ.IsAddHaarMeasure]

/-- Frontiers are null when distinct window tiles meet in null sets. -/
theorem frontier_null
    (hinter : ∀ p ∈ S.Gam, ∀ p' ∈ S.Gam, p ≠ p' → μ (S.gamTile p ∩ S.gamTile p') = 0) (b : B) :
    μ (frontier (S.tile b)) = 0 := by
  apply measure_mono_null (S.frontier_subset_other b)
  refine (measure_biUnion_null_iff (Set.to_countable _)).2 fun p hp => ?_
  rw [← S.gamTile_zero b]
  exact hinter _ (S.zero_mem_Gam b) p hp.1 (Ne.symm hp.2)

/-- **Almost every point is regular.** -/
theorem ae_regular
    (hinter : ∀ p ∈ S.Gam, ∀ p' ∈ S.Gam, p ≠ p' → μ (S.gamTile p ∩ S.gamTile p') = 0) :
    ∀ᵐ z ∂μ, ∀ q : Q, z + S.γ q ∈ S.Off := by
  rw [ae_all_iff]
  intro q
  have hOff : ∀ z, (z + S.γ q ∈ S.Off ↔
      ∀ p : Q × B, p ∈ S.Gam → z + S.γ q - S.γ p.1 ∉ frontier (S.tile p.2)) := fun z => Iff.rfl
  simp only [hOff]
  rw [ae_all_iff]
  intro p
  by_cases hp : p ∈ S.Gam
  · have hnull : μ ((fun z => z + (S.γ q - S.γ p.1)) ⁻¹' frontier (S.tile p.2)) = 0 := by
      rw [measure_preimage_add_right]
      exact S.frontier_null μ hinter p.2
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with z hz _
    simpa [add_sub_assoc] using hz
  · exact Filter.Eventually.of_forall fun z h => absurd h hp

end measureSide

end SelfReplicatingTiling

end Foundations.Substitutions.Geometry
