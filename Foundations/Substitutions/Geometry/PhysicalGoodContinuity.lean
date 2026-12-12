import Foundations.Substitutions.Geometry.PhysicalGood
import Foundations.Substitutions.Geometry.PartitionAgreement
import Foundations.Substitutions.Geometry.HistoryPhysicalMeasurability

/-! # Continuity of the physical tiling on the good set

Near a point whose translates avoid all tile frontiers, the finitely many tiles meeting a window
do not change: the tile set of `(z, 0)` agrees with that of `(z₀, 0)` on the window.  By the
partition agreement lemma the indexed walks from the tile covering `0` then agree for any
prescribed index range, so labels are locally constant and endpoints locally constant in `z`.  The
height `s` only translates.  Hence `y ↦ goodTiling y` is continuous on the good set, and a
function continuous on a measurable set is measurable after a constant extension. -/
namespace Foundations.Substitutions.Geometry
open Foundations.FiniteAdelicCarrier.Executable Foundations.WordSubstitution Filter Topology
open Foundations.Substitutions.Geometry.PhysicalWordRealization

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B] [DecidableEq B] [Fintype E]
  [DecidableEq E] [AddCommGroup Q] (S : SelfReplicatingTiling T B E Q)

namespace SelfReplicatingTiling

/-- Membership in a tile is locally constant off its frontier. -/
theorem eventually_mem_tile_iff (z0 c : T) (b : B) (h : z0 - c ∉ frontier (S.tile b)) :
    ∀ᶠ z in 𝓝 z0, (z - c ∈ S.tile b ↔ z0 - c ∈ S.tile b) := by
  have hcont : Continuous (fun z : T => z - c) := continuous_id.sub continuous_const
  by_cases hin : z0 - c ∈ S.tile b
  · have hint : z0 - c ∈ interior (S.tile b) := by
      by_contra hni
      exact h ⟨subset_closure hin, hni⟩
    have : ∀ᶠ z in 𝓝 z0, z - c ∈ interior (S.tile b) :=
      hcont.continuousAt.eventually (isOpen_interior.mem_nhds hint)
    filter_upwards [this] with z hz
    exact ⟨fun _ => hin, fun _ => interior_subset hz⟩
  · have : ∀ᶠ z in 𝓝 z0, z - c ∈ (S.tile b)ᶜ :=
      hcont.continuousAt.eventually ((S.tile_compact _).isClosed.isOpen_compl.mem_nhds hin)
    filter_upwards [this] with z hz
    exact ⟨fun h' => absurd h' hz, fun h' => absurd h' hin⟩

section regular
variable [Countable Q] [MeasurableSpace T] [BorelSpace T] [ProperSpace T]

/-- A regular point avoids every translated tile frontier. -/
theorem regular_not_mem_frontier {x : T × ℝ} (hx : S.AmbientRegular x) (q : Q) (b : B) :
    x.1 - S.γ q ∉ frontier (S.tile b) := by
  have hne : (Set.Ioo 0 (S.w b)).Nonempty := Set.nonempty_Ioo.2 (S.w_pos b)
  obtain ⟨_, ⟨p1, rfl⟩, hp1⟩ := S.v_range_dense.exists_mem_open isOpen_Ioo hne
  have hGam : (p1, b) ∈ S.Gam := ⟨hp1.1.le, hp1.2⟩
  have := hx (p1 - q) (p1, b) hGam
  have e : x.1 + S.γ (p1 - q) - S.γ p1 = x.1 - S.γ q := by rw [map_sub]; abel
  simp only at this
  rwa [e] at this

/-- **Local constancy of the tile set on a window.** -/
theorem eventually_tileSet_window (z0 : T) (hz0 : ∀ q b, z0 - S.γ q ∉ frontier (S.tile b))
    (L : ℝ) : ∀ᶠ z in 𝓝 z0, ∀ r : ℝ × B,
      (r.1 ≤ L ∧ -L ≤ r.1 + S.w r.2) →
        (r ∈ S.ambientTileSet (z, 0) ↔ r ∈ S.ambientTileSet (z0, 0)) := by
  obtain ⟨R, hR⟩ := S.tile_bound
  set W : ℝ := ∑ c, S.w c with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun c _ => (S.w_pos c).le
  have hWb : ∀ b, S.w b ≤ W := S.w_le_sum
  set F : Set Q := {q | ‖S.γ q‖ ≤ ‖z0‖ + 1 + R ∧ |S.v q| ≤ |L| + W} with hF
  have hFfin : F.Finite := (S.slab (max (‖z0‖ + 1 + R) (|L| + W))).subset fun q hq =>
    ⟨hq.1.trans (le_max_left _ _), hq.2.trans (le_max_right _ _)⟩
  have hev : ∀ᶠ z in 𝓝 z0, ∀ q ∈ F, ∀ b, (z - S.γ q ∈ S.tile b ↔ z0 - S.γ q ∈ S.tile b) := by
    rw [Filter.eventually_all_finite hFfin]
    intro q _
    rw [Filter.eventually_all]
    intro b
    exact S.eventually_mem_tile_iff z0 (S.γ q) b (hz0 q b)
  have hball : ∀ᶠ z in 𝓝 z0, ‖z - z0‖ < 1 := by
    have : ∀ᶠ z in 𝓝 z0, dist z z0 < 1 := Metric.ball_mem_nhds z0 one_pos
    filter_upwards [this] with z hz
    rwa [← dist_eq_norm]
  filter_upwards [hev, hball] with z hz hzb r ⟨hr1, hr2⟩
  have hrabs : |r.1| ≤ |L| + W := by
    have := hWb r.2
    rw [abs_le]; constructor
    · linarith [le_abs_self L]
    · linarith [le_abs_self L]
  have hγz : ∀ q, z - S.γ q ∈ S.tile r.2 → ‖S.γ q‖ ≤ ‖z0‖ + 1 + R := by
    intro q hq
    have h1 := hR _ _ hq
    have h2 : ‖z‖ ≤ ‖z0‖ + 1 := by
      calc ‖z‖ = ‖z0 + (z - z0)‖ := by congr 1; abel
        _ ≤ ‖z0‖ + ‖z - z0‖ := norm_add_le _ _
        _ ≤ ‖z0‖ + 1 := by linarith
    calc ‖S.γ q‖ = ‖z - (z - S.γ q)‖ := by congr 1; abel
      _ ≤ ‖z‖ + ‖z - S.γ q‖ := norm_sub_le _ _
      _ ≤ ‖z0‖ + 1 + R := by linarith
  have hγz0 : ∀ q, z0 - S.γ q ∈ S.tile r.2 → ‖S.γ q‖ ≤ ‖z0‖ + 1 + R := by
    intro q hq
    have h1 := hR _ _ hq
    calc ‖S.γ q‖ = ‖z0 - (z0 - S.γ q)‖ := by congr 1; abel
      _ ≤ ‖z0‖ + ‖z0 - S.γ q‖ := norm_sub_le _ _
      _ ≤ ‖z0‖ + 1 + R := by linarith
  constructor
  · rintro ⟨q, hq, hr⟩
    have hvq : |S.v q| ≤ |L| + W := by
      have : r.1 = -S.v q := by simpa using hr
      rw [← abs_neg, ← this]; exact hrabs
    exact ⟨q, (hz q ⟨hγz q hq, hvq⟩ r.2).1 hq, hr⟩
  · rintro ⟨q, hq, hr⟩
    have hvq : |S.v q| ≤ |L| + W := by
      have : r.1 = -S.v q := by simpa using hr
      rw [← abs_neg, ← this]; exact hrabs
    exact ⟨q, (hz q ⟨hγz0 q hq, hvq⟩ r.2).2 hq, hr⟩

end regular

section continuity
variable [Countable Q] [MeasurableSpace T] [BorelSpace T] [ProperSpace T]
  [TopologicalSpace B] [DiscreteTopology B]
  {S} (P : S.Presentation) (hdeg : ∀ y ∈ S.Off, S.degree y = 1)

theorem good_slice {y : T × ℝ} (hy : S.Good y) : S.Good (y.1, 0) := by
  have h : ((0, y.2) + (y.1, 0) : T × ℝ) = y := by ext <;> simp
  exact (S.good_add_time (y.1, 0) y.2).1 (by rw [h]; exact hy)

/-- The configuration of a good point: the slice configuration translated by the height. -/
noncomputable def sliceConfig {y : T × ℝ} (hy : S.Good y) : Configuration P.subst S.w :=
  translate y.2 (S.goodConfig P hdeg (S.good_slice hy) 0)

theorem tileSet_sliceConfig {y : T × ℝ} (hy : S.Good y) :
    tileSet (S.sliceConfig P hdeg hy) = S.ambientTileSet y := by
  unfold sliceConfig
  rw [tileSet_translate, tileSet_goodConfig, ← S.ambientTileSet_add_time]
  congr 1
  ext <;> simp

theorem goodTiling_eq_sliceConfig {y : T × ℝ} (hy : S.Good y) :
    S.goodTiling P hdeg hy = Quotient.mk _ (S.sliceConfig P hdeg hy) := by
  apply Quotient.sound
  change tileSet _ = tileSet _
  rw [tileSet_goodConfig, tileSet_sliceConfig]

/-- **Locally constant indexed slice.** -/
theorem eventually_slice_agree {y0 : T × ℝ} (hy0 : S.Good y0) (n : ℕ) :
    ∀ᶠ z in 𝓝 y0.1, ∀ hz : S.Good (z, 0), ∀ i : ℤ, |i| ≤ (n : ℤ) →
      (S.goodConfig P hdeg hz 0).label i = (S.goodConfig P hdeg (S.good_slice hy0) 0).label i ∧
      (S.goodConfig P hdeg hz 0).endpoint i =
        (S.goodConfig P hdeg (S.good_slice hy0) 0).endpoint i := by
  have hy00 := S.good_slice hy0
  set P0 := S.goodPartition P hdeg hy00 with hP0
  set o0 := S.originAt P hdeg hy00 0 with ho0
  -- a window radius controlling the walk
  obtain ⟨L, hL0, hL⟩ : ∃ L : ℝ, 0 ≤ L ∧ ∀ i : ℤ, |i| ≤ (n : ℤ) + 1 →
      -L ≤ P0.endpointAt o0 i ∧ P0.endpointAt o0 i ≤ L := by
    refine ⟨∑ i ∈ Finset.Icc (-((n : ℤ) + 1)) ((n : ℤ) + 1), |P0.endpointAt o0 i|,
      Finset.sum_nonneg fun _ _ => abs_nonneg _, fun i hi => ?_⟩
    have hmem : i ∈ Finset.Icc (-((n : ℤ) + 1)) ((n : ℤ) + 1) := by
      rw [Finset.mem_Icc]; rw [abs_le] at hi; exact hi
    have this : |P0.endpointAt o0 i| ≤
        ∑ i ∈ Finset.Icc (-((n : ℤ) + 1)) ((n : ℤ) + 1), |P0.endpointAt o0 i| :=
      Finset.single_le_sum (f := fun i => |P0.endpointAt o0 i|) (fun _ _ => abs_nonneg _) hmem
    constructor
    · linarith [neg_abs_le (P0.endpointAt o0 i)]
    · linarith [le_abs_self (P0.endpointAt o0 i)]
  have hreg : ∀ q b, y0.1 - S.γ q ∉ frontier (S.tile b) := by
    intro q b
    have := S.regular_not_mem_frontier hy00.1 q b
    simpa using this
  filter_upwards [S.eventually_tileSet_window y0.1 (fun q b => by simpa using hreg q b) L]
    with z hz hzg i hi
  set P' := S.goodPartition P hdeg hzg with hP'
  set o' := S.originAt P hdeg hzg 0 with ho'
  have hwin : ∀ r : ℝ × B, r.1 ≤ L ∧ -L ≤ r.1 + S.w r.2 → (r ∈ P0.tiles ↔ r ∈ P'.tiles) := by
    intro r hr
    exact (hz r hr).symm
  have ho : o0.val = o'.val := by
    have hc0 : o0.val.1 ≤ 0 ∧ 0 < o0.val.1 + S.w o0.val.2 := ((P0.cover 0).choose_spec).2
    have hc' : o'.val.1 ≤ 0 ∧ 0 < o'.val.1 + S.w o'.val.2 := ((P'.cover 0).choose_spec).2
    have hwin0 : o0.val.1 ≤ L ∧ -L ≤ o0.val.1 + S.w o0.val.2 := by
      refine ⟨by linarith [hc0.1], ?_⟩
      have := hc0.2; linarith
    have hin' : o0.val ∈ P'.tiles := (hwin _ hwin0).1 o0.property
    exact P'.owner_unique hin' o'.property ⟨hc0.1, hc0.2⟩ ⟨hc'.1, hc'.2⟩
  have hagree := LabelledIntervalPartition.tileAt_agree P0 P' L hwin o0 o' ho n hL i hi
  exact ⟨by simpa [goodConfig, LabelledIntervalPartition.labelAt] using
      congrArg Prod.snd hagree.symm,
    by simpa [goodConfig, LabelledIntervalPartition.endpointAt] using
      congrArg Prod.fst hagree.symm⟩

theorem continuous_sliceConfig :
    Continuous (fun y : {y : T × ℝ // S.Good y} => S.sliceConfig P hdeg y.2) := by
  have hz : Continuous (fun y : {y : T × ℝ // S.Good y} => y.1.1) :=
    continuous_fst.comp continuous_subtype_val
  have hs : Continuous (fun y : {y : T × ℝ // S.Good y} => y.1.2) :=
    continuous_snd.comp continuous_subtype_val
  apply continuous_induced_rng.2
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
  · refine continuous_iff_continuousAt.2 fun y0 => ?_
    have hev := (hz.tendsto y0).eventually
      (S.eventually_slice_agree P hdeg y0.2 i.natAbs)
    refine (continuousAt_const (y := (S.goodConfig P hdeg (S.good_slice y0.2) 0).label i)).congr ?_
    filter_upwards [hev] with y hy
    exact ((hy (S.good_slice y.2) i (by rw [Int.abs_eq_natAbs])).1).symm
  · refine continuous_iff_continuousAt.2 fun y0 => ?_
    have hev := (hz.tendsto y0).eventually
      (S.eventually_slice_agree P hdeg y0.2 i.natAbs)
    have hc : ContinuousAt (fun y : {y : T × ℝ // S.Good y} =>
        (S.goodConfig P hdeg (S.good_slice y.2) 0).endpoint i) y0 := by
      refine (continuousAt_const (y := (S.goodConfig P hdeg (S.good_slice y0.2) 0).endpoint i)).congr ?_
      filter_upwards [hev] with y hy
      exact ((hy (S.good_slice y.2) i (by rw [Int.abs_eq_natAbs])).2).symm
    exact hc.add hs.continuousAt

/-- **The physical tiling of a good point depends continuously on the point.** -/
theorem continuous_goodTiling :
    Continuous (fun y : {y : T × ℝ // S.Good y} => S.goodTiling P hdeg y.2) := by
  have : (fun y : {y : T × ℝ // S.Good y} => S.goodTiling P hdeg y.2) =
      (Quotient.mk (physicalSetoid P.subst S.w)) ∘
        (fun y : {y : T × ℝ // S.Good y} => S.sliceConfig P hdeg y.2) := by
    funext y; exact S.goodTiling_eq_sliceConfig P hdeg y.2
  rw [this]
  exact continuous_quot_mk.comp (S.continuous_sliceConfig P hdeg)

end continuity

end SelfReplicatingTiling

end Foundations.Substitutions.Geometry
