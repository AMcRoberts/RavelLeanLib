import Foundations.Substitutions.WilsonTick.RavelPacketTransfer

/-! # Spatial superpositions on one pair of refinements -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {α ι : Type*} [Fintype ι]
  (D : SiteSchedule g slope α) (u : ι → α) (w : ι → ℝ)

def packetValue (G : α × α → ℝ) :=
  ∑ i, ∑ j, w i * w j * G (u i,u j)

def packetSize (w : ι → ℝ) := ∑ i, ∑ j, |w i * w j|

theorem packet_eval (N p k : ℕ) :
    packetTrace (packetAt D u w N p) (2*k+1) =
    packetValue u w (fun a => spatialEntry g slope (traceNormalization g slope)
      N p (separationSchedule D a N p) k) := by
  unfold packetTrace SlicePacket.corr packetValue
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm]
  rfl

structure SpatialFamily (D : SiteSchedule g slope α) (m o : ℕ → ℕ)
    (F : α × α → ℕ → ℝ → ℝ) (G : α × α → ℝ → ℝ) : Prop where
  meshMono : StrictMono m
  volumeMono : StrictMono o
  mesh : SpatialMesh (separationSchedule D) m F
  volume : ∀ a t, 0 < t → Tendsto (fun i => F a (o i) t) atTop (𝓝 (G a t))

namespace SpatialFamily
variable {D} {m o : ℕ → ℕ} {F : α × α → ℕ → ℝ → ℝ} {G : α × α → ℝ → ℝ}
  (L : SpatialFamily D m o F G)

include L in
theorem entries {t : ℝ} (ht : 0 < t) (fit : t ≤ traceRadius) (hg : g.IsSimple)
    (hs : 0 < slope) (a : α × α) : zoomWeight t * |G a t| ≤ 1 := by
  apply le_of_tendsto ((L.volume _ _ ht).abs.const_mul _)
  refine Eventually.of_forall fun i => ?_
  have hi : t ∈ timeRange (o i) := ⟨ht,by linarith [fit.trans_lt radius_lt,Nat.cast_nonneg (α := ℝ) (o i)]⟩
  have c := L.mesh a _ _ hi _ ((oddScale_tendsto ht.le).comp L.meshMono.tendsto_atTop)
  apply le_of_tendsto (c.abs.const_mul _)
  filter_upwards [L.meshMono.tendsto_atTop.eventually (shift_bound hs (separationSchedule D) a hi),
    L.meshMono.tendsto_atTop.eventually (envelope_exact hg hs),
    L.meshMono.tendsto_atTop.eventually (oddScale_eventually ht hi.2)] with n b e z
  exact (mul_le_mul_of_nonneg_left b (zoomWeight_pos ht (fit.trans_lt radius_lt)).le).trans
    (e.1 _ _ ht fit z.1)

include L in
theorem packet_cap (hg : g.IsSimple) (hs : 0 < slope) {t : ℝ}
    (ht : 0 < t) (fit : t ≤ traceRadius) :
    zoomWeight t * packetValue u w (fun a => G a t) ≤ packetSize w := by
  unfold packetValue packetSize
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_left_comm]
  have e := L.entries ht fit hg hs (u i,u j)
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul (zoomWeight t),abs_of_pos (zoomWeight_pos ht (fit.trans_lt radius_lt))]
  exact mul_le_of_le_one_right (abs_nonneg _) e

include L in
theorem mesh_packet (p : ℕ) (t : ℝ) (ht : 0 < t) (fit : t < (p:ℝ)+1) (k : ℕ → ℕ)
    (lim : Tendsto (fun i => oddTraceTime (m i) (k i)) atTop (𝓝 t)) :
    Tendsto (fun i => packetTrace (packetAt D u w (m i) p) (2*k i+1)) atTop
      (𝓝 (packetValue u w (fun a => F a p t))) := by
  simp_rw [packet_eval,packetValue]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (L.mesh (u i,u j) p t ⟨ht,fit⟩ k lim).const_mul _

include L in
theorem volume_packet (t : ℝ) (ht : 0 < t) :
    Tendsto (fun i => packetValue u w (fun a => F a (o i) t)) atTop
      (𝓝 (packetValue u w (fun a => G a t))) :=
  tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (L.volume (u i,u j) t ht).const_mul _

include L in
theorem packet_order (hs : 0 < slope) {x y : ℝ} (hx : 0 < x) (le : x ≤ y) :
    0 ≤ packetValue u w (fun a => G a y) ∧
    packetValue u w (fun a => G a y) ≤ packetValue u w (fun a => G a x) := by
  let T := fun p t => packetValue u w (fun a => F a p t)
  have hy := hx.trans_le le
  have both : ∀ᶠ i in atTop, 0 ≤ T (o i) y ∧ T (o i) y ≤ T (o i) x := by
    filter_upwards [(tendsto_natCast_atTop_atTop.comp L.volumeMono.tendsto_atTop).eventually_gt_atTop y]
      with i hi
    have hpy : y < (o i:ℝ)+1 := by change y < (o i:ℝ) at hi; linarith
    have hpx := le.trans_lt hpy
    have b (t : ℝ) (ht : 0 < t) (fit : t < (o i:ℝ)+1) :=
      L.mesh_packet u w (o i) t ht fit _ ((oddScale_tendsto ht.le).comp L.meshMono.tendsto_atTop)
    let W := ravelWilsonFamily g slope
    have : IsProbabilityMeasure W.haar := W.probability
    have : W.haar.IsHaarMeasure := W.invariantHaar
    have e := L.meshMono.tendsto_atTop.eventually
      ((oddScale_eventually hx hpx).and (oddScale_eventually hy hpy))
    constructor
    · apply ge_of_tendsto (b y hy hpy)
      filter_upwards [e] with j bj
      exact mul_nonneg (sq_nonneg _) ((packetAt D u w (m j) (o i)).corr_nonneg W.haar
        (ravel_lattice_even slope _ _) (ravel_h_ge _ _) (ravel_beta_nonneg (g := g) hs.le _ _)
        bj.2.1 (by have := bj.2; omega))
    · apply le_of_tendsto_of_tendsto (b y hy hpy) (b x hx hpx)
      filter_upwards [e] with j bj
      have k : oddScale x (m j) ≤ oddScale y (m j) := Nat.floor_le_floor (by gcongr)
      exact mul_le_mul_of_nonneg_left ((packetAt D u w (m j) (o i)).corr_antitone W.haar
        (ravel_lattice_even slope _ _) (ravel_h_ge _ _) (ravel_beta_nonneg (g := g) hs.le _ _)
        bj.1.1 k bj.2.2) (sq_nonneg _)
  exact ⟨ge_of_tendsto (L.volume_packet u w _ hy) (both.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto (L.volume_packet u w _ hy) (L.volume_packet u w _ hx)
      (both.mono fun _ h => h.2)⟩
end SpatialFamily

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.SpatialFamily.packet_order
