import Foundations.Substitutions.WilsonTick.RavelCloverNativeCommonDepth

/-! # Propagation of arbitrary signed superpositions through a single native insertion -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open scoped MatrixOrder InnerProductSpace
variable {I : Type} [Fintype I]
variable {N p c d H m : ℕ} {x : Site (ravelLattice g slope N p)}
  {Y : I → Chain (ravelLattice g slope N p)}


def packet (g : GaugeGroup) (slope : ℝ) (N p : ℕ)
    (Y : I → Chain (ravelLattice g slope N p)) (v : I → ℝ) : HalfRead g slope N p :=
  fun U => ∑ i, v i * word g slope N p (Y i).sites U

def cost (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (X : HalfRead g slope N p) :=
  pairing g slope N p X X

theorem packet_eq (hz : 0 < traceNormalization g slope N)
    (fy : ∀ i, Fits g slope N p (Y i).sites) (v : I → ℝ) :
    cost g slope N p (packet g slope N p Y v) =
      ∑ i, ∑ j, v i * (overlap g slope N p (Y i) (Y j) * v j) := by
  have := law_prob g slope N p
  let X := fun i => word g slope N p (Y i).sites
  have cx (i) : Continuous (X i) := word_cont _ _ _ _ _
  refine (SlicePacket.weighted_form (law g slope N p) X X cx cx v).trans ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [overlap,joined_moment hz (fy i) (fy j),Complex.ofReal_re]
  change v i * v j * pairing g slope N p (X i) (X j) =
    v i * (pairing g slope N p (X i) (X j) * v j)
  ring

theorem packet_moment (hz : 0 < traceNormalization g slope N)
    (v : I → ℝ) {k : ℕ} (fy : ∀ i, Fits g slope N p (walk c x (Y i) k).sites) :
    cost g slope N p (packet g slope N p (fun i => walk c x (Y i) k) v) =
      quadratic (columnKernel g slope N p c x Y) v k := by
  rw [packet_eq hz fy]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mixed_walk (x := x) (Y := Y) (c := c) hz i j (k := k) (a := k) (b := k) (by omega)]

def PacketEstimate (g : GaugeGroup) (slope : ℝ) (N p c d H n s : ℕ)
    (x : Site (ravelLattice g slope N p)) :=
  ∀ (J : Type) [Fintype J] (Z : J → Chain (ravelLattice g slope N p)),
    (∀ i, (Z i).count ≤ n) → (∀ i, Strip d H (Z i).sites) →
    (∀ i, Apart (2*d+1) (Z i).sites) → ∀ v : J → ℝ,
    cost g slope N p (packet g slope N p (fun i => push c x (Z i)) v) ≤
      ((N:ℝ)+2)^9 * cost g slope N p (packet g slope N p Z v) +
        (∑ i, |v i|)^2 / ((N:ℝ)+2)^s

theorem packet_estimate (hg : g.IsSimple) (hs : 0 < slope) :
    ∀ᶠ N in atTop, ∀ p c d H n s, ∀ x : Site (ravelLattice g slope N p),
      1 ≤ d → Strip d c (fun _ : Fin 1 => x) →
      2*(budgetDepth n s+1)*c+H ≤ half N p →
      PacketEstimate g slope N p c d H n s x := by
  obtain ⟨C,cp,cap⟩ := profile_ceiling hg hs
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  filter_upwards [cap,env,thermal_small hg hs C] with N bound e small p c d H n s x hd hx fit
    J inst Z sz strip gap v
  have hz := e.2.2.1
  let k := budgetDepth n s
  have base : 1 ≤ (N:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have room (j : ℕ) (hj : j ≤ k+1) : j*c+H ≤ half N p :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right c (by omega : j ≤ 2*(k+1))) H).trans fit
  obtain ⟨D,r,u,q⟩ := common_column hs.le hz hd hx strip (by omega : 1 ≤ k+1) fit
  have b (i : J) : columnKernel g slope N p c x Z i i (k+1) ≤
      (((N:ℝ)+2)^8)^(k+1+n) := by
    rw [column_diag hz]
    refine (bound p c d H x (Z i) hd hx (strip i) (gap i) _ (room _ le_rfl)).trans ?_
    exact (pow_le_pow_left₀ (sq_nonneg _) (small p) _).trans
      (pow_le_pow_right₀ (one_le_pow₀ base) (Nat.add_le_add_left (sz i) _))
  have z := q.mesh_step v (by positivity : 0 < (N:ℝ)+2) (n := n) (s := s) (by unfold k; omega) b
  rw [← packet_moment hz _ (fun i => walk_fit hd hx (strip i) (room 1 (by omega))),
    ← packet_moment hz _ (fun i => walk_fit hd hx (strip i) (room 0 (by omega)))] at z
  exact z

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.packet_estimate
