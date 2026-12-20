import Foundations.Substitutions.WilsonTick.RavelCloverNativeCommonQuadrature

/-! # All tails of a Wilson column in one positive spectral resolution -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open scoped MatrixOrder InnerProductSpace
variable {I : Type} [Fintype I]
variable {N p c d H m : ℕ} {x : Site (ravelLattice g slope N p)}
  {Y : I → Chain (ravelLattice g slope N p)}

def columnKernel (g : GaugeGroup) (slope : ℝ) (N p c : ℕ)
    (x : Site (ravelLattice g slope N p)) (Y : I → Chain (ravelLattice g slope N p))
    (i j : I) (k : ℕ) :=
  overlap g slope N p (Y i) (walk c x (Y j) (2*k))

omit [Fintype I] in
theorem mixed_walk (hz : 0 < traceNormalization g slope N) (i j : I)
    {a b k : ℕ} (eq : a+b = 2*k) :
    overlap g slope N p (walk c x (Y i) a) (walk c x (Y j) b) =
      columnKernel g slope N p c x Y i j k := by
  induction a generalizing b with
  | zero => rw [walk,show b=2*k by omega]; rfl
  | succ a ih =>
    rw [walk,move_one hz]
    have e : turn c (side c x a) = side c x b := by
      unfold side
      split_ifs <;> first | exact turn_invol _ _ | rfl | omega
    rw [e,← walk.eq_2 c x (Y j) b]
    exact ih (by omega)

omit [Fintype I] in
theorem column_diag (hz : 0 < traceNormalization g slope N) (i : I) (k : ℕ) :
    columnKernel g slope N p c x Y i i k = profile g slope N p c x (Y i) k :=
  (mixed_walk (c := c) (x := x) (Y := Y) hz i i (a := k) (b := k) (by omega)).symm

theorem mixed_form (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    (hd : 1 ≤ d) (hx : Strip d c (fun _ : Fin 1 => x))
    (hy : ∀ i, Strip d H (Y i).sites)
    {K : ℕ} (fit : K*c+H ≤ half N p) (q m : ℕ) (inside : ∀ i : Fin m, 2*i.val+q ≤ K) :
    PositiveGram (blocks (columnKernel g slope N p c x Y) q m) := by
  let u := fun i : I × Fin m => 2*i.2.val+q
  let X := fun i => word g slope N p (walk c x (Y i.1) (u i)).sites
  have cx (i) : Continuous (X i) := word_cont _ _ _ _ _
  have fy (i) : Fits g slope N p (walk c x (Y i.1) (u i)).sites :=
    walk_fit hd hx (hy i.1) ((Nat.add_le_add_right (Nat.mul_le_mul_right c (inside i.2)) H).trans fit)
  have e (i j : I × Fin m) :
      pairing g slope N p (X i) (X j) = blocks (columnKernel g slope N p c x Y) q m i j := by
    unfold blocks
    refine Eq.trans ?_ (mixed_walk (x := x) (Y := Y) (c := c) hz i.1 j.1
      (a := u i) (b := u j) (by unfold u; omega))
    rw [overlap,joined_moment hz (fy i) (fy j),Complex.ofReal_re]
  constructor
  · intro i j
    rw [← e,← e]
    exact pairing_symm (cx i) (cx j)
  intro v
  have := law_prob g slope N p
  have pos := pairing_nonneg (g := g) hs N p
    (Y := fun U => ∑ i, v i * X i U) (continuous_finsetSum _ fun i _ => (cx i).const_mul _)
  refine pos.trans_eq ((SlicePacket.weighted_form (law g slope N p) X X cx cx v).trans ?_)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change v i * v j * pairing g slope N p (X i) (X j) = _
  rw [e]
  ring

theorem common_column (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    (hd : 1 ≤ d) (hx : Strip d c (fun _ : Fin 1 => x))
    (hy : ∀ i, Strip d H (Y i).sites) (hm : 1 ≤ m) (fit : 2*m*c+H ≤ half N p) :
    ∃ D : ℕ, ∃ r : Fin D → ℝ, ∃ u : I → Fin D → ℝ,
      Resolves (columnKernel g slope N p c x Y) m r u :=
  common_quadrature hm (mixed_form hs hz hd hx hy fit 0 _ (fun i => by omega))
    (mixed_form hs hz hd hx hy fit 1 _ (fun i => by omega))

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.common_column
