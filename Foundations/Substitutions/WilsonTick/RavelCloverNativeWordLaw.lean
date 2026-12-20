import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordConnected

/-! # Centered link entries and positivity of both cut matrices -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

variable {N p n b : ℕ}


theorem pairing_sub {X Y : halfField g slope N p → ℝ} (cx : Continuous X)
    (cy : Continuous Y) (a : ℝ) :
    pairing g slope N p (fun U => X U - a) Y =
      pairing g slope N p X Y - a * pairing g slope N p (fun _ => 1) Y := by
  have := law_prob g slope N p
  let μ := law g slope N p
  have A := reflForm_integrable μ cx cy
  have B := reflForm_integrable μ (φ := fun _ => 1) continuous_const cy
  simp only [one_mul] at B
  unfold pairing reflForm
  simp only [sub_mul,one_mul]
  rw [integral_sub A (B.const_mul a),integral_const_mul]

theorem link_center (hz : 0 < traceNormalization g slope N)
    {x : Sites g slope N p n} {y : Sites g slope N p b}
    (hx : Fits g slope N p x) (hy : Fits g slope N p y) :
    pairing g slope N p (centeredHalf g slope N p x) (centeredHalf g slope N p y) =
      (moment g slope N p (join x y)).re -
        (moment g slope N p x).re * (moment g slope N p y).re := by
  have := law_prob g slope N p
  let I := fun _ : halfField g slope N p => (1:ℝ)
  have ci : Continuous I := continuous_const
  have one : pairing g slope N p I I = 1 := by simp [pairing,reflForm,I]
  have X := word_cont g slope N p x
  have Y := word_cont g slope N p y
  have z : pairing g slope N p I (centeredHalf g slope N p y) = 0 := by
    rw [pairing_symm ci (centeredHalf_cont _ _ _ _ _)]
    unfold centeredHalf
    rw [pairing_sub Y ci,one,show pairing g slope N p (word g slope N p y) I = _
      from half_mean hz hy,mul_one,sub_self]
  rw [show pairing g slope N p (centeredHalf g slope N p x) (centeredHalf g slope N p y) = _
      from pairing_sub X (centeredHalf_cont _ _ _ _ _) (moment g slope N p x).re,
    show pairing g slope N p (fun _ => 1) (centeredHalf g slope N p y) = _ from z,
    mul_zero,sub_zero,pairing_symm X (centeredHalf_cont _ _ _ _ _)]
  unfold centeredHalf
  rw [pairing_sub Y X,pairing_symm Y X,pairing_symm continuous_const X,
    half_mean hz hx,joined_moment hz hx hy,Complex.ofReal_re,mul_comm]

theorem link_entry (hz : 0 < traceNormalization g slope N)
    {x : Sites g slope N p n} {m : ℕ} (room : Room g slope N p x m)
    {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    pairing g slope N p (centeredHalf g slope N p (advance x i))
      (centeredHalf g slope N p (advance x j)) = residual g slope N p x (i+j) := by
  rw [link_center hz (room.fits hi) (room.fits hj),moment_shift hz x i,moment_shift hz x j,
    recut_value hz,pow_two]

theorem link_cut (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    {x : Sites g slope N p n} {m : ℕ} (room : Room g slope N p x m) :
    cutForm (fun j => residual g slope N p x (j-2)) 2 (m+1) := by
  intro v
  have := law_prob g slope N p
  let X := fun i : Fin (m+1) => centeredHalf g slope N p (advance x i.val)
  have cx (i) : Continuous (X i) := centeredHalf_cont _ _ _ _ _
  have pos := pairing_nonneg (g := g) hs N p
    (Y := fun U => ∑ i, v i * X i U) (continuous_finsetSum _ fun i _ => (cx i).const_mul _)
  refine pos.trans_eq ((SlicePacket.weighted_form (law g slope N p) X X cx cx v).trans ?_)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : pairing g slope N p (X i) (X j) = residual g slope N p x (i.val+j.val) :=
    link_entry hz room (by omega) (by omega)
  change v i * v j * pairing g slope N p (X i) (X j) = _
  simp only [e,Nat.add_sub_cancel]
  ring

end
end Foundations.Substitutions.WilsonTick.CloverNative
