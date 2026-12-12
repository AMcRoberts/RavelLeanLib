import Foundations.Substitutions.WilsonTick.FieldContinuumCircleRotation

/-! A thermal-size SU(2) edit can be tapered to the identity through
a collar. Interpolation stays in SU(2) and the squared increments
cost the inverse of the number of time steps. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Slice YM.Next.Foundations Orient Bridge
open scoped Quaternion

noncomputable section

def quaternionChord (g : SUtwo.El) (t : ℝ) : ℍ[ℝ] :=
  1 + t • ((lift g : ℍ[ℝ]) - 1)

theorem quaternion_chord_norm (g : SUtwo.El)
    (close : ‖(lift g : ℍ[ℝ]) - 1‖ ≤ 1/2) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    1/2 ≤ ‖quaternionChord g t‖ := by
  have h := norm_sub_norm_le (1 : ℍ[ℝ]) (quaternionChord g t)
  have eq : (1 : ℍ[ℝ]) - quaternionChord g t = -(t • ((lift g : ℍ[ℝ]) - 1)) := by
    unfold quaternionChord
    abel
  rw [eq,norm_one,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1] at h
  have e := mul_le_mul_of_nonneg_left close ht.1
  linarith only [h,e,ht.2]

def chordRotation (g : SUtwo.El) (close : ‖(lift g : ℍ[ℝ]) - 1‖ ≤ 1/2)
    (t : ℝ) (ht : t ∈ Set.Icc 0 1) : SUtwo.El :=
  Φ ⟨‖quaternionChord g t‖⁻¹ • quaternionChord g t, by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (by linarith [quaternion_chord_norm g close ht])]⟩

theorem lift_chord_rotation (g : SUtwo.El) (close : ‖(lift g : ℍ[ℝ]) - 1‖ ≤ 1/2)
    (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    (lift (chordRotation g close t ht) : ℍ[ℝ]) =
      ‖quaternionChord g t‖⁻¹ • quaternionChord g t := by
  unfold chordRotation
  rw [lift_Φ]

theorem chord_rotation_zero (g : SUtwo.El) (close : ‖(lift g : ℍ[ℝ]) - 1‖ ≤ 1/2)
    (hz : (0 : ℝ) ∈ Set.Icc 0 1) : chordRotation g close 0 hz = 1 := by
  apply lift_inj
  rw [lift_chord_rotation,lift_one]
  simp [quaternionChord]

theorem chord_rotation_one (g : SUtwo.El) (close : ‖(lift g : ℍ[ℝ]) - 1‖ ≤ 1/2)
    (ho : (1 : ℝ) ∈ Set.Icc 0 1) : chordRotation g close 1 ho = g := by
  apply lift_inj
  rw [lift_chord_rotation]
  have pt : quaternionChord g 1 = (lift g : ℍ[ℝ]) := by
    unfold quaternionChord
    simp
  rw [pt,lift_norm,inv_one,one_smul]

private theorem normalize_quaternion_distance (X Y : ℍ[ℝ])
    (hX : 1/2 ≤ ‖X‖) (hY : 0 < ‖Y‖) :
    ‖‖X‖⁻¹ • X - ‖Y‖⁻¹ • Y‖ ≤ 4 * ‖X-Y‖ := by
  have Xpos : 0 < ‖X‖ := by linarith
  have decomp : ‖X‖⁻¹ • X - ‖Y‖⁻¹ • Y =
      ‖X‖⁻¹ • (X-Y) + (‖X‖⁻¹ - ‖Y‖⁻¹) • Y := by
    simp only [smul_sub,sub_smul]
    abel
  have scal : |‖X‖⁻¹ - ‖Y‖⁻¹| * ‖Y‖ = ‖X‖⁻¹ * |‖Y‖ - ‖X‖| := by
    have e : (‖X‖⁻¹ - ‖Y‖⁻¹) * ‖Y‖ = ‖X‖⁻¹ * (‖Y‖ - ‖X‖) := by
      field_simp [Xpos.ne',hY.ne']
    calc
      _ = |(‖X‖⁻¹ - ‖Y‖⁻¹) * ‖Y‖| := by rw [abs_mul,abs_of_pos hY]
      _ = |‖X‖⁻¹ * (‖Y‖ - ‖X‖)| := congrArg abs e
      _ = _ := by rw [abs_mul,abs_of_pos (inv_pos.mpr Xpos)]
  have inv_le : ‖X‖⁻¹ ≤ 2 := by
    rw [inv_eq_one_div,div_le_iff₀ Xpos]
    linarith
  rw [decomp]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr Xpos),scal]
  have h := mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le Y X) (inv_pos.mpr Xpos).le
  rw [norm_sub_rev Y X] at h
  nlinarith only [h,mul_le_mul_of_nonneg_right inv_le (norm_nonneg (X-Y))]

/-- A short arc can be parametrized by normalized chords. The
Lipschitz constant scales with the original edit. -/
theorem chord_rotation_increment (g : SUtwo.El) (close : ‖(lift g : ℍ[ℝ]) - 1‖ ≤ 1/2)
    {s t : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    ‖(lift (chordRotation g close s hs) : ℍ[ℝ]) -
      (lift (chordRotation g close t ht) : ℍ[ℝ])‖ ≤
      4 * (|s-t| * ‖(lift g : ℍ[ℝ]) - 1‖) := by
  rw [lift_chord_rotation,lift_chord_rotation]
  have h := normalize_quaternion_distance (quaternionChord g s) (quaternionChord g t)
    (quaternion_chord_norm g close hs) (by linarith [quaternion_chord_norm g close ht])
  have diff : quaternionChord g s - quaternionChord g t =
      (s-t) • ((lift g : ℍ[ℝ]) - 1) := by
    simp only [quaternionChord,sub_smul]
    abel
  rwa [diff,norm_smul,Real.norm_eq_abs] at h


private theorem circle_thread_frame_cont {n : Side} {a : Axis} (j : ℕ) :
    Continuous (fun U : WilsonThreadHistory a n => circleThreadFrame U j) := by
  induction j with
  | zero => exact continuous_const
  | succ j ih =>
    apply continuous_pi
    intro p
    change Continuous (fun U : WilsonThreadHistory a n =>
      (U (j : Per n) p)⁻¹ * circleThreadFrame U j p)
    exact ((continuous_apply p).comp (continuous_apply (j : Per n))).inv.mul
      ((continuous_apply p).comp ih)

private theorem lift_conjugate_chord (g h : SUtwo.El) :
    ‖(lift (g * h * g⁻¹) : ℍ[ℝ]) - 1‖ = ‖(lift h : ℍ[ℝ]) - 1‖ := by
  have unit : (lift g : ℍ[ℝ]) * (lift g⁻¹ : ℍ[ℝ]) = 1 := by
    rw [← lift_mul,mul_inv_cancel,lift_one]
  rw [← unit,lift_mul,lift_mul]
  have factor : (lift g : ℍ[ℝ]) * (lift h : ℍ[ℝ]) * (lift g⁻¹ : ℍ[ℝ]) -
        (lift g : ℍ[ℝ]) * (lift g⁻¹ : ℍ[ℝ]) =
      (lift g : ℍ[ℝ]) * ((lift h : ℍ[ℝ]) - 1) * (lift g⁻¹ : ℍ[ℝ]) := by noncomm_ring
  rw [factor,norm_mul,norm_mul,lift_norm,lift_norm,one_mul,mul_one,unit]

/-- The prescribed source edit, represented in the parallel frame
at its marked time. The frame change has no chord cost. -/
def circleCollarSeed {n : Side} {a : Axis} (x w : Leaf SUtwo a n)
    (mark : Per n) (U : WilsonThreadHistory a n) (e : Tile a n) : SUtwo.El :=
  let g := circleThreadFrame U mark.val e.1
  g⁻¹ * (w e * (x e)⁻¹) * g

theorem circle_collar_seed_chord {n : Side} {a : Axis} (x w : Leaf SUtwo a n)
    (mark : Per n) (U : WilsonThreadHistory a n) (e : Tile a n) :
    ‖(lift (circleCollarSeed x w mark U e) : ℍ[ℝ]) - 1‖ =
      ‖(lift (w e * (x e)⁻¹) : ℍ[ℝ]) - 1‖ := by
  unfold circleCollarSeed
  simpa only [inv_inv] using
    lift_conjugate_chord (circleThreadFrame U mark.val e.1)⁻¹ (w e * (x e)⁻¹)

def circleCollarProfile {n : Side} {a : Axis}
    (x w : Leaf SUtwo a n) (mark : Per n) (τ : Per n → Set.Icc (0 : ℝ) 1)
    (close : ∀ e, ‖(lift (w e * (x e)⁻¹) : ℍ[ℝ]) - 1‖ ≤ 1/2)
    (U : WilsonThreadHistory a n) : WilsonLeafHistory a n :=
  fun t e => chordRotation (circleCollarSeed x w mark U e)
    ((circle_collar_seed_chord x w mark U e).trans_le (close e)) (τ t) (τ t).2

def circleCollarRotation {n : Side} {a : Axis}
    (x w : Leaf SUtwo a n) (mark : Per n) (τ : Per n → Set.Icc (0 : ℝ) 1)
    (close : ∀ e, ‖(lift (w e * (x e)⁻¹) : ℍ[ℝ]) - 1‖ ≤ 1/2)
    (U : WilsonThreadHistory a n) : WilsonLeafHistory a n :=
  circleTransportRotation U (circleCollarProfile x w mark τ close U)

theorem circle_collar_rotation_held {n : Side} {a : Axis}
    (x w : Leaf SUtwo a n) (mark : Per n) (τ : Per n → Set.Icc (0 : ℝ) 1)
    (close : ∀ e, ‖(lift (w e * (x e)⁻¹) : ℍ[ℝ]) - 1‖ ≤ 1/2)
    (one : ((τ mark : Set.Icc (0 : ℝ) 1) : ℝ) = 1) :
    ∀ U e, circleCollarRotation x w mark τ close U mark e * x e = w e := by
  intro U e
  unfold circleCollarRotation circleCollarProfile circleTransportRotation
  simp only [one]
  rw [chord_rotation_one]
  unfold circleCollarSeed
  group

theorem circle_collar_rotation_increment {n : Side} {a : Axis} (hn : 2 ≤ n.val)
    (x w : Leaf SUtwo a n) (mark : Per n) (τ : Per n → Set.Icc (0 : ℝ) 1)
    (close : ∀ e, ‖(lift (w e * (x e)⁻¹) : ℍ[ℝ]) - 1‖ ≤ 1/2)
    (U : WilsonThreadHistory a n) (t : Per n) (openCut : t.val+1 < n.val) (e : Tile a n) :
    let r := circleCollarRotation x w mark τ close U
    ‖(lift (r t e) : ℍ[ℝ]) - (lift (temporalRotationAtSource (U t) (r (t+1)) e) : ℍ[ℝ])‖ ≤
      4 * (|((τ t : Set.Icc (0 : ℝ) 1) : ℝ) - (τ (t+1) : ℝ)| *
        ‖(lift (w e * (x e)⁻¹) : ℍ[ℝ]) - 1‖) := by
  intro r
  unfold r circleCollarRotation
  rw [circle_transport_rotation_chord hn U _ t openCut]
  unfold circleCollarProfile
  have h := chord_rotation_increment (circleCollarSeed x w mark U e)
    ((circle_collar_seed_chord x w mark U e).trans_le (close e)) (τ t).2 (τ (t+1)).2
  exact h.trans_eq (congrArg (fun D : ℝ => 4 * (|(τ t : ℝ)-(τ (t+1) : ℝ)| * D))
    (circle_collar_seed_chord x w mark U e))


theorem circle_collar_rotation_continuous {n : Side} {a : Axis}
    (x w : Leaf SUtwo a n) (mark : Per n) (τ : Per n → Set.Icc (0 : ℝ) 1)
    (close : ∀ e, ‖(lift (w e * (x e)⁻¹) : ℍ[ℝ]) - 1‖ ≤ 1/2) :
    Continuous (circleCollarRotation x w mark τ close) := by
  have frame (j : ℕ) (e : Tile a n) :
      Continuous (fun U : WilsonThreadHistory a n => circleThreadFrame U j e.1) :=
    (continuous_apply _).comp (circle_thread_frame_cont j)
  have prof (t : Per n) (e : Tile a n) :
      Continuous (fun U => circleCollarProfile x w mark τ close U t e) := by
    let g := fun U => circleCollarSeed x w mark U e
    have gc : Continuous g := ((frame _ _).inv.mul continuous_const).mul (frame _ _)
    let A := fun U => quaternionChord (g U) (τ t)
    have lifted : Continuous (fun U => (lift (g U) : ℍ[ℝ])) :=
      (continuous_subtype_val.comp lift_cont).comp gc
    have scalar : Continuous (fun _ : WilsonThreadHistory a n => (τ t : ℝ)) := continuous_const
    have ac : Continuous A := by
      change Continuous (fun U => (1 : ℍ[ℝ]) + ((τ t : ℝ) • ((lift (g U) : ℍ[ℝ])-1)))
      exact continuous_const.add (scalar.smul (lifted.sub continuous_const))
    have apos (U) : (‖A U‖ : ℝ) ≠ 0 := by
      have h := quaternion_chord_norm (g U) ((circle_collar_seed_chord x w mark U e).trans_le (close e))
        (τ t).2
      change 1/2 ≤ ‖A U‖ at h
      linarith
    have c := (ac.norm.inv₀ apos).smul ac
    apply Φ_cont.comp
    exact Continuous.subtype_mk c _
  apply continuous_pi
  intro t
  apply continuous_pi
  intro e
  exact ((frame t.val e).mul (prof t e)).mul (frame t.val e).inv

theorem circle_collar_rotation_zero {n : Side} {a : Axis}
    (x w : Leaf SUtwo a n) (mark : Per n) (τ : Per n → Set.Icc (0 : ℝ) 1)
    (close : ∀ e, ‖(lift (w e * (x e)⁻¹) : ℍ[ℝ]) - 1‖ ≤ 1/2)
    (U : WilsonThreadHistory a n) (t : Per n) (zero : (τ t : ℝ) = 0) (e : Tile a n) :
    circleCollarRotation x w mark τ close U t e = 1 := by
  unfold circleCollarRotation circleTransportRotation circleCollarProfile
  simp only [zero]
  rw [chord_rotation_zero]
  group

/-- The squared temporal cost of the actual short rotation on a
linear collar scales as the inverse collar width. -/
theorem circle_collar_rotation_energy {n : Side} {a : Axis} (hn : 2 ≤ n.val)
    (x w : Leaf SUtwo a n) (mark : Per n) (τ : Per n → Set.Icc (0 : ℝ) 1)
    (close : ∀ e, ‖(lift (w e * (x e)⁻¹) : ℍ[ℝ]) - 1‖ ≤ 1/2)
    (U : WilsonThreadHistory a n) (start width : ℕ) (widthPos : 0 < width)
    (openCollar : start+width < n.val) (e : Tile a n)
    (lip : ∀ j ∈ Finset.range width,
      |(τ ((start+j : ℕ) : Per n) : ℝ) - (τ (((start+j : ℕ) : Per n)+1) : ℝ)| ≤ 1/(width : ℝ)) :
    let r := circleCollarRotation x w mark τ close U
    (∑ j ∈ Finset.range width,
      ‖(lift (r ((start+j : ℕ) : Per n) e) : ℍ[ℝ]) -
        (lift (temporalRotationAtSource (U ((start+j : ℕ) : Per n))
          (r (((start+j : ℕ) : Per n)+1)) e) : ℍ[ℝ])‖^2) ≤
        (4 * ‖(lift (w e * (x e)⁻¹) : ℍ[ℝ]) - 1‖)^2 / width := by
  intro r
  unfold r circleCollarRotation
  apply circle_transport_collar_energy hn U _ start width widthPos openCollar e
  intro j hj
  unfold circleCollarProfile
  have step := chord_rotation_increment (circleCollarSeed x w mark U e)
    ((circle_collar_seed_chord x w mark U e).trans_le (close e))
    (τ ((start+j : ℕ) : Per n)).2 (τ (((start+j : ℕ) : Per n)+1)).2
  have eq := congrArg
    (fun D : ℝ => 4 * (|(τ ((start+j : ℕ) : Per n) : ℝ) -
      (τ (((start+j : ℕ) : Per n)+1) : ℝ)| * D)) (circle_collar_seed_chord x w mark U e)
  refine (step.trans_eq eq).trans ?_
  have h := mul_le_mul_of_nonneg_right (lip j hj)
    (norm_nonneg ((lift (w e * (x e)⁻¹) : ℍ[ℝ]) - 1))
  calc
    _ ≤ 4 * ((1/(width : ℝ)) * ‖(lift (w e * (x e)⁻¹) : ℍ[ℝ]) - 1‖) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by ring


/-- A piecewise linear profile supported in the two time collars of
a marked slice, with value one at the marked slice. -/
def circleTentProfile {n : Side} (mark : Per n) (width : ℕ) (h : 0 < width)
    (t : Per n) : Set.Icc (0 : ℝ) 1 :=
  ⟨max (1 - |(t.val : ℝ) - mark.val| / (width : ℝ)) 0,
    le_max_right _ _,max_le (by
      have : 0 ≤ |(t.val : ℝ)-mark.val| / (width : ℝ) := by positivity
      linarith) zero_le_one⟩

theorem circle_tent_at_mark {n : Side} (mark : Per n) (width : ℕ) (h : 0 < width) :
    (circleTentProfile mark width h mark : ℝ) = 1 := by
  simp [circleTentProfile]

theorem circle_tent_zero {n : Side} (mark t : Per n) (width : ℕ) (h : 0 < width)
    (out : (width : ℝ) ≤ |(t.val : ℝ) - mark.val|) :
    (circleTentProfile mark width h t : ℝ) = 0 := by
  have hp : 0 < (width : ℝ) := by exact_mod_cast h
  exact max_eq_right (sub_nonpos.mpr ((le_div_iff₀ hp).mpr (by simpa using out)))

theorem circle_tent_increment {n : Side} (hn : 2 ≤ n.val) (mark t : Per n)
    (width : ℕ) (h : 0 < width) (openCut : t.val+1 < n.val) :
    |(circleTentProfile mark width h t : ℝ) - (circleTentProfile mark width h (t+1) : ℝ)| ≤
      1/(width : ℝ) := by
  have hp : 0 < (width : ℝ) := by exact_mod_cast h
  have k : (t+1).val = t.val+1 := by
    rw [ZMod.val_add,TorusPlaquetteOrder.val_one hn,Nat.mod_eq_of_lt openCut]
  have k' : ((t+1).val : ℝ) = (t.val : ℝ)+1 := by exact_mod_cast k
  unfold circleTentProfile
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have e : 1 - |(t.val : ℝ)-mark.val|/(width : ℝ) -
      (1 - |((t+1).val : ℝ)-mark.val|/(width : ℝ)) =
      (|((t+1).val : ℝ)-mark.val| - |(t.val : ℝ)-mark.val|) / (width : ℝ) := by ring
  rw [e,abs_div,abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  have step := abs_abs_sub_abs_le_abs_sub (((t+1).val : ℝ)-mark.val) ((t.val : ℝ)-mark.val)
  rw [k',show (t.val : ℝ)+1-mark.val-((t.val : ℝ)-mark.val) = 1 by ring,abs_one] at step
  rw [k']
  exact step

/-- An explicit continuous, thread-dependent rotation is available
for every thermal-size held-leaf edit. It is the identity beyond the
collars and its temporal mismatch only pays the profile increments. -/
theorem circle_tent_rotation_exists {n : Side} {a : Axis}
    (x w : Leaf SUtwo a n) (mark : Per n) (width : ℕ) (h : 0 < width)
    (close : ∀ e, ‖(lift (w e * (x e)⁻¹) : ℍ[ℝ]) - 1‖ ≤ 1/2) :
    ∃ r : WilsonThreadHistory a n → WilsonLeafHistory a n,
      Continuous r ∧ (∀ U e, r U mark e * x e = w e) ∧
      (∀ U t e, (width : ℝ) ≤ |(t.val : ℝ)-mark.val| → r U t e = 1) := by
  let τ := circleTentProfile mark width h
  exact ⟨circleCollarRotation x w mark τ close,circle_collar_rotation_continuous x w mark τ close,
    circle_collar_rotation_held x w mark τ close (circle_tent_at_mark mark width h),
    fun U t e he => circle_collar_rotation_zero x w mark τ close U t (circle_tent_zero mark t width h he) e⟩


theorem circle_tent_rotation_temporal_budget {n : Side} {a : Axis} (hn : 2 ≤ n.val)
    (x w : Leaf SUtwo a n) (mark : Per n) (start width : ℕ) (h : 0 < width)
    (openCollar : start+width < n.val)
    (close : ∀ e, ‖(lift (w e * (x e)⁻¹) : ℍ[ℝ]) - 1‖ ≤ 1/2)
    (U : WilsonThreadHistory a n) (e : Tile a n) :
    let r := circleCollarRotation x w mark (circleTentProfile mark width h) close U
    (∑ j ∈ Finset.range width,
      ‖(lift (r ((start+j : ℕ) : Per n) e) : ℍ[ℝ]) -
        (lift (temporalRotationAtSource (U ((start+j : ℕ) : Per n))
          (r (((start+j : ℕ) : Per n)+1)) e) : ℍ[ℝ])‖^2) ≤
        (4 * ‖(lift (w e * (x e)⁻¹) : ℍ[ℝ]) - 1‖)^2 / width := by
  apply circle_collar_rotation_energy hn x w mark _ close U start width h openCollar e
  intro j hj
  apply circle_tent_increment hn _ _ width h
  have jlt := Finset.mem_range.mp hj
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  omega


theorem circle_collar_rotation_chord_from_identity {n : Side} {a : Axis}
    (x w : Leaf SUtwo a n) (mark : Per n) (τ : Per n → Set.Icc (0 : ℝ) 1)
    (close : ∀ e, ‖(lift (w e * (x e)⁻¹) : ℍ[ℝ]) - 1‖ ≤ 1/2)
    (U : WilsonThreadHistory a n) (t : Per n) (e : Tile a n) :
    ‖(lift (circleCollarRotation x w mark τ close U t e) : ℍ[ℝ]) - 1‖ ≤
      4 * ((τ t : ℝ) * ‖(lift (w e * (x e)⁻¹) : ℍ[ℝ]) - 1‖) := by
  unfold circleCollarRotation circleTransportRotation
  rw [lift_conjugate_chord]
  unfold circleCollarProfile
  have hz : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h := chord_rotation_increment (circleCollarSeed x w mark U e)
    ((circle_collar_seed_chord x w mark U e).trans_le (close e)) (τ t).2 hz
  rw [chord_rotation_zero,lift_one,sub_zero,abs_of_nonneg (τ t).2.1] at h
  exact h.trans_eq (congrArg (fun D : ℝ => 4 * ((τ t : ℝ) * D))
    (circle_collar_seed_chord x w mark U e))

end
end Foundations.Substitutions.WilsonTick
