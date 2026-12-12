import Foundations.Substitutions.WilsonTick.Ground

/-! Replica loss for the vacuum-normalized physical transfer. -/

namespace Foundations.Substitutions.WilsonTick.Doeblin

open Filter MeasureTheory

noncomputable section

variable {X : Type*} [MeasurableSpace X] [Nonempty X]
  {μ : Measure X} [IsProbabilityMeasure μ] {k : X → X → ℝ} {δ : ℝ}

/-- The transition density of `ratio` relative to the reference measure. -/
def rowDensity (μ : Measure X) (k : X → X → ℝ) (h : X → ℝ) (x y : X) : ℝ :=
  k x y * h y / op μ k h x

omit [IsProbabilityMeasure μ] in
lemma Bounds.rowDensity_bm (hk : Bounds k δ) {h : X → ℝ} (hh : BM h) (x : X) :
    BM (rowDensity μ k h x) := by
  change BM (fun y => k x y * h y / op μ k h x)
  simpa only [div_eq_mul_inv] using
    ((hk.row_bm x).mul hh).mul (BM.const (op μ k h x)⁻¹)

lemma Bounds.rowDensity_nonneg (hk : Bounds k δ) {h : X → ℝ} (hh : Weight h) (x y : X) :
    0 ≤ rowDensity μ k h x y :=
  div_nonneg (mul_nonneg ((hk.pos).le.trans (hk.low x y)) (hh.pos y).le) (hk.op_pos hh x).le

lemma Bounds.rowDensity_one (hk : Bounds k δ) {h : X → ℝ} (hh : Weight h) (x : X) :
    ∫ y, rowDensity μ k h x y ∂μ = 1 := by
  simp only [rowDensity]
  rw [integral_div]
  exact div_self (hk.op_pos hh x).ne'

omit [Nonempty X] [IsProbabilityMeasure μ] in
lemma integral_rowDensity_mul (h f : X → ℝ) (x : X) :
    ∫ y, rowDensity μ k h x y * f y ∂μ = ratio μ k h f x := by
  unfold ratio op
  rw [← integral_div]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by unfold rowDensity op; ring

private theorem normalized_replica_square {w f : X → ℝ} (hw : BM w) (hf : BM f)
    (hone : ∫ y, w y ∂μ = 1) :
    ∫ y, ∫ z, w y * w z * (f y - f z) ^ 2 ∂μ ∂μ =
      2 * ((∫ y, w y * (f y * f y) ∂μ) - (∫ y, w y * f y ∂μ) ^ 2) := by
  let F := ∫ y, w y * f y ∂μ
  let Q := ∫ y, w y * (f y * f y) ∂μ
  have wf := (hw.mul hf).int (μ := μ)
  have wff := (hw.mul (hf.mul hf)).int (μ := μ)
  have inner (y : X) :
      (∫ z, w y * w z * (f y - f z) ^ 2 ∂μ) =
        (w y * (f y * f y) + w y * Q) - (2 * F) * (w y * f y) := by
    have e (z : X) :
        w y * w z * (f y - f z) ^ 2 =
          ((w y * (f y * f y)) * w z + w y * (w z * (f z * f z))) -
            (2 * (w y * f y)) * (w z * f z) := by ring
    simp_rw [e]
    rw [integral_sub (f := fun z => (w y * (f y * f y)) * w z + w y * (w z * (f z * f z)))
        (g := fun z => (2 * (w y * f y)) * (w z * f z))
        ((hw.int.const_mul _).add (wff.const_mul _)) (wf.const_mul _),
      integral_add (f := fun z => (w y * (f y * f y)) * w z)
        (g := fun z => w y * (w z * (f z * f z))) (hw.int.const_mul _) (wff.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, hone, mul_one]
    change _ - (2 * (w y * f y)) * F = _
    ring
  simp_rw [inner]
  rw [integral_sub (f := fun y => w y * (f y * f y) + w y * Q)
      (g := fun y => (2 * F) * (w y * f y)) (wff.add (hw.int.mul_const Q)) (wf.const_mul _),
    integral_add (f := fun y => w y * (f y * f y)) (g := fun y => w y * Q) wff
      (hw.int.mul_const Q), integral_mul_const, integral_const_mul, hone, one_mul]
  change Q + Q - 2 * F * F = 2 * (Q - F ^ 2)
  ring

/-- Squared difference of two physical successors with the same preceding slice. -/
def replicaLoss (μ : Measure X) (k : X → X → ℝ) (h f : X → ℝ) (x : X) : ℝ :=
  ∫ y, ∫ z, rowDensity μ k h x y * rowDensity μ k h x z * (f y - f z) ^ 2 ∂μ ∂μ

theorem Bounds.replicaLoss_eq (hk : Bounds k δ) {h f : X → ℝ}
    (hh : Weight h) (hf : BM f) (x : X) :
    replicaLoss μ k h f x =
      2 * (ratio μ k h (fun y => f y * f y) x - ratio μ k h f x ^ 2) := by
  unfold replicaLoss
  rw [normalized_replica_square (hk.rowDensity_bm (μ := μ) hh.bm x) hf
    (hk.rowDensity_one (μ := μ) hh x), integral_rowDensity_mul, integral_rowDensity_mul]

/-- Vacuum (L^2) loss of one physical transfer equals half the replica loss. -/
theorem Ground.vacuum_replica_loss (hk : Bounds k δ) {l : ℝ} {h f : X → ℝ}
    (hh : Ground μ k l h) (hsym : ∀ x y, k x y = k y x) (hf : BM f) :
    vac μ h (replicaLoss μ k h f) =
      2 * (vac μ h (fun y => f y * f y) - vac μ h (fun y => ratio μ k h f y ^ 2)) := by
  let F := ratio μ k h f
  have hF : BM F := hk.ratio_bm (μ := μ) hh.weight hf
  have h₁ := (hh.sq_bm.mul (hk.ratio_bm (μ := μ) hh.weight (hf.mul hf))).int (μ := μ)
  have h₂ : Integrable (fun x => h x ^ 2 * F x ^ 2) μ := by
    simpa only [pow_two] using (hh.sq_bm.mul (hF.mul hF)).int (μ := μ)
  unfold vac
  have e (x : X) : h x ^ 2 * replicaLoss μ k h f x =
      2 * (h x ^ 2 * ratio μ k h (fun y => f y * f y) x - h x ^ 2 * F x ^ 2) := by
    rw [hk.replicaLoss_eq hh.weight hf]
    change _ = 2 * (h x ^ 2 * ratio μ k h (fun y => f y * f y) x -
      h x ^ 2 * ratio μ k h f x ^ 2)
    ring
  simp_rw [e]
  rw [integral_const_mul, integral_sub h₁ h₂, hh.stationary hk hsym (hf.mul hf)]
  unfold F
  ring

/-- In a two-step bridge even the unnormalized middle density has no middle ground factor. -/
theorem Ground.rowDensity_two_step {l : ℝ} {h : X → ℝ} (hh : Ground μ k l h) (x y z : X) :
    rowDensity μ k h x y * rowDensity μ k h y z =
      (h z / (l ^ 2 * h x)) * (k x y * k y z) := by
  unfold rowDensity
  rw [hh.eigen x, hh.eigen y]
  field_simp [hh.lam_pos.ne', (hh.weight.pos x).ne', (hh.weight.pos y).ne']

/-- The normalized middle law conditioned on both endpoints is the bare two-slab bridge. -/
theorem Ground.rowDensity_bridge {l : ℝ} {h : X → ℝ}
    (hh : Ground μ k l h) (x y z : X) :
    (rowDensity μ k h x y * rowDensity μ k h y z) /
        (∫ u, rowDensity μ k h x u * rowDensity μ k h u z ∂μ) =
      (k x y * k y z) / ∫ u, k x u * k u z ∂μ := by
  simp_rw [hh.rowDensity_two_step]
  rw [integral_const_mul]
  have hl : l ≠ 0 := hh.lam_pos.ne'
  have hx := (hh.weight.pos x).ne'
  have hz := (hh.weight.pos z).ne'
  have hne : h z / (l ^ 2 * h x) ≠ 0 := div_ne_zero hz (mul_ne_zero (pow_ne_zero 2 hl) hx)
  exact mul_div_mul_left _ _ hne

end

end Foundations.Substitutions.WilsonTick.Doeblin

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice Doeblin

noncomputable section

variable {G : Gauge} {n : Side} {a : Axis} {β : ℝ}

/-- Physical one-tick vacuum loss, evaluated with two independent successors of the same slice. -/
theorem heat_vacuum_replica_loss (hβ : 0 ≤ β) {f : Leaf G a n → ℝ} (hf : BM f) :
    let μ := trans n G a
    let k := heatR (G := G) (n := n) a β
    let h := top μ k
    vac μ h (replicaLoss μ k h f) =
      2 * (vac μ h (fun y => f y * f y) - vac μ h (fun y => ratio μ k h f y ^ 2)) :=
  (heat_ground hβ).vacuum_replica_loss (slab_bounds hβ) (heatR_symm a β) hf

/-- The physical middle-slice law given its neighbours. -/
theorem heat_bridge_middle (hβ : 0 ≤ β) (x y z : Leaf G a n) :
    let μ := trans n G a
    let k := heatR (G := G) (n := n) a β
    let h := top μ k
    (rowDensity μ k h x y * rowDensity μ k h y z) /
        (∫ u, rowDensity μ k h x u * rowDensity μ k h u z ∂μ) =
      (k x y * k y z) / ∫ u, k x u * k u z ∂μ :=
  (heat_ground hβ).rowDensity_bridge x y z

/-- The two temporal threads can be retained as latent variables with the exact Wilson weight. -/
theorem heat_bridge_thread_integral (x y z : Leaf G a n) :
    heatR a β x y * heatR a β y z =
      ∫ u, ∫ v, Slice.weight a β x y u * Slice.weight a β y z v ∂threads n G a ∂threads n G a := by
  simp_rw [integral_const_mul]
  rw [integral_mul_const]
  rfl

/-- With both temporal threads retained, the bridge has the full Wilson potential on the
middle slice and half potentials on the two endpoint slices. -/
theorem heat_bridge_thread_weight (x y z : Leaf G a n) (u v : Thread G a n) :
    Slice.weight a β x y u * Slice.weight a β y z v =
      evenPart a β x * evenPart a β z *
        Real.exp (-β * (potential a y + transition a x y u + transition a y z v)) := by
  unfold Slice.weight evenPart
  simp_rw [← Real.exp_add]
  congr 1
  ring

/-- Swapping the tails of two histories at a cut changes only the kinetic plaquettes
crossing the cut. The two potential factors on each side cancel in the comparison. -/
theorem paired_seam_exchange (x x' y y' : Leaf G a n) (u v : Thread G a n) :
    Slice.weight a β x y' u * Slice.weight a β x' y v =
      Real.exp (-β * (transition a x y' u + transition a x' y v -
        transition a x y u - transition a x' y' v)) *
        (Slice.weight a β x y u * Slice.weight a β x' y' v) := by
  unfold Slice.weight evenPart
  simp_rw [← Real.exp_add]
  congr 1
  ring

end

end Foundations.Substitutions.WilsonTick
