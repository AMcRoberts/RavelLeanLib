import Foundations.Substitutions.WilsonTick.Bridge
import Foundations.Substitutions.WilsonTick.Staple

/-! Constant link modes on the actual periodic lattice.

`const g` puts the group element `g μ` on every link of direction `μ`.

* `face_const`: every face in the `(μ, ν)` plane has value `g_μ g_ν g_μ⁻¹ g_ν⁻¹`.
* `energy_const`: `energy (const g) = |sites| · ∑_{μ<ν} price (g_μ g_ν g_μ⁻¹ g_ν⁻¹)`.
* `energy_toron` (SU(2), `g = Φ ∘ x`): `energy = |sites| · ∑_{μ<ν} 2 ‖x_μ × x_ν‖²`, the exact positive,
  quartic-level cost of non-parallel constant modes; `energy_toron_zero_iff`: the constant mode is
  flat exactly when all four links commute.
* Commuting constant modes are invisible to local gauge-invariant observables
  (`toron_invisible`): with `g_μ` pairwise commuting, the explicit gauge built one axis at a time
  (`axisGauge`, `flatten`) sends every link that does not cross the coordinate seam to `1`. So a
  gauge-invariant observable that only reads non-seam links takes the same value on `const g` as on
  the trivial configuration. Translation invariance moves the seam (`translate_const`).
* The flat holonomy is seen only by winding observables: the straight Polyakov line of length `m`
  in direction `μ` reads `g_μ ^ m` (`polyakov_const`).
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open Finset YM YM.Lattice YM.Wilson YM.Next.Foundations
open Foundations.Substitutions.WilsonTick.Bridge
open scoped Quaternion

noncomputable section

set_option autoImplicit false

variable {G : Gauge} {n : Side}

/-- The constant link configuration. -/
def const (g : Axis → G.El) : Config G n := fun e => g e.2

theorem face_const (g : Axis → G.El) (p : Face (Per n)) :
    faceValue (const g) p = g p.2.val.1 * g p.2.val.2 * (g p.2.val.1)⁻¹ * (g p.2.val.2)⁻¹ := by
  simp [faceValue, square, travel, Step.read, Step.used, posDir, negDir, const, mul_assoc]

/-- **Energy of a constant mode**. -/
theorem energy_const (g : Axis → G.El) :
    energy (const (n := n) g) = (Fintype.card (Site n) : ℝ) *
      ∑ a : PlaqAxes, G.price (g a.val.1 * g a.val.2 * (g a.val.1)⁻¹ * (g a.val.2)⁻¹) := by
  unfold energy
  simp_rw [face_const]
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- **SU(2) constant modes**: the exact cost is `|sites| ∑_{μ<ν} 2 ‖x_μ × x_ν‖²`. -/
theorem energy_toron (x : Axis → S3) :
    energy (const (n := n) (Φ ∘ x)) = (Fintype.card (Site n) : ℝ) *
      ∑ a : PlaqAxes, 2 * ‖SU2.cross (x a.val.1) (x a.val.2)‖ ^ 2 := by
  rw [energy_const]
  simp only [Function.comp_apply, price_comm]

lemma cross_zero_iff (u v : ℍ[ℝ]) : SU2.cross u v = 0 ↔ u * v = v * u := by
  rw [← sub_eq_zero (a := u * v), SU2.comm_eq_cross, smul_eq_zero]; norm_num

/-- A constant SU(2) mode is flat exactly when its four links commute. -/
theorem energy_toron_zero_iff (x : Axis → S3) :
    energy (const (n := n) (Φ ∘ x)) = 0 ↔
      ∀ a : PlaqAxes, (x a.val.1 : ℍ[ℝ]) * x a.val.2 = x a.val.2 * x a.val.1 := by
  rw [energy_toron, mul_eq_zero]
  have hc : (Fintype.card (Site n) : ℝ) ≠ 0 := by positivity
  simp only [hc, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun a _ => by positivity)]
  simp [cross_zero_iff]

/-! ### Commuting constant modes are invisible to local gauge-invariant observables -/

/-- Links that do not cross the coordinate seam in their own direction. -/
def Inner (e : Edge (Site n)) : Prop := (e.1 e.2).val + 1 < (n : ℕ)

/-- The gauge `x ↦ h ^ (x_μ)` along one axis. -/
def axisGauge (h : G.El) (μ : Axis) : Site n → G.El := fun x => h ^ (x μ).val

lemma step_other (x : Site n) {μ ν : Axis} (h : ν ≠ μ) : (x + step ν : Site n) μ = x μ := by
  simp [step_apply, Ne.symm h]

lemma step_self_val (x : Site n) (μ : Axis) (hx : (x μ).val + 1 < (n : ℕ)) :
    ((x + step μ : Site n) μ).val = (x μ).val + 1 := by
  have h1 : (1 : Per n).val = 1 := by
    rw [ZMod.val_one_eq_one_mod]; exact Nat.mod_eq_of_lt (by omega)
  simp only [Pi.add_apply, step_apply, if_true]
  rw [ZMod.val_add_of_lt (by rw [h1]; exact hx), h1]

/-- Off-axis links are unchanged by an axis gauge when they commute with `h`. -/
lemma gauge_axis_other (U : Config G n) (h : G.El) {μ ν : Axis} (hν : ν ≠ μ) (x : Site n)
    (hc : Commute h (U (x, ν))) : Lattice.gauge (axisGauge h μ) U (x, ν) = U (x, ν) := by
  simp only [Lattice.gauge, axisGauge, step_other x hν]
  rw [((hc.pow_left _).eq), mul_assoc, mul_inv_cancel, mul_one]

/-- On-axis non-seam links carrying `h` are sent to `1`. -/
lemma gauge_axis_self (U : Config G n) (h : G.El) (μ : Axis) (x : Site n) (hx : Inner (x, μ))
    (hU : U (x, μ) = h) : Lattice.gauge (axisGauge h μ) U (x, μ) = 1 := by
  simp only [Lattice.gauge, axisGauge, hU]
  rw [step_self_val x μ hx, pow_succ, mul_inv_cancel]

/-- Elements commuting with every `g μ`. -/
def Cent (g : Axis → G.El) (a : G.El) : Prop := ∀ μ, Commute a (g μ)

lemma cent_gauge (g : Axis → G.El) (hg : ∀ μ ν, Commute (g μ) (g ν)) (U : Config G n)
    (hU : ∀ e, Cent g (U e)) (μ : Axis) (e : Edge (Site n)) :
    Cent g (Lattice.gauge (axisGauge (g μ) μ) U e) := by
  intro ν
  simp only [Lattice.gauge, axisGauge]
  exact (((hg μ ν).pow_left _).mul_left (hU e ν)).mul_left (((hg μ ν).pow_left _).inv_left)

lemma other_of_cent (g : Axis → G.El) (U : Config G n) (hU : ∀ e, Cent g (U e)) {μ ν : Axis}
    (hν : ν ≠ μ) (x : Site n) : Lattice.gauge (axisGauge (g μ) μ) U (x, ν) = U (x, ν) :=
  gauge_axis_other U (g μ) hν x (hU (x, ν) μ).symm

/-- The four axis gauges applied in turn. -/
def flatten (g : Axis → G.El) : Config G n :=
  Lattice.gauge (axisGauge (g 3) 3) (Lattice.gauge (axisGauge (g 2) 2) (Lattice.gauge (axisGauge (g 1) 1)
    (Lattice.gauge (axisGauge (g 0) 0) (const g))))

/-- **Flattening**: for pairwise commuting `g`, every non-seam link of the gauge-transformed
constant mode is `1`. -/
theorem flatten_inner (g : Axis → G.El) (hg : ∀ μ ν, Commute (g μ) (g ν)) (e : Edge (Site n))
    (he : Inner e) : flatten g e = 1 := by
  set U0 : Config G n := const g
  set U1 := Lattice.gauge (axisGauge (g 0) 0) U0
  set U2 := Lattice.gauge (axisGauge (g 1) 1) U1
  set U3 := Lattice.gauge (axisGauge (g 2) 2) U2
  have c0 : ∀ e, Cent g (U0 e) := fun e ν => hg _ _
  have c1 : ∀ e, Cent g (U1 e) := cent_gauge g hg U0 c0 0
  have c2 : ∀ e, Cent g (U2 e) := cent_gauge g hg U1 c1 1
  have c3 : ∀ e, Cent g (U3 e) := cent_gauge g hg U2 c2 2
  have h0 : ∀ x, Inner (x, (0 : Axis)) → Lattice.gauge (axisGauge (g 3) 3) U3 (x, 0) = 1 :=
    fun x hx =>
    (other_of_cent g U3 c3 (μ := 3) (ν := 0) (by decide) x).trans <|
    (other_of_cent g U2 c2 (μ := 2) (ν := 0) (by decide) x).trans <|
    (other_of_cent g U1 c1 (μ := 1) (ν := 0) (by decide) x).trans <|
    gauge_axis_self U0 (g 0) 0 x hx rfl
  have h1 : ∀ x, Inner (x, (1 : Axis)) → Lattice.gauge (axisGauge (g 3) 3) U3 (x, 1) = 1 :=
    fun x hx =>
    (other_of_cent g U3 c3 (μ := 3) (ν := 1) (by decide) x).trans <|
    (other_of_cent g U2 c2 (μ := 2) (ν := 1) (by decide) x).trans <|
    gauge_axis_self U1 (g 1) 1 x hx (other_of_cent g U0 c0 (μ := 0) (ν := 1) (by decide) x)
  have h2 : ∀ x, Inner (x, (2 : Axis)) → Lattice.gauge (axisGauge (g 3) 3) U3 (x, 2) = 1 :=
    fun x hx =>
    (other_of_cent g U3 c3 (μ := 3) (ν := 2) (by decide) x).trans <|
    gauge_axis_self U2 (g 2) 2 x hx <|
    (other_of_cent g U1 c1 (μ := 1) (ν := 2) (by decide) x).trans
      (other_of_cent g U0 c0 (μ := 0) (ν := 2) (by decide) x)
  have h3 : ∀ x, Inner (x, (3 : Axis)) → Lattice.gauge (axisGauge (g 3) 3) U3 (x, 3) = 1 :=
    fun x hx =>
    gauge_axis_self U3 (g 3) 3 x hx <|
    (other_of_cent g U2 c2 (μ := 2) (ν := 3) (by decide) x).trans <|
    (other_of_cent g U1 c1 (μ := 1) (ν := 3) (by decide) x).trans
      (other_of_cent g U0 c0 (μ := 0) (ν := 3) (by decide) x)
  obtain ⟨x, ν⟩ := e
  change Lattice.gauge (axisGauge (g 3) 3) U3 (x, ν) = 1
  fin_cases ν
  · exact h0 x he
  · exact h1 x he
  · exact h2 x he
  · exact h3 x he

/-- **Flat holonomy is invisible locally**: a gauge-invariant observable that reads only non-seam
links takes the same value on a commuting constant mode as on the trivial configuration. -/
theorem toron_invisible {X : Type*} (g : Axis → G.El) (hg : ∀ μ ν, Commute (g μ) (g ν))
    (f : Config G n → X) (hf : GaugeInvariant f)
    (hloc : ∀ U V : Config G n, (∀ e, Inner e → U e = V e) → f U = f V) :
    f (const g) = f (fun _ => 1) := by
  have h : f (flatten g) = f (const g) := by
    unfold flatten; rw [hf, hf, hf, hf]
  rw [← h]
  exact hloc _ _ fun e he => flatten_inner g hg e he

/-- Constant modes are translation invariant, so the seam can be placed anywhere. -/
lemma translate_const (g : Axis → G.El) (b : Site n) : Lattice.translate b (const g) = const g := rfl

/-- **Winding observables do see the holonomy**: the straight line of `m` positive steps in
direction `μ` reads `g_μ ^ m`. -/
theorem polyakov_const (g : Axis → G.El) (μ : Axis) (m : ℕ) (x : Site n) :
    travel (const g) x (List.replicate m (posDir μ)) = g μ ^ m := by
  induction m generalizing x with
  | zero => simp [travel]
  | succ m ih =>
    rw [List.replicate_succ, travel, ih, pow_succ']
    rfl

end

end Foundations.Substitutions.WilsonTick.Orient
