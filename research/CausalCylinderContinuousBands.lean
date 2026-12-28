import research.CausalCylinderSpacetime
import Mathlib.Topology.ContinuousMap.Bounded.Normed

namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open scoped Classical InnerProductSpace
noncomputable section


section Extension
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (Q : GridAction V)

theorem maximal (x : V) :
    x ∈ sector Q ↔ ∃ f : Spacetime → V, Continuous f ∧ ∀ a t, f (event a t) = Q.op a t x := by
  constructor
  · intro hx
    let y : sector Q := ⟨x,hx⟩
    exact ⟨(path Q y).val,(path Q y).val.continuous,path_event Q y⟩
  rintro ⟨f,cont,onGrid⟩
  have z : event 0 0 = 0 := by
    have h := event_add 0 0 0 0
    rw [zero_add,zero_add] at h
    exact (add_left_cancel ((add_zero _).trans h)).symm
  have start : f 0 = x := by rw [← z,onGrid,Q.zero]
  have bound (p : Spacetime) : ‖f p‖ ≤ ‖x‖ := by
    refine event_dense.induction_on (p := fun y => ‖f y‖ ≤ ‖x‖) p
      (isClosed_le cont.norm continuous_const) ?_
    rintro ⟨a,t⟩
    exact ((congrArg norm (onGrid a t)).trans ((Q.op a t).norm_map _)).le
  refine ⟨⟨BoundedContinuousFunction.ofNormedAddCommGroup f cont ‖x‖ bound,?_⟩,start⟩
  intro a t
  change f (event a t) = Q.op a t (f 0)
  rw [start,onGrid]

variable (L : V →L[ℂ] V)
    (comm : ∀ a t x, Q.op a t (L x) = L (Q.op a t x))

include comm in
theorem preserved : ∀ x ∈ sector Q, L x ∈ sector Q := by
  intro x hx
  obtain ⟨f,c,h⟩ := (maximal Q x).mp hx
  exact (maximal Q _).mpr ⟨L ∘ f,L.continuous.comp c,fun a t => by
    rw [Function.comp_apply,h,comm]⟩

def restrictOp : sector Q →L[ℂ] sector Q := L.restrict (preserved Q L comm)

theorem intertwines (x : sector Q) (p : Spacetime) :
    (path Q (restrictOp Q L comm x)).val p = L ((path Q x).val p) := by
  refine event_dense.induction_on (p := fun y =>
    (path Q (restrictOp Q L comm x)).val y = L ((path Q x).val y)) p
    (isClosed_eq (path Q _).val.continuous (L.continuous.comp (path Q x).val.continuous)) ?_
  rintro ⟨a,t⟩
  exact (path_event Q _ a t).trans ((comm a t x.val).trans
    (congrArg L (path_event Q x a t)).symm)

theorem covariant [CompleteSpace V] (p : Spacetime) (x : sector Q) :
    (translations Q).operator p (restrictOp Q L comm x) =
      restrictOp Q L comm ((translations Q).operator p x) := by
  apply Subtype.ext
  exact (shift_val Q _ _).trans ((intertwines Q L comm x p).trans
    (congrArg L (shift_val Q p x)).symm)
end Extension

section Native

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B)


variable (hs : 0 < slope)
local notation "H" => sector (native B Q)

def energy (s : Set ℝ) : H →L[ℂ] H :=
  if h : MeasurableSet s then
    restrictOp (native B Q) (band B s) (band_commutes B hs Q h)
  else 0

theorem read_energy {s : Set ℝ} (h : MeasurableSet s) (x : H) :
    (energy B Q hs s x).val = band B s x.val := by
  rw [energy,dif_pos h]
  rfl

theorem energy_commutes (s : Set ℝ) (p : Spacetime) (x : H) :
    (translations (native B Q)).operator p (energy B Q hs s x) =
    energy B Q hs s ((translations (native B Q)).operator p x) := by
  rw [energy]
  split
  · exact covariant _ _ _ p x
  · simp


theorem energy_empty : energy B Q hs ∅ = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  rw [read_energy B Q hs MeasurableSet.empty,
    (band_zero B hs MeasurableSet.empty).mpr measure_empty]
  rfl

theorem energy_full : energy B Q hs Set.univ = ContinuousLinearMap.id ℂ H := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  rw [read_energy B Q hs MeasurableSet.univ,Energy.band_full B hs]
  rfl

theorem energy_inter {s t : Set ℝ} (h : MeasurableSet s) (k : MeasurableSet t) :
    (energy B Q hs s).comp (energy B Q hs t) = energy B Q hs (s ∩ t) := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  rw [ContinuousLinearMap.comp_apply,read_energy B Q hs h,read_energy B Q hs k,
      read_energy B Q hs (h.inter k),← ContinuousLinearMap.comp_apply,band_inter B hs h k]

private theorem symmetric_adj {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] (U : X →L[ℂ] X) (h : ∀ y x, ⟪U y,x⟫_ℂ = ⟪y,U x⟫_ℂ) :
    U.adjoint = U := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right,h]

theorem energy_symmetry (s : Set ℝ) (y x : H) :
    ⟪energy B Q hs s y,x⟫_ℂ = ⟪y,energy B Q hs s x⟫_ℂ := by
  by_cases h : MeasurableSet s
  ·
    change ⟪(energy B Q hs s y).val,x.val⟫_ℂ = ⟪y.val,(energy B Q hs s x).val⟫_ℂ
    let : (discarded B s)ᗮ.HasOrthogonalProjection := complementProjection B s
    exact (congrArg (fun z => ⟪z,x.val⟫_ℂ) (read_energy B Q hs h y)).trans
      ((Submodule.inner_starProjection_left_eq_right (discarded B s)ᗮ y.val x.val).trans
        (congrArg (fun z => ⟪y.val,z⟫_ℂ) (read_energy B Q hs h x).symm))
  rw [energy,dif_neg h]
  simp

def selfAdjointOn (X : HilbertSpace) (U : X.Operator) : Prop := U.adjoint = U

private theorem selfAdjointOn_of_inner (X : HilbertSpace) (U : X.Operator)
    (h : ∀ y x, ⟪U y,x⟫_ℂ = ⟪y,U x⟫_ℂ) : selfAdjointOn X U := symmetric_adj U h

theorem energy_adjoint (s : Set ℝ) :
    selfAdjointOn (hilbert (native B Q)) (energy B Q hs s) :=
  selfAdjointOn_of_inner _ _ (energy_symmetry B Q hs s)

open scoped Function in
theorem energy_additive (U : ℕ → Set ℝ) (h : ∀ i, MeasurableSet (U i))
    (dis : Pairwise (Disjoint on U)) (x : H) :
    HasSum (fun i => energy B Q hs (U i) x) (energy B Q hs (⋃ i, U i) x) := by
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun s : Finset ℕ => (∑ i ∈ s, energy B Q hs (U i) x).val)
    atTop (𝓝 (energy B Q hs (⋃ i, U i) x).val)
  simp only [Submodule.coe_sum,read_energy B Q hs (h _),read_energy B Q hs (MeasurableSet.iUnion h)]
  exact band_additive B hs U h dis x.val

theorem energy_diagonal {s : Set ℝ} (h : MeasurableSet s) (x : H) :
    ((Energy.law B hs x.val).real s : ℂ) = ⟪x,energy B Q hs s x⟫_ℂ := by
  rw [Energy.diagonal_identity B hs x.val h]
  exact congrArg (fun z => ⟪x.val,z⟫_ℂ) (read_energy B Q hs h x).symm

set_option maxHeartbeats 700000 in
theorem energy_invariant (p : Spacetime) (x : H) :
    Energy.law B hs ((translations (native B Q)).operator p x).val =
      Energy.law B hs x.val := by
  apply Measure.ext
  intro s h
  have size (y : H) : Energy.law B hs y.val s =
      ENNReal.ofReal (‖energy B Q hs s y‖^2) := by
    rw [Energy.law_apply B hs y.val h,← read_energy B Q hs h y]
    rfl
  rw [size,size,← energy_commutes,(translations (native B Q)).unitary]

theorem stationary (x : H) :
    (∀ t, (translations (native B Q)).operator (Energy.axisTime t) x = x) ↔
      energy B Q hs {0} x = x := by
  have a (t : ℝ) :
      (translations (native B Q)).operator (Energy.axisTime t) x = x ↔
        Q.op 0 t x.val = x.val := by
    rw [← event_time,← Subtype.val_inj,translates]
  simp only [a]
  rw [Energy.stationary_projection B hs Q]
  exact (iff_of_eq (congrArg (fun z => z = x.val) (read_energy B Q hs (measurableSet_singleton 0) x).symm)).trans Subtype.val_inj

end Native

#print axioms maximal
#print axioms energy_adjoint
#print axioms energy_additive
#print axioms energy_invariant
#print axioms stationary

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime

