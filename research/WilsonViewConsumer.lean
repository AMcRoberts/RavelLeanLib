import research.WilsonViewTrace

/-! A point-count Hecke family on every Wilson row, and the exact
Wilson and selected-phase interfaces on the decoded view. -/
namespace Foundations.Logic.Survival.ExactWilson.Modular
open Foundations.Logic.Survival WilsonSlots
open Foundations.NumberTheory.AbelianSurfaces
open Scalar Scalar.Betti Scalar.ArithmeticDiagram PointCounts ATG
open Foundations.Substitutions.WilsonTick CloverNative CloverNative.Assembly
open NativePisotInterface.Singular.Past.Wilson Repoint CrossTime
open MeasureTheory Filter Topology _root_.YangMills
open scoped Classical
noncomputable section

variable {A : Surface.Variety} (M : Model A) {bad : Finset Place} (v : PointCounts.Site bad)
    {g : GaugeGroup} {s : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
    {F : ℕ → ℝ → ℝ} {S : Row g s m o hm F} {A₀ : History.Family g s}
    {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
    (K : Record A₀ W S row base rows)

attribute [local instance] levelSheets
local notation "L" => Places.integralLevel ℚ

/-- The sheet label selects a left translate. Right Hecke operators
therefore act on every row by the same character. -/
def rowAt (k : ℕ) (x : Fine.RowsAt g s k) (i : Fin (k+1)) (b : FiniteG) :
    Fine.Values g s (gridIndex.symm i.val) :=
  fun a u => globalProfile M bad (incoming v k i * b) * x i a u

theorem row_identity (k : ℕ) (x : Fine.RowsAt g s k) (i : Fin (k+1)) :
    rowAt M v k (g := g) (s := s) x i 1 = encode M v g s k x i := by
  funext a u
  rw [rowAt,mul_one,encode_at]
  rfl

theorem row_hecke (k : ℕ) (x : Fine.RowsAt g s k) (i : Fin (k+1)) (b : FiniteG)
    (t : Test bad) (a) (u) :
    (∑ r, rowAt M v k (g := g) (s := s) x i
      (b * stepAt L (heckeElement ℚ 1 bad t) r) a u) =
      PointCounts.target M bad t * rowAt M v k (g := g) (s := s) x i b a u := by
  exact WilsonEquivalence.row_hecke M v k (fun _ => x i a u) i b t

/-- This is the original Properties predicate at the original volume
order, with its Wilson field expressed entirely using the encoded grid. -/
theorem properties_iff (hs : 0 < s) (h : Thread (down M v g s))
    (mesh : ℕ → ℕ) (mono : StrictMono mesh) (order : ℕ → ℕ)
    (T : Hierarchy (Orbit.meshModel g s mesh mono)) :
    T.Properties order ↔
      (∀ n, ∀ a : Fin n → Bands.Token, ∀ t : WilsonFamily.SeparatedTest n,
        Fine.Orders g s ((historyEquiv M v g s).symm h) mesh order (Orbit.center ∘ a) t
          (∫ x, t x * T.correlation none (T.project ∘ a) x)) ∧
      T.Reconstructed ∧ T.OperatorProductExpansion ∧ T.TraceTest := by
  have e := wilson_orders_iff M v hs h mesh mono order (fun a => T.correlation none (T.project ∘ a))
  exact ⟨fun ok => ⟨e.mp ok.wilson,ok.reconstruction,ok.ope,ok.nonfree⟩,
    fun ok => ⟨e.mpr ok.1,ok.2.1,ok.2.2.1,ok.2.2.2⟩⟩

section Trace
variable {C : WilsonFamily g} (T : Hierarchy C)

private theorem trace_axis (ok : T.Reconstructed) (t : ℝ) (ht : 0 < t) :
    T.continuation (traceTags T 2) (ray t) 0 = T.traceTwo t := by
  have order : StrictMono (fun i => YangMills.time ((Hierarchy.timePair t).ofLp i)) := by
    intro i j lt
    have a : i = 0 := by omega
    have b : j = 1 := by omega
    subst i j
    change -(t/2) < t/2
    exact (neg_neg_of_pos (half_pos ht)).trans (half_pos ht)
  have eq := ok.root (traceTags T 2) (Hierarchy.timePair t) order
  rw [ray_times,ray_space] at eq
  exact eq

include K in
/-- Sample agreement and full positive-time agreement are equivalent
in the challenge's ordered continuation class. -/
theorem sample_identification_iff (hg : g.IsSimple) (hs : 0 < s)
    (h : Thread (down M v g s)) (ok : T.Reconstructed) (c : ℝ) :
    (∀ i, Tendsto (fun z => (c:ℂ)^2 * observedPair M v h m o i 0 z)
      CloverSplit.nested (𝓝 (T.traceTwo (sampleTime i)))) ↔
    ∀ t : ℝ, 0 < t → T.traceTwo t = ((c^2 * S.timeRead t : ℝ) : ℂ) := by
  have samples (i : ℕ) : Tendsto (fun z => (c:ℂ)^2 * observedPair M v h m o i 0 z)
      CloverSplit.nested (𝓝 ((c^2 * S.timeRead (sampleTime i) : ℝ) : ℂ)) := by
    rw [Complex.ofReal_mul,Complex.ofReal_pow,show S.timeRead (sampleTime i) =
      History.decode K.law (2*i+1) 1 from (K.gram i 0).symm]
    exact (observedPair_value M v K hg hs h i 0).const_mul _
  constructor
  · intro same
    let U := fun z => T.continuation (traceTags T 2) (ray z) 0
    let V := fun z => (c:ℂ)^2 * timeTube S.spectrum (ray z)
    have du : DifferentiableOn ℂ U rightHalf :=
      (ok.analytic (traceTags T 2) 0).comp ray_diff ray_inside
    obtain ⟨_,_,_,_,_,_,reg,_⟩ := S.pair.spectral
    have dv : DifferentiableOn ℂ V rightHalf :=
      (reg.comp ray_diff ray_inside).const_mul _
    have atTime (t : ℝ) (ht : 0 < t) : V t = ((c^2 * S.timeRead t : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul,Complex.ofReal_pow,← axis_real S t ht]
      rfl
    have eq : Set.EqOn U V rightHalf := by
      apply Assembly.uniqueness du dv
      intro i
      exact (trace_axis T ok _ (sampleTime_pos i)).trans
        ((tendsto_nhds_unique (same i) (samples i)).trans (atTime _ (sampleTime_pos i)).symm)
    intro t ht
    exact (trace_axis T ok t ht).symm.trans
      ((eq (realPoint t ht).property).trans (atTime t ht))
  intro all i
  rw [all _ (sampleTime_pos i)]
  exact samples i

include K in
/-- Consume the discrete pair tests without assuming a second match on a
real interval. All tests and the UV calibration use the selected row. -/
theorem trace_test_from_view (hg : g.IsSimple) (hs : 0 < s)
    (h : Thread (down M v g s)) (ok : T.Reconstructed) (center : Wick.Centered T)
    {c : ℝ} (cal : S.Calibrated c)
    (samples : ∀ i, Tendsto (fun z => (c:ℂ)^2 * observedPair M v h m o i 0 z)
      CloverSplit.nested (𝓝 (T.traceTwo (sampleTime i)))) : T.TraceTest := by
  have eq := (sample_identification_iff M v K T hg hs h ok c).mp samples
  refine (Wick.trace_test_iff hg T).mpr ⟨center,?_⟩
  have lim := (Complex.continuous_ofReal.tendsto _).comp cal.2
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [eq r hr,Complex.real_smul]
  exact Complex.ofReal_mul _ _

end Trace
#print axioms row_hecke
#print axioms properties_iff
#print axioms sample_identification_iff
#print axioms trace_test_from_view
end
end Foundations.Logic.Survival.ExactWilson.Modular
