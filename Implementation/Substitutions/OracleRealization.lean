import Foundations.Substitutions.WilsonTick.RavelWilsonSheets
import Implementation.Substitutions.LinearOracle
/- Ravel Project, various models.
Directly binds the Oracle finite-survival / modularity layer (`FaceOracle`, `FaceTrace`,
`FaceTate`, `FiniteSurvivalSlots`, `WilsonEquivalence`, `SurfaceUnconditionalModularity`)
to the completed Yang-Mills CloverNative, SlotBalance, SymRealization, Observable,
and JointExistence Assembly machinery in `Foundations.Substitutions.WilsonTick`.
Zero `AdelicSadic`, zero `research.*`. -/
import Foundations.Substitutions.Evolution.FaceOracle
import Foundations.Substitutions.Evolution.FaceTrace
import Foundations.Substitutions.Evolution.FaceTate
import Foundations.Substitutions.Evolution.FiniteSurvivalSlots
import Foundations.NumberTheory.AbelianSurfaces.PointCounts.WilsonEquivalence
import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceUnconditionalModularity
import Foundations.Substitutions.WilsonTick.RavelCloverNativeCells
import Foundations.Substitutions.WilsonTick.RavelCloverNativePopulation
import Foundations.Substitutions.WilsonTick.RavelCloverNativeFamily
import Foundations.Substitutions.WilsonTick.RavelCloverNativeParity
import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVRaw
import Foundations.Substitutions.WilsonTick.RavelCloverNativeObservable
import Foundations.Substitutions.WilsonTick.RavelWilsonSlotBalance
import Foundations.Substitutions.WilsonTick.RavelWilsonSlotLaw
import Foundations.Substitutions.WilsonTick.RavelYMRealization
import Foundations.Substitutions.WilsonTick.RavelCloverNativeJointExistence
import Foundations.Substitutions.Model.GeometryField
import Foundations.Substitutions.Model.MassGeometryResponse
import Foundations.Substitutions.Model.TraceLens
import Foundations.Substitutions.Model.TraceInversion
import Foundations.Substitutions.Model.ClockGeometryComparison
import Foundations.Substitutions.Model.WilsonDiamond

namespace Foundations.Substitutions.OracleRealization

open Foundations.Logic.Survival
open PisotSpec PisotSpec.Subst PisotSpec.IntrinsicTiling
open Foundations.Substitutions.Evolution
open Foundations.Substitutions.Evolution.FaceOracle
open Foundations.Substitutions.Evolution.FaceTate
open Foundations.Substitutions.Evolution.FiniteSurvivalSlots
open Foundations.NumberTheory.AbelianSurfaces
open Scalar Scalar.Betti Scalar.ArithmeticDiagram ATG PointCounts
open Foundations.Logic.Survival.WilsonSlots
open Foundations.Logic.Survival.ExactWilson.Modular
open Implementation.Substitutions.LinearOracle (RealizationData)
open IsDedekindDomain AlgebraicGeometry CategoryTheory
open scoped Classical

noncomputable section

section LinearQuotientTate

/-- Exact index-sum conservation for `FaceTate.balanced` on any integer coordinate vector `z`. -/
theorem balanced_sum {n : ℕ} (height : ℤ) (pivot : Fin n) (z : Fin n → ℤ) :
    (∑ i : Fin n, balanced height (∑ j : Fin n, z j) (z i) (i == pivot)) = height := by
  classical
  have hsum : (∑ i : Fin n, (z i + if i == pivot then height - ∑ j, z j else 0)) =
      (∑ i : Fin n, z i) + ∑ i : Fin n, (if i = pivot then height - ∑ j, z j else 0) := by
    simp only [Finset.sum_add_distrib, beq_iff_eq]
  rw [show (∑ i : Fin n, balanced height (∑ j, z j) (z i) (i == pivot)) =
    (∑ i : Fin n, (z i + if i == pivot then height - ∑ j, z j else 0)) from rfl, hsum]
  simp [Finset.sum_ite_eq']

/-- Two normalized coordinates with the same `indexSum` differ by an element of the
zero-sum sublattice (`∑ (u - v) = 0`), matching `FaceTrace.retreat_displacement` step sums. -/
theorem balanced_diff_sum_zero {n : ℕ} (height : ℤ) (p₁ p₂ : Fin n) (z₁ z₂ : Fin n → ℤ) :
    (∑ i : Fin n,
      (balanced height (∑ j, z₁ j) (z₁ i) (i == p₁) -
       balanced height (∑ j, z₂ j) (z₂ i) (i == p₂))) = 0 := by
  rw [Finset.sum_sub_distrib, balanced_sum, balanced_sum, sub_self]

/-- Exact congruence of `FaceTate.digit` for a linear integer matrix `X` weighted by `q`. -/
theorem digit_mod_eq (p k : ℕ) (w a b : ℤ) (hab : a % Int.ofNat (p ^ k) = b % Int.ofNat (p ^ k)) :
    digit p k w a = digit p k w b := by
  unfold digit coordinate
  rw [Int.mul_emod, Int.mul_emod w b, hab]

/-- Diagonal `(0, 0)` subtraction annihilates the `(0, 0)` principal-two code of any
`4 × 4` transport matrix `X`. -/
theorem principal_pivot_zero (p : ℕ) (w : ℤ) (X : Matrix (Fin 4) (Fin 4) ℤ) :
    principal p w (X 0 0) (X 0 0) true = 0 := by
  simp [principal, digit, coordinate]

/-- Exact residue multiplicativity of `FaceTate.coordinate` on integer matrix entries. -/
theorem coordinate_add (w a b : ℤ) :
    coordinate w (a + b) = coordinate w a + coordinate w b := by
  simp [coordinate, mul_add]

theorem coordinate_mul (w c a : ℤ) :
    coordinate w (c * a) = c * coordinate w a := by
  unfold coordinate; ring

end LinearQuotientTate

section OracleSurvivalBridge

/-- Fresh unramified place outside any finite exceptional set `bad : Finset PointCounts.Place`. -/
theorem fresh_site (bad : Finset PointCounts.Place) : Nonempty (PointCounts.Site bad) := by
  let e : ATG.Prime ≃ Nat.Primes := Rat.HeightOneSpectrum.primesEquiv
  let idx := fun u : PointCounts.Place => (e (placeSpectrum ℚ u)).val
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (bad.sup idx + 1)
  let w := e.symm ⟨p, hprime⟩
  let u : PointCounts.Place := ⟨w.asIdeal, w.isMaximal⟩
  have heq : idx u = p := congrArg Subtype.val (e.apply_symm_apply ⟨p, hprime⟩)
  refine ⟨PointCounts.site u fun hit => ?_⟩
  have hle := Finset.le_sup (f := idx) hit
  rw [heq] at hle
  exact Nat.not_succ_le_self _ (hp.trans hle)

/-- Every Oracle backward trace step `FaceOracle.retreat` preserves exact linear prefix displacement. -/
theorem oracle_trace_step {n : ℕ} {q p : TracePoint n} {col : Fin n → Vec n}
    {s : Rule n} {k : ℕ} (h : retreat q col s k = some p) :
    (s q.1)[k]? = some p.1 ∧ ∀ i, p.2 i + width col ((s q.1).take k) i = q.2 i :=
  retreat_displacement h

/-- Any balanced word pair `ab u = ab v` yields `CompleteSurvival` and a unique thread across
all finite Oracle directive cuts. -/
theorem oracle_finite_survival {n : ℕ} {u v : List (Fin n)} (eq : ab u = ab v)
    (seq : List (Rule n)) :
    CompleteSurvival.{0, 0} (forget eq seq) ∧
    (∃! _b : Thread (forget eq seq), True) :=
  slot_survival eq seq

end OracleSurvivalBridge

section YMRealization

open Foundations.Substitutions.WilsonTick
open Foundations.Substitutions.WilsonTick.CloverNative
open Foundations.Logic.Survival.SlotBalance
open MeasureTheory Filter Topology _root_.YangMills Set
open scoped InnerProductSpace

section Shared
attribute [local instance] levelSheets
variable {A : Surface.Variety} {M : Model A} {bad : Finset PointCounts.Place}
    (D : MarkedSection M bad) (v : PointCounts.Site bad) {g : GaugeGroup} {s : ℝ}
    (h : Thread (down M v g s))

/-- Every output tensor retains its root, sheet, run and displacement.
Use the root cell as the existing mesh offset. The two depths select
the containing prefix and the section read independently. -/
def rootReading (R : RealizationData) (i : Fin R.rootThreads.size) (N p : ℕ) :=
  let r := R.root i
  (r.values, D.axialOn v h 1 (N + r.slot.rootCell) p 3 r.slot.runIndex r.precision)

theorem root_reading (hs : 0 < s) (R : RealizationData)
    (i : Fin R.rootThreads.size) (N p : ℕ) :
    rootReading D v h R i N p =
      ((R.root i).values, CloverNative.read g s (N + (R.root i).slot.rootCell) p 3) := by
  simp only [rootReading,D.axialOn_eq v h hs,one_pow,one_mul]

/-- The same marked form reads each Wilson row and acts on its label.
Every recovered prefix is independent of the two read depths. -/
def SheetReadings : Prop :=
  (∀ z extra e, D.onGrid v h z extra e = Fine.read g s ((historyEquiv M v g s).symm h) z) ∧
  (∀ k, Function.Injective (fun i : Fin (k+1) =>
      (QuotientGroup.mk (incoming v k i) : ATG.FiniteG ⧸ Places.integralLevel ℚ)) ∧
    (Matrix.diagonal (amplitude M v k)).rank = k+1 ∧
    Function.Bijective (encode M v g s k) ∧
    (∀ x : Fine.Level g s (k+1), down M v g s k (compile M v g s (k+1) x) =
      compile M v g s k (Fine.forgetGrid g s k x)) ∧
    ∀ (i : Fin (k+1)) (b : ATG.FiniteG) (t : PointCounts.Test bad) (e : ATG.FiniteG → ℕ)
      (a : Thread (allDown M bad)),
      (∑ j, D.read (incoming v k i * b * ATG.stepAt (Places.integralLevel ℚ)
        (heckeElement ℚ 1 bad t) j)
        (e (incoming v k i * b * ATG.stepAt (Places.integralLevel ℚ)
          (heckeElement ℚ 1 bad t) j))) =
      PointCounts.readings M bad a t * D.read (incoming v k i * b) (e (incoming v k i * b))) ∧
  (∀ scaleA : ℝ, 0 < scaleA → ∃ c : ℝ, 0 < c ∧ ∀ N p i extra e,
    scaleA * D.axialOn v h c N p i extra e = CloverNative.target g * D.axialOn v h 1 N p i extra e) ∧
  ∃ N₀, ∀ N ≥ N₀, ∀ p, CloverNative.UV.Regular g s N p ∧
    (∀ offset extra e, 0 < D.axialOn v h 1 (N + offset) p 3 extra e) ∧
    ∀ R : RealizationData, ∀ i : Fin R.rootThreads.size,
      (rootReading D v h R i N p).1 = (R.root i).values ∧
      0 < (rootReading D v h R i N p).2

theorem sheet_readings (hg : g.IsSimple) (hs : 0 < s) : SheetReadings D v h := by
  refine ⟨D.onGrid_read v h hs, fun k => ⟨indexed_integral v k, matrix_rank M v k,
    (rowEquiv M v g s k).bijective,compile_down M v g s k,
    fun i b t e a => D.hecke a t (incoming v k i * b) e⟩, ?_, ?_⟩
  · intro scaleA hA
    have ht : 0 < CloverNative.target g := Wick.amplitude_positive hg
    refine ⟨Real.sqrt (CloverNative.target g / scaleA),Real.sqrt_pos.mpr (div_pos ht hA),?_⟩
    intro N p i extra e
    rw [D.axialOn_eq v h hs,D.axialOn_eq v h hs,one_pow,one_mul,
      Real.sq_sqrt (div_pos ht hA).le,← mul_assoc,mul_div_cancel₀ _ hA.ne']
  obtain ⟨K,hK⟩ := CloverNative.active_interval (g := g) hg hs
  obtain ⟨L,hL⟩ := eventually_atTop.mp (CloverNative.UV.regular_grid (g := g) hg hs)
  refine ⟨max 1 (max K L),fun N hn p => ?_⟩
  have lo := (le_max_left 1 (max K L)).trans hn
  have later := (le_max_right 1 (max K L)).trans hn
  have live (offset extra e : ℕ) : 0 < D.axialOn v h 1 (N + offset) p 3 extra e := by
    rw [D.axialOn_eq v h hs,one_pow,one_mul]
    apply hK _ (((le_max_left K L).trans later).trans (Nat.le_add_right _ _)) p 3 (by decide)
    rw [ravel_lattice_even s (N+offset) p]
    have side : N+offset+2 ≤ (p+1)*(N+offset+2) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    omega
  exact ⟨hL N ((le_max_right K L).trans later) p,live,fun R i => ⟨rfl,live _ _ _⟩⟩
end Shared

/-- One surface section and one finite population for every admissible
chart, with every arity, label and displacement retained. -/
theorem oracle_ym_wilson_realization (A : Surface.Variety) [GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] (g : GaugeGroup) (hg : g.IsSimple)
    {s : ℝ} (hs : 0 < s) :
    ∃ (M : Model A) (bad : Finset PointCounts.Place), M.Pointed ∧
      Nonempty (PointCounts.Site bad) ∧ CompleteSurvival.{0,0} (allDown M bad) ∧
      (∃! _a : Thread (allDown M bad), True) ∧ ∃ D : MarkedSection M bad,
      ∃ b : Thread (Fine.forgetGrid g s),
      ∀ v : PointCounts.Site bad, CompleteSurvival.{0,0} (down M v g s) ∧
        ∃! h : Thread (down M v g s), (historyEquiv M v g s).symm h = b ∧ SheetReadings D v h := by
  obtain ⟨M,bad,pt,_,_,surv,unique,x,y,f,unit,_,act,profile,_⟩ := unconditional_surface_modularity A
  let D : MarkedSection M bad := ⟨origin x y,f,unit,(fun i => act i.1 i.2),profile⟩
  obtain ⟨b,_,_⟩ := Fine.survive g s hs
  refine ⟨M,bad,pt,fresh_site bad,surv,unique,D,b,fun v => ?_⟩
  let E := historyEquiv M v g s
  exact ⟨(native_survival M v g s hs).1,E b,
    ⟨E.symm_apply_apply b,sheet_readings D v (E b) hg hs⟩,
    fun y valid => E.symm_apply_eq.mp valid.1⟩

/-- Direct finite Boltzmann population realization (`CloverNative.FiniteRow.saturation` +
`SlotBalance.realize`): replaces ad-hoc observational row saturation with the exact
YM signed Boltzmann population and finite-simplex convex carrier realization. -/
theorem oracle_ym_finite_row_realization {g : GaugeGroup} {s : ℝ} {N p n : ℕ}
    (R : CloverNative.FiniteRow g s N p n) (Z : ℝ) :
    (let mark := fun j => zoomWeight (UVCells.mark N R.pair j) *
      (R.word Z (CloverNative.labels 1) ![tsite (ravelLattice g s N p) (2 * j + 1), 0]).re
     (0 < UVCells.peak N R.pair ∧ IsGreatest (mark '' (↑(UVCells.slots N) : Set ℕ)) 1) ∨
      (R.amplitude = 0 ∧ ∀ i, R.word Z (CloverNative.labels 1) ![tsite (ravelLattice g s N p) i, 0] = 0)) ∧
    (∀ (Ω I : Type) [TopologicalSpace Ω] [CompactSpace Ω] [HereditarilyLindelofSpace Ω]
      [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [Fintype I]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → I → ℂ) (_hf : Continuous f),
      ∃ m : ℕ, ∃ w : stdSimplex ℝ (Fin m), ∃ u : Fin m → Ω,
        (∀ j, u j ∈ μ.support) ∧ ∀ i, ∫ U, f U i ∂μ = ∑ j, (w.val j : ℂ) * f (u j) i) := by
  refine ⟨R.saturation Z, fun Ω I _ _ _ _ _ _ μ _ f _hf => ?_⟩
  exact SlotBalance.realize f (fun i => ∫ U, f U i ∂μ) μ.support
    (Measure.nonempty_support (μ := μ) (NeZero.ne _)) (SlotBalance.support_balance μ f _hf)

/-- Direct YM observable spectral carrier (`CloverNative.observable_carrier` & `positive_weight`):
establishes nonzero positive spectral weight `0 < ρ (Ioi 0)` and a strictly contracting mobile
Hilbert trace vector with nonvanishing temporal increment overlaps. -/
theorem oracle_ym_observable_carrier {g : GaugeGroup} (hg : g.IsSimple) {slope : ℝ} (hs : 0 < slope)
    {m o : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}
    {H K : Points 2 → ℂ} (L : CloverNative.Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (P : CloverNative.PairLimit g slope m hm o H)
    (k : CloverNative.PairFunction g slope m o H K) {x y : Points 2}
    (hx : genericPair x) (hy : genericPair y) (ne : K x ≠ K y) :
    0 < ρ (Ioi 0) ∧
    ∃ s : ℝ, ∃ sp : 0 < s,
    ∃ cut : HasEnergyCutoffs ρ, ∃ hn : ρ (Iio 0) = 0, ∃ d : TraceSpace ρ,
      d ∈ mobile hn ∧ (dist (K x) (K y) / 2) ^ 2 ≤ 32 * G s * (inner ℂ (traceState cut (half_pos sp)) d).re ∧
      ∀ u : ℝ, ∀ hu : 0 < u,
        (0 < ‖evolve hn hu.le d‖ ∧ ‖evolve hn hu.le d‖ < ‖d‖) ∧
        ∀ a : ℝ, ∀ ha : 0 < a, ∀ v : ℝ, ∀ hv : 0 < v,
          ∃ n : ℕ, inner ℂ (increment hn cut ha hv n) (evolve hn hu.le d) ≠ 0 :=
  ⟨CloverNative.positive_weight hg hs L R P k hx hy ne,
   CloverNative.observable_carrier hg hs L R P k hx hy ne⟩

/-- Direct YM equivariant decoder symmetry & correlation transfer (`RavelYMRealization.Decoder`). -/
theorem oracle_ym_decoder_symmetric {X Y Γ : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {actX : Γ → X → X} {actY : Γ → Y → Y} {ρ : Measure Y}
    (D : WilsonTick.Decoder μ actX actY ρ) :
    (∀ γ, ρ.map (actY γ) = ρ) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Y → E},
      AEStronglyMeasurable F D.toSymRealization.measure →
      ∫ y, F y ∂D.toSymRealization.measure = ∫ x, F (D.realize x) ∂μ) :=
  ⟨D.symmetric, fun hF => D.toSymRealization.integral hF⟩

/-- Direct YM mesh/volume `CloverNative.Assembly.Row` selection (`Assembly.selection`). -/
theorem oracle_ym_selection (g : GaugeGroup) (hg : g.IsSimple) {slope : ℝ} (hs : 0 < slope) :
    ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ F : ℕ → ℝ → ℝ,
      WilsonRegularity (CloverNative.Assembly.model g slope m hm) ∧
      CloverNative.Mesh g slope m F ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        Nonempty (CloverNative.Assembly.Row g slope m (p ∘ q) hm F) :=
  CloverNative.Assembly.selection hg hs

end YMRealization

section YMGravityRealization

open Foundations.Substitutions.WilsonTick
open Foundations.Substitutions.WilsonTick.CloverNative
open Foundations.Substitutions.Model
open Foundations.Substitutions.Model.ClockGeometryComparison
open MeasureTheory Filter Topology _root_.YangMills

variable {A : Surface.Variety} {M : Model A} {bad : Finset PointCounts.Place}
    (D : MarkedSection M bad) (v : PointCounts.Site bad) {g : GaugeGroup} {slope : ℝ}
    (h : Thread (down M v g slope))

/-- The same two-point Wilson row supplies both vertex and edge readings.
Only the indexing map changes. -/
def ymCloverDensity (N p : ℕ) {V : Type*} (slot : V → ℕ) (x : V) : ℝ :=
  D.axialOn v h 1 (N + slot x) p 3 0 0

abbrev ymCloverEdgeWeight (N p : ℕ) {E : Type*} (edgeSlot : E → ℕ) :=
  ymCloverDensity D v h N p edgeSlot

theorem density_from_root (hs : 0 < slope) (R : RealizationData)
    (i : Fin R.rootThreads.size) (N p : ℕ) :
    ymCloverDensity D v h N p (fun j => (R.root j).slot.rootCell) i =
      (rootReading D v h R i N p).2 := by
  simp only [ymCloverDensity,rootReading,D.axialOn_eq v h hs]

private lemma ymChain_step_right (k a b : ℕ) (hab : a ≤ b) (hb : b < k + 1) :
    Relation.ReflTransGen (GeometryAdjacent (V := Fin (k + 1)) (E := Fin k) Fin.castSucc Fin.succ)
      ⟨a, Nat.lt_of_le_of_lt hab hb⟩ ⟨b, hb⟩ := by
  induction b, hab using Nat.le_induction with
  | base => exact Relation.ReflTransGen.refl
  | succ m hm ih =>
    refine (ih (Nat.lt_of_succ_lt hb)).tail ?_
    exact ⟨⟨m, Nat.succ_lt_succ_iff.mp hb⟩, Or.inl ⟨rfl, rfl⟩⟩

private lemma ymChain_adj_symm {V E : Type*} (s t : E → V) {u v : V}
    (h : GeometryAdjacent s t u v) : GeometryAdjacent s t v u := by
  obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · exact ⟨e, Or.inr ⟨h2, h1⟩⟩
  · exact ⟨e, Or.inl ⟨h2, h1⟩⟩

private lemma ymChain_reflTrans_symm {V E : Type*} (s t : E → V) {u v : V}
    (h : Relation.ReflTransGen (GeometryAdjacent s t) u v) :
    Relation.ReflTransGen (GeometryAdjacent s t) v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ step ih => exact (Relation.ReflTransGen.single (ymChain_adj_symm s t step)).trans ih

/-- Every `k + 1`-level causal chain is connected under `GeometryAdjacent`. -/
theorem ymChain_connected (k : ℕ) (u v : Fin (k + 1)) :
    Relation.ReflTransGen (GeometryAdjacent (V := Fin (k + 1)) (E := Fin k) Fin.castSucc Fin.succ)
      u v := by
  rcases Nat.le_total u.val v.val with huv | hvu
  · simpa using ymChain_step_right k u.val v.val huv v.isLt
  · exact ymChain_reflTrans_symm Fin.castSucc Fin.succ
      (by simpa using ymChain_step_right k v.val u.val hvu u.isLt)

/-- At a single cutoff the same section and observation history work on every
connected graph. The indexed edge weights may depend on both grid indices. -/
theorem oracle_ym_gravity_realization (hg : g.IsSimple) (hs : 0 < slope)
    {coupling : ℝ} (hCoup : 0 < coupling)
    {V E : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [DecidableEq E]
    (source target : E → V)
    (connected : ∀ u v, Relation.ReflTransGen (GeometryAdjacent source target) u v)
    (slot : V → ℕ) :
    ∃ N₀, ∀ N ≥ N₀, ∀ p : ℕ, ∀ weight : E → ℝ, (∀ e, 0 < weight e) →
        let μ := CloverNative.target g
        let ρ := ymCloverDensity D v h N p slot
        CloverNative.UV.Regular g slope N p ∧
        (∀ x : V, 0 < ρ x) ∧
        (∃! Φ : V → ℝ,
          (geometryOperator source target weight μ).mulVec Φ = coupling • ρ ∧
          (∀ x : V, 0 < Φ x) ∧
          μ * (∑ x, Φ x) = coupling * (∑ x, ρ x) ∧
          (∀ e : E, 0 < edgeMetricLength source target weight Φ e) ∧
          (∀ l : List E, ∀ m : ℝ,
            traceCost source target weight (m • Φ) l =
              traceCost source target weight 0 l +
                m * (traceCost source target weight Φ l - traceCost source target weight 0 l)) ∧
          (∀ p₁ p₂ : List E,
            traceCost source target weight 0 p₁ = traceCost source target weight 0 p₂ →
            ∀ {m : ℝ}, 0 < m →
              (traceCost source target weight (m • Φ) p₁ < traceCost source target weight (m • Φ) p₂ ↔
               traceCost source target weight Φ p₁ < traceCost source target weight Φ p₂))) ∧
        (∀ d : ℝ,
          (geometryOperator source target weight μ).mulVec
              (fun _ => gravitationalSusceptibility coupling μ * d) =
            (fun _ => coupling * d)) ∧
        (∀ {G : Type*} [Group G] (π : G →* Matrix (Fin 2) (Fin 2) ℂ),
          (∀ u, π u ∈ Matrix.unitaryGroup (Fin 2) ℂ) →
          ∀ x y₁ y₂ z u₁ u₂ v₁ v₂ : G,
            wilsonPotential π (diamondHolonomy (x * u₁ * y₁⁻¹) (y₁ * u₂ * z⁻¹)
              (x * v₁ * y₂⁻¹) (y₂ * v₂ * z⁻¹)) =
              wilsonPotential π (diamondHolonomy u₁ u₂ v₁ v₂) ∧
            0 ≤ wilsonPotential π (diamondHolonomy u₁ u₂ v₁ v₂) ∧
            wilsonPotential π (diamondHolonomy u₁ u₂ v₁ v₂) ≤ 2) := by
  obtain ⟨_,_,_,N₀,ok⟩ := sheet_readings D v h hg hs
  refine ⟨N₀,fun N hN p weight hw => ?_⟩
  obtain ⟨regular,positive,_⟩ := ok N hN p
  have hμ : 0 < CloverNative.target g := Wick.amplitude_positive hg
  have hρ_pos : ∀ x : V, 0 < ymCloverDensity D v h N p slot x :=
    fun x => positive (slot x) 0 0
  obtain ⟨Φ, hΦeq, hΦuniq⟩ :=
    geometry_response_unique source target weight (fun e => (hw e).le)
      (CloverNative.target g) hμ coupling (ymCloverDensity D v h N p slot)
  have hΦpos : ∀ x : V, 0 < Φ x :=
    geometry_response_strict_positive source target weight hw connected
      (CloverNative.target g) hμ coupling hCoup (ymCloverDensity D v h N p slot) Φ
      (fun x => (hρ_pos x).le) ⟨Classical.arbitrary V, hρ_pos _⟩ hΦeq
  have hflux : CloverNative.target g * (∑ x, Φ x) =
      coupling * (∑ x, ymCloverDensity D v h N p slot x) :=
    geometry_integrated_source_law source target weight
      (CloverNative.target g) coupling Φ (ymCloverDensity D v h N p slot) hΦeq
  refine ⟨regular, hρ_pos, ?_, ?_, ?_⟩
  · refine ⟨Φ, ⟨hΦeq, hΦpos, hflux,
      fun e => edge_metric_positive source target weight hw Φ (fun x => (hΦpos x).le) e,
      fun l m => trace_affine source target weight Φ l m,
      fun p₁ p₂ htie m hm => positive_drive_order source target weight Φ p₁ p₂ htie hm⟩, ?_⟩
    rintro Ψ ⟨hΨeq, _⟩
    exact hΦuniq Ψ hΨeq
  · intro d
    exact geometry_uniform_response source target weight (CloverNative.target g) hμ.ne' coupling d
  · intro G _ π hunit x y₁ y₂ z u₁ u₂ v₁ v₂
    exact ⟨diamond_wilson_gauge_invariant π x y₁ y₂ z u₁ u₂ v₁ v₂,
      wilsonPotential_bounds π hunit (diamondHolonomy u₁ u₂ v₁ v₂)⟩

/-- All chain conductances and all vertex inputs come from that same thread.
The graph response is the preceding theorem applied to this one chain. -/
theorem oracle_ym_chain_gravity_realization (hg : g.IsSimple) (hs : 0 < slope)
    {coupling : ℝ} (hCoup : 0 < coupling) (k : ℕ) :
    ∃ N₀, ∀ N ≥ N₀, ∀ p : ℕ,
      let weight := ymCloverEdgeWeight D v h N p (E := Fin k) Fin.val
      let μ := CloverNative.target g
      let ρ := ymCloverDensity D v h N p (V := Fin (k+1)) Fin.val
      (∀ e : Fin k, 0 < weight e) ∧
      (∀ x : Fin (k+1), 0 < ρ x) ∧
      ∃! Φ : Fin (k+1) → ℝ,
        (geometryOperator Fin.castSucc Fin.succ weight μ).mulVec Φ = coupling • ρ ∧
        (∀ x, 0 < Φ x) ∧ μ * (∑ x, Φ x) = coupling * (∑ x, ρ x) ∧
        ∀ e : Fin k, 0 < edgeMetricLength Fin.castSucc Fin.succ weight Φ e := by
  obtain ⟨_,_,_,K,ok⟩ := sheet_readings D v h hg hs
  obtain ⟨L,graph⟩ := oracle_ym_gravity_realization.{0,0,0} D v h hg hs hCoup
    Fin.castSucc Fin.succ (ymChain_connected k) Fin.val
  refine ⟨max K L,fun N hn p => ?_⟩
  intro weight μ ρ
  have pos := (ok N ((le_max_left K L).trans hn) p).2.1
  have hw : ∀ e, 0 < weight e := fun e => pos e.val 0 0
  obtain ⟨_,hp,⟨Φ,⟨eq,positive,flux,metric,_,_⟩,_⟩,_⟩ :=
    graph N ((le_max_right K L).trans hn) p weight hw
  refine ⟨hw,hp,Φ,⟨eq,positive,flux,metric⟩,?_⟩
  obtain ⟨_,_,one⟩ := geometry_response_unique Fin.castSucc Fin.succ weight
    (fun e => (hw e).le) μ (Wick.amplitude_positive hg) coupling ρ
  exact fun y good => (one y good.1).trans (one Φ eq).symm

end YMGravityRealization

#print axioms density_from_root
#print axioms oracle_ym_gravity_realization
#print axioms oracle_ym_chain_gravity_realization

#print axioms balanced_sum
#print axioms balanced_diff_sum_zero
#print axioms principal_pivot_zero
#print axioms oracle_finite_survival
#print axioms oracle_ym_wilson_realization
#print axioms oracle_ym_finite_row_realization
#print axioms oracle_ym_observable_carrier
#print axioms oracle_ym_decoder_symmetric
#print axioms oracle_ym_selection

end

end Foundations.Substitutions.OracleRealization
