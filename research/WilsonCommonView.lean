import Implementation.Substitutions.OracleRealization
import research.WilsonMovingSection
import research.WilsonActiveInterval
import research.WilsonGroupOrders
import research.WilsonGridFields
import research.WilsonSpectralSpace
import research.WilsonSpatialKernel

/-! Common Wilson data for every good-place chart, with the mesh and
the volume refinement fixed before choosing a place. -/
namespace Foundations.Logic.Survival.ExactWilson.Modular
open Foundations.Logic.Survival WilsonSlots
open Foundations.NumberTheory.AbelianSurfaces
open Scalar Scalar.Betti Scalar.ArithmeticDiagram PointCounts ATG
open Foundations.Substitutions.WilsonTick CloverNative CloverNative.Assembly
open Foundations.Substitutions.OracleRealization
open NativePisotInterface.Singular.Past.Wilson Repoint CrossTime
open MeasureTheory Filter Topology _root_.YangMills NumberField
open scoped Classical NumberField.AdeleRing
noncomputable section

variable {A : Surface.Variety} (M : Model A) {bad : Finset Place} (v : PointCounts.Site bad)

/-- There are available charts outside any prescribed finite set. -/
theorem fresh_chart (bad : Finset Place) : Nonempty (PointCounts.Site bad) := fresh_site bad

section Common
attribute [local instance] levelSheets
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj
variable (X : Surface.Variety) [GrpObj X] [IsProper X.hom] [GeometricallyIntegral X.hom]

/-- One Wilson family and one arithmetic history. The construction yields
a single time-axis reading for all good primes and all decoded grids. -/
theorem common_view (g : GaugeGroup) (hg : g.IsSimple) (s : ℝ) (hs : 0 < s)
    (A₀ : History.Family g s) (W : Recut.Tables) :
    ∃ (N : Model X) (exc : Finset Place), N.Pointed ∧ Nonempty (PointCounts.Site exc) ∧
      CompleteSurvival.{0,0} (allDown N exc) ∧ (∃! _a : Thread (allDown N exc), True) ∧
      ∃ D : MarkedSection N exc, ∃ history : Thread (Fine.forgetGrid g s),
      ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ F : ℕ → ℝ → ℝ,
      ∃ row base : ℕ → History.Law, ∃ rows : Bands.Rows,
        WilsonRegularity (Orbit.meshModel g s m hm) ∧ Mesh g s m F ∧
        ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ S : Row g s m (p ∘ q) hm F,
        ∃ K : Record (allWords (grid g s) A₀) W S row base rows,
        ∃ B : Action (grid g s) A₀ K, ∃ Q : Translation B,
        ∃ U : rightHalf → ℂ,
          (∀ r, ∀ hr : 0 < r, U (realPoint r hr) = (S.timeRead r : ℂ)) ∧
          (∀ i extra, D.uvWeight i extra *
            (U (realPoint _ (UV.Recut.radius_positive i))).re = diagonal K.law i) ∧
          ∀ w : PointCounts.Site exc,
            (∀ k, Function.Injective (fun i : Fin (k+1) =>
              (QuotientGroup.mk (incoming w k i) : FiniteG ⧸ Places.integralLevel ℚ)) ∧
              (Matrix.diagonal (amplitude N w k)).rank = k+1 ∧
              Function.Bijective (encode N w g s k) ∧
              (∀ x : Fine.Level g s (k+1),
                down N w g s k (compile N w g s (k+1) x) =
                  compile N w g s k (Fine.forgetGrid g s k x)) ∧
              ∀ x : Fine.RowsAt g s k, ∀ i : Fin (k+1), ∀ b : FiniteG,
                ∀ t : Test exc, ∀ a u,
                (∑ r, rowAt N w k (g := g) (s := s) x i
                  (b * stepAt (Places.integralLevel ℚ) (heckeElement ℚ 1 exc t) r) a u) =
                  PointCounts.target N exc t * rowAt N w k (g := g) (s := s) x i b a u) ∧
            CompleteSurvival.{0,0} (down N w g s) ∧
            ∃! h : Thread (down N w g s),
              (historyEquiv N w g s).symm h = history ∧
              Fine.FullReadings g s history ∧
              Fine.SelectedOrders g s history m (p ∘ q) S.answers ∧
              (∀ a : Thread (allDown N exc), SignedCapacity.Changing ((historyEquiv N w g s).symm h) D a ∧
                SignedCapacity.MeshReadings ((historyEquiv N w g s).symm h) D K a) ∧
              SheetReadings D w h ∧
              D.MovingRead w h K ∧
              D.TranslationRead ((historyEquiv N w g s).symm h) ∧
              D.SignedTotals ((historyEquiv N w g s).symm h) ∧
              D.GroupOrders ((historyEquiv N w g s).symm h) K ∧
              D.FieldTables w h ∧
              D.Active ((historyEquiv N w g s).symm h) ∧
              (∃! c, D.TableScale ((historyEquiv N w g s).symm h) c) ∧
              CanonicalSpace B Q hg hs ((historyEquiv N w g s).symm h) ∧
              SpatialRead B Q hg hs ((historyEquiv N w g s).symm h) ∧
              MotionRead B Q hg hs ((historyEquiv N w g s).symm h) ∧
              RefinementRead ((historyEquiv N w g s).symm h) m (p ∘ q) ∧
              scaleSet ((historyEquiv N w g s).symm h) m (p ∘ q) = {c | S.Calibrated c} ∧
              SplitRead D ((historyEquiv N w g s).symm h) m (p ∘ q) S.spectrum
                (diagonal K.law) (SpaceTime.LocalHull.price S) ∧
              (∀ V, ReadsAxis N w h m (p ∘ q) V ↔ V = U) ∧
              (∀ T : Hierarchy (Orbit.meshModel g s m hm),
                T.Properties (p ∘ q) ↔
                  (∀ d, ∀ a : Fin d → Bands.Token, ∀ t : WilsonFamily.SeparatedTest d,
                    Fine.Orders g s ((historyEquiv N w g s).symm h) m (p ∘ q) (Orbit.center ∘ a) t
                      (∫ x, t x * T.correlation none (T.project ∘ a) x)) ∧
                  T.Reconstructed ∧ T.OperatorProductExpansion ∧ T.TraceTest) ∧
              ∀ c, S.Calibrated c ↔
                0 < c ∧ UVRead (fun r => c^2 * timeReadOf U r) (CloverNative.target g) := by
  obtain ⟨N,exc,pt,site,surv,unique,D,history,charts⟩ := oracle_ym_wilson_realization X g hg hs
  obtain ⟨m,hm,F,row,base,rows,reg,mesh,pick⟩ := Orbit.selection_two hg hs A₀ W
  refine ⟨N,exc,pt,site,surv,unique,D,history,m,hm,F,row,base,rows,reg,mesh,fun p hp => ?_⟩
  obtain ⟨q,hq,S,K,B,⟨Q⟩,_⟩ := pick p hp
  refine ⟨q,hq,S,K,B,Q,axis S,axis_real S,?_,fun w => ?_⟩
  · intro i extra
    rw [D.uv_weight,axis_real,Complex.ofReal_re,exact_diagonal K]
  obtain ⟨full,h,⟨same,oracle⟩,_⟩ := charts w
  have ok := Fine.fullReadingsAt g s hs history
  have orders : Fine.SelectedOrders g s history m (p ∘ q) S.answers :=
    Fine.selectedOrders g s hg hs history S (r := id) strictMono_id
  have hit := axis_reads N w K hg hs h
  have finite := oracle.2.1
  refine ⟨fun k => ⟨(finite k).1,(finite k).2.1,(finite k).2.2.1,(finite k).2.2.2.1,
    row_hecke N w (g := g) (s := s) k⟩,full,h,
    ⟨same,ok,orders,(fun a => ⟨SignedCapacity.changing _ D a,SignedCapacity.mesh_readings _ D K hs a⟩),
      oracle,D.moving_read w h K hg hs,D.translation_read _ hs,D.signed_totals _ hs,D.group_orders _ K hs,
      D.field_tables w h hs,D.active _ hg hs,D.table_scale _ hg hs,
      canonical_space B Q hg hs _,spatial_readings B Q hg hs _,motion_read B Q hg hs _,refinement_read B Q hg hs _,
      scales_from_history B Q hg hs _,split_read B Q hg hs D _,fun V => ⟨fun hv => reads_unique N w h hv hit,fun eq => eq.symm ▸ hit⟩,
      properties_iff N w hs h m hm (p ∘ q),calibration_iff N w K hg hs h hit⟩,?_⟩
  exact fun y hy => (historyEquiv N w g s).symm.injective (hy.1.trans same.symm)
end Common

#print axioms fresh_chart
#print axioms indexed_integral
#print axioms common_view
end
end Foundations.Logic.Survival.ExactWilson.Modular
