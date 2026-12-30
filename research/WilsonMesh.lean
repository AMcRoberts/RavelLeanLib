import research.WilsonViewConsumer
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelCentralAction

/-! The normalized section of the surface theorem supplies all Wilson
mesh and reciprocal time factors at the same marked frame. -/
namespace Foundations.Logic.Survival.ExactWilson.Modular
open Foundations.Logic.Survival WilsonSlots
open Foundations.NumberTheory.AbelianSurfaces
open Scalar Scalar.Betti Scalar.ArithmeticDiagram PointCounts ATG
open Foundations.Substitutions.WilsonTick CloverNative CloverNative.Assembly
open NativePisotInterface.Singular.Past.Wilson Repoint CrossTime
open MeasureTheory Filter Topology _root_.YangMills
open scoped Classical
noncomputable section

attribute [local instance] levelSheets
local notation "L" => Places.integralLevel ℚ
local notation "op" => Places.integralLevel_isOpen ℚ
local notation "hc" => Places.integralLevel_isCompact ℚ

namespace MarkedSection
variable {X : Surface.Variety} {M : Model X} {bad : Finset Place} (D : MarkedSection M bad)

def uvWeight (i extra : ℕ) :=
  (D.read (positionAt i 4) extra).re * Real.log ((i:ℝ)+1)^2

theorem uv_weight (i extra : ℕ) :
    D.uvWeight i extra = zoomWeight (UV.Recut.radius i) := by
  rw [uvWeight,scalar_read,zoomWeight,UV.Recut.radius,inv_inv]
  rw [← Complex.ofReal_natCast,← Complex.ofReal_inv,← Complex.ofReal_pow,
    Complex.ofReal_re,Nat.cast_add,Nat.cast_one]

def smear {g : GaugeGroup} {s : ℝ} (b : Thread (Fine.forgetGrid g s))
    (N p : ℕ) {d : ℕ} (v : Fin d → Bands.Token) (t : WilsonFamily.SeparatedTest d)
    (extra : ℕ) :=
  D.weight N d extra * ∑ x : Sites g s N p d, t (Bands.locate (family g s) N p x) *
    Fine.entry g s (b.val (gridIndex (d,N,p) + extra)) (d,N,p)
      (Nat.le_add_right _ extra) v x

theorem smear_exact {g : GaugeGroup} {s : ℝ} (b : Thread (Fine.forgetGrid g s))
    (N p : ℕ) {d : ℕ} (v : Fin d → Bands.Token) (t : WilsonFamily.SeparatedTest d)
    (extra : ℕ) :
    D.smear b N p v t extra = Fine.tableSmear g s b N p v t extra := by
  rw [smear,D.mesh_weight g s]
  rfl

/-- One joint all-place history supplies the eigenvalue used to read
a changing mesh. Every sheet is read at its own recovery depth. -/
def meshFromSheets (a : Thread (allDown M bad)) (v : PointCounts.Site bad)
    (N d : ℕ) (extra : FiniteG → ℕ) : ℂ :=
  let u := positionAt (N+1) (2*d)
  let t : Test bad := (v,0)
  (∑ j, D.read (u * stepAt L (heckeElement ℚ 1 bad t) j)
    (extra (u * stepAt L (heckeElement ℚ 1 bad t) j))) / PointCounts.readings M bad a t

theorem mesh_from_sheets (a : Thread (allDown M bad)) (v : PointCounts.Site bad)
    (N d : ℕ) (extra : FiniteG → ℕ) :
    D.meshFromSheets a v N d extra = D.weight N d (extra (positionAt (N+1) (2*d))) := by
  have nz : PointCounts.readings M bad a (v,0) ≠ 0 := by
    rw [PointCounts.readings_eq,← (placeParams_good M bad v).1]
    exact mul_ne_zero (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _))
      (pow_ne_zero 2 (Units.ne_zero _))
  unfold meshFromSheets
  dsimp only
  rw [D.hecke,mul_div_cancel_left₀ _ nz]
  rfl

include D in
/-- Distinct mesh denominators give distinct integral-level cosets. -/
theorem mesh_distinct (d : ℕ) (hd : 0 < d) :
    Function.Injective (fun N : ℕ =>
      (QuotientGroup.mk (positionAt (N+1) (2*d)) : FiniteG ⧸ L)) := by
  intro N P same
  have hk := QuotientGroup.eq.mp same
  have h := D.form.property.2.1 (point D.frame) (positionAt (N+1) (2*d)) _ hk
  rw [mul_inv_cancel_left] at h
  rw [← D.read_at _ 0,← D.read_at (positionAt (N+1) (2*d)) 0,D.scalar_read,D.scalar_read] at h
  rw [inv_pow,inv_pow,inv_inj] at h
  have q : (P + 1 + 1) ^ (2*d*2) = (N + 1 + 1) ^ (2*d*2) := by exact_mod_cast h
  exact Nat.succ.inj (Nat.succ.inj
    (Nat.pow_left_injective (by omega : 2*d*2 ≠ 0) q)).symm
end MarkedSection
end
end Foundations.Logic.Survival.ExactWilson.Modular
