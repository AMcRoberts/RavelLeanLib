import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelCentralAction
import Foundations.Substitutions.WilsonTick.RavelWilsonGrid
import Foundations.NumberTheory.AbelianSurfaces.PointCounts.WilsonEquivalence

/-! Wilson's heterogeneous moment rows on the point-count sheets.
The row index determines the tensor shape. Padding off that index is
zero and can be undone by evaluating just the indexed component. -/
namespace Foundations.Logic.Survival.ExactWilson.Modular
open Foundations.Logic.Survival WilsonSlots
open Foundations.NumberTheory.AbelianSurfaces
open Scalar Scalar.Betti Scalar.ArithmeticDiagram ATG PointCounts
open Foundations.Substitutions.WilsonTick CloverNative
open _root_.YangMills NumberField
open scoped Classical NumberField.AdeleRing
noncomputable section

export PointCounts.WilsonEquivalence (FieldAt shearCoordinate shear_exact shear_injective
  markedCurve marked_curve_law markedIndex chart_equivalence incoming amplitude amplitude_ne
  indexed indexed_integral matrix_rank)

variable {A : Surface.Variety} (M : Model A) {bad : Finset Place} (v : PointCounts.Site bad)
    (g : GaugeGroup) (s : ℝ)

abbrev Bundle := ∀ j : ℕ, Fine.Values g s (gridIndex.symm j)

def padded (k : ℕ) (x : Fine.RowsAt g s k) (i : Fin (k+1)) : Bundle g s :=
  Pi.single i.val (x i)

theorem padded_at (k : ℕ) (x : Fine.RowsAt g s k) (i : Fin (k+1)) :
    padded g s k x i i.val = x i := Pi.single_eq_same _ _

/-- The levels and restriction are the original shared finite populations. -/
def nativeSystem : WilsonEquivalence.RowSystem (Bundle g s) where
  Level := Fine.Level g s
  forgetLevel := Fine.forgetGrid g s
  toRows k x := padded g s k x.val
  toRows_inj k := by
    intro x y h
    apply Subtype.ext
    funext i
    exact (padded_at g s k x.val i).symm.trans
      ((congrFun (congrFun h i) i.val).trans (padded_at g s k y.val i))
  toRows_forget _ _ _ := rfl

abbrev SheetLevel := WilsonEquivalence.SheetLevel M v (nativeSystem g s)
abbrev compile : ∀ k, Fine.Level g s k ≃ SheetLevel M v g s k := WilsonEquivalence.compile M v (nativeSystem g s)
abbrev down := WilsonEquivalence.down M v (nativeSystem g s)
abbrev historyEquiv : Thread (Fine.forgetGrid g s) ≃ Thread (down M v g s) := WilsonEquivalence.historyEquiv M v (nativeSystem g s)

theorem compile_down (k : ℕ) (x : Fine.Level g s (k+1)) :
    down M v g s k (compile M v g s (k+1) x) =
      compile M v g s k (Fine.forgetGrid g s k x) :=
  WilsonEquivalence.compile_down M v (nativeSystem g s) k x

def encode (k : ℕ) (x : Fine.RowsAt g s k) : Fine.RowsAt g s k :=
  fun i => WilsonEquivalence.encode M v (Bundle g s) k (padded g s k x) i i.val

theorem encode_at (k : ℕ) (x : Fine.RowsAt g s k) (i : Fin (k+1)) :
    encode M v g s k x i = amplitude M v k i • x i := by
  change amplitude M v k i • padded g s k x i i.val = _
  rw [padded_at]

def decode (k : ℕ) (x : Fine.RowsAt g s k) : Fine.RowsAt g s k :=
  fun i => (amplitude M v k i)⁻¹ • x i

def rowEquiv (k : ℕ) : Fine.RowsAt g s k ≃ Fine.RowsAt g s k where
  toFun := encode M v g s k
  invFun := decode M v g s k
  left_inv x := by
    funext i
    rw [decode,encode_at,inv_smul_smul₀ (amplitude_ne M v k i)]
  right_inv x := by
    funext i
    rw [encode_at,decode,smul_inv_smul₀ (amplitude_ne M v k i)]

theorem sheet_entry (h : Thread (down M v g s)) (k : ℕ) (i : Fin (k+1)) :
    (h.val k).val i i.val =
      amplitude M v k i • (((historyEquiv M v g s).symm h).val k).val i := by
  obtain ⟨b,rfl⟩ := (historyEquiv M v g s).surjective h
  rw [Equiv.symm_apply_apply]
  exact encode_at M v g s k (b.val k).val i

theorem native_survival (hs : 0 < s) :
    CompleteSurvival.{0,0} (down M v g s) ∧ (∃! _b : Thread (down M v g s), True) := by
  let : ∀ k, Finite ((nativeSystem g s).Level k) := fun k =>
    Finite.of_injective (fun _ => ()) (fun _ _ _ => (Fine.uniqueLevel g s hs k).elim _ _)
  obtain ⟨_,complete,lift⟩ := WilsonEquivalence.wilson_equivalence M v (nativeSystem g s)
  obtain ⟨b,_,_⟩ := Fine.survive g s hs
  exact ⟨complete,lift ⟨b,trivial,fun _ _ => Subtype.ext (funext fun k =>
    (Fine.uniqueLevel g s hs k).elim _ _)⟩⟩

local notation "L" => Places.integralLevel ℚ
local notation "op" => Places.integralLevel_isOpen ℚ
local notation "hc" => Places.integralLevel_isCompact ℚ
local instance levelSheets (b : FiniteG) : Fintype (Sheets L b) :=
  @Fintype.ofFinite _ (Places.integralLevel_sheets_finite ℚ b)

structure MarkedSection {X : Surface.Variety} (M : Model X) (bad : Finset Place) where
  frame : Arch ℚ
  form : sections L
  unit : form.val (point frame) 1 = 1
  eigen : ∀ i : Test bad, sectionHecke L (heckeElement ℚ 1 bad i) form =
    PointCounts.target M bad i • form
  profile : form.val (point frame) = globalProfile M bad

namespace MarkedSection
variable {X : Surface.Variety} {M : Model X} {bad : Finset Place} (D : MarkedSection M bad)

def digit (n e : ℕ) : ℚˣ := Units.mk0 (((n+1:ℕ) : ℚ)^e) (by positivity)
def positionAt (n e : ℕ) : FiniteG := finiteMap ℚ (Central.scalar (digit n e))

def depthAt (u : FiniteG) := cellIndex L op (DoubleCoset.mk L L u)

def read (u : FiniteG) (extra : ℕ) :=
  fineMean L op hc (depthAt u + extra) D.form (point D.frame) u

theorem read_at (u : FiniteG) (extra : ℕ) :
    D.read u extra = D.form.val (point D.frame) u :=
  recover_all L op hc u _ (Nat.le_add_right _ _) _ _

theorem scalar_read (n e extra : ℕ) :
    D.read (positionAt n e) extra = (((n+1:ℕ) : ℂ)⁻¹)^(e*2) := by
  have id := scalar_action D.form D.frame _ _ (Central.scalar_matrix (digit n e)) 1
  rw [D.unit,mul_one] at id
  have nz : ((digit n e).val : ℂ) ≠ 0 := by exact_mod_cast (digit n e).ne_zero
  have w : (((n+1:ℕ) : ℂ)⁻¹)^(e*2) = (((digit n e).val : ℂ)^2)⁻¹ := by
    change _ = ((((((n+1:ℕ) : ℚ)^e : ℚ) : ℂ)^2))⁻¹
    rw [Rat.cast_pow,Rat.cast_natCast,pow_mul,inv_pow,inv_pow]
  rw [read_at,w,← mul_one ((((digit n e).val : ℂ)^2)⁻¹),id,
    inv_mul_cancel_left₀ (pow_ne_zero 2 nz)]
  rfl

theorem hecke (a : Thread (allDown M bad)) (t : Test bad) (u : FiniteG)
    (extra : FiniteG → ℕ) :
    (∑ j, D.read (u * stepAt L (heckeElement ℚ 1 bad t) j)
      (extra (u * stepAt L (heckeElement ℚ 1 bad t) j))) =
      PointCounts.readings M bad a t * D.read u (extra u) := by
  simp only [read_at,PointCounts.readings_eq]
  rw [step_eq_move L (heckeElement ℚ 1 bad) (D.form.val (point D.frame)) t u]
  exact (restrict_finite L (heckeElement ℚ 1 bad) (PointCounts.target M bad)
    D.form D.eigen D.frame).2.2 t u

def weight (N d extra : ℕ) := D.read (positionAt (N+1) (2*d)) extra

theorem mesh_weight (g : GaugeGroup) (s : ℝ) (N d extra : ℕ) :
    D.weight N d extra = ((family g s).mesh N : ℂ) ^ (4*d) := by
  rw [weight,scalar_read,show 2*d*2 = 4*d by omega]
  change _ = (((((N+2:ℕ) : ℝ)⁻¹ : ℝ) : ℂ) ^ (4*d))
  rw [Complex.ofReal_inv,Complex.ofReal_natCast]

variable (v : PointCounts.Site bad) {g : GaugeGroup} {s : ℝ}
    (h : Thread (down M v g s))

/-- The value at the incoming sheet is the nonzero diagonal entry of
the actual section returned by the surface theorem. -/
theorem incoming_read (k : ℕ) (i : Fin (k+1)) (e : ℕ) :
    D.read (incoming v k i) e = amplitude M v k i := by
  rw [D.read_at,D.profile]
  rfl

def atIndex (k : ℕ) (i : Fin (k+1)) (e : ℕ) : Fine.Values g s (gridIndex.symm i.val) :=
  (D.read (incoming v k i) e)⁻¹ • (h.val k).val i i.val

theorem atIndex_eq (k : ℕ) (i : Fin (k+1)) (e : ℕ) :
    D.atIndex v h k i e = (((historyEquiv M v g s).symm h).val k).val i := by
  rw [atIndex,D.incoming_read,sheet_entry,inv_smul_smul₀ (amplitude_ne M v k i)]

/-- Read one grid at any containing prefix and any section depth. -/
def onGrid (z : Fine.Grid) (extra e : ℕ) : Fine.Values g s z :=
  (congrArg (Fine.Values g s) (gridIndex.symm_apply_apply z)).mp
    (D.atIndex v h (gridIndex z + extra)
      ⟨gridIndex z,Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩ e)

theorem onGrid_entry (z : Fine.Grid) (extra e : ℕ) :
    D.onGrid v h z extra e = Fine.entry g s
      (((historyEquiv M v g s).symm h).val (gridIndex z + extra)) z (Nat.le_add_right _ _) := by
  rw [onGrid,D.atIndex_eq]
  rfl

theorem onGrid_read (hs : 0 < s) (z : Fine.Grid) (extra e : ℕ) :
    D.onGrid v h z extra e = Fine.read g s ((historyEquiv M v g s).symm h) z := by
  rw [D.onGrid_entry,Fine.entry_exact g s hs,Fine.read_eq g s hs]

def axialOn (c : ℝ) (N p i extra e : ℕ) :=
  (D.onGrid v h (2,N,p) extra e (CloverNative.labels c) ![tsite (ravelLattice g s N p) i,0]).re

theorem axialOn_eq (hs : 0 < s) (c : ℝ) (N p i extra e : ℕ) :
    D.axialOn v h c N p i extra e = c^2 * CloverNative.read g s N p i := by
  rw [axialOn,D.onGrid_entry,Fine.entry_exact g s hs]
  exact CloverNative.axial_at g s hs.le N p i c

end MarkedSection
end
end Foundations.Logic.Survival.ExactWilson.Modular
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.native_survival
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection.onGrid_read
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection.axialOn_eq
