/- Ravel Project, various models
The arithmetic face kernel gives a finite-dimensional family of
continuous functions on the central quotient. Construct period matrices
on this family and isolate the precise consequence of nonvanishing. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PeriodSpan
import Foundations.NumberTheory.AbelianSurfaces.Scalar.DiagramOccurrence
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
open Matrix Betti Discrete Cusp MeasureTheory
noncomputable section
variable {F Q L Z : Type} [Field F] [NumberField F] [Fintype Q]
    (e : L → Matrix Z Q ℂ) (w : Ambient F → Q → ℂ)

def closedColumns : Submodule ℂ (Q → ℂ) where
  carrier := {x | faces e x = 0}
  zero_mem' := map_zero _
  add_mem' := fun {x y} hx hy => by
    change faces e (x+y) = 0
    rw [map_add,hx,hy,zero_add]
  smul_mem' := by
    intro c x hx
    funext l
    change e l *ᵥ (c • x) = 0
    rw [mulVec_smul,show e l *ᵥ x = 0 from congrFun hx l,smul_zero]

def closedFunction : closedColumns e →ₗ[ℂ] Ambient F → ℂ where
  toFun y := vector w y.val
  map_add' x y := by
    funext g
    exact dotProduct_add (w g) x.val y.val
  map_smul' c y := by
    funext g
    change w g ⬝ᵥ (c • y.val) = c • (w g ⬝ᵥ y.val)
    rw [dotProduct_smul]

variable (level : Subgroup (FinitePart F)) (u : FrameOrbit F → FinitePart F → Q → ℂ)
    (normalizer : Global F →* ℂ)
    (covers : ∀ r, Defect level u r → r ∈ Submodule.span ℂ (faceRows e))
    (analytic : ∀ b j, (fun z => u z b j) ∈ analyticReadings F)
    (op : IsOpen (level : Set (FinitePart F))) (cont : Continuous normalizer)
    (lift : ∀ g : Global F, w (QuotientGroup.mk g⁻¹) - (normalizer g)⁻¹ • u (point g.1) g.2 ∈
      Submodule.span ℂ (faceRows e))

include covers analytic op cont lift in
theorem closed_cont (y : closedColumns e) : Continuous (closedFunction e w y) := by
  let f := glue level u e covers analytic y.val y.property
  have vr := read_vector e level u normalizer w lift f.val y.val y.property rfl
  have law := vector_law normalizer _ _ vr
  change Continuous (vector w y.val)
  rw [← vector_eq normalizer _ _ vr]
  exact normalized_continuous _ _ _ law (adelic_cont level f op) cont

variable [∀ p, MeasurableSpace (Orbit F p)] [∀ p, BorelSpace (Orbit F p)]
    [∀ p, CompactSpace (Orbit F p)] (ν : ∀ p, Measure (Orbit F p)) [∀ p, IsProbabilityMeasure (ν p)]

include covers analytic op cont lift in
theorem period_model (p : Parabolic) :
    ∃ (s : Finset (closedColumns e →ₗ[ℂ] ℂ)) (b : s → Global F) (c : Global F → s → ℂ),
      (∀ g y, constantTerm ν (closedFunction e w y) p g =
        ∑ i, c g i * constantTerm ν (closedFunction e w y) p (b i)) ∧
      (∀ r (a : Fin r → Global F) y,
        periods ν p b (translates r a (closedFunction e w y)) =
          (Matrix.of fun i l => ∑ j, c ((a j)⁻¹*b i) l) *ᵥ periods ν p b (closedFunction e w y)) ∧
      ∀ g y, ‖constantTerm ν (closedFunction e w y) p g‖^2 ≤
        ∫ x, ‖closedFunction e w y (g • embed F p x)‖^2 ∂ν p := by
  have h := closed_cont e w level u normalizer covers analytic op cont lift
  obtain ⟨s,b,c,all,action⟩ := finite_periods ν _ h p
  exact ⟨s,b,c,all,action,fun g y => period_le ν _ (h y) p g⟩

include covers analytic op cont lift in
/-- In particular one detector suffices for the entire orbit. A
nonzero period forces a common eigenline for every translation sum
on the constructed detector. -/
theorem surviving_period (p : Parabolic) (y : closedColumns e)
    (live : ∃ g, constantTerm ν (closedFunction e w y) p g ≠ 0) :
    ∃ (s : Finset (closedColumns e →ₗ[ℂ] ℂ)) (b : s → Global F) (c : Global F → s → ℂ),
      let v := periods ν p b (closedFunction e w y)
      v ≠ 0 ∧ ∀ r (a : Fin r → Global F) (z : ℂ),
        (∀ x, ∑ i, closedFunction e w y ((a i)⁻¹ • x) = z * closedFunction e w y x) →
        (Matrix.of fun i l => ∑ j, c ((a j)⁻¹*b i) l) *ᵥ v = z • v := by
  obtain ⟨s,b,c,all,act,_⟩ := period_model e w level u normalizer covers analytic op cont lift ν p
  refine ⟨s,b,c,?_,?_⟩
  · intro zero
    obtain ⟨g,hg⟩ := live
    apply hg
    rw [all g y]
    exact Finset.sum_eq_zero fun i _ => by rw [show constantTerm ν _ p (b i) = 0 from congrFun zero i,mul_zero]
  · intro r a z eq
    rw [← act]
    exact periods_eigen ν p b _ r a z eq

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
