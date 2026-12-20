/- Ravel Project, various models
Direct discrete occurrence. The existence of a closed irreducible
constituent does not consume a constant-term estimate. The cusp test
on the generating vector is a conclusion with two alternatives. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PeriodGeometry
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SurfaceOccurrence
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
open Matrix Betti Discrete Cusp MeasureTheory
noncomputable section

variable {F Q L Z S : Type} [Field F] [NumberField F] [Fintype Q]
    (e : L → Matrix Z Q ℂ) (level : Subgroup (FinitePart F))
    (u : FrameOrbit F → FinitePart F → Q → ℂ)
    (normalizer : Global F →* ℂ) (w : Ambient F → Q → ℂ)
    [MeasurableSpace (Ambient F)] [MeasurableConstSMul (Global F) (Ambient F)]
    (m : Measure (Ambient F)) [SMulInvariantMeasure (Global F) (Ambient F) m]
    [m.IsOpenPosMeasure]

def sheetCount (t : S → FinitePart F) [∀ i, Fintype (Sheets level (t i))] (i : S) :=
  Fintype.card (Sheets level (t i))

def sheetRep (t : S → FinitePart F) [∀ i, Fintype (Sheets level (t i))]
    (i : S) (j : Fin (sheetCount level t i)) : level :=
  Quotient.out ((Fintype.equivFin (Sheets level (t i))).symm j)

omit [MeasurableSpace (Ambient F)] [MeasurableConstSMul (Global F) (Ambient F)] in
theorem sheet_full (t : S → FinitePart F) [∀ i, Fintype (Sheets level (t i))]
    (i : S) : Function.Bijective (fun j =>
      (QuotientGroup.mk (sheetRep level t i j) : Sheets level (t i))) := by
  have e : (fun j => (QuotientGroup.mk (sheetRep level t i j) : Sheets level (t i))) =
      ⇑(Fintype.equivFin (Sheets level (t i))).symm := funext fun j => Quotient.out_eq' _
  rw [e]
  exact (Fintype.equivFin _).symm.bijective

variable [∀ p, MeasurableSpace (Orbit F p)] [∀ p, BorelSpace (Orbit F p)]
    [∀ p, CompactSpace (Orbit F p)]
    (μ : ∀ p, Measure (Orbit F p)) [∀ p, IsProbabilityMeasure (μ p)]

set_option maxHeartbeats 1000000 in
theorem direct_discrete
    (t : S → FinitePart F) [∀ s, Fintype (Sheets level (t s))]
    (d : S → ℕ) (rep : ∀ s, Fin (d s) → level)
    (full : ∀ s, Function.Bijective (fun j =>
      (QuotientGroup.mk (rep s j) : Sheets level (t s))))
    (c : S → ℂ) [FiniteDimensional ℂ (system level t d rep c normalizer m)]
    (covers : ∀ r, Defect level u r → r ∈ Submodule.span ℂ (faceRows e))
    (analytic : ∀ b j, (fun z => u z b j) ∈ analyticReadings F)
    (op : IsOpen (level : Set (FinitePart F))) (cont : Continuous normalizer)
    (triv : ∀ k : level, normalizer (1,k.val) = 1)
    (lift : ∀ g : Global F, w (QuotientGroup.mk g⁻¹) - (normalizer g)⁻¹ • u (point g.1) g.2 ∈
      Submodule.span ℂ (faceRows e))
    (integral : ∀ i, MemLp (fun x => w x i) 2 m)
    (f : analyticSections level) (y : closedColumns e)
    (read : f.val.val = assembled u y.val) (nz : adelic level f.val ≠ 0)
    (eig : ∀ i, sectionHecke level (t i) f.val = c i • f.val) :
    (∃ v ∈ system level t d rep c normalizer m, v ≠ 0 ∧
      irreducible (regular m (Global F)) (cyclic (regular m (Global F)) v) ∧
      ((∀ p g, constantTerm μ (closedFunction e w y) p g = 0) →
        cyclic (regular m (Global F)) v ≤ periodKernel m μ (embed F) (Global F))) ∧
    (∀ p g, ‖constantTerm μ (closedFunction e w y) p g‖^2 +
      (∫ x, ‖closedFunction e w y (g • embed F p x) -
        constantTerm μ (closedFunction e w y) p g‖^2 ∂μ p) =
      ∫ x, ‖closedFunction e w y (g • embed F p x)‖^2 ∂μ p) ∧
    ∀ p, (∀ g, constantTerm μ (closedFunction e w y) p g = 0) ∨
      ∃ (s : Finset (closedColumns e →ₗ[ℂ] ℂ)) (b : s → Global F) (r : Global F → s → ℂ),
        let v := periods μ p b (closedFunction e w y)
        v ≠ 0 ∧ ∀ i,
          (Matrix.of fun j l => ∑ k, r ((Cusp.shift level t d rep i k)⁻¹*b j) l) *ᵥ v =
          (reading level c i / twist level t normalizer i) • v := by
  classical
  have vr := read_vector e level u normalizer w lift f.val y.val y.property read
  have law := vector_law normalizer _ _ vr
  have ve := vector_eq normalizer _ _ vr
  have cf := adelic_cont level f op
  have cn := closed_cont e w level u normalizer covers analytic op cont lift y
  have eig' := shift_sum level t d rep c f.val full eig
  have shiftχ := shift_scale level t d rep normalizer triv
  have eq (i) (x : Ambient F) :
      ∑ j, closedFunction e w y ((Cusp.shift level t d rep i j)⁻¹ • x) =
        (reading level c i / twist level t normalizer i) * closedFunction e w y x := by
    have h := normalized_sum _ _ _ law _ _ _ (shiftχ i) (eig' i) x
    rw [ve] at h
    exact h
  have mem : MemLp (closedFunction e w y) 2 m := vector_mem w m integral _
  have live : mem.toLp _ ≠ 0 := by
    intro h
    have ne := normalized_live _ _ _ law m cf cont nz
    rw [ve] at ne
    exact ne ((MemLp.toLp_eq_toLp_iff mem (MemLp.zero : MemLp (0 : Ambient F → ℂ) 2 m)).mp h)
  obtain ⟨v,hv,nv,sub,irr⟩ := joint_occurs (regular m (Global F)) (regular_inner m)
    (regular_cont m) (fun i => Fin (count level d i)) (Cusp.shift level t d rep)
    (fun i => reading level c i / twist level t normalizer i) _
    (fun i => hecke_l2 m _ _ mem _ (eq i)) live
  refine ⟨⟨v,hv,nv,irr,fun zero => sub.trans (orbit_in_kernel m μ (embed F) (Global F) _ mem ?_)⟩,
    period_balance μ _ cn,?_⟩
  · intro p g
    exact ⟨compact_integrable (μ := μ p) (cn.comp ((embed_continuous F p).const_smul g)),zero p g⟩
  · intro p
    by_cases h : ∀ g, constantTerm μ (closedFunction e w y) p g = 0
    · exact Or.inl h
    obtain ⟨s,b,r,ne,action⟩ :=
      surviving_period e w level u normalizer covers analytic op cont lift μ p y (not_forall.mp h)
    exact Or.inr ⟨s,b,r,ne,fun i => action _ _ _ (eq i)⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
