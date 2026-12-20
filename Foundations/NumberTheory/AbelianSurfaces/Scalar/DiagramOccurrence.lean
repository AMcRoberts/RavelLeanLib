/- Ravel Project, various models
Arithmetic matrix return and closed discrete occurrence. The principal
series test on the two radicals is a matrix condition on the supplied
space of columns, before its eigenvector is known. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.DiagramGlobal
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ConstantTerms
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
open Matrix Betti MeasureTheory Discrete Cusp
noncomputable section
variable {F Q L Z S : Type} [Field F] [NumberField F] [Fintype Q]
    (e : L → Matrix Z Q ℂ) (level : Subgroup (FinitePart F))
    (u : FrameOrbit F → FinitePart F → Q → ℂ)
    (η : Global F →* ℂ) (w : Ambient F → Q → ℂ)

def vector (y : Q → ℂ) (x : Ambient F) := w x ⬝ᵥ y

theorem read_vector
    (lift : ∀ g : Global F, w (QuotientGroup.mk g⁻¹) - (η g)⁻¹ • u (point g.1) g.2 ∈
      Submodule.span ℂ (faceRows e))
    (f : sections level) (y : Q → ℂ) (hy : faces e y = 0) (read : f.val = assembled u y)
    (g : Global F) :
    vector w y (QuotientGroup.mk g⁻¹) = adelic level f g / η g := by
  have eq := annihilate e hy (lift g)
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,sub_eq_zero] at eq
  change _ = f.val (point g.1) g.2 / η g
  rw [read,div_eq_inv_mul]
  exact eq

theorem vector_law (f : Global F → ℂ) (v : Ambient F → ℂ)
    (read : ∀ g, v (QuotientGroup.mk g⁻¹) = f g / η g) :
    ∀ l ∈ rationalCenter F, ∀ g, f (l*g) = η l * f g := by
  intro l hl g
  have h := read (l*g)
  rw [_root_.mul_inv_rev,QuotientGroup.mk_mul_of_mem _ ((rationalCenter F).inv_mem hl),
    read,map_mul] at h
  have ng := ((Group.isUnit g).map η).ne_zero
  have nl := ((Group.isUnit l).map η).ne_zero
  rw [eq_div_iff (mul_ne_zero nl ng)] at h
  rw [← h]
  field_simp

theorem vector_eq (f : Global F → ℂ) (v : Ambient F → ℂ)
    (read : ∀ g, v (QuotientGroup.mk g⁻¹) = f g / η g) :
    normalized _ f η (vector_law η f v read) = v := by
  funext x
  induction x using QuotientGroup.induction_on with
  | _ g =>
    have h := read g⁻¹
    rw [inv_inv] at h
    exact h.symm

variable [MeasurableSpace (Ambient F)] [MeasurableConstSMul (Global F) (Ambient F)]
    (m : Measure (Ambient F)) [SMulInvariantMeasure (Global F) (Ambient F) m]
    [m.IsOpenPosMeasure] [∀ p, MeasurableSpace (Orbit F p)]
    [∀ p, BorelSpace (Orbit F p)] [∀ p, CompactSpace (Orbit F p)]
    (ν : ∀ p, Measure (Orbit F p)) [∀ p, IsProbabilityMeasure (ν p)]

omit [SMulInvariantMeasure (Global F) (Ambient F) m] [m.IsOpenPosMeasure]
    [MeasurableConstSMul (Global F) (Ambient F)] [∀ p, BorelSpace (Orbit F p)] [∀ p, CompactSpace (Orbit F p)] in
theorem vector_mem (integral : ∀ i, MemLp (fun x => w x i) 2 m) (y : Q → ℂ) :
    MemLp (vector w y) 2 m := by
  exact memLp_finsetSum Finset.univ (fun i _ => (integral i).mul_const (y i))

variable {R K T V W I : Type} [CommRing R] [Field K]
    [Fintype T] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype L] [DecidableEq Q] [Fintype Z] [Fintype I] [DecidableEq I]

set_option maxHeartbeats 1400000 in
theorem from_arithmetic [IsDomain R] [IsNoetherianRing R]
    (π : R →+* ℂ) (onto : Function.Surjective π)
    (a : T → Matrix V V R) (s : T → Matrix W W R)
    (h : L → Matrix V V R) (o : Matrix Q V R)
    (points : ∀ r : R, r ≠ 0 → ∃ φ : R →+* K, φ r ≠ 0 ∧ Nonempty (Reading φ a s h o))
    (arrows : ∀ n, Nonempty (Arrows π n a s h o e))
    (covers : ∀ r, Defect level u r → r ∈ Submodule.span ℂ (faceRows e))
    (analytic : ∀ b j, (fun z => u z b j) ∈ analyticReadings F)
    (separate : Submodule.span ℂ (faceRows e ∪ Set.range (fun i : FrameOrbit F × FinitePart F =>
      u i.1 i.2)) = ⊤)
    (N : S → Matrix Q Q ℂ) (height : Q → ℕ)
    (lower : ∀ t i j, N t i j ≠ 0 → height i < height j)
    (stab : ∀ t l z, e l z ᵥ* N t ∈ Submodule.span ℂ (faceRows e))
    (t : S → FinitePart F) [∀ i, Fintype (Sheets level (t i))]
    (d : S → ℕ) (rep : ∀ i, Fin (d i) → level)
    (full : ∀ i, Function.Bijective (fun j =>
      (QuotientGroup.mk (rep i j) : Sheets level (t i))))
    (c : S → ℂ)
    (localEq : ∀ i z b, (∑ j, u z (b*(rep i j).val*t i)) - c i • u z b - u z b ᵥ* N i ∈
      Submodule.span ℂ (faceRows e))
    (op : IsOpen (level : Set (FinitePart F))) (cont : Continuous η)
    (triv : ∀ k : level, η (1,k.val) = 1)
    (lift : ∀ g : Global F, w (QuotientGroup.mk g⁻¹) - (η g)⁻¹ • u (point g.1) g.2 ∈
      Submodule.span ℂ (faceRows e))
    (integral : ∀ i, MemLp (fun x => w x i) 2 m)
    (b : Parabolic → Global F → I → Global F) (cover : ∀ p g, ∃ i, b p g i = g)
    (M : Parabolic → Global F → Test level S → Matrix I I ℂ)
    (inter : ∀ y p g i, periods ν p (b p g)
      (translates _ (Cusp.shift level t d rep i) (vector w y)) =
        M p g i *ᵥ periods ν p (b p g) (vector w y))
    (gap : ∀ p g, ∃ i, (M p g i -
      (reading level c i / twist level t η i) • (1 : Matrix I I ℂ)).det ≠ 0)
    [FiniteDimensional ℂ (system level t d rep c η m)] :
    (∃ f : analyticSections level, adelic level f.val ≠ 0 ∧
      (∀ i, sectionHecke level (t i) f.val = c i • f.val) ∧ ∃ J, realizes level f.val J) ∧
    ∃ v ∈ system level t d rep c η m, v ≠ 0 ∧
      cyclic (regular m (Global F)) v ≤ periodKernel m ν (embed F) (Global F) ∧
      irreducible (regular m (Global F)) (cyclic (regular m (Global F)) v) := by
  obtain ⟨f,⟨y,hy,read⟩,nz,eig,alg⟩ := global_from_matrices π onto a s h o e points arrows
    level u covers analytic separate N height lower stab t (fun i => Fin (d i)) rep full c localEq
  refine ⟨⟨f,nz,eig,alg⟩,?_⟩
  have vr := read_vector e level u η w lift f.val y hy read
  have law := vector_law η _ _ vr
  have ve := vector_eq η _ _ vr
  have cf := adelic_cont level f op
  have cn := normalized_continuous _ _ _ law cf cont
  have eig' := shift_sum level t d rep c f.val full eig
  have shiftχ := shift_scale level t d rep η triv
  have eq := fun i => normalized_sum _ _ _ law _ _ _ (shiftχ i) (eig' i)
  have per := all_periods ν (vector w y) (count level d) (Cusp.shift level t d rep)
    (fun i => reading level c i / twist level t η i) b M cover (inter y) gap
    (by rw [← ve]; exact eq)
  refine occurrence_from_quotient _ _ _ law ν m (embed F) (fun i => Fin (count level d i))
    (Cusp.shift level t d rep) (reading level c) (twist level t η)
    (by rw [ve]; exact vector_mem w m integral y) (normalized_live _ _ _ law m cf cont nz)
    ?_ shiftχ eig'
  intro p g
  refine ⟨compact_integrable (μ := ν p) (cn.comp ((embed_continuous F p).const_smul g)),?_⟩
  rw [ve]
  exact per p g
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
