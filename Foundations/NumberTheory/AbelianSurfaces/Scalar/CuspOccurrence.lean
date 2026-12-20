/- Ravel Project, various models
Joint occurrence on the rational and central quotient. Both standard
constant terms are taken on the actual adelic unipotent orbits. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CuspOrbits
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open Betti Discrete MeasureTheory
noncomputable section
variable {F S : Type} [Field F] [NumberField F] (K : Subgroup (FinitePart F))

abbrev Test (K : Subgroup (FinitePart F)) (S : Type) := S ⊕ (↥K ⊕ Stabilizer F)

def count (d : S → ℕ) : Test K S → ℕ
  | .inl s => d s
  | .inr _ => 1

variable (t : S → FinitePart F) (d : S → ℕ) (rep : ∀ s, Fin (d s) → K)
    (eigen : S → ℂ) (η : Global F →* ℂ)

def shift : (i : Test K S) → Fin (count K d i) → Global F
  | .inl s, j => (1,(rep s j).val*t s)
  | .inr (.inl k), _ => (1,k.val)
  | .inr (.inr a), _ => (a.val,1)

def reading : Test K S → ℂ
  | .inl s => eigen s
  | .inr (.inl _) => 1
  | .inr (.inr a) => weight F a

def twist : Test K S → ℂ
  | .inl s => η (1,t s)
  | .inr (.inl k) => η (1,k.val)
  | .inr (.inr a) => η (a.val,1)

theorem shift_scale (triv : ∀ k : K, η (1,k.val) = 1) :
    ∀ i j, η (shift K t d rep i j) = twist K t η i := by
  rintro (s|k|a) j
  · change η (1,(rep s j).val*t s) = η (1,t s)
    rw [show ((1:Arch F),(rep s j).val*t s) = ((1:Arch F),(rep s j).val)*((1:Arch F),t s)
      by simp, map_mul,triv,one_mul]
  · rfl
  · rfl

variable [∀ s, Fintype (Sheets K (t s))]

theorem shift_sum (f : sections K)
    (full : ∀ s, Function.Bijective (fun j => (QuotientGroup.mk (rep s j) : Sheets K (t s))))
    (eig : ∀ s, sectionHecke K (t s) f = eigen s • f) :
    ∀ i b, ∑ j, adelic K f (b * shift K t d rep i j) = reading K eigen i * adelic K f b := by
  rintro (s|k|a) b
  · exact section_sum K f (t s) (rep s) (full s) (eigen s) (eig s) b
  · change (∑ _ : Fin 1, adelic K f (b*((1:Arch F),k.val))) = 1 * adelic K f b
    rw [Fin.sum_univ_one,one_mul]
    exact (adelic_laws K f).2.1 b k.val k.property
  · change (∑ _ : Fin 1, adelic K f (b*(a.val,(1:FinitePart F)))) = weight F a * adelic K f b
    rw [Fin.sum_univ_one]
    exact (adelic_laws K f).2.2 b a

variable [MeasurableSpace (Ambient F)] [MeasurableConstSMul (Global F) (Ambient F)]
    (m : Measure (Ambient F)) [SMulInvariantMeasure (Global F) (Ambient F) m]
    [m.IsOpenPosMeasure] [∀ p, MeasurableSpace (Orbit F p)]
    [∀ p, BorelSpace (Orbit F p)] [∀ p, CompactSpace (Orbit F p)]
    (ν : ∀ p, Measure (Orbit F p)) [∀ p, IsProbabilityMeasure (ν p)]

abbrev system := joint (regular m (Global F)) (fun i => Fin (count K d i))
  (shift K t d rep) (fun i => reading K eigen i / twist K t η i)

def constantTerm (f : Ambient F → ℂ) (p : Parabolic) (g : Global F) :=
  ∫ u, f (g • embed F p u) ∂ν p

theorem compact_integrable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {u : X → ℂ} (h : Continuous u) :
    Integrable u μ := h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

set_option maxHeartbeats 800000 in
theorem occurs [FiniteDimensional ℂ (system K t d rep eigen η m)]
    (op : IsOpen (K : Set (FinitePart F))) (f : analyticSections K)
    (nz : adelic K f.val ≠ 0) (cont : Continuous η)
    (rat : ∀ γ, η (Betti.diagonal (archMap F) (finiteMap F) γ) = 1)
    (cen : ∀ z ∈ Subgroup.center (Global F), ∀ g,
      adelic K f.val (z*g) = η z * adelic K f.val g)
    (triv : ∀ k : K, η (1,k.val) = 1)
    (full : ∀ s, Function.Bijective (fun j => (QuotientGroup.mk (rep s j) : Sheets K (t s))))
    (eig : ∀ s, sectionHecke K (t s) f.val = eigen s • f.val)
    (integral : MemLp (normalized (rationalCenter F) (adelic K f.val) η
      (fun _ h => descends K f.val η rat cen h)) 2 m)
    (cusp : ∀ p g, constantTerm ν (normalized (rationalCenter F) (adelic K f.val) η
      (fun _ h => descends K f.val η rat cen h)) p g = 0) :
    ∃ v ∈ system K t d rep eigen η m, v ≠ 0 ∧
      cyclic (regular m (Global F)) v ≤ periodKernel m ν (embed F) (Global F) ∧
      irreducible (regular m (Global F)) (cyclic (regular m (Global F)) v) := by
  let law : ∀ z ∈ rationalCenter F, ∀ x, adelic K f.val (z*x) = η z * adelic K f.val x :=
    fun _ h => descends K f.val η rat cen h
  have cf := adelic_cont K f op
  have cn := normalized_continuous _ _ _ law cf cont
  refine occurrence_from_quotient _ _ _ law ν m (embed F) (fun i => Fin (count K d i))
    (shift K t d rep) (reading K eigen) (twist K t η) integral
    (normalized_live _ _ _ law m cf cont nz) ?_ (shift_scale K t d rep η triv)
    (shift_sum K t d rep eigen f.val full eig)
  intro p g
  exact ⟨compact_integrable (μ := ν p) (cn.comp ((embed_continuous F p).const_smul g)),cusp p g⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
