import Mathlib

/-! Standalone algebraic core of the tile-field D+1 correspondence.
    No project imports, sorry, admit, or extra axioms. External results
    (native coincidence, weights and tagged gap) are not reproved here.
    Kernel compilation is requested; Lean was not available in the build
    environment. The tests in the C++ archive are independent of this file.
-/
namespace NativeCovariantReturn

section Algebra
variable {R : Type*} [Ring R]

/-- A seam changes coordinates from two chart values to difference and right. -/
def change (s : R) (v : R × R) : R × R := (v.1 - s * v.2, v.2)
def unchange (s : R) (v : R × R) : R × R := (v.1 + s * v.2, v.2)

theorem change_unchange (s : R) (v : R × R) :
    change s (unchange s v) = v := by
  rcases v with ⟨a,b⟩
  simp [change, unchange]

theorem unchange_change (s : R) (v : R × R) :
    unchange s (change s v) = v := by
  rcases v with ⟨a,b⟩
  simp [change, unchange]

def defect (L T s t : R) : R := L * t - s * T

def diagonal (L T : R) (v : R × R) : R × R := (L * v.1, T * v.2)

def triangular (L T s t : R) (v : R × R) : R × R :=
  (L * v.1 + defect L T s t * v.2, T * v.2)

/-- Local covariant difference, including the entire curvature correction. -/
theorem covariant_difference (L T s t a b : R) :
    L * a - s * T * b =
      L * (a - t * b) + defect L T s t * b := by
  unfold defect
  noncomm_ring

/-- Composition of native comparisons, with no commutativity assumption. -/
theorem defect_comp (L₁ L₂ T₁ T₂ s t u : R) :
    defect (L₁ * L₂) (T₁ * T₂) s u =
      L₁ * defect L₂ T₂ t u + defect L₁ T₁ s t * T₂ := by
  unfold defect
  noncomm_ring

/-- Triangular transfer is conjugate to the two separate chart pulls. -/
theorem change_intertwines (L T s t : R) (v : R × R) :
    change s (diagonal L T v) = triangular L T s t (change t v) := by
  apply Prod.ext
  · simp only [change, diagonal, triangular, defect]
    noncomm_ring
  · rfl

/-- Eliminating interior temporal seams preserves the complete transfer. -/
theorem triangular_comp (L₁ L₂ T₁ T₂ s t u : R) (v : R × R) :
    triangular L₁ T₁ s t (triangular L₂ T₂ t u v) =
      triangular (L₁ * L₂) (T₁ * T₂) s u v := by
  apply Prod.ext
  · simp only [triangular, defect]
    noncomm_ring
  · simp only [triangular, mul_assoc]

/-- An exact finite weighted common-cell ledger. Weights can be central
    scalars embedded in R; centrality is not needed for this left-weighted
    identity. No zero-curvature assumption is made. -/
theorem weighted_covariant_difference {ι : Type*} (cells : Finset ι)
    (w L T t a b : ι → R) (s : R) :
    (∑ i ∈ cells, w i * (L i * a i - s * T i * b i)) =
      (∑ i ∈ cells, w i * (L i * (a i - t i * b i))) +
      (∑ i ∈ cells, w i * (defect (L i) (T i) s (t i) * b i)) := by
  calc
    _ = ∑ i ∈ cells, (w i * (L i * (a i - t i * b i)) +
        w i * (defect (L i) (T i) s (t i) * b i)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [covariant_difference, mul_add]
    _ = _ := Finset.sum_add_distrib

/-- The missing term cannot universally be dropped for unrestricted
    endpoint observables: the local square must commute. -/
theorem exact_local_iff_flat (L T s t : R) :
    (∀ a b : R, L * a - s * T * b = L * (a - t * b)) ↔
      L * t = s * T := by
  constructor
  · intro h
    have h₀ := h 0 1
    simp only [mul_zero, mul_one, zero_sub, mul_neg] at h₀
    have h₁ := congrArg (fun z : R => -z) h₀
    simpa using h₁.symm
  · intro h a b
    calc
      L * a - s * T * b =
          L * (a - t * b) + defect L T s t * b :=
        covariant_difference L T s t a b
      _ = L * (a - t * b) := by
        simp [defect, h]

end Algebra

section Measure
variable {K : Type*} [Field K]

/-- The native finite length ledger supplies the hypothesis mass_sum:
    see PacketGeometry/PisotMassGap and TwoSheetCutTransfer in the project.
    This is the finite conditional-to-source reweighting, not a hull
    invariant measure or a Wilson spectral measure. -/
theorem source_weight_conservation {ι : Type*} (cells : Finset ι)
    (m : ι → K) (rootMass total : K)
    (mass_sum : ∑ i ∈ cells, m i = rootMass) :
    (∑ i ∈ cells, m i / total) = rootMass / total := by
  rw [div_eq_mul_inv]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, mass_sum]

/-- Reweighting conditional child mass by source mass cancels the
    conditional normalization. This can be applied to stopped cells. -/
theorem conditional_to_source (m rootMass total : K) (h : rootMass ≠ 0) :
    (rootMass / total) * (m / rootMass) = m / total := by
  by_cases ht : total = 0
  · simp [ht]
  · field_simp

end Measure

#print axioms change_unchange
#print axioms unchange_change
#print axioms covariant_difference
#print axioms defect_comp
#print axioms change_intertwines
#print axioms triangular_comp
#print axioms weighted_covariant_difference
#print axioms exact_local_iff_flat
#print axioms source_weight_conservation
#print axioms conditional_to_source

end NativeCovariantReturn
