/- Ravel Project, various models
Comparison with a common multiplier and based local words in dmt:identify.
See docs/ScalarReturn.md. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison
open Matrix
noncomputable section
variable {K n I : Type} [Field K] [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype I] [DecidableEq I]

omit [Nonempty n] in
/-- A common commutant is scalar since the actual probe words span. -/
theorem centralizer (A : I → Matrix n n K)
    (size : Fintype.card I = Fintype.card n * Fintype.card n)
    (good : (gram A).det ≠ 0)
    (Z : Matrix n n K) (comm : ∀ i, A i * Z = Z * A i) :
    ∃ c : K, Z = scalar n c := by
  have h : Z ∈ Set.center (Matrix n n K) := by
    rw [Semigroup.mem_center_iff]
    intro X
    obtain ⟨x,rfl⟩ := (full A size good).2 X
    change (∑ i, x i • A i) * Z = Z * (∑ i, x i • A i)
    simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,comm]
  rw [Matrix.center_eq_scalar_image] at h
  obtain ⟨c,_,hc⟩ := h
  exact ⟨c,hc.symm⟩

theorem form_unique (A : I → Matrix n n K)
    (size : Fintype.card I = Fintype.card n * Fintype.card n)
    (good : (gram A).det ≠ 0) (invert : ∀ i, IsUnit (A i))
    (S T : Matrix n n K) (s : IsUnit S) (t : IsUnit T) (μ : I → K)
    (left : ∀ i, (A i)ᵀ * S * A i = μ i • S)
    (right : ∀ i, (A i)ᵀ * T * A i = μ i • T) :
    ∃ c : K, c ≠ 0 ∧ T = c • S := by
  obtain ⟨U,rfl⟩ := s
  let Z := (↑U⁻¹ : Matrix n n K)*T
  have eq : U.val * Z = T := by simp [Z,← Matrix.mul_assoc]
  have comm (i : I) : A i * Z = Z * A i := by
    apply (((isUnit_transpose _).mpr (invert i)).mul U.isUnit).mul_left_cancel
    calc
      _ = ((A i)ᵀ * U.val * A i) * Z := by simp only [Matrix.mul_assoc]
      _ = μ i • T := by rw [left,smul_mul_assoc,eq]
      _ = (A i)ᵀ * (U.val * Z) * A i := by rw [eq,right]
      _ = _ := by simp only [Matrix.mul_assoc]
  obtain ⟨c,hc⟩ := centralizer A size good Z comm
  have out : T = c • U.val := by
    rw [← eq,hc,Matrix.scalar_apply]
    ext i j; simp [Matrix.mul_diagonal,mul_comm]
  exact ⟨c,fun h => t.ne_zero (by rw [out,h,zero_smul]),out⟩

/-- One frame transports the marked alternating forms and every tested
local matrix. It need not preserve a chosen basis or choice of line. -/
theorem paired_frame (A B : I → Matrix n n K)
    (size : Fintype.card I = Fintype.card n * Fintype.card n)
    (good : (gram A).det ≠ 0) (pairs : gram A = gram B)
    (triples : ∀ i j, probes A (A i*A j) = probes B (B i*B j))
    (invert : ∀ i, IsUnit (A i)) (S T : Matrix n n K)
    (s : IsUnit S) (t : IsUnit T) (μ : I → K)
    (left : ∀ i, (A i)ᵀ * S * A i = μ i • S)
    (right : ∀ i, (B i)ᵀ * T * B i = μ i • T) :
    ∃ (P : (Matrix n n K)ˣ) (c : K), c ≠ 0 ∧ P.valᵀ * T * P.val = c • S ∧
      (∀ i, B i * P.val = P.val * A i) ∧
      ∀ X Y, probes A X = probes B Y → Y * P.val = P.val * X := by
  obtain ⟨P,base,localEq⟩ := one_frame A B size good pairs triples
  have tr (i : I) : (A i)ᵀ * P.valᵀ = P.valᵀ * (B i)ᵀ := by
    rw [← transpose_mul,← transpose_mul,base]
  have change (i : I) :
      (A i)ᵀ * (P.valᵀ*T*P.val) * A i = μ i • (P.valᵀ*T*P.val) := by
    calc
      _ = (A i)ᵀ * P.valᵀ * T * (P.val*A i) := by simp only [Matrix.mul_assoc]
      _ = P.valᵀ * ((B i)ᵀ * T * B i) * P.val := by
        rw [tr,← base i]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [right,mul_smul_comm,smul_mul_assoc]
  obtain ⟨c,nz,e⟩ := form_unique A size good invert S _ s
    ((((isUnit_transpose _).mpr P.isUnit).mul t).mul P.isUnit) μ left change
  exact ⟨P,c,nz,e,base,localEq⟩

section Topology
variable {G : Type} [Group G] [TopologicalSpace G]
    [TopologicalSpace K] [T2Space K] [IsTopologicalRing K]

omit [Nonempty n] in
/-- The tested local elements need only generate a dense subgroup.
The same P may be used for each of the places. -/
theorem local_group (ρ σ : G →* Matrix n n K)
    (hr : Continuous ρ) (hs : Continuous σ)
    (P : Matrix n n K) (generators : Set G)
    (dense : Dense (Subgroup.closure generators : Set G))
    (tests : ∀ g ∈ generators, σ g * P = P * ρ g) :
    ∀ g, σ g * P = P * ρ g := by
  let H : Subgroup G :=
    { carrier := {g | σ g * P = P * ρ g}
      one_mem' := by simp
      mul_mem' := by
        intro x y hx hy
        change σ x * P = P * ρ x at hx
        change σ y * P = P * ρ y at hy
        change σ (x*y) * P = P * ρ (x*y)
        rw [map_mul,map_mul,Matrix.mul_assoc,hy,← Matrix.mul_assoc,hx,Matrix.mul_assoc]
      inv_mem' := by
        intro x hx
        change σ x * P = P * ρ x at hx
        change σ x⁻¹ * P = P * ρ x⁻¹
        calc
          _ = σ x⁻¹ * (P * ρ x) * ρ x⁻¹ := by
            rw [Matrix.mul_assoc,Matrix.mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
          _ = _ := by rw [← hx,← Matrix.mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul] }
  have sub : Subgroup.closure generators ≤ H := (Subgroup.closure_le _).mpr tests
  have closed : IsClosed (H : Set G) :=
    isClosed_eq (hs.mul continuous_const) (continuous_const.mul hr)
  intro g
  exact (closure_minimal (show (Subgroup.closure generators : Set G) ⊆ H from sub) closed)
    (dense g)
end Topology
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison
