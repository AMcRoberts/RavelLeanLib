import Mathlib

/-!
# The real Perron-line / internal-space splitting

This file proves the linear-algebra core needed for geometric realization: a
real, `f`-invariant splitting
`V = (Perron eigenline) ⊕ (internal space)`.  The result is intentionally
scoped to that splitting; it does not construct a lattice, window, or
number-field place data.

**The construction, directly over `ℝ`** (no detour through the complex
Jordan decomposition, and no reconciliation of real/complex-conjugate
eigenvalue pairs is needed for *this* piece): for a linear endomorphism `f`
of a finite-dimensional real vector space with a *simple* real eigenvalue
`β` (algebraic multiplicity `1`, i.e. `f.charpoly.rootMultiplicity β = 1`),
`N := f - β•1` has `ker N` exactly `1`-dimensional (the geometric
multiplicity is squeezed between `1` -- `β` is an eigenvalue -- and the
algebraic multiplicity `1`, via `LinearMap.finrank_eigenspace_le`), and
`ker N = f.maxGenEigenspace β` (equal finite dimension, one contains the
other), which forces `ker(N²) = ker N` (both sit inside `maxGenEigenspace
β`, which is the union of all `ker(N^k)`, already exhausted at `k=1`). This
is exactly what makes `ker N` and `range N` disjoint (a common nonzero
element would come from a vector in `ker(N²) \ ker N`, empty), and rank-
nullity finishes the complementary splitting. `range N` is `f`-invariant
(`f` and `N` are both polynomials in `f`, hence commute) -- exactly the
"contracting/internal space" the geometric realization needs.

Zero `sorry`, standard axioms only.
-/

namespace Foundations
namespace RealEigenSplitting

open Module

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- **The real Perron-line / internal-space splitting.** For a simple real
eigenvalue `β` of `f` (algebraic multiplicity `1`), `V` splits as the
direct sum of the eigenline `f.eigenspace β` and the `f`-invariant
complement `range(f - β•1)`. -/
theorem isCompl_eigenspace_range_of_rootMultiplicity_eq_one
    (f : Module.End ℝ V) (β : ℝ) (w : V) (hw : w ≠ 0) (hweigen : f w = β • w)
    (hrm : f.charpoly.rootMultiplicity β = 1) :
    IsCompl (f.eigenspace β) (LinearMap.range (f - β • (1 : Module.End ℝ V))) := by
  have hwmem : w ∈ f.eigenspace β := by
    rw [Module.End.mem_eigenspace_iff]; exact hweigen
  have hle : finrank ℝ (f.eigenspace β) ≤ 1 := by
    rw [← hrm]; exact LinearMap.finrank_eigenspace_le f β
  have hge : 1 ≤ finrank ℝ (f.eigenspace β) := by
    have : Nontrivial ↥(f.eigenspace β) :=
      ⟨⟨0, Submodule.zero_mem _⟩, ⟨w, hwmem⟩, fun h => hw (congrArg Subtype.val h).symm⟩
    exact Module.finrank_pos
  have hdim1 : finrank ℝ (f.eigenspace β) = 1 := le_antisymm hle hge
  have hmaxdim : finrank ℝ (f.maxGenEigenspace β) = 1 := by
    rw [LinearMap.finrank_maxGenEigenspace_eq]; exact hrm
  have hle2 : f.eigenspace β ≤ f.maxGenEigenspace β := (f.genEigenspace β).monotone le_top
  have heq : f.eigenspace β = f.maxGenEigenspace β :=
    Submodule.eq_of_le_of_finrank_eq hle2 (hdim1.trans hmaxdim.symm)
  have hker2 : LinearMap.ker ((f - β • (1 : Module.End ℝ V)) ^ 2) = f.eigenspace β := by
    apply le_antisymm
    · intro x hx
      have hx' : x ∈ f.genEigenspace β (2:ℕ) := Module.End.mem_genEigenspace_nat.mpr hx
      have hx'' : x ∈ f.maxGenEigenspace β := (f.genEigenspace β).monotone le_top hx'
      rwa [← heq] at hx''
    · intro x hx
      have hx0 : f x = β • x := Module.End.mem_eigenspace_iff.mp hx
      have hx' : (f - β • (1 : Module.End ℝ V)) x = 0 := by simp [hx0]
      show ((f - β • (1 : Module.End ℝ V)) ^ 2) x = 0
      rw [sq, Module.End.mul_apply, hx', map_zero]
  set N := f - β • (1 : Module.End ℝ V) with hN
  have hkerN : LinearMap.ker N = f.eigenspace β := by
    ext v
    simp only [LinearMap.mem_ker, hN, Module.End.mem_eigenspace_iff]
    constructor
    · intro h
      have : f v = β • v := by have := sub_eq_zero.mp h; simpa using this
      exact this
    · intro h; simp [h]
  have hdisj : Disjoint (f.eigenspace β) (LinearMap.range N) := by
    rw [Submodule.disjoint_def]
    intro v hv hvr
    obtain ⟨u, hu⟩ := hvr
    have hv0 : N v = 0 := by rw [← hkerN] at hv; exact hv
    have hNNu : N (N u) = 0 := by rw [hu]; exact hv0
    have hu2 : u ∈ LinearMap.ker (N ^ 2) := by
      show (N ^ 2) u = 0
      rw [sq, Module.End.mul_apply]; exact hNNu
    rw [hker2, ← hkerN] at hu2
    rw [← hu, hu2]
  have hrank : finrank ℝ (f.eigenspace β) + finrank ℝ (LinearMap.range N) = finrank ℝ V := by
    rw [hdim1]
    have hrn := LinearMap.finrank_range_add_finrank_ker N
    rw [hkerN, hdim1] at hrn
    omega
  have hsup : f.eigenspace β ⊔ LinearMap.range N = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hsupinf := Submodule.finrank_sup_add_finrank_inf_eq (f.eigenspace β) (LinearMap.range N)
    rw [hdisj.eq_bot] at hsupinf
    simp only [finrank_bot] at hsupinf
    omega
  exact ⟨hdisj, codisjoint_iff.mpr hsup⟩

omit [FiniteDimensional ℝ V] in
/-- The complementary "internal space" `range(f - β•1)` is `f`-invariant --
`f` and `f - β•1` commute (both are polynomials in `f`), so `f` maps the
range of one into the range of the other. Exactly the invariance the
geometric realization's contracting-space projection needs. -/
theorem range_sub_smul_mapsTo_self
    (f : Module.End ℝ V) (β : ℝ) :
    ∀ v ∈ LinearMap.range (f - β • (1 : Module.End ℝ V)),
      f v ∈ LinearMap.range (f - β • (1 : Module.End ℝ V)) := by
  rintro v ⟨u, rfl⟩
  refine ⟨f u, ?_⟩
  show (f - β • (1 : Module.End ℝ V)) (f u) = f ((f - β • (1 : Module.End ℝ V)) u)
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul]

end RealEigenSplitting
end Foundations
