import Mathlib
set_option autoImplicit false
open Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace RamanujanBound.Statement

open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped AdeleRing
variable {n : ℕ} {E : Type} [Field E] [NumberField E]

def unipotent {R : Type} [CommRing R] (k : ℕ) (x : Fin n → Fin n → R) : GL (Fin n) R :=
  let N : Matrix (Fin n) (Fin n) R := of fun i j => if i < k ∧ k ≤ j then x i j else 0
  have : N * N = 0 := by
    ext i j
    refine mul_apply.trans (Finset.sum_eq_zero fun l _ => ?_)
    rcases lt_or_ge l.1 k with h | h <;> simp [N, h, not_le.2, not_lt.2]
  ⟨1 + N, 1 - N, by simp [add_mul, mul_sub, this], by simp [mul_add, sub_mul, this]⟩

variable (E) in
abbrev AdeleClass := 𝔸[E] ⧸ AdeleRing.principalSubgroup (𝓞 E) E

def IsCuspidal (φ : GL (Fin n) 𝔸[E] → ℂ) : Prop :=
  ∀ [MeasurableSpace (AdeleClass E)] [BorelSpace (AdeleClass E)] (μ : Measure (Fin n → Fin n → AdeleClass E)) [μ.IsAddHaarMeasure],
    ∀ k, 0 < k → k < n → ∀ g, ∫ x, φ (unipotent k (fun i j => (x i j).out) * g) ∂μ = 0

structure IsCuspForm (φ : GL (Fin n) 𝔸[E] → ℂ) : Prop where
  ne_zero : φ ≠ 0
  continuous : Continuous φ
  bounded : ∃ C, ∀ g, ‖φ g‖ ≤ C
  left (γ : GL (Fin n) E) (g) : φ (GeneralLinearGroup.map (algebraMap E 𝔸[E]) γ * g) = φ g
  cuspidal : IsCuspidal φ

variable (v : HeightOneSpectrum (𝓞 E))

open Classical in
def adeleAt : v.adicCompletion E →ₙ+* 𝔸[E] where
  toFun x := (0, RestrictedProduct.single (fun w : HeightOneSpectrum (𝓞 E) => w.adicCompletionIntegers E) v x)
  map_zero' := Prod.ext rfl (Subtype.ext (Pi.single_zero v))
  map_add' x y := Prod.ext (add_zero _).symm (Subtype.ext (Pi.single_add v x y))
  map_mul' x y := Prod.ext (mul_zero _).symm (Subtype.ext (Pi.single_mul v x y))

def matrixAt : GL (Fin n) (v.adicCompletion E) →* GL (Fin n) 𝔸[E] := Units.map
  { toFun h := 1 + (h - 1).map (adeleAt v)
    map_one' := by simp
    map_mul' g h := by
      have e : g * h - 1 = (g - 1) + (h - 1) + (g - 1) * (h - 1) := by noncomm_ring
      simp only [e, Matrix.map_add _ (map_add _), Matrix.map_mul]
      noncomm_ring }

variable (n) in
def maximalCompact : Subgroup (GL (Fin n) (v.adicCompletion E)) :=
  (GeneralLinearGroup.map (algebraMap (v.adicCompletionIntegers E) (v.adicCompletion E))).range

def IsUnramified (φ : GL (Fin n) 𝔸[E] → ℂ) : Prop := ∀ k ∈ maximalCompact n v, ∀ g, φ (g * matrixAt v k) = φ g

def heckeMatrix {R : Type} [CommRing R] (ϖ : Rˣ) (j : ℕ) : GL (Fin n) R :=
  Units.map (diagonalRingHom (Fin n) R).toMonoidHom (MulEquiv.piUnits.symm fun i : Fin n => if i < j then ϖ else 1)

structure HasSatake (φ : GL (Fin n) 𝔸[E] → ℂ) (α : Fin n → ℂ) : Prop where
  unramified : IsUnramified v φ
  hecke (ϖ : (v.adicCompletion E)ˣ) : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ) → ∀ j, 1 ≤ j → j ≤ n → ∀ g,
    ∑ᶠ x ∈ MulAction.orbit (maximalCompact n v) (QuotientGroup.mk (heckeMatrix ϖ j) : _ ⧸ maximalCompact n v), φ (g * matrixAt v x.out) =
      (√(v.asIdeal.absNorm : ℝ) : ℝ) ^ (j * (n - j)) * (∑ s ∈ Finset.univ.powersetCard j, ∏ i ∈ s, α i) * φ g

end RamanujanBound.Statement

end

noncomputable section
namespace FormsOfAllRanks.Statement
open NumberField IsDedekindDomain MeasureTheory RamanujanBound.Statement
open scoped AdeleRing SchwartzMap

structure Eigenform (n : ℕ) (E : Type) [Field E] [NumberField E] where
  φ : GL (Fin n) 𝔸[E] → ℂ
  S : Finset (HeightOneSpectrum (𝓞 E))
  α : HeightOneSpectrum (𝓞 E) → Fin n → ℂ
  cusp : IsCuspForm φ
  satake : ∀ p ∉ S, HasSatake p φ (α p)

end FormsOfAllRanks.Statement
end
