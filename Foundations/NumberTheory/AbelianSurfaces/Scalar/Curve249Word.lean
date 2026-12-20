/- Ravel Project, various models
A four-inertia word for the curve y² + (x³+1)y = x² + x at the
coefficient prime eleven. The directions are integral lifts of the
residual orbit vectors through their transvection words; the word
is the product of four conjugated inertia transvections. Everything
here is an exact integral matrix identity in the symplectic basis
(e₁, e₂, f₁, f₂) with the monodromy line spanned by e₁. -/
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Curve249Word
open Matrix

abbrev M4 := Matrix (Fin 4) (Fin 4) ℤ
abbrev V4 := Fin 4 → ℤ

/-- The standard alternating form `ψ(x,y) = xᵀ J y`. -/
def J : M4 := !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0]

/-- The rank-one direction `N_v x = ψ(v,x) v`. -/
def N (v : V4) : M4 := Matrix.of fun i j => v i * ∑ k, v k * J k j

/-- The symplectic transvection `x ↦ x + c ψ(w,x) w`. -/
def T (w : V4) (c : ℤ) : M4 := 1 + c • N w

def e₁ : V4 := ![1, 0, 0, 0]

/-- Integral lifts of the residual conjugators, as transvection words. -/
def g₂ : M4 := T ![-1, 0, 1, 0] 10
def g₃ : M4 := T ![1, 0, -1, 0] 1 * T ![-1, 0, 1, 1] 10
def g₄ : M4 := T ![0, 1, -1, -1] 1 * T ![-1, 0, 1, 1] 10

def v₂ : V4 := ![11, 0, -10, 0]
def v₃ : V4 := ![12, 0, -11, -10]
def v₄ : V4 := ![11, 1, -11, -11]

theorem g₂_symplectic : g₂ᵀ * J * g₂ = J := by decide
theorem g₃_symplectic : g₃ᵀ * J * g₃ = J := by decide
theorem g₄_symplectic : g₄ᵀ * J * g₄ = J := by decide

theorem g₂_e₁ : g₂ *ᵥ e₁ = v₂ := by decide
theorem g₃_e₁ : g₃ *ᵥ e₁ = v₃ := by decide
theorem g₄_e₁ : g₄ *ᵥ e₁ = v₄ := by decide

/-- Conjugating the inertia direction: `g N_u = N_{gu} g` for the three lifts,
so `1 + c N_{g u} = g (1 + c N_u) g⁻¹`. -/
theorem g₂_conj : g₂ * N e₁ = N v₂ * g₂ := by decide
theorem g₃_conj : g₃ * N e₁ = N v₃ * g₃ := by decide
theorem g₄_conj : g₄ * N e₁ = N v₄ * g₄ := by decide

/-- The four-inertia word with inertia parameters `t₁, …, t₄` on the directions
`e₁, v₂, v₃, v₄`: the factor `T v t = g (1 + t N_{e₁}) g⁻¹` is a conjugated inertia element. -/
def wordT (t₁ t₂ t₃ t₄ : ℤ) : M4 := T e₁ t₁ * T v₂ t₂ * T v₃ t₃ * T v₄ t₄

/-- The four-inertia word with weights `r = (1,1,1,2)` and inertia parameter `ε`. -/
def word (ε : ℤ) : M4 := wordT ε ε ε (2 * ε)

/-- The trace form of the discriminant for a multiplier-one word:
`a² - 4b + 8` with `2b = a² - tr W²`. -/
def disc (W : M4) : ℤ := 2 * (W * W).trace - W.trace ^ 2 + 8

theorem word_four : word 4 = !![82353, 83176, 82576, 7256; 88, 89, 88, 8;
    28420, 28704, 28497, 2504; 2112, 2152, 2072, 233] := by decide

theorem word_four_symplectic : (word 4)ᵀ * J * word 4 = J := by decide

theorem word_four_trace : (word 4).trace = 111172 := by decide

theorem word_four_disc : disc (word 4) = 12337844224 := by decide

/-- The unit discriminant at `ε = 4` is a nonsquare modulo eleven. -/
theorem word_four_nonsquare :
    (disc (word 4) : ZMod 11) = 2 ∧ ∀ x : ZMod 11, x ^ 2 ≠ 2 := by
  rw [word_four_disc]; decide

/-- The residual characteristic data at `ε = 4`: `a ≡ 6`, `2b = a² - tr W² ≡ 10`. -/
theorem word_four_residual :
    ((word 4).trace : ZMod 11) = 6 ∧ (((word 4) * (word 4)).trace : ZMod 11) = 4 := by
  decide

/-- At `ε = 3` the residual word has prime order 61 and residual
characteristic data `a ≡ 1`, `tr W² ≡ 7` (so `b ≡ 8`): its eigenvalues are
primitive 61st roots of unity, and 61 does not divide 240. -/
theorem word_three_symplectic : (word 3)ᵀ * J * word 3 = J := by decide

theorem word_three_residual :
    ((word 3).trace : ZMod 11) = 1 ∧ (((word 3) * (word 3)).trace : ZMod 11) = 7 := by
  decide

theorem word_three_order :
    ((word 3).map (Int.cast : ℤ → ZMod 11)) ^ 61 = 1 ∧
      (word 3).map (Int.cast : ℤ → ZMod 11) ≠ 1 := by
  decide +kernel

theorem word_eleven_symplectic : (word 11)ᵀ * J * word 11 = J := by decide

theorem word_eleven_trace : (word 11).trace = 412130 := by decide

/-- At `ε = 11` the discriminant is `11⁴ · u` with `u ≡ 8`, a nonsquare unit. -/
theorem word_eleven_disc : disc (word 11) = 11 ^ 4 * 11520836 := by decide

theorem word_eleven_nonsquare :
    ((11520836 : ℤ) : ZMod 11) = 8 ∧ ∀ x : ZMod 11, x ^ 2 ≠ 8 := by decide

/-- The word at `ε = 11` is congruent to the identity modulo eleven. -/
theorem word_eleven_trivial_mod :
    (word 11).map (Int.cast : ℤ → ZMod 11) = 1 := by decide


/-- The word with inertia parameters `(1, 1, 5, 4)`. -/
theorem wordT_1154 : wordT 1 1 5 4 = !![-473, -484, -472, -44; 44, 45, 44, 4;
    4421, 4526, 4407, 416; 1166, 1216, 1116, 157] := by decide

theorem wordT_1154_symplectic : (wordT 1 1 5 4)ᵀ * J * wordT 1 1 5 4 = J := by decide

/-- Its reduction modulo eleven. -/
theorem wordT_1154_mod : (wordT 1 1 5 4).map (Int.cast : ℤ → ZMod 11) =
    !![0, 0, 1, 0; 0, 1, 0, 4; 10, 5, 7, 9; 0, 6, 5, 3] := by decide

/-- Residual data `a ≡ 0`, `tr W² ≡ 8` (so `2b = a² - tr W² ≡ 3`, `b ≡ 7`). -/
theorem wordT_1154_residual :
    ((wordT 1 1 5 4).trace : ZMod 11) = 0 ∧ (((wordT 1 1 5 4) * (wordT 1 1 5 4)).trace : ZMod 11) = 8 := by
  decide

/-- Its discriminant is a unit `≡ 2`, a nonsquare modulo eleven. -/
theorem wordT_1154_disc :
    disc (wordT 1 1 5 4) = 16273424 ∧ ((16273424 : ℤ) : ZMod 11) = 2 ∧ ∀ x : ZMod 11, x ^ 2 ≠ 2 := by
  decide

end Foundations.NumberTheory.AbelianSurfaces.Scalar.Curve249Word
