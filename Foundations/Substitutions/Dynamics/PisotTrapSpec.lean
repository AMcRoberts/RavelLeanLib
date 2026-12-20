import Foundations.Substitutions.Dynamics.PisotIrreducible

/-!
# Specification: substitutions, real overlaps, traps, and the conjecture

This file fixes the MEANING of the Pisot halting axiom. Nothing here is computational.

* `Subst n`: images of `n` letters. `mat`: incidence matrix, `mat a b = #a in σ(b)`.
* `IrredPisot`: `det ≠ 0` and `charpoly` Pisot (hence irreducible, `irreducible_of_pisot`;
  primitive, `Subst.irredPisot_isPrimitive` in `PisotPrimitive.lean`).
* `LengthVec`: positive left eigenvector, `ℓ_b β = Σ_a ℓ_a M_ab` (natural tile lengths).
* Overlap `(x, y, u)`: tile `x` on `[0, ℓ_x)`, tile `y` on `[u, u + ℓ_y)`, positive overlap.
* `children`: subtile pairs of `σ(x)` and `σ(y)` placed at `β u` that still overlap.
* `coincident`: `x = y ∧ u = 0`.
* `RealOverlap`: realised in a supertile `σᵏ(a)` against a same-type return vector
  (Solomyak's `Ξ`).
* `HasRealTrap σ`: a finite set of overlaps containing a real overlap, closed under
  `children`, with no coincidence.

`PisotConjectureTrap`: no irreducible Pisot substitution has a real trap.

BRIDGE (cited, not formalised here): for Pisot substitution tilings of `ℝ`,
`¬ HasRealTrap σ` is Solomyak's overlap coincidence (every real overlap leads to a
coincidence: the finite descendant set of a non-leading overlap is a real trap and
conversely), which is equivalent to pure discrete spectrum (Solomyak 1997). So
`PisotConjectureTrap` is the Pisot conjecture for irreducible Pisot substitutions.
-/

open Polynomial

namespace PisotSpec

structure Subst (n : ℕ) where
  img : Fin n → List (Fin n)

namespace Subst

variable {n : ℕ} (σ : Subst n)

def mat : Matrix (Fin n) (Fin n) ℤ := fun a b => ((σ.img b).count a : ℤ)

def IrredPisot : Prop := σ.mat.det ≠ 0 ∧ ∃ β : ℝ, IsPisotPoly σ.mat.charpoly β

/-- `σᵏ(a)` as a word. -/
def iter : ℕ → Fin n → List (Fin n)
  | 0, a => [a]
  | k + 1, a => (iter k a).flatMap σ.img

/-- Natural tile lengths for the Pisot root `β`. -/
def LengthVec (β : ℝ) (ℓ : Fin n → ℝ) : Prop :=
  (∀ a, 0 < ℓ a) ∧ ∀ b, ℓ b * β = ∑ a, ℓ a * (σ.mat a b : ℝ)

/-- Left endpoint of the `i`-th tile of the word `w`. -/
def pos (ℓ : Fin n → ℝ) (w : List (Fin n)) (i : ℕ) : ℝ := ((w.take i).map ℓ).sum

abbrev Overlap (n : ℕ) := Fin n × Fin n × ℝ

def IsOverlap (ℓ : Fin n → ℝ) (o : Overlap n) : Prop := o.2.2 < ℓ o.1 ∧ -ℓ o.2.1 < o.2.2

def coincident (o : Overlap n) : Prop := o.1 = o.2.1 ∧ o.2.2 = 0

/-- Children of `(x, y, u)`: subtiles `σ(x)_j` at `pos j` and `σ(y)_k` at `β u + pos k`. -/
def IsChild (β : ℝ) (ℓ : Fin n → ℝ) (o c : Overlap n) : Prop :=
  ∃ j k : ℕ, ∃ hj : j < (σ.img o.1).length, ∃ hk : k < (σ.img o.2.1).length,
    c = ((σ.img o.1)[j], (σ.img o.2.1)[k],
      β * o.2.2 + pos ℓ (σ.img o.2.1) k - pos ℓ (σ.img o.1) j) ∧ IsOverlap ℓ c

/-- A real overlap: tiles `x` at index `i`, `y` at index `j` of a supertile `w = σᵏ(a)`,
the second tiling shifted by a same-type return vector `s = pos r₁ - pos r₂`. -/
def RealOverlap (β : ℝ) (ℓ : Fin n → ℝ) (o : Overlap n) : Prop :=
  ∃ (k : ℕ) (a : Fin n) (i j r₁ r₂ : ℕ),
    let w := σ.iter k a
    ∃ (hi : i < w.length) (hj : j < w.length) (h₁ : r₁ < w.length) (h₂ : r₂ < w.length),
      w[r₁] = w[r₂] ∧ o.1 = w[i] ∧ o.2.1 = w[j] ∧
      o.2.2 = pos ℓ w j - (pos ℓ w r₁ - pos ℓ w r₂) - pos ℓ w i ∧ IsOverlap ℓ o

/-- A real trap. -/
def HasRealTrap : Prop :=
  ∃ (β : ℝ) (ℓ : Fin n → ℝ), IsPisotPoly σ.mat.charpoly β ∧ σ.LengthVec β ℓ ∧
    ∃ T : Finset (Overlap n), (∃ o ∈ T, σ.RealOverlap β ℓ o) ∧
      (∀ o ∈ T, IsOverlap ℓ o ∧ ¬ coincident o) ∧
      (∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)

end Subst

/-- The Pisot conjecture in trap form (equivalent to pure discrete spectrum by the cited
bridge). -/
def PisotConjectureTrap : Prop :=
  ∀ (n : ℕ) (σ : Subst n), σ.IrredPisot → ¬ σ.HasRealTrap

end PisotSpec
