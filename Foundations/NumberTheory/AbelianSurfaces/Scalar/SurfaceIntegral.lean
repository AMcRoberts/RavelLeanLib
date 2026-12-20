/- Ravel Project, various models
The integral lattice on the dual and its exact reduction.
Finite quotients are images of the joint group, not independently
labelled tables of local conjugacy classes. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SurfaceMatrix
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PowerSamples
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix TraceComparison
noncomputable section
variable {p : ℕ} [Fact p.Prime] {G M I : Type} [Group G] [AddCommGroup M]
    [Fintype I] [DecidableEq I]
    (b : Module.Basis I ℤ_[p] (Tate.ModuleAt p M)) (ρ : G →* AddMonoid.End M)

def integralPrimal : G →* Matrix I I ℤ_[p] :=
  (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp (Tate.action p ρ)

def integralDual : G →* Matrix I I ℤ_[p] where
  toFun g := (integralPrimal b ρ g⁻¹)ᵀ
  map_one' := by simp
  map_mul' g h := by rw [_root_.mul_inv_rev,map_mul,transpose_mul]

theorem scalar_extension (g : G) :
    (integralDual b ρ g).map (algebraMap ℤ_[p] ℚ_[p]) = matrixAction b ρ g := by
  let e := Tate.dualCoordinates b
  let κ := Algebra.linearMap ℤ_[p] ℚ_[p]
  ext i j
  have hj : e.symm (Pi.single j 1) = κ.comp (b.coord j) := by
    apply b.ext
    intro k
    change b.constr ℚ_[p] (Pi.single j 1 : I → ℚ_[p]) (b k) = κ (b.coord j (b k))
    rw [Module.Basis.constr_basis]
    by_cases h : k = j
    · subst k; simp [κ]
    · simp [h,Ne.symm h,κ]
  change algebraMap ℤ_[p] ℚ_[p] ((integralPrimal b ρ g⁻¹) j i) =
    (e (Tate.dualAction p ρ g (e.symm (Pi.single j 1)))) i
  rw [hj]
  change algebraMap ℤ_[p] ℚ_[p] (LinearMap.toMatrix b b (Tate.action p ρ g⁻¹) j i) = _
  rw [LinearMap.toMatrix_apply]
  rfl

abbrev ZMat (d : ℕ) (p : ℕ) [Fact p.Prime] := Matrix (Fin d) (Fin d) ℤ_[p]
abbrev ModMat (d p n : ℕ) := Matrix (Fin d) (Fin d) (ZMod (p^n))

variable {d : ℕ} (A B : G →* ZMat d p)

def reduced (n : ℕ) : G →* ModMat d p n :=
  (PadicInt.toZModPow n).mapMatrix.toMonoidHom.comp A

def paired (n : ℕ) : G →* (ModMat d p n)ˣ × (ModMat d p n)ˣ :=
  (reduced A n).toHomUnits.prod (reduced B n).toHomUnits

abbrev Image (n : ℕ) := ↥(paired A B n).range

def readLeft (n : ℕ) : Image A B n →* ModMat d p n :=
  (Units.coeHom _).comp ((MonoidHom.fst _ _).comp (paired A B n).range.subtype)

def readRight (n : ℕ) : Image A B n →* ModMat d p n :=
  (Units.coeHom _).comp ((MonoidHom.snd _ _).comp (paired A B n).range.subtype)

/-- The pair can use different primes and conjugating elements at
different precisions. A power is allowed, with no division by p. -/
theorem trace_match [NeZero d]
    (matchAt : ∀ n (x : Image A B n), ∃ (g : G) (k : ℕ) (u : Image A B n),
      x = u * ((paired A B n).rangeRestrict g)^k * u⁻¹ ∧
      (reduced A n g).charpoly = (reduced B n g).charpoly)
    (g : G) : (A g).trace = (B g).trace := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  rw [AddMonoidHom.map_trace,AddMonoidHom.map_trace]
  let f := (paired A B n).rangeRestrict
  change (readLeft A B n (f g)).trace = (readRight A B n (f g)).trace
  obtain ⟨s,k,u,hit,eq⟩ := matchAt n (f g)
  rw [hit]
  cases subsingleton_or_nontrivial (ZMod (p^n)) with
  | inl h => exact Subsingleton.elim _ _
  | inr h =>
    exact sample_compare (NeZero.pos d) (readLeft A B n) (readRight A B n) f (s,k,u) eq
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
