/- Ravel Project, various models
Rank calculation on the full coefficient image of dac:main,
including the nilpotent directions. References in docs/AbelianSurfaces.md. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.RankLift

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar
open Matrix Polynomial
noncomputable section
variable {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- A detector may use a different local ring at every coefficient
and order. Ordinary points alone need not separate a nonreduced ring. -/
theorem determined_rank {D : Type} {A F : D → Type}
    [∀ d, CommRing (A d)] [∀ d, Field (F d)]
    (read : ∀ d, R →+* A d)
    (separates : ∀ x : R, (∀ d, read d x = 0) → x = 0)
    (res : ∀ d, A d →+* F d)
    (units : ∀ d x, res d x ≠ 0 → IsUnit x)
    (M : Matrix ι ι R) (r : ι → R)
    (simple : ∀ d, Function.Injective (res d ∘ (read d ∘ r)))
    (identity : ∀ d, aeval (M.map (read d))
      (∏ i, (X - C (read d (r i)))) = 0)
    (V : ∀ d, Matrix ι ι (A d))
    (basis : ∀ d, ((V d).map (res d)).det ≠ 0)
    (eig : ∀ d j, (M.map (read d)).map (res d) *ᵥ (fun i => res d (V d i j)) =
      res d (read d (r j)) • fun i => res d (V d i j)) :
    M.charpoly = ∏ i, (X - C (r i)) := by
  apply Polynomial.ext
  intro n
  apply sub_eq_zero.mp
  apply separates
  intro d
  rw [map_sub,← coeff_map,← coeff_map,← Matrix.charpoly_map]
  have e := rank_lift (res d) (units d) (M.map (read d)) (read d ∘ r)
    (simple d) (identity d) (V d) (basis d) (eig d)
  rw [e]
  simp [Polynomial.map_prod]

/-- For a Noetherian local base the entire sequence of infinitesimal
readings is faithful. This also works for nonreduced bases. -/
theorem jet_separates [IsNoetherianRing R] [IsLocalRing R] (I : Ideal R)
    (proper : I ≠ ⊤) (x : R)
    (van : ∀ n : ℕ, Ideal.Quotient.mk (I^n) x = 0) : x = 0 := by
  have mem : x ∈ ⨅ n : ℕ, I^n := Ideal.mem_iInf.mpr fun n =>
    Ideal.Quotient.eq_zero_iff_mem.mp (van n)
  rw [I.iInf_pow_eq_bot_of_isLocalRing proper] at mem
  exact mem

/-- Faithfulness passes through a faithful action coefficient by
coefficient, without assuming the finite algebra is flat. -/
theorem by_action {B V : Type} [CommRing B] [AddCommGroup V] [Module B V]
    [FaithfulSMul B V] {D : Type} {W : D → Type} [∀ d, Zero (W d)]
    (read : ∀ d, V → W d)
    (separates : ∀ v, (∀ d, read d v = 0) → v = 0)
    (b : B) (van : ∀ v : V, ∀ d, read d (b • v) = 0) : b = 0 := by
  apply eq_of_smul_eq_smul (α := V)
  intro v
  rw [zero_smul]
  exact separates _ (van v)

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar
