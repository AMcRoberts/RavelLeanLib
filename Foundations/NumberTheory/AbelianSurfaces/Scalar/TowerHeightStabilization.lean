/- Ravel Project, various models
Stabilization of the canonical step-kernel cotangent exponent, linearity and
boundedness of the cumulative Faltings–Raynaud tower height, and the direct
Northcott-to-`r = 0` reduction via `ArithmeticReturn.principal_collision`.

Key results:
1. `kerCotExp_eventually_const`: the `p`-adic cotangent exponent
   `kerCotExp M k := Nat.log p (Nat.card (kernelCotangent M k))` is eventually
   constant (`∃ M k₀ d_∞, ∀ k ≥ k₀, kerCotExp M k = d_∞`).
2. `kernel_towerHeight_stabilizes`: combining `TowerVolume.tower_volume`
   (`#K_{n+1}/#K_n = p^{16-r}`) with `kerCotExp_eventually_const`, the cumulative
   height `towerHeight L p (fun _ => 16 - r) (kerCotExp M)` is strictly linear
   beyond `k₀` with slope `stepHeightDefect L p (16 - r) d_∞`, and becomes
   identically constant and uniformly bounded at the exact Cartier-duality
   balance `2 * d_∞ = (16 - r) * [L : ℚ]`.
3. `principal_collision_of_bounded_integral_invariant`: over any number field `F`,
   a bounded-height integral invariant `J → 𝒪_F` separating non-isomorphic models
   `principalModel A d n` forces a collision `m < n`, `principalModel A d n ≅
   principalModel A d m` (via `northcott_tuple`), hence `uniformFrames A d.basis`
   and `allComparisons A d.basis`.
4. `carrier_rank_zero_of_bounded_integral_invariant`: under the same bounded-height
   integral invariant, the carrier rank `r` from `carrier_rank` vanishes (`r = 0`). -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.StepCotangentStabilization
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticReturn
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField
open scoped BigOperators CategoryTheory.MonObj
noncomputable section

section CotangentHeightStabilization
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)

/-- **Uniqueness of the loss rank**: two exact loss growth laws have the same exponent. -/
theorem carrier_rank_unique {r₁ r₂ M₁ M₂ : ℕ}
    (h₁ : ∀ m ≥ M₁, ∀ k, lossCount A d m k = p ^ (r₁ * k))
    (h₂ : ∀ m ≥ M₂, ∀ k, lossCount A d m k = p ^ (r₂ * k)) : r₁ = r₂ := by
  have e := (h₁ (max M₁ M₂) (le_max_left _ _) 1).symm.trans (h₂ (max M₁ M₂) (le_max_right _ _) 1)
  rw [mul_one, mul_one] at e
  exact Nat.pow_right_injective (Fact.out : p.Prime).two_le e

/-- The canonical carrier rank `r` of the tower (the exponent of `carrier_rank`). -/
def carrierRank : ℕ := Module.finrank ℤ_[p] (StableTate A d)

theorem carrierRank_spec :
    (carrierRank A d = 0 ↔ uniformFrames A d.basis) ∧ (carrierRank A d = 0 ∨ 3 ≤ carrierRank A d) ∧
      carrierRank A d ≤ 15 ∧
      ∃ M, ∀ m ≥ M, ∀ k, lossCount A d m k = p ^ (carrierRank A d * k) := by
  obtain ⟨M, r, hiff, halt, hle, hloss, -, ⟨basis⟩, -⟩ := carrier_rank A d
  have hr : carrierRank A d = r := by
    rw [carrierRank, Module.finrank_eq_card_basis basis, Fintype.card_fin]
  rw [hr]
  exact ⟨hiff, halt, hle, M, hloss⟩

/-- Any exact loss growth exponent is `carrierRank A d`. -/
theorem eq_carrierRank_of_loss {r M : ℕ} (h : ∀ m ≥ M, ∀ k, lossCount A d m k = p ^ (r * k)) :
    r = carrierRank A d := by
  obtain ⟨-, -, -, M', h'⟩ := carrierRank_spec A d
  exact carrier_rank_unique A d h h'

/-- The `p`-adic cotangent exponent of the canonical step-kernel ring at depth `M + k`. -/
def kerCotExp (M k : ℕ) : ℕ :=
  Nat.log p (Nat.card (kernelCotangent A d L M k))

/-- **Eventual constancy of `kerCotExp`.**
Beyond the Raynaud–Faltings stabilization depth `k₀`, `kerCotExp M k` is constant. -/
theorem kerCotExp_eventually_const (eq : L.fixingSubgroup = principalFrame A d.basis) :
    ∃ M : ℕ, (∀ n ≥ M, Function.Bijective (deckStepHom A d L n)) ∧ ∃ k₀ : ℕ,
      ∀ k ≥ k₀, kerCotExp A d L M k = kerCotExp A d L M k₀ := by
  obtain ⟨M, hbij, k₀, hstab⟩ := kernelCotangent_stabilizes A d L eq
  refine ⟨M, hbij, k₀, fun k hk => ?_⟩
  unfold kerCotExp
  rw [(hstab k hk).2]

/-- **Faltings–Raynaud Tower Height Stabilization Law.**
Combining `TowerVolume.tower_volume` (`16 - r`) with `kerCotExp_eventually_const`,
the cumulative tower height is strictly linear beyond `k₀` with constant slope
`stepHeightDefect L p (16 - r) d_inf`, and is constant and uniformly bounded on
the entire tower at the exact balance `2 * d_inf = (16 - r) * [L : ℚ]`. -/
theorem kernel_towerHeight_stabilizes [NumberField L]
    (eq : L.fixingSubgroup = principalFrame A d.basis) :
    let r := carrierRank A d
    ∃ M k₀ : ℕ,
      let d_inf := kerCotExp A d L M k₀
      (r = 0 ↔ uniformFrames A d.basis) ∧ r ≤ 15 ∧
      (∀ n ≥ M, Function.Bijective (deckStepHom A d L n)) ∧
      (∀ k ≥ k₀, kerCotExp A d L M k = d_inf) ∧
      (∀ j : ℕ,
        towerHeight L p (fun _ => 16 - r) (kerCotExp A d L M) (k₀ + j) =
          towerHeight L p (fun _ => 16 - r) (kerCotExp A d L M) k₀ +
            (j : ℝ) * stepHeightDefect L p (16 - r) d_inf) ∧
      (2 * d_inf = (16 - r) * Module.finrank ℚ L →
        (∀ k ≥ k₀,
          towerHeight L p (fun _ => 16 - r) (kerCotExp A d L M) k =
            towerHeight L p (fun _ => 16 - r) (kerCotExp A d L M) k₀) ∧
        ∃ B : ℝ, ∀ k : ℕ,
          |towerHeight L p (fun _ => 16 - r) (kerCotExp A d L M) k| ≤ B) := by
  obtain ⟨hiff, -, hle, -⟩ := carrierRank_spec A d
  obtain ⟨M₂, hbij, k₀, hconst⟩ := kerCotExp_eventually_const A d L eq
  let r := carrierRank A d
  let d_inf := kerCotExp A d L M₂ k₀
  refine ⟨M₂, k₀, hiff, hle, hbij, hconst, fun j => ?_, fun hbal => ?_⟩
  · exact towerHeight_eventually_linear p (fun _ => 16 - r) (kerCotExp A d L M₂)
      k₀ (16 - r) d_inf (fun _ _ => rfl) hconst j
  · exact towerHeight_bounded_of_balanced p (fun _ => 16 - r) (kerCotExp A d L M₂)
      k₀ r d_inf (fun _ _ => rfl) hconst hbal

end CotangentHeightStabilization

section NorthcottCollisionBridge
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)

/-- **Finite classification of the principal tower forces `uniformFrames` and `allComparisons`.** -/
theorem uniformFrames_of_finite_principal_classes (sc : scalarEndomorphisms A)
    {I : Type*} [Finite I] (cls : ℕ → I)
    (hsep : ∀ m n : ℕ, cls m = cls n →
      ∃ e : principalModel A d n ≅ principalModel A d m, IsMonHom e.hom) :
    uniformFrames A d.basis ∧ allComparisons A d.basis := by
  obtain ⟨m, n, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite cls
  have hunif : uniformFrames A d.basis := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨e, he⟩ := hsep m n heq
      exact principal_collision A d sc hlt e
    · obtain ⟨e, he⟩ := hsep n m heq.symm
      exact principal_collision A d sc hgt e
  exact ⟨hunif, compare_frames A d.basis hunif⟩

/-- **Northcott-to-`r = 0` Bridge.**
Over any number field `F`, if the principal tower `D_n = principalModel A d n` admits a
finite tuple of integral `𝒪_F`-invariants `inv n : J → 𝒪_F` of uniformly bounded
archimedean height (`‖φ (inv n i)‖ ≤ B`) that separates non-isomorphic models, then
`uniformFrames A d.basis` and `allComparisons A d.basis` hold. -/
theorem principal_collision_of_bounded_integral_invariant (sc : scalarEndomorphisms A)
    (F : IntermediateField ℚ Closure) [NumberField F] {J : Type*} [Finite J] (B : ℝ)
    (inv : ℕ → J → integralClosure ℤ F)
    (hbdd : ∀ n i (φ : F →+* ℂ), ‖φ ((inv n i : integralClosure ℤ F) : F)‖ ≤ B)
    (hsep : ∀ m n : ℕ, inv m = inv n →
      ∃ e : principalModel A d n ≅ principalModel A d m, IsMonHom e.hom) :
    uniformFrames A d.basis ∧ allComparisons A d.basis := by
  have : Finite { f : J → integralClosure ℤ F //
      ∀ i (φ : F →+* ℂ), ‖φ ((f i : integralClosure ℤ F) : F)‖ ≤ B } :=
    northcott_tuple F B
  refine uniformFrames_of_finite_principal_classes A d sc
    (I := { f : J → integralClosure ℤ F //
      ∀ i (φ : F →+* ℂ), ‖φ ((f i : integralClosure ℤ F) : F)‖ ≤ B })
    (cls := fun n => ⟨inv n, hbdd n⟩) (fun m n h => hsep m n (congrArg Subtype.val h))

/-- Under the bounded-height integral invariant hypothesis, every carrier rank `r`
from `carrier_rank` / `tower_volume` vanishes (`r = 0`). -/
theorem carrier_rank_zero_of_bounded_integral_invariant (sc : scalarEndomorphisms A)
    (F : IntermediateField ℚ Closure) [NumberField F] {J : Type*} [Finite J] (B : ℝ)
    (inv : ℕ → J → integralClosure ℤ F)
    (hbdd : ∀ n i (φ : F →+* ℂ), ‖φ ((inv n i : integralClosure ℤ F) : F)‖ ≤ B)
    (hsep : ∀ m n : ℕ, inv m = inv n →
      ∃ e : principalModel A d n ≅ principalModel A d m, IsMonHom e.hom)
    : carrierRank A d = 0 :=
  (carrierRank_spec A d).1.mpr
    (principal_collision_of_bounded_integral_invariant A d sc F B inv hbdd hsep).1

end NorthcottCollisionBridge

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
