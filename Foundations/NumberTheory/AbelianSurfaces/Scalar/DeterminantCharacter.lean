/- Ravel Project, various models
A rationally trivial smooth character detecting each positive Frobenius
power, built from the dual Tate determinant at the coefficient prime. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.DiscreteCharacters
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IdeleSeparation
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PolarizedTranslation
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck
open CategoryTheory AlgebraicGeometry Matrix Betti Surface NumberField
open scoped CategoryTheory.MonObj Classical NumberField.AdeleRing
noncomputable section

def detGL : FiniteGL →* Ideles := Units.map Matrix.detMonoidHom
def detQ : RatGL →* ℚˣ := Units.map Matrix.detMonoidHom

theorem det_cont : Continuous detGL := by
  apply Units.continuous_iff.mpr
  constructor
  · change Continuous (fun x : FiniteGL => x.val.det)
    exact Units.continuous_val.matrix_det
  simp_rw [← map_inv]
  change Continuous (fun x : FiniteGL => (x⁻¹).val.det)
  exact (Units.continuous_val.comp continuous_inv).matrix_det

theorem det_rational (g : RatGL) : detGL (finiteGL g) = Deck.diagonal (detQ g) :=
  Units.ext ((algebraMap ℚ 𝔸ᶠ[ℚ]).map_det g.val).symm

variable {p : ℕ} [Fact p.Prime]
theorem det_at (M : Four ℤ_[p]) : ev (here p) (insert M).det = scalar p M.det := by
  rw [RingHom.map_det,RingHom.map_det]
  exact congrArg Matrix.det (at_prime M)

theorem det_integral (M : Four ℤ_[p]) : IntegralAtAll (insert M).det := by
  intro w
  by_cases hw : w = here p
  · subst w
    rw [det_at]
    exact (localInt p M.det).property
  · rw [RingHom.map_det]
    change ((insert M).map (ev w)).det ∈ RingAt w
    rw [away M w hw,det_one]; exact (RingAt w).one_mem

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (b : Module.Basis Index ℤ_[p] (Integral A p))

theorem det_unit (g : Galois) : detGL (act A b g) ∈ integralUnits := by
  constructor
  · exact det_integral (integralDual b (action A) g)
  · rw [← map_inv,← map_inv]
    exact det_integral (integralDual b (action A) g⁻¹)

theorem det_distinct (g : Galois) (det : (matrixAction b (action A) g).det ^ 2 ≠ 1) :
    readUnit (here p) (detGL (act A b g)) ^ 2 ≠ 1 := by
  change ev (here p) (insert (integralDual b (action A) g)).det ^ 2 ≠ 1
  rw [det_at,← map_pow]
  intro h
  have e := scalar_inj (h.trans (map_one (scalar p)).symm)
  apply det
  have eq := congrArg (algebraMap ℤ_[p] ℚ_[p]) e
  rw [map_pow,RingHom.map_det,map_one] at eq
  rw [← scalar_extension]
  exact eq

theorem detects (g : Galois) (det : (matrixAction b (action A) g).det ^ 2 ≠ 1) :
    ∃ (ξ : Ideles →* ℂ) (L : Subgroup FiniteGL),
      IsOpen (L : Set FiniteGL) ∧
      (∀ rat : RatGL, ξ (detGL (finiteGL rat)) = 1) ∧
      (∀ k ∈ L, ξ (detGL k) = 1) ∧
      ξ (detGL (act A b g)) ≠ 1 ∧ ∀ x, ‖ξ x‖ = 1 := by
  obtain ⟨K,op,inc,ne⟩ := separate (here p) _ (det_unit A b g) (det_distinct A b g det)
  obtain ⟨ξ,hξ,hx,norm⟩ := separates_quotient _ _ ne
  refine ⟨ξ,K.comap detGL,op.preimage det_cont,?_,fun k hk => hξ _ hk,hx,norm⟩
  intro a
  rw [det_rational]
  exact hξ _ (inc ⟨_,rfl⟩)

theorem deep_motion (g : Galois) (q : ℕ) (large : 1 < q)
    (det : (matrixAction b (action A) g).det = (q : ℚ_[p])^2) (N : ℕ) :
    ∃ k : ℕ, 0 < k ∧ stageAction A b N (g^k) = 1 ∧
      (matrixAction b (action A) (g^k)).det ^ 2 ≠ 1 := by
  let k := Fintype.card (Equiv.Perm (Stage A b N))
  have hk : 0 < k := Fintype.card_pos
  refine ⟨k,hk,by rw [map_pow]; exact pow_card_eq_one,?_⟩
  rw [map_pow,Matrix.det_pow,det]
  have h : 1 < ((q^2)^k)^2 :=
    one_lt_pow₀ (one_lt_pow₀ (one_lt_pow₀ large (by decide)) hk.ne') (by decide)
  exact_mod_cast h.ne'

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck
