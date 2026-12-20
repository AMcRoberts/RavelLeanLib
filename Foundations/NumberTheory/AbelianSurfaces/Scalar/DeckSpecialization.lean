/- Ravel Project, various models
Free lifted cells, cor:native-old-character-comparison. The character
quotient is computed over the integral ring before any reduction. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.DeckSelection

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.OldCharacters
variable {H R J : Type} [Group H] [Fintype H] [CommRing R]

def evaluateDeck (χ : H →* R) : (H → J → R) →ₗ[R] (J → R) where
  toFun v := ∑ g, χ g • v g
  map_add' v w := by simp [smul_add,Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun g _ => smul_comm _ _ _

theorem evaluate_translate (χ : H →* R) (g : H) (v : H → J → R) :
    evaluateDeck χ (regular H R J g v) = χ g • evaluateDeck χ v := by
  change (∑ t, χ t • v (g⁻¹*t)) = χ g • ∑ t, χ t • v t
  rw [← Equiv.sum_comp (Equiv.mulLeft g) (fun t => χ t • v (g⁻¹*t))]
  simp [map_mul,mul_smul,Finset.smul_sum]

theorem deck_kernel_le (χ : H →* R) :
    relations (regular H R J) χ ≤ LinearMap.ker (evaluateDeck χ) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨g,v⟩,rfl⟩
  change evaluateDeck χ (regular H R J g v - χ g • v) = 0
  rw [map_sub,map_smul,evaluate_translate,sub_self]

variable [DecidableEq H]
def baseCell (H : Type) [Group H] [DecidableEq H] : (J → R) →ₗ[R] (H → J → R) where
  toFun v g := if g = 1 then v else 0
  map_add' v w := by funext g; by_cases h : g = 1 <;> simp [h]
  map_smul' r v := by funext g; by_cases h : g = 1 <;> simp [h]

theorem eval_base (χ : H →* R) (v : J → R) :
    evaluateDeck χ (baseCell H v) = v := by
  change (∑ g : H, χ g • (if g = 1 then v else 0)) = v
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · simp
  · intro g _ h
    simp [h]

theorem split_cells (v : H → J → R) :
    ∑ g, regular H R J g (baseCell H (v g)) = v := by
  funext t
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
  · change (if t⁻¹*t = 1 then v t else 0) = _
    simp
  · intro g _ h
    change (if g⁻¹*t = 1 then v g else 0) = _
    simp [inv_mul_eq_one,h]

theorem cell_difference (χ : H →* R) (v : H → J → R) :
    v - baseCell H (evaluateDeck χ v) ∈ relations (regular H R J) χ := by
  have h (g : H) : regular H R J g (baseCell H (v g)) -
      χ g • baseCell H (v g) ∈ relations (regular H R J) χ :=
    Submodule.subset_span ⟨(g,baseCell H (v g)),rfl⟩
  have e := (relations (regular H R J) χ).sum_mem (t := Finset.univ) (fun g _ => h g)
  rw [Finset.sum_sub_distrib,split_cells] at e
  change v - baseCell H (∑ g, χ g • v g) ∈ _
  rw [map_sum]
  simp only [map_smul]
  exact e

def deckEquiv (χ : H →* R) :
    ((H → J → R) ⧸ relations (regular H R J) χ) ≃ₗ[R] (J → R) where
  toLinearMap := (relations (regular H R J) χ).liftQ (evaluateDeck χ) (deck_kernel_le χ)
  invFun v := (relations (regular H R J) χ).mkQ (baseCell H v)
  left_inv x := by
    induction x using Submodule.Quotient.induction_on with
    | _ v =>
      change Submodule.Quotient.mk (baseCell H (evaluateDeck χ v)) = Submodule.Quotient.mk v
      exact ((Submodule.Quotient.eq _).mpr (cell_difference χ v)).symm
  right_inv v := eval_base χ v

theorem deckEquiv_mk (χ : H →* R) (v : H → J → R) :
    deckEquiv χ ((relations (regular H R J) χ).mkQ v) = ∑ g, χ g • v g := rfl


/-- The specialized operator in free coordinates. -/
def specialize (χ : H →* R) (T : Module.End R (H → J → R)) : Module.End R (J → R) :=
  (evaluateDeck χ).comp (T.comp (baseCell H))

theorem specialize_act (χ : H →* R) (T : Module.End R (H → J → R))
    (comm : ∀ g, Commute T (regular H R J g)) (v : H → J → R) :
    specialize χ T (evaluateDeck χ v) = evaluateDeck χ (T v) := by
  have e := congrArg (fun a => evaluateDeck χ (T a)) (split_cells v)
  simp only [map_sum] at e
  have each (g) : T (regular H R J g (baseCell H (v g))) =
      regular H R J g (T (baseCell H (v g))) := LinearMap.congr_fun (comm g).eq _
  simp only [each,evaluate_translate] at e
  change evaluateDeck χ (T (baseCell H (∑ g, χ g • v g))) = _
  simp only [map_sum,map_smul]
  exact e

theorem specialize_mul (χ : H →* R) (T U : Module.End R (H → J → R))
    (comm : ∀ g, Commute T (regular H R J g)) :
    specialize χ (T * U) = specialize χ T * specialize χ U := by
  ext v j
  exact congrFun (specialize_act χ T comm (U (baseCell H v))).symm j

/-- Reduction of each operator entry is independent of the character. -/
theorem specialize_residue {p : ℕ} [Fact p.Prime] (h : IsPGroup p H)
    (χ ψ : H →* R) (I : Ideal R) [CharP (R ⧸ I) p] [IsReduced (R ⧸ I)]
    (T : Module.End R (H → J → R)) (v : J → R) (j : J) :
    Ideal.Quotient.mk I (specialize χ T v j) = Ideal.Quotient.mk I (specialize ψ T v j) := by
  change Ideal.Quotient.mk I ((∑ g, χ g • T (baseCell H v) g) j) =
    Ideal.Quotient.mk I ((∑ g, ψ g • T (baseCell H v) g) j)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,
    residual_one h χ I,residual_one h ψ I]

end Foundations.NumberTheory.AbelianSurfaces.Scalar.OldCharacters
