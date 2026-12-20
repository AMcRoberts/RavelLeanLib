/- Ravel Project, various models
The finite self-twist test on the good local factors, and the square of
the correcting character in the last descent step. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.GoodPrimeDescent
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ExteriorDescent
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti Spin CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {G E : Type} [Group G] [Field E]

def tensorChar (ρ : G →* Four E) (χ : G →* E) : G →* Four E where
  toFun g := χ g • ρ g
  map_one' := by rw [map_one,map_one,one_smul]
  map_mul' g h := by rw [map_mul,map_mul,mul_smul,Matrix.smul_mul,Matrix.mul_smul]

variable (F : Type) [Field F] [NumberField F] {p : ℕ} [Fact p.Prime] (bad : Finset (Place F))
    [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]

theorem matching_twist_trace (ρ : baseSubgroup F →* Four E) (χ : baseSubgroup F →* E)
    (c : Continuous ρ) (cc : Continuous χ)
    (eq : ∀ v : Away F p bad, (ρ (goodElement F bad v)).charpoly =
      (χ (goodElement F bad v) • ρ (goodElement F bad v)).charpoly) (g : baseSubgroup F) :
    (ρ g).trace = χ g * (ρ g).trace := by
  have t : Continuous (tensorChar ρ χ) := cc.smul c
  have e := trace_from_good (p := p) F bad ρ (tensorChar ρ χ) c t eq g
  exact e.trans (trace_smul _ _)

theorem kernel_test (ρ : baseSubgroup F →* Four E) (χ : baseSubgroup F →* E)
    (c : Continuous ρ) (cc : Continuous χ)
    (eq : ∀ v : Away F p bad, (ρ (goodElement F bad v)).charpoly =
      (χ (goodElement F bad v) • ρ (goodElement F bad v)).charpoly)
    {H : Subgroup (baseSubgroup F)} (triv : ∀ h ∈ H, χ h = 1)
    {a : Fin 16 → H} (tests : TestFamily ρ H a) : χ = 1 := by
  apply MonoidHom.ext
  intro g
  by_contra ne
  obtain ⟨i,hi⟩ := tests.2.2 χ triv g ne
  exact hi (matching_twist_trace F bad ρ χ c cc eq _)

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (b : Module.Basis Index ℤ_[p] (Integral A p))

theorem twist_alternatives (emb : ℚ_[p] →+* E) (ce : Continuous emb)
    (χ : baseSubgroup F →* E) (cc : Continuous χ) (ne : χ ≠ 1) :
    let H := χ.toHomUnits.ker
    let R := baseAction F A b
    let ρ := Spin.extend R emb
    (¬ IsSemisimpleModule (MonoidAlgebra ℚ_[p] H) (Spin.Space (R.comp H.subtype))) ∨
    (∃ L : Intertwiners (R.comp H.subtype), ∀ c : ℚ_[p], ∃ x, L x ≠ c • x) ∨
    ∃ v : Away F p bad, (ρ (goodElement F bad v)).charpoly ≠
      (χ (goodElement F bad v) • ρ (goodElement F bad v)).charpoly := by
  classical
  intro H R ρ
  rcases absolute_tests R H with h | h | ⟨a,test⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  refine Or.inr (Or.inr ?_)
  by_contra! eq
  have c : Continuous ρ := by
    apply continuous_matrix
    intro i j
    exact ce.comp (((continuous_rational A b).matrix_elem i j).comp continuous_subtype_val)
  exact ne (kernel_test F bad ρ χ c cc eq
    (fun h hh => congrArg Units.val (show χ.toHomUnits h = 1 from hh)) (test emb))

theorem square_from_good (ρ : baseSubgroup F →* Four E) (χ θ : baseSubgroup F →* E)
    (c : Continuous ρ) (cc : Continuous χ) (ct : Continuous θ)
    (eq : ∀ v : Away F p bad, (χ (goodElement F bad v) • ρ (goodElement F bad v)).charpoly =
      (θ (goodElement F bad v)^2 • ρ (goodElement F bad v)).charpoly)
    {H : Subgroup (baseSubgroup F)}
    (same : ∀ h ∈ H, χ h = θ h ^ 2)
    {a : Fin 16 → H} (tests : TestFamily ρ H a) :
    (∀ g, χ g = θ g ^ 2) ∧
    ∀ g x y z w t, exterior (pairedRoots (x*(θ g)⁻¹) (y*(θ g)⁻¹)
        (z*(θ g)⁻¹) (w*(θ g)⁻¹)) 1 t =
      exterior (pairedRoots x y z w) (χ g)⁻¹ t := by
  have u : Continuous (tensorChar ρ χ) := cc.smul c
  have v : Continuous (tensorChar ρ (θ^2)) := (ct.pow 2).smul c
  have all (g : baseSubgroup F) : χ g = θ g ^ 2 := by
    obtain ⟨i,nz⟩ := tests.2.1 g
    have e := trace_from_good (p := p) F bad (tensorChar ρ χ) (tensorChar ρ (θ^2))
      u v eq (g*a i)
    change (χ (g*a i) • ρ (g*a i)).trace = (θ (g*a i)^2 • ρ (g*a i)).trace at e
    rw [trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,map_mul χ,map_mul θ,
      same _ (a i).property,mul_pow] at e
    exact mul_right_cancel₀ (pow_ne_zero 2 ((Group.isUnit _).map θ).ne_zero)
      (mul_right_cancel₀ nz e)
  exact ⟨all,fun g x y z w t => corrected_exterior x y z w t _ _ (all g)⟩

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
