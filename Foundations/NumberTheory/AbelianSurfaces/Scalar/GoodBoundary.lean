/- Ravel Project, various models
The power version of prime coverage is sufficient for the boundary
test in prop:classical-section-spin. No sample table or perfectness
assumption. Only two named matrices are needed in the residual image. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.GoodPrimeComparison
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BoundaryExclusion
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Boundary
open Matrix Betti Surface Filter Topology
open scoped commutatorElement
noncomputable section
variable (F : Type) [Field F] [NumberField F] {p : ℕ} [Fact p.Prime] (bad : Finset (Place F))
    {K : Type} [Field K] (ρ : baseSubgroup F →* Four K) (μ χ : baseSubgroup F →* Kˣ)
    (r : IsLocallyConstant ρ) (s : IsLocallyConstant μ) (t : IsLocallyConstant χ)
attribute [local instance] Surface.absoluteGalois

include r s t in
theorem good_exclusion {q N : ℕ} [Fact q.Prime]
    (z : Kˣ) (ord : orderOf (z^2) = q) (large : 3 < q) (nd : ¬ q ∣ N)
    (a b : baseSubgroup F) (ha : ρ a = torus z) (hb : ρ b = Matrix.J (Fin 2) K) :
    ∃ v : Away F p bad, ¬LeviReading (ρ (goodElement F bad v)).charpoly
      (μ (goodElement F bad v)) (χ (goodElement F bad v)) N := by
  have : CompactSpace (baseSubgroup F) := isCompact_iff_compactSpace.mp
    (Subgroup.isClosed_of_isOpen _ (base_open F)).isCompact
  let U := {g | ρ g = torus (z^2) ∧ μ g = 1 ∧ χ g = 1}
  have ne : U.Nonempty := ⟨⁅a,b⁆,explicit_commutator ρ a b z ha hb,
    abelian_trivial μ a b,abelian_trivial χ a b⟩
  have op : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro g hg
    filter_upwards [(IsLocallyConstant.iff_eventually_eq ρ).mp r g,
      (IsLocallyConstant.iff_eventually_eq μ).mp s g,
      (IsLocallyConstant.iff_eventually_eq χ).mp t g] with h e i j
    exact ⟨e.trans hg.1,i.trans hg.2.1,j.trans hg.2.2⟩
  by_contra! fail
  apply no_omission F p bad
  apply Spin.omit_of_open _ U ne op
  intro v m u hu
  exact exclude_sample ρ μ χ (goodElement (p := p) F bad) (v,m,u)
    (z^2) ord large nd hu.1 hu.2.1 hu.2.2 (fail v)

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (B : Module.Basis Index ℤ_[p] (Integral A p))

def residual : baseSubgroup F →* Four (ZMod p) :=
  ((ZMod.ringEquivCongr (pow_one p)).toRingHom.mapMatrix.toMonoidHom).comp
    ((PadicInt.toZModPow 1).mapMatrix.toMonoidHom.comp
      ((integralDual B (action A)).comp (baseSubgroup F).subtype))

theorem residual_local : IsLocallyConstant (residual F A B) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [continuous_subtype_val.continuousAt.eventually (matrix_local A B 1 g.val)]
    with h e
  exact congrArg (fun M : Four (ZMod (p^1)) => M.map (ZMod.ringEquivCongr (pow_one p))) e

theorem residual_alternatives {q N : ℕ} [Fact q.Prime]
    (ν ξ : baseSubgroup F →* (ZMod p)ˣ) (m : IsLocallyConstant ν) (c : IsLocallyConstant ξ)
    (z : (ZMod p)ˣ) (ord : orderOf z = q) (large : 3 < q) (nd : ¬ q ∣ N) :
    torus (z^(q/2+1)) ∉ Set.range (residual F A B) ∨
    Matrix.J (Fin 2) (ZMod p) ∉ Set.range (residual F A B) ∨
    ∃ v : Away F p bad, ¬LeviReading (residual F A B (goodElement F bad v)).charpoly
      (ν (goodElement F bad v)) (ξ (goodElement F bad v)) N := by
  classical
  by_cases x : torus (z^(q/2+1)) ∈ Set.range (residual F A B)
  · by_cases y : Matrix.J (Fin 2) (ZMod p) ∈ Set.range (residual F A B)
    · obtain ⟨a,ha⟩ := x
      obtain ⟨b,hb⟩ := y
      obtain ⟨u,hu⟩ := (Fact.out : q.Prime).odd_of_ne_two (by omega)
      have e : (z^(q/2+1))^2 = z := by
        rw [← pow_mul,show (q/2+1)*2 = q+1 by omega,pow_succ,← ord,pow_orderOf_eq_one,one_mul]
      exact Or.inr (Or.inr (good_exclusion F bad _ ν ξ (residual_local F A B)
        m c (z^(q/2+1)) (by rw [e,ord]) large nd a b ha hb))
    · exact Or.inr (Or.inl y)
  · exact Or.inl x
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Boundary
