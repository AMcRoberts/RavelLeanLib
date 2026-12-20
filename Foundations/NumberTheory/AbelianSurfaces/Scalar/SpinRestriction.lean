/- Ravel Project, various models
The same rational Frobenius controls all local spin readings in its
fibre. Keep inertia until its action is known to be trivial. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CommonRationalPlace
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open NumberField Matrix Betti CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section

theorem power_charpoly {I K : Type} [Fintype I] [DecidableEq I] [CommRing K]
    (ρ : Galois →* Matrix I I K) (g σ u i : Galois) (f : ℕ)
    (eq : g = (u*σ^f*u⁻¹)*i) :
    (ρ g).charpoly = (ρ σ ^ f * ρ (u⁻¹*i*u)).charpoly := by
  rw [eq,← map_pow,← map_mul]
  have e : ρ (u*σ^f*u⁻¹*i) = ρ u * ρ (σ^f*u⁻¹*i) := by
    rw [← map_mul]; simp only [mul_assoc]
  rw [e,charpoly_mul_comm,← map_mul]
  simp only [mul_assoc]

variable (F : Type) [Field F] [NumberField F]
    (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (bad : Finset (Place F))

def commonSpin (v : Place F) : Prop :=
  letI : Algebra F Closure := (intoClosure F).toRingHom.toAlgebra
  let ρ := matrixAction d.basis (action A)
  let c := readings A d.basis (placesFrob F p bad) (placesNorm F p bad) (coefficientEmbedding p)
  ∃ (P : Ideal (IntegersAbove F)) (σ : Galois),
    P.IsMaximal ∧ P.LiesOver v.val ∧ residueAction F P σ⁻¹ (rationalNorm F v) ∧
    ∀ w : Away F p bad, below F w.val = below F v →
      ∃ (Q : Ideal (IntegersAbove F)) (u i : Galois) (f : ℕ),
        Q.IsMaximal ∧ Q.LiesOver w.val.val ∧ 0 < f ∧ placesNorm F p bad w = rationalNorm F v ^ f ∧
        inertiaAt F Q i ∧ placesFrob F p bad w = (u*σ^f*u⁻¹)*i ∧
        (∀ z : ℂ, fullSpin (placesNorm F p bad w : ℂ) (c (w,0)) (c (w,1)) (c (w,2)) z =
          ((ρ σ ^ f * ρ (u⁻¹*i*u)).charpoly.map (coefficientEmbedding p)).eval z) ∧
        (ρ i = 1 → ∀ z : ℂ, fullSpin (placesNorm F p bad w : ℂ) (c (w,0)) (c (w,1)) (c (w,2)) z =
          ((ρ σ ^ f).charpoly.map (coefficientEmbedding p)).eval z)

theorem simultaneous_spin
    (polarized : ∀ w : Away F p bad, (localMatrix A d.basis (placesFrob F p bad) w)ᵀ *
      Matrix.J (Fin 2) ℚ_[p] * localMatrix A d.basis (placesFrob F p bad) w =
      (placesNorm F p bad w : ℚ_[p]) • Matrix.J (Fin 2) ℚ_[p])
    (v : Place F) : commonSpin F A d bad v := by
  let : Algebra F Closure := (intoClosure F).toRingHom.toAlgebra
  let ρ := matrixAction d.basis (action A)
  obtain ⟨P,σ,m,l,h,all⟩ := below_all F v
  refine ⟨P,σ,m,l,h,?_⟩
  intro w hw
  obtain ⟨Q,u,i,f,mq,lq,hf,e,hi,eq⟩ :=
    all w.val hw (placesFrob F p bad w) (chosen_spec F w.val)
  refine ⟨Q,u,i,f,mq,lq,hf,e,hi,eq,?_⟩
  have base := spin_at A d.basis (placesFrob F p bad) (placesNorm F p bad)
    (coefficientEmbedding p) w (positive F p bad w) (polarized w)
  have cp : (localMatrix A d.basis (placesFrob F p bad) w).charpoly =
      (ρ σ ^ f * ρ (u⁻¹*i*u)).charpoly := power_charpoly ρ _ _ _ _ _ eq
  constructor
  · intro z; rw [← cp]; exact base z
  · intro h z
    have kill : ρ (u⁻¹*i*u) = 1 := by
      rw [map_mul,map_mul,show ρ i = 1 from h,mul_one,← map_mul,inv_mul_cancel,map_one]
    rw [kill,Matrix.mul_one] at cp
    rw [← cp]; exact base z
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
