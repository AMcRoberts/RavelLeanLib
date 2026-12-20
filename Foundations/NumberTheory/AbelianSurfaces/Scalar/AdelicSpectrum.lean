/- Ravel Project, various models
Central normalization on the adelic quotient and transport of the
full family of double coset equations to a unitary translation action. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.AutomorphicHilbert
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiSource
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Discrete
open MeasureTheory Filter Betti
noncomputable section
variable {G : Type} [Group G] (L : Subgroup G) (f : G → ℂ) (χ : G →* ℂ)

def normalized (law : ∀ l ∈ L, ∀ x, f (l*x) = χ l * f x) : G ⧸ L → ℂ :=
  fun q => Quotient.liftOn' q (fun x => f x⁻¹ / χ x⁻¹) (by
    intro x y e
    rw [QuotientGroup.leftRel_eq] at e
    have h : y⁻¹*x ∈ L := by simpa using L.inv_mem e
    have nz : χ (y⁻¹*x) ≠ 0 := ((Group.isUnit _).map χ).ne_zero
    have a := law _ h x⁻¹
    have b : χ (y⁻¹*x) * χ x⁻¹ = χ y⁻¹ := by rw [← map_mul,mul_assoc,mul_inv_cancel,mul_one]
    rw [mul_assoc,mul_inv_cancel,mul_one] at a
    rw [a,← b,mul_div_mul_left _ _ nz])

variable (law : ∀ l ∈ L, ∀ x, f (l*x) = χ l * f x)

theorem normalized_read (x : G) :
    normalized L f χ law (QuotientGroup.mk x⁻¹) = f x / χ x := by
  change f (x⁻¹)⁻¹ / χ (x⁻¹)⁻¹ = _
  rw [inv_inv]

theorem normalized_ne (live : f ≠ 0) : normalized L f χ law ≠ 0 := by
  intro zero
  apply live
  funext x
  have h := normalized_read L f χ law x
  rw [zero,Pi.zero_apply] at h
  exact (div_eq_zero_iff.mp h.symm).resolve_right ((Group.isUnit x).map χ).ne_zero

theorem normalized_sum {I : Type} [Fintype I] (t : I → G) (c m : ℂ)
    (scale : ∀ i, χ (t i) = m) (eq : ∀ b, ∑ i, f (b*t i) = c * f b) (x : G ⧸ L) :
    ∑ i, normalized L f χ law ((t i)⁻¹ • x) = c/m * normalized L f χ law x := by
  induction x using QuotientGroup.induction_on with
  | _ b =>
    change (∑ i, f ((t i)⁻¹*b)⁻¹ / χ ((t i)⁻¹*b)⁻¹) = c/m * (f b⁻¹ / χ b⁻¹)
    simp only [mul_inv_rev,inv_inv,map_mul,scale,← Finset.sum_div,eq]
    rw [div_mul_div_comm,mul_comm m]

/-- Any product of rational and central factors acts by the same
character, before any choice of representatives in the quotient. -/
def covariance : Subgroup G where
  carrier := {l | ∀ x, f (l*x) = χ l * f x}
  one_mem' := by intro x; simp
  mul_mem' := by
    intro a b ha hb x
    rw [mul_assoc,ha,hb,map_mul,mul_assoc]
  inv_mem' := by
    intro a ha x
    apply mul_left_cancel₀ ((Group.isUnit a).map χ).ne_zero
    rw [← ha,mul_inv_cancel_left,← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul]

section
variable {F : Type} [Field F] [NumberField F]
    (K : Subgroup (FinitePart F)) (u : sections K) (η : Global F →* ℂ)

def rationalCenter (F : Type) [Field F] [NumberField F] : Subgroup (Global F) :=
  (Betti.diagonal (archMap F) (finiteMap F)).range ⊔ Subgroup.center _

theorem descends (rat : ∀ γ, η (Betti.diagonal (archMap F) (finiteMap F) γ) = 1)
    (cen : ∀ z ∈ Subgroup.center (Global F), ∀ g, adelic K u (z*g) = η z * adelic K u g) :
    rationalCenter F ≤ covariance (adelic K u) η := by
  apply sup_le _ cen
  rintro _ ⟨γ,rfl⟩ g
  change adelic K u _ = η _ * adelic K u _
  rw [(adelic_laws K u).1,rat,one_mul]

theorem section_sum (t : FinitePart F) [Fintype (Sheets K t)]
    {I : Type} [Fintype I] (rep : I → K)
    (full : Function.Bijective (fun i => (QuotientGroup.mk (rep i) : Sheets K t)))
    (c : ℂ) (eig : sectionHecke K t u = c • u) (b : Global F) :
    ∑ i, adelic K u (b*((1 : Arch F),(rep i).val*t)) = c * adelic K u b := by
  rw [← adelic_hecke K u t rep full]
  change adelic K (sectionHecke K t u) b = _
  rw [eig,map_smul,Pi.smul_apply,smul_eq_mul]
end

section
variable {X : Type} [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]
    (μ : Measure X) [SMulInvariantMeasure G X μ]
    {P : Type} {Y : P → Type} [∀ p, MeasurableSpace (Y p)] (ν : ∀ p, Measure (Y p)) (sample : ∀ p, Y p → X)

/-- An additional family of equations can record the archimedean
type, bad level and other translates along with the spherical sums. -/
theorem occurrence_from_quotient [MeasurableSpace (G ⧸ L)] [MeasurableConstSMul G (G ⧸ L)]
    (m : Measure (G ⧸ L)) [SMulInvariantMeasure G (G ⧸ L) m]
    (whereAt : ∀ p, Y p → G ⧸ L)
    {T : Type} (J : T → Type) [∀ t, Fintype (J t)]
    (g : ∀ t, J t → G) (c s : T → ℂ)
    [FiniteDimensional ℂ (joint (regular m G) J g (fun t => c t / s t))]
    (integral : MemLp (normalized L f χ law) 2 m)
    (live : ¬ normalized L f χ law =ᵐ[m] 0)
    (period : vanishes ν whereAt G (normalized L f χ law))
    (scale : ∀ t i, χ (g t i) = s t)
    (eigen : ∀ t b, ∑ i, f (b*g t i) = c t * f b) :
    ∃ v ∈ joint (regular m G) J g (fun t => c t / s t), v ≠ 0 ∧
      cyclic (regular m G) v ≤ periodKernel m ν whereAt G ∧
      irreducible (regular m G) (cyclic (regular m G) v) :=
  discrete_period_occurrence m ν whereAt J g _ _ integral live period
    (fun t => normalized_sum L f χ law _ _ _ (scale t) (eigen t))
end
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Discrete
