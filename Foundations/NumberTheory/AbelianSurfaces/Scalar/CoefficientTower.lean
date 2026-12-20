/- Ravel Project, various models
Concrete p-adic coefficient towers for finite trace comparison.
References in docs/ScalarReturn.md. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.LocalComparison
import Foundations.Spectral.CompanionAdelicFamily

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison
open Matrix Foundations.FiniteAdelicCarrier.Executable Foundations.Spectral
noncomputable section

/-- All coordinates of the order modulo p^(n+1), rather than just
one quotient of the order by a chosen ideal above p. -/
def coefficientTower (R : ExactPowerBasisRing) {p : ℕ} (hp : Nat.Prime p) :=
  levelFamily R p (by exact_mod_cast hp.pos)

theorem tower_valid (R : ExactPowerBasisRing) {p : ℕ} (hp : Nat.Prime p) :
    (coefficientTower R hp).AdelicValid ∧ (coefficientTower R hp).HasSeparatingPlace := by
  let pos : (0:ℤ) < p := by exact_mod_cast hp.pos
  exact ⟨⟨levelFamily_Valid R p pos,levelFamily_PowerValid R p pos⟩,
    levelFamily_index R p pos,levelFamily_cofinal R p pos (by simpa using hp.two_le) _⟩

variable {K : Type} [Field K]

def levelMatch (R : ExactPowerBasisRing) {p : ℕ} (hp : Nat.Prime p)
    (θ a b : K) : Prop :=
  ∃ (x y : ZVector) (d : K), x.length = R.rank ∧ y.length = R.rank ∧ d ≠ 0 ∧
    d*a = Polynomial.eval₂ (Int.castRingHom K) θ (powerBasisPolynomial R x) ∧
    d*b = Polynomial.eval₂ (Int.castRingHom K) θ (powerBasisPolynomial R y) ∧
    ∀ i m, ((coefficientTower R hp).pointOfVector x i).residue m =
      ((coefficientTower R hp).pointOfVector y i).residue m

theorem levelMatch.read {R : ExactPowerBasisRing} {p : ℕ} {hp : Nat.Prime p}
    {θ a b : K} (h : levelMatch R hp θ a b) :
    sameReading (coefficientTower R hp) θ a b := by
  obtain ⟨x,y,d,hx,hy,nd,ax,by',eq⟩ := h
  exact ⟨x,y,d,hx,hy,nd,ax,by',funext fun i =>
    PrimeIdealCompletionPoint.ext_residue (funext (eq i))⟩

theorem levelMatch.eq {R : ExactPowerBasisRing} {p : ℕ} {hp : Nat.Prime p}
    {θ a b : K} (h : levelMatch R hp θ a b) : a = b :=
  h.read.eq (tower_valid R hp).1.1 (tower_valid R hp).2

/-- The dyadic comparison requires no hypothesis on the determinant
of the incidence matrix or the constant term of the relation. -/
theorem dyadic_frame (R : ExactPowerBasisRing) (θ : K)
    (A B : Fin 16 → M4 K) (good : (gram A).det ≠ 0)
    (pair : ∀ i j, levelMatch R Nat.prime_two θ (gram A i j) (gram B i j))
    (triple : ∀ i j k, levelMatch R Nat.prime_two θ
      (probes A (A i*A j) k) (probes B (B i*B j) k))
    (invert : ∀ i, IsUnit (A i)) (S T : M4 K)
    (s : IsUnit S) (t : IsUnit T) (μ : Fin 16 → K)
    (left : ∀ i, (A i)ᵀ * S * A i = μ i • S)
    (right : ∀ i, (B i)ᵀ * T * B i = μ i • T) :
    ∃ (P : (M4 K)ˣ) (c : K), c ≠ 0 ∧ P.valᵀ*T*P.val = c • S ∧
      (∀ i, B i * P.val = P.val * A i) ∧
      ∀ X Y, (∀ i, levelMatch R Nat.prime_two θ (probes A X i) (probes B Y i)) →
        Y * P.val = P.val * X := by
  obtain ⟨v,sep⟩ := tower_valid R Nat.prime_two
  obtain ⟨P,c,nz,form,base,localEq⟩ := adelic_frame _ v.1 sep θ A B (by decide) good
    (fun i j => (pair i j).read) (fun i j k => (triple i j k).read) invert S T s t μ left right
  exact ⟨P,c,nz,form,base,fun X Y eq => localEq _ _ (fun i => (eq i).read)⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison
