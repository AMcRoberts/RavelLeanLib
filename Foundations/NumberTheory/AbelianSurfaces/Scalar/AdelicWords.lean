/- Ravel Project, various models
Finite and completed arithmetic comparisons for dmt:identify.
See docs/ScalarReturn.md. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.Pairing
import Foundations.NumberTheory.AbelianSurfaces.Scalar.RankDetermination
import Foundations.FiniteAdelicCarrier.ExecutableCompletionTowers
import Foundations.FiniteAdelicCarrier.JetCarry

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison
open Matrix Foundations.FiniteAdelicCarrier.Executable
noncomputable section

variable {K n I : Type} [Field K] [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype I] [DecidableEq I]

/-- Exact trace comparisons on the project's simultaneous finite
completion family. A common denominator may vary with the word. -/
def sameReading (F : DisplayedFiniteAdelicCompletionFamily) (θ : K) (a b : K) : Prop :=
  ∃ (x y : ZVector) (d : K), x.length = F.ring.rank ∧ y.length = F.ring.rank ∧ d ≠ 0 ∧
    d*a = Polynomial.eval₂ (Int.castRingHom K) θ (powerBasisPolynomial F.ring x) ∧
    d*b = Polynomial.eval₂ (Int.castRingHom K) θ (powerBasisPolynomial F.ring y) ∧
    F.pointOfVector x = F.pointOfVector y

theorem sameReading.eq {F : DisplayedFiniteAdelicCompletionFamily} {θ a b : K}
    (h : sameReading F θ a b) (valid : F.Valid) (sep : F.HasSeparatingPlace) :
    a = b := by
  obtain ⟨x,y,d,hx,hy,nd,pa,pb,e⟩ := h
  have xy := F.pointOfVector_injective_on_rank_of_hasSeparatingPlace valid sep hx hy e
  exact mul_left_cancel₀ nd (pa.trans (xy.symm ▸ pb.symm))

omit [Field K] in
/-- The place tests can be supplied by distinct actual based paths;
no equality of the underlying paths is required. -/
theorem sameReading.of_paths {A : Type} [Fintype A] [DecidableEq A]
    (F : DisplayedFiniteAdelicCompletionFamily) (valid : F.AdelicValid)
    (sep : F.HasSeparatingPlace)
    (table : AlphabetTable A) (σ : Foundations.WordSubstitution.Substitution A)
    (wt : A → ZVector) (validWt : ExactWeightTransportValid F.ring σ wt)
    (p q : List (PrefixSuffixStep A))
    (eq : F.pathPoint valid.1 wt p = F.pathPoint valid.1 wt q)
    (decode : ZVector → K) :
    decode (latticePowerBasisVector F.ring.rank table wt (pathLatticeAddress σ p)) =
    decode (latticePowerBasisVector F.ring.rank table wt (pathLatticeAddress σ q)) :=
  congrArg decode
    (F.pathPoint_eq_implies_authoritativePowerBasisAddress_eq_of_adelicValid
      valid sep table σ wt validWt eq)

/-- All dyadic words use the same frame, obtained from the based tests.
The conclusion includes the pairing and all local matrices. -/
theorem adelic_frame (F : DisplayedFiniteAdelicCompletionFamily)
    (valid : F.Valid) (sep : F.HasSeparatingPlace) (θ : K)
    (A B : I → Matrix n n K) (size : Fintype.card I = Fintype.card n * Fintype.card n)
    (good : (gram A).det ≠ 0)
    (pair : ∀ i j, sameReading F θ (gram A i j) (gram B i j))
    (triple : ∀ i j k, sameReading F θ (probes A (A i*A j) k) (probes B (B i*B j) k))
    (invert : ∀ i, IsUnit (A i)) (S T : Matrix n n K)
    (s : IsUnit S) (t : IsUnit T) (μ : I → K)
    (left : ∀ i, (A i)ᵀ * S * A i = μ i • S)
    (right : ∀ i, (B i)ᵀ * T * B i = μ i • T) :
    ∃ (P : (Matrix n n K)ˣ) (c : K), c ≠ 0 ∧ P.valᵀ * T * P.val = c • S ∧
      (∀ i, B i * P.val = P.val * A i) ∧
      ∀ X Y, (∀ i, sameReading F θ (probes A X i) (probes B Y i)) →
        Y * P.val = P.val * X := by
  obtain ⟨P,c,nz,form,inter,all⟩ := paired_frame A B size good
    (Matrix.ext fun i j => (pair i j).eq valid sep)
    (fun i j => funext fun k => (triple i j k).eq valid sep)
    invert S T s t μ left right
  exact ⟨P,c,nz,form,inter,fun X Y h =>
    all X Y (funext fun i => (h i).eq valid sep)⟩

section Integral
variable {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

/-- The matrix representatives and their conjugators are chosen
inside the quantifier over precision. They need not lift compatibly. -/
def finiteMatch (J : Ideal R) (A B : Matrix n n R) : Prop :=
  ∀ k : ℕ, ∃ (X Y : Matrix n n (R ⧸ (J^k))) (U V : (Matrix n n (R ⧸ (J^k)))ˣ),
    X = U.val * A.map (Ideal.Quotient.mk (J^k)) * U.val⁻¹ ∧
    Y = V.val * B.map (Ideal.Quotient.mk (J^k)) * V.val⁻¹ ∧ X.charpoly = Y.charpoly

theorem trace_of_finiteMatch {J : Ideal R} (proper : J ≠ ⊤)
    {A B : Matrix n n R} (h : finiteMatch J A B) : A.trace = B.trace := by
  apply sub_eq_zero.mp
  apply jet_separates J proper
  intro k
  obtain ⟨X,Y,U,V,rfl,rfl,eq⟩ := h k
  rw [charpoly_units_conj,charpoly_units_conj,Matrix.charpoly_map,Matrix.charpoly_map] at eq
  rw [map_sub,sub_eq_zero,A.trace_eq_neg_charpoly_coeff,B.trace_eq_neg_charpoly_coeff,
    map_neg,map_neg,← Polynomial.coeff_map,← Polynomial.coeff_map,eq]


/-- The integral comparison may use a different finite quotient at
each depth and for each individual word. After passage to a common
field, one conjugator works for the entire family. -/
theorem integral_frame (φ : R →+* K) (J : Ideal R) (proper : J ≠ ⊤)
    (A B : I → Matrix n n R) (size : Fintype.card I = Fintype.card n * Fintype.card n)
    (good : (gram (fun i => (A i).map φ)).det ≠ 0)
    (pair : ∀ i j, finiteMatch J (A i*A j) (B i*B j))
    (triple : ∀ i j k, finiteMatch J (A i*A j*A k) (B i*B j*B k)) :
    ∃ P : (Matrix n n K)ˣ,
      (∀ i, (B i).map φ * P.val = P.val * (A i).map φ) ∧
      ∀ X Y, (∀ i, finiteMatch J (X*A i) (Y*B i)) →
        Y.map φ * P.val = P.val * X.map φ := by
  have tr (M : Matrix n n R) : (M.map φ).trace = φ M.trace := by
    simp [Matrix.trace]
  have two : gram (fun i => (A i).map φ) = gram (fun i => (B i).map φ) := by
    ext i j
    simp only [gram,of_apply,← Matrix.map_mul,tr,trace_of_finiteMatch proper (pair j i)]
  have three : ∀ i j, probes (fun k => (A k).map φ) ((A i).map φ*(A j).map φ) =
      probes (fun k => (B k).map φ) ((B i).map φ*(B j).map φ) := by
    intro i j
    funext k
    simp only [probes,← Matrix.map_mul,tr,trace_of_finiteMatch proper (triple i j k)]
  obtain ⟨P,base,all⟩ := one_frame _ _ size good two three
  refine ⟨P,base,fun X Y h => all _ _ ?_⟩
  funext i
  simp only [probes,← Matrix.map_mul,tr,trace_of_finiteMatch proper (h i)]

end Integral
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison
