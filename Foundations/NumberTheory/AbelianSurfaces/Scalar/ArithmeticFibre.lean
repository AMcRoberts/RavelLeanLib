/- Ravel Project, various models
Producing a specialization tensor from a dual quotient reading and a
singleton spectral separation. No projector coefficients are input. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticSeparator
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
open Matrix Polynomial
variable {R K T V W L Q : Type} [CommRing R] [Field K] [Fintype T]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype L]

/-- A multiplication table records one operator on the joint span.
The same coefficient table must work on both sides. -/
structure Reading (φ : R →+* K) (a : T → Matrix V V R) (s : T → Matrix W W R)
    (h : L → Matrix V V R) (o : Matrix Q V R) where
  B : Matrix V V K
  C : Matrix W W K
  one : T → K
  table : T → T → K
  oneA : combine (fun i => (a i).map φ) one = 1
  oneS : combine (fun i => (s i).map φ) one = 1
  mulA : ∀ i, combine (fun j => (a j).map φ) (table i) = B * (a i).map φ
  mulS : ∀ i, combine (fun j => (s j).map φ) (table i) = C * (s i).map φ
  out : (Q → K) →ₗ[K] K
  r : K
  nz : out.comp (o.map φ).mulVecLin ≠ 0
  law : ∀ x, out (o.map φ *ᵥ B *ᵥ x) = r * out (o.map φ *ᵥ x)
  gap : C.charpoly.eval r ≠ 0
  commute : ∀ i j, (h i).map φ * (h j).map φ = (h j).map φ * (h i).map φ
  idem : ∀ i, (h i).map φ * (h i).map φ = (h i).map φ
  kills : ∀ i x, out (o.map φ *ᵥ (h i).map φ *ᵥ x) = 0
  compat : ∀ i j, (h i).map φ * (a j).map φ = (a j).map φ * (h i).map φ

variable {φ : R →+* K} {a : T → Matrix V V R} {s : T → Matrix W W R}
    {h : L → Matrix V V R} {o : Matrix Q V R}

noncomputable def Reading.separator (d : Reading φ a s h o) := evalWords d.one d.table d.C.charpoly

omit [Fintype L] in
theorem Reading.separated (d : Reading φ a s h o) :
    combine (fun i => (s i).map φ) d.separator = 0 ∧
    ∀ v, d.out (o.map φ *ᵥ combine (fun i => (a i).map φ) d.separator *ᵥ v) =
      d.C.charpoly.eval d.r * d.out (o.map φ *ᵥ v) := by
  constructor
  · rw [separator,evalWords_eq _ _ _ _ d.oneS d.mulS,Matrix.aeval_self_charpoly]
  · intro v
    rw [separator,evalWords_eq _ _ _ _ d.oneA d.mulA]
    exact eval_reading d.B d.r (d.out.comp (o.map φ).mulVecLin) d.law _ v

theorem Reading.solution (d : Reading φ a s h o) :
    ∃ (x : T × V → K) (b : Q),
      (∀ row, readRow φ (stack (singletonRows s) (weightRows a h) row) x = 0) ∧
      readRow φ (outputRows a o b) x ≠ 0 := by
  obtain ⟨v,vis,ker⟩ := horizontal (d.out.comp (o.map φ).mulVecLin) d.nz
    (fun i => (h i).map φ) d.commute d.idem d.kills
  let A := combine (fun i => (a i).map φ) d.separator
  have nz : o.map φ *ᵥ A *ᵥ v ≠ 0 := by
    intro bad
    have e := d.separated.2 v
    change d.out (o.map φ *ᵥ A *ᵥ v) = _ at e
    rw [bad,map_zero] at e
    exact mul_ne_zero d.gap vis e.symm
  obtain ⟨b,hit⟩ : ∃ b, (o.map φ *ᵥ A *ᵥ v) b ≠ 0 := by
    by_contra! z; exact nz (funext z)
  refine ⟨fun p => d.separator p.1 * v p.2,b,?_,?_⟩
  · rintro (⟨⟨i,j⟩,k⟩ | ⟨l,i⟩)
    · rw [stack_left]
      have e := congrArg (fun M : Matrix W W K => M i j) d.separated.1
      simp only [combine,Matrix.sum_apply,Matrix.smul_apply,Matrix.map_apply,
        smul_eq_mul,Matrix.zero_apply] at e
      simp only [singletonRows,← mul_assoc,← Finset.sum_mul]
      simp_rw [mul_comm (φ _)]
      rw [e,zero_mul]
    · change readRow φ (outputRows a (h l) i) (fun p => d.separator p.1 * v p.2) = 0
      rw [read_product,mulVec_mulVec]
      have e : (h l).map φ * A = A * (h l).map φ := by
        simp only [A,combine,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,
          Matrix.smul_mul,d.compat]
      change (((h l).map φ * A) *ᵥ v) i = 0
      rw [e,← mulVec_mulVec,ker,mulVec_zero]
      rfl
  · rw [read_product]
    exact hit
end Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
