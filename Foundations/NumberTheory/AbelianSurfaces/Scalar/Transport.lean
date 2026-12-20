/- Ravel Project, various models
Transfer from a common trace frame to the shifted filtration test.
See docs/ScalarReturn.md. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.AdelicWords
import Foundations.NumberTheory.AbelianSurfaces.Scalar.Alternating

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison
open Matrix Foundations.FiniteAdelicCarrier.Executable
noncomputable section
variable {K : Type} [Field K] [CharZero K]
abbrev M4 (K : Type) := Matrix (Fin 4) (Fin 4) K
abbrev V4 (K : Type) := Fin 4 → K

/-- Every equivariant rank-two quotient of the transported return is
still onto on the high plane. The two quotient rows need not be
individual eigenvectors. -/
theorem transported_rank {a b c d x y z : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (pair : a*b=c*d)
    (distinct : Function.Injective (![a^2,b^2,c^2,d^2] : Fin 4 → K))
    (good : x*y*z*(x*z-y^2) ≠ 0)
    (P : (M4 K)ˣ) (Y : M4 K) (inter : Y * P.val = P.val * diagonal ![a,b,c,d])
    (f g : V4 K) (p q r s : K)
    (first : f ᵥ* Y = p • f + q • g)
    (second : g ᵥ* Y = r • f + s • g)
    (onto : ∀ u v : K, ∃ w, f ⬝ᵥ w = u ∧ g ⬝ᵥ w = v) :
    let u := P.val *ᵥ ![1,x,0,y]
    let v := P.val *ᵥ ![0,y,1,z]
    (f ⬝ᵥ u)*(g ⬝ᵥ v) - (f ⬝ᵥ v)*(g ⬝ᵥ u) ≠ 0 := by
  have h (l : V4 K) (m n : K) (e : l ᵥ* Y = m • f + n • g) (i : Fin 4) :
      (l ᵥ* P.val) i * ![a,b,c,d] i = m*(f ᵥ* P.val) i + n*(g ᵥ* P.val) i := by
    rw [← vecMul_diagonal,vecMul_vecMul,← inter,← vecMul_vecMul,e,add_vecMul,
      smul_vecMul,smul_vecMul]
    rfl
  have surj : ∀ u v : K, ∃ w, (f ᵥ* P.val) ⬝ᵥ w = u ∧ (g ᵥ* P.val) ⬝ᵥ w = v := by
    intro u v
    obtain ⟨w,l,t⟩ := onto u v
    refine ⟨(↑P⁻¹ : M4 K) *ᵥ w,?_⟩
    rw [← dotProduct_mulVec,← dotProduct_mulVec,mulVec_mulVec]
    simpa using And.intro l t
  dsimp only
  simp only [dotProduct_mulVec]
  exact high_plane_rank ha hb hc hd pair distinct good _ _ p q r s
    (h f p q first) (h g r s second) surj

/-- One completed family of pair and triple readings fixes a frame
before any of the local quotients are chosen. All primitive high-plane
tests in this frame use that same P. -/
theorem adelic_rank (F : DisplayedFiniteAdelicCompletionFamily)
    (valid : F.Valid) (sep : F.HasSeparatingPlace) (θ : K)
    (A B : Fin 16 → M4 K) (good : (gram A).det ≠ 0)
    (pair : ∀ i j, sameReading F θ (gram A i j) (gram B i j))
    (triple : ∀ i j k, sameReading F θ (probes A (A i*A j) k) (probes B (B i*B j) k))
    (invert : ∀ i, IsUnit (A i)) (S T : M4 K)
    (s : IsUnit S) (t : IsUnit T) (μ : Fin 16 → K)
    (left : ∀ i, (A i)ᵀ * S * A i = μ i • S)
    (right : ∀ i, (B i)ᵀ * T * B i = μ i • T) :
    ∃ (P : (M4 K)ˣ) (scale : K), scale ≠ 0 ∧ P.valᵀ*T*P.val = scale • S ∧
      ∀ a b c d x y z : K, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → a*b=c*d →
        Function.Injective (![a^2,b^2,c^2,d^2] : Fin 4 → K) → x*y*z*(x*z-y^2) ≠ 0 →
        ∀ Y : M4 K, (∀ i, sameReading F θ (probes A (diagonal ![a,b,c,d]) i)
          (probes B Y i)) →
        ∀ (f g : V4 K) (p q r s : K), f ᵥ* Y = p • f + q • g →
          g ᵥ* Y = r • f + s • g →
          (∀ u v : K, ∃ w, f ⬝ᵥ w = u ∧ g ⬝ᵥ w = v) →
          let u := P.val *ᵥ ![1,x,0,y]
          let v := P.val *ᵥ ![0,y,1,z]
          (f ⬝ᵥ u)*(g ⬝ᵥ v) - (f ⬝ᵥ v)*(g ⬝ᵥ u) ≠ 0 := by
  obtain ⟨P,m,nz,form,_,inter⟩ := adelic_frame F valid sep θ A B (by decide)
    good pair triple invert S T s t μ left right
  refine ⟨P,m,nz,form,?_⟩
  intro a b c d x y z ha hb hc hd e distinct openPlane Y eq
  exact transported_rank ha hb hc hd e distinct openPlane P Y (inter _ _ eq)

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison
