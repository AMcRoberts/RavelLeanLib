import Foundations.Substitutions.Model.ParityAlgebra
import Mathlib.Analysis.InnerProductSpace.ProdL2

namespace Foundations.Substitutions.Model

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable def parityScale : ℝ := Real.sqrt 2/2

theorem parityScale_nonnegative : 0 ≤ parityScale := by unfold parityScale; positivity

theorem parityScale_square : 2*parityScale^2=1 := by
  unfold parityScale
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem parityScale_complex_square : (2:ℂ)*(parityScale:ℂ)*(parityScale:ℂ)=1 := by
  have scalar := congrArg Complex.ofReal parityScale_square
  simpa [pow_two,mul_assoc] using scalar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

noncomputable def normalizedParityLinear : Module.End ℂ (E × E) where
  toFun x := ((parityScale:ℂ) • (x.1+x.2),(parityScale:ℂ) • (x.1-x.2))
  map_add' x y := by ext <;> simp [smul_add,smul_sub] <;> module
  map_smul' c x := by ext <;> simp [smul_add,smul_sub,smul_smul] <;> module

theorem normalizedParity_involutive (x : E × E) :
    normalizedParityLinear (normalizedParityLinear x)=x := by
  apply Prod.ext
  · change (parityScale:ℂ) • ((parityScale:ℂ) • (x.1+x.2)+
        (parityScale:ℂ) • (x.1-x.2))=x.1
    calc
      _ = ((2:ℂ)*(parityScale:ℂ)*(parityScale:ℂ)) • x.1 := by module
      _ = _ := by rw [parityScale_complex_square,one_smul]
  · change (parityScale:ℂ) • ((parityScale:ℂ) • (x.1+x.2)-
        (parityScale:ℂ) • (x.1-x.2))=x.2
    calc
      _ = ((2:ℂ)*(parityScale:ℂ)*(parityScale:ℂ)) • x.2 := by module
      _ = _ := by rw [parityScale_complex_square,one_smul]

noncomputable def normalizedParityEquiv : (E × E) ≃ₗ[ℂ] (E × E) :=
  LinearEquiv.ofInvolutive normalizedParityLinear normalizedParity_involutive

/-- The normalized parity basis is unitary for the Hilbert direct sum,
not for the default maximum norm on an ordinary product. -/
noncomputable def parityUnitary : WithLp 2 (E × E) ≃ₗᵢ[ℂ] WithLp 2 (E × E) where
  __ := normalizedParityEquiv.withLpCongr 2
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖WithLp.toLp 2 ((parityScale:ℂ) • (x.fst+x.snd),
      (parityScale:ℂ) • (x.fst-x.snd))‖^2=‖x‖^2
    rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst,WithLp.toLp_snd,norm_smul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg parityScale_nonnegative]
    calc
      _ = parityScale^2*(‖x.fst+x.snd‖^2+‖x.fst-x.snd‖^2) := by ring
      _ = parityScale^2*(2*(‖x.fst‖^2+‖x.snd‖^2)) := by rw [parallelogram_law_with_norm ℂ]
      _ = (2*parityScale^2)*(‖x.fst‖^2+‖x.snd‖^2) := by ring
      _ = _ := by rw [parityScale_square,one_mul]

theorem parityUnitary_intertwines (R S : Module.End ℂ E) (x : WithLp 2 (E × E)) :
    parityUnitary (WithLp.toLp 2 (pairedAction R S x.ofLp))=
      WithLp.toLp 2 (parityDiagonal R S (parityUnitary x).ofLp) := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> simp [parityUnitary,normalizedParityEquiv,normalizedParityLinear,
    pairedAction,parityDiagonal,map_add,map_sub,map_smul,smul_add,smul_sub] <;> module

end Foundations.Substitutions.Model
