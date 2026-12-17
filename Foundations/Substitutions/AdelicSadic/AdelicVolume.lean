/- Ravel Project, various models
On the joint real and finite space the determinant cancels exactly.
This is the volume change used in the common-matrix argument of Dan Rust. -/
import Foundations.Substitutions.AdelicSadic.InternalHaar
namespace PisotSpec.AdelicSadic
open Matrix MeasureTheory TopologicalSpace
open scoped ENNReal
noncomputable section
variable {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
attribute [local instance] discrete_residue

abbrev Ambient := (Fin d → ℝ) × Internal M
def adelicVolume (det : M.det ≠ 0) : Measure (Ambient M) :=
  volume.prod (internalHaar M det)

def realPower (k : ℕ) := (Int.castRingHom ℝ).mapMatrix (M^k)
def expand (k : ℕ) : Ambient M → Ambient M :=
  Prod.map (Matrix.toLin' (realPower M k)) (act M k)

theorem real_det (k : ℕ) : (realPower M k).det = (M.det : ℝ)^k := by
  rw [realPower,← RingHom.map_det,det_pow,map_pow]; rfl

theorem real_nonsingular (det : M.det ≠ 0) (k : ℕ) : (realPower M k).det ≠ 0 := by
  rw [real_det]
  exact pow_ne_zero _ (by exact_mod_cast det)

theorem expand_embedding (det : M.det ≠ 0) (k : ℕ) : MeasurableEmbedding (expand M k) := by
  have := compact_internal M det
  refine MeasurableEmbedding.prodMap
    (Continuous.measurableEmbedding (LinearMap.continuous_of_finiteDimensional _) ?_)
    ((continuous_act M k).isClosedEmbedding (act_injective M det k)).measurableEmbedding
  exact Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (real_nonsingular M det k)))

theorem expand_volume (det : M.det ≠ 0) (k : ℕ) (s : Set (Ambient M)) :
    adelicVolume M det (expand M k '' s) = adelicVolume M det s := by
  let f := Matrix.toLin' (realPower M k)
  have emb := expand_embedding M det k
  have e : adelicVolume M det = (adelicVolume M det).comap (expand M k) := by
    apply Measure.prod_eq
    intro u v _ _
    have img : expand M k '' (u ×ˢ v) = (f '' u) ×ˢ (act M k '' v) := by
      ext ⟨x,y⟩
      constructor
      · rintro ⟨⟨z,t⟩,⟨hz,ht⟩,h⟩
        exact ⟨⟨z,hz,congrArg Prod.fst h⟩,⟨t,ht,congrArg Prod.snd h⟩⟩
      · rintro ⟨⟨z,hz,rfl⟩,⟨t,ht,rfl⟩⟩
        exact ⟨(z,t),⟨hz,ht⟩,rfl⟩
    rw [emb.comap_apply,img,adelicVolume,Measure.prod_prod,act_haar,
      Measure.addHaar_image_linearMap]
    have abs : ENNReal.ofReal |LinearMap.det f| = (↑(M.det.natAbs^k) : ℝ≥0∞) := by
      rw [LinearMap.det_toLin',real_det,abs_pow,← Int.cast_abs]
      rw [← Int.natCast_natAbs,Int.cast_natCast,ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast,Nat.cast_pow]
    have non : (↑(M.det.natAbs ^ k) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (pow_ne_zero k (Int.natAbs_ne_zero.mpr det))
    rw [abs,mul_mul_mul_comm,ENNReal.mul_inv_cancel non (by simp),one_mul]
  exact (emb.comap_apply _ s).symm.trans (congrArg (fun μ : Measure (Ambient M) => μ s) e.symm)
end
end PisotSpec.AdelicSadic
