/- Ravel Project, various models
Uniform contraction of the opposite root group in an adelic cell. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PackedVolume
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ExpandingRadical
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open Matrix Betti NumberField InfinitePlace.Completion Set Topology
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : InfinitePlace F} (hv : v.IsReal)

omit [NumberField F] in
theorem localized_cont : Continuous (localized hv) := by
  have e : Continuous (insertReal hv) := by
    apply (isometry_extensionEmbeddingOfIsReal hv).isEmbedding.continuous_iff.mpr
    have h : extensionEmbeddingOfIsReal hv ∘ insertReal hv = id :=
      funext (insertReal hv).symm_apply_apply
    rw [h]; exact continuous_id
  apply continuous_pi
  intro w
  by_cases h : w = v
  · subst w; simp only [localized]; exact e
  · simp only [localized,dif_neg h]; exact continuous_const

theorem root_cont : Continuous (fun p : ℝ × ℝ × ℝ => localRoot hv p.1 p.2.1 p.2.2) := by
  have c := localized_cont hv
  have mk (x y z : ℝ × ℝ × ℝ → InfiniteAdeleRing F)
      (a : Continuous x) (b : Continuous y) (d : Continuous z) :
      Continuous (fun t => rootMatrix (x t) (y t) (z t)) := by
    apply continuous_matrix
    intro i j
    cases i <;> cases j <;> rename_i i j <;> fin_cases i <;> fin_cases j <;>
      simp only [rootMatrix,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
        fromBlocks_apply₂₁,fromBlocks_apply₂₂] <;> first | exact a | exact b | exact d | exact b.neg | exact continuous_const
  refine Continuous.prodMk ?_ continuous_const
  apply Continuous.subtype_mk
  refine Continuous.prodMk ?_ continuous_const
  apply Units.continuous_iff.mpr
  have x := c.comp (continuous_fst (X := ℝ) (Y := ℝ × ℝ))
  have y := c.comp (continuous_fst.comp (continuous_snd (X := ℝ) (Y := ℝ × ℝ)))
  have z := c.comp (continuous_snd.comp (continuous_snd (X := ℝ) (Y := ℝ × ℝ)))
  exact ⟨mk _ _ _ x y z,mk _ _ _ x.neg y.neg z.neg⟩

def reverseRoot (x y z : ℝ) : Global F :=
  let J : Global F := (turn (InfiniteAdeleRing F),1)
  J * localRoot hv x y z * J⁻¹

theorem reverse_cont :
    Continuous (fun p : ℝ × ℝ × ℝ => reverseRoot hv p.1 p.2.1 p.2.2) :=
  (continuous_const.mul (root_cont hv)).mul continuous_const

theorem inverse_root_scale (n : ℕ) (hn : 1 ≤ n) (x y z : ℝ) :
    let a := expand hv (Real.log n)
    a⁻¹ * localRoot hv x y z * a = localRoot hv (x/n) (y/n) (z/(n:ℝ)^2) := by
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := local_scale hv n hn (x/n) (y/n) (z/(n:ℝ)^2)
  dsimp only at h ⊢
  rw [mul_div_cancel₀ _ pos.ne',mul_div_cancel₀ _ pos.ne',
    mul_div_cancel₀ _ (pow_ne_zero 2 pos.ne')] at h
  rw [← h]; group

theorem opposite_scale (n : ℕ) (hn : 1 ≤ n) (x y z : ℝ) :
    let a := expand hv (Real.log n)
    a * reverseRoot hv x y z * a⁻¹ = reverseRoot hv (x/n) (y/n) (z/(n:ℝ)^2) := by
  let J : Global F := (turn (InfiniteAdeleRing F),1)
  let a := expand hv (Real.log n)
  have e : J * a⁻¹ = a * J := by
    have h := flip_real hv (-Real.log n)
    rw [neg_neg,expand_neg] at h
    exact h
  have i : a * J⁻¹ = J⁻¹ * a⁻¹ := by
    have q := congrArg Inv.inv e
    simpa only [_root_.mul_inv_rev,inv_inv] using q
  change a * (J * localRoot hv x y z * J⁻¹) * a⁻¹ =
    J * localRoot hv (x/n) (y/n) (z/(n:ℝ)^2) * J⁻¹
  rw [← inverse_root_scale hv n hn]
  change _ = J * (a⁻¹ * localRoot hv x y z * a) * J⁻¹
  simp only [← mul_assoc]
  rw [← e,mul_assoc _ a J⁻¹,i,← mul_assoc]

def centralPatch (S : Set (Global F)) :=
  {g ∈ S | ∀ t, g * expand hv t = expand hv t * g}

def oppositePatch (S : Set (Global F)) :=
  thick (reverseRoot hv) (centralPatch hv S)

theorem contracted (S : Set (Global F)) (n : ℕ) (hn : 1 ≤ n) (k : Global F)
    (hk : k ∈ oppositePatch hv S) :
    let a := expand hv (Real.log n)
    a*k*a⁻¹ ∈ oppositePatch hv S := by
  obtain ⟨x,y,z,⟨hx,hy,hz⟩,g,hg,rfl⟩ := hk
  have div (x t : ℝ) (h : |x| ≤ 1) (ht : 1 ≤ t) : |x/t| ≤ 1 := by
    rw [abs_div,abs_of_pos (lt_of_lt_of_le zero_lt_one ht)]
    exact (div_le_one (by linarith)).mpr (h.trans ht)
  have b : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨x/n,y/n,z/(n:ℝ)^2,⟨div _ _ hx b,div _ _ hy b,div _ _ hz (one_le_pow₀ b)⟩,
    g,hg,?_⟩
  rw [← opposite_scale hv n hn]
  let t := expand hv (Real.log n)
  have e : Commute g t := hg.2 (Real.log n)
  change t * (reverseRoot hv x y z * g) * t⁻¹ = t * reverseRoot hv x y z * t⁻¹ * g
  rw [← mul_assoc,mul_assoc _ g _,e.inv_right.eq,← mul_assoc]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
