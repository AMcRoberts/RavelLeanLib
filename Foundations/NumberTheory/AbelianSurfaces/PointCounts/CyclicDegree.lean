import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicInverse

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti
open Foundations.Logic.Survival NumberField RamanujanBound.Statement Filter
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {n : ℕ} {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S
local notation "G" => GL (Fin n) 𝔸[ℚ]
local notation "P" => LocalHecke.Prime

open private val_det_glK val_det_glHecke from Foundations.NumberTheory.AbelianSurfaces.PointCounts.CuspidalSurvival

def degAt (p : P) (g : G) : ℤ := ord p (pr p g).val.det

theorem deg_mul (p : P) (g h : G) : degAt p (g*h) = degAt p g + degAt p h := by
  have e : pr p (g*h) = pr p g * pr p h := by unfold pr; rw [map_mul,map_mul]
  rw [degAt,e,Units.val_mul,Matrix.det_mul]
  exact ord_mul p (pr p g).det.ne_zero (pr p h).det.ne_zero

theorem deg_clear (p : P) (g : G) :
    ord p (algebraMap ℚ (LocalField p) (intFactor (finite n g)).det.val) + degAt p g = 0 := by
  let γ := intFactor (finite n g)
  have h : finite n (ratAdele n γ * g) ∈ integralLevelGL n := by
    rw [map_mul,finite_ratAdele]
    exact intFactor_spec _
  have z : degAt p (ratAdele n γ * g) = 0 := by
    unfold degAt
    exact (val_eq_one_iff_ord_zero p (pr p _).det.ne_zero).mp
      (val_det_glK (w:=p) ⟨_,h p⟩)
  have d : (pr p (ratAdele n γ)).val.det = algebraMap ℚ (LocalField p) γ.det.val := by
    unfold pr
    rw [finite_ratAdele]
    exact ((algebraMap ℚ (LocalField p)).map_det γ.val).symm
  rw [deg_mul,degAt,d] at z
  exact z

theorem ht_clear (g : G) (h : arch n g = 1) :
    ht g = |((intFactor (finite n g)).det.val : ℝ)| := by
  let γ := intFactor (finite n g)
  have hi : finite n (ratAdele n γ * g) ∈ integralLevelGL n := by
    rw [map_mul,finite_ratAdele]
    exact intFactor_spec _
  have v := ht_compact _ hi
  rw [ht_mul,ht_rat,one_mul,map_mul,arch_ratAdele,h,mul_one,(rat_det γ).1] at v
  exact v

theorem deg_eq (p : P) (g h : G) (a : arch n g = 1) (b : arch n h = 1)
    (e : ht g = ht h) : degAt p g = degAt p h := by
  rw [ht_clear _ a,ht_clear _ b] at e
  have d := deg_clear p g
  have f := deg_clear p h
  rcases abs_eq_abs.mp e with he|he
  · rw [Rat.cast_injective (α:=ℝ) he] at d
    exact add_left_cancel (d.trans f.symm)
  rw [← Rat.cast_neg] at he
  rw [Rat.cast_injective (α:=ℝ) he,map_neg,ord,Valuation.map_neg] at d
  exact add_left_cancel (d.trans f.symm)

variable (t : P → ℂˣ)

def factor (g : G) : ℂˣ := ∏ᶠ p, t p ^ degAt p g

theorem factor_finite (g : G) :
    (Function.mulSupport (fun p => t p ^ degAt p g)).Finite := by
  apply Filter.eventually_cofinite.mp
  filter_upwards [projGLAt_eventually_glK (finite n g)] with p hp
  have z : degAt p g = 0 :=
    (val_eq_one_iff_ord_zero p (pr p g).det.ne_zero).mp (val_det_glK (w:=p) ⟨_,hp⟩)
  rw [z,zpow_zero]

theorem factor_mul (g h : G) : factor t (g*h) = factor t g * factor t h := by
  unfold factor
  simp_rw [deg_mul,_root_.zpow_add]
  exact finprod_mul_distrib (factor_finite t g) (factor_finite t h)

theorem factor_one : factor t (1:G) = 1 := by
  apply mul_left_cancel (a:=factor t (1:G))
  rw [← factor_mul,one_mul,mul_one]

theorem factor_inv (g : G) : factor t g⁻¹ = (factor t g)⁻¹ := by
  apply mul_left_cancel (a:=factor t g)
  rw [← factor_mul,mul_inv_cancel,factor_one,mul_inv_cancel]

theorem factor_sheet (r : Rows) (k : glK r.p n) :
    factor t (matrixAt r.p (k.val * glHecke r.p n r.j)) = t r.p ^ r.j := by
  let x := matrixAt r.p (k.val * glHecke r.p n r.j)
  have entry : degAt r.p x = (r.j : ℤ) := by
    unfold degAt pr x
    rw [matrix_at,projGLAt_embedGLAt_same,ord,Units.val_mul,Matrix.det_mul,map_mul,
      val_det_glK k,one_mul,val_det_glHecke r.j r.hj,WithZero.log_exp,neg_neg]
  refine (finprod_eq_single (fun p => t p ^ degAt p x) r.p ?_).trans ?_
  · intro p ne
    unfold degAt pr x
    rw [matrix_at,projGLAt_embedGLAt_ne n ne,Units.val_one,det_one,ord_one,zpow_zero]
  rw [entry,zpow_natCast]

theorem interpolate (F : Finset G) (ha : ∀ g ∈ F, arch n g = 1) :
    ∃ f : ℝ → ℂ, Continuous f ∧ (∃ B, ∀ z, ‖f z‖ ≤ B) ∧
      ∀ g ∈ F, f (ht g) = (factor t g : ℂ) := by
  let E := F.image ht
  have pts (z : ↥E) : ∃ g ∈ F, ht g = z.val := Finset.mem_image.mp z.property
  choose g hg hgt using pts
  have bumps (z : ↥E) : ∃ f : C(ℝ,ℝ), Set.EqOn f 0 (↑(E.erase z.val) : Set ℝ) ∧
      Set.EqOn f 1 {z.val} ∧ ∀ x, f x ∈ Set.Icc (0:ℝ) 1 := by
    apply exists_continuous_zero_one_of_isClosed (E.erase z.val).finite_toSet.isClosed isClosed_singleton
    exact Set.disjoint_singleton_right.mpr (Finset.notMem_erase _ _)
  choose b off on inside using bumps
  let v (z : ↥E) := (factor t (g z) : ℂ)
  refine ⟨fun x => ∑ z : ↥E, (b z x : ℂ) * v z,?_,⟨∑ z : ↥E, ‖v z‖,fun x => ?_⟩,?_⟩
  · exact continuous_finsetSum _ fun z _ =>
      (Complex.continuous_ofReal.comp (b z).continuous).mul continuous_const
  · apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro z _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inside z x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (inside z x).2
  intro a h
  let z : ↥E := ⟨ht a,Finset.mem_image.mpr ⟨a,h,rfl⟩⟩
  dsimp only
  rw [Finset.sum_eq_single z]
  · have one : b z (ht a) = 1 := on z (Set.mem_singleton _)
    have same : factor t (g z) = factor t a := by
      unfold factor
      exact finprod_congr fun p => congrArg (fun d : ℤ => t p ^ d)
        (deg_eq p _ _ (ha _ (hg z)) (ha _ h) (hgt z))
    rw [one,Complex.ofReal_one,one_mul]
    exact congrArg Units.val same
  · intro y _ ne
    have zero : b y (ht a) = 0 := off y (Finset.mem_erase.mpr
      ⟨fun e => ne (Subtype.ext e.symm),z.property⟩)
    rw [zero,Complex.ofReal_zero,zero_mul]
  simp
#print axioms interpolate
#print axioms ht_unip
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
