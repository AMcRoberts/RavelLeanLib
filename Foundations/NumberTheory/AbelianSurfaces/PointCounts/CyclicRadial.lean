import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicUnitOrbit

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places
open NumberField RamanujanBound.Statement
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {n : ℕ}
local notation "G" => GL (Fin n) 𝔸[ℚ]

open private archEmbed arch_archEmbed finite_archEmbed continuous_archEmbed from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport

theorem joint {x y : G} (a : arch n x = arch n y) (b : finite n x = finite n y) : x = y := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact Prod.ext (Scalar.Cusp.ratInfRingEquiv.injective
    (congrFun (congrFun (congrArg (fun a => a.val) a) i) j))
    (congrFun (congrFun (congrArg (fun a => a.val) b) i) j)

theorem ht_pos (g : G) : 0 < ht g := by
  have h : finite n (cleared g) ∈ integralLevelGL n := by
    rw [cleared,map_mul,finite_ratAdele]
    exact intFactor_spec _
  have v := ht_compact _ h
  unfold cleared at v
  rw [ht_mul,ht_rat,one_mul] at v
  rw [v]
  exact abs_pos.mpr (Units.ne_zero _)

def radius (g : G) : ℝˣ :=
  Units.mk0 (ht g ^ (n⁻¹ : ℝ)) (Real.rpow_pos_of_pos (ht_pos g) _).ne'

theorem radius_cont : Continuous (radius (n:=n)) := by
  have c : Continuous (fun g : G => ht g ^ (n⁻¹ : ℝ)) :=
    ht_cont.rpow_const (fun g => Or.inl (ht_pos g).ne')
  rw [Units.continuous_iff]
  exact ⟨c,c.inv₀ (fun g => (Real.rpow_pos_of_pos (ht_pos g) _).ne')⟩

theorem radius_mul (a b : G) : radius (a*b) = radius a * radius b := by
  apply Units.ext
  change ht (a*b) ^ (n⁻¹ : ℝ) = ht a ^ (n⁻¹ : ℝ) * ht b ^ (n⁻¹ : ℝ)
  rw [ht_mul,Real.mul_rpow (ht_pos a).le (ht_pos b).le]

theorem radius_one {g : G} (h : ht g = 1) : radius g = 1 := by
  apply Units.ext
  change ht g ^ (n⁻¹ : ℝ) = 1
  rw [h,Real.one_rpow]

def dilation (n : ℕ) (t : ℝˣ) : GL (Fin n) 𝔸[ℚ] :=
  archEmbed (GeneralLinearGroup.scalar (Fin n) t)

theorem dilation_cont : Continuous (dilation n) := by
  apply continuous_archEmbed.comp
  rw [Units.continuous_iff]
  constructor
  · apply continuous_matrix
    intro i j
    change Continuous (fun t : ℝˣ => (Matrix.diagonal fun _ : Fin n => t.val) i j)
    by_cases eq : i = j
    · subst j
      simp only [diagonal_apply_eq]
      exact Units.continuous_val
    simp only [diagonal_apply_ne _ eq]
    exact continuous_const
  apply continuous_matrix
  intro i j
  change Continuous (fun t : ℝˣ => (Matrix.diagonal fun _ : Fin n => t.inv) i j)
  by_cases eq : i = j
  · subst j
    simp only [diagonal_apply_eq]
    exact (Units.continuous_iff.mp continuous_id).2
  simp only [diagonal_apply_ne _ eq]
  exact continuous_const

theorem dilation_mul (a b : ℝˣ) : dilation n (a*b) = dilation n a * dilation n b := by
  apply joint
  · simp only [dilation,map_mul,arch_archEmbed]
  simp only [dilation,map_mul,finite_archEmbed,one_mul]

theorem dilation_one : dilation n 1 = 1 := by
  apply joint
  · rw [dilation,arch_archEmbed,map_one,map_one]
  rw [dilation,finite_archEmbed,map_one]

theorem dilation_central (t : ℝˣ) (g : G) :
    dilation n t * g = g * dilation n t := by
  apply joint
  · rw [map_mul,map_mul,dilation,arch_archEmbed,GeneralLinearGroup.scalar_commute]
  rw [map_mul,map_mul,dilation,finite_archEmbed,one_mul,mul_one]

theorem radius_dilation (hn : 0 < n) (t : ℝˣ) (pos : 0 < t.val) : radius (dilation n t) = t := by
  have h : finite n (dilation n t) ∈ integralLevelGL n := by
    rw [dilation,finite_archEmbed]
    exact (integralLevelGL n).one_mem
  apply Units.ext
  change ht (dilation n t) ^ (n⁻¹ : ℝ) = t.val
  rw [ht_compact _ h,dilation,arch_archEmbed,GeneralLinearGroup.det_scalar,
    Fintype.card_fin,Units.val_pow_eq_pow_val,abs_of_pos (pow_pos pos _),
    Real.pow_rpow_inv_natCast pos.le hn.ne']

def radial (φ : space n) : space n :=
  ⟨fun g => φ.val (g * dilation n (radius g)⁻¹),by
    obtain ⟨cont,⟨C,bound⟩,left,cusp⟩ := φ.property
    refine ⟨cont.comp (continuous_id.mul (dilation_cont.comp radius_cont.inv)),
      ⟨C,fun _ => bound _⟩,fun γ g => ?_,?_⟩
    · dsimp only
      rw [radius_mul,radius_one (ht_rat γ),one_mul,mul_assoc,left]
    intro meas borel μ haar k lo hi g
    simp only [radius_mul,radius_one (ht_unip _ _),one_mul,mul_assoc]
    exact cusp μ k lo hi _⟩

theorem radial_one (φ : space n) : (radial φ).val 1 = φ.val 1 := by
  have h : ht (1:G) = 1 := by simp [ht]
  change φ.val (1 * dilation n (radius (1:G))⁻¹) = _
  rw [radius_one h,inv_one,dilation_one,mul_one]

theorem radial_scale (hn : 0 < n) (φ : space n) (g : G) (t : ℝˣ) (pos : 0 < t.val) :
    (radial φ).val (g * dilation n t) = (radial φ).val g := by
  change φ.val (g * dilation n t * dilation n (radius (g * dilation n t))⁻¹) = _
  rw [radius_mul,radius_dilation hn t pos,_root_.mul_inv_rev,mul_assoc,
    ← dilation_mul,mul_inv_cancel_left]
  rfl

theorem radial_unit (φ : space n) (k : G) (h : ht k = 1)
    (fixed : ∀ g, φ.val (g*k) = φ.val g) (g : G) :
    (radial φ).val (g*k) = (radial φ).val g := by
  change φ.val (g * k * dilation n (radius (g*k))⁻¹) = _
  rw [radius_mul,radius_one h,mul_one,mul_assoc,← dilation_central,← mul_assoc,fixed]
  rfl

#print axioms radial_scale
#print axioms radial_unit
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
