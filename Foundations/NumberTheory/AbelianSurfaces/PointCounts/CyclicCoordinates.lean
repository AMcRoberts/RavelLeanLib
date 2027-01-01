import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicUnits
namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places NumberField RamanujanBound.Statement
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {n : ℕ} {S : Finset LocalHecke.Prime}
local notation "G" => GL (Fin n) 𝔸[ℚ]
def pr (p : LocalHecke.Prime) (g : G) := projGLAt n p (finite n g)

theorem commute_at (p : LocalHecke.Prime) (g : G) (h : pr p g = 1) (a : LocalGL p n) :
    matrixAt p a * g = g * matrixAt p a := by
  have ea : arch n (matrixAt p a * g) = arch n (g * matrixAt p a) := by
    rw [map_mul,map_mul,arch_one,one_mul,mul_one]
  have ef : finite n (matrixAt p a * g) = finite n (g * matrixAt p a) := by
    rw [map_mul,map_mul,matrix_at]
    apply finite_slide
    unfold pr at h
    rw [h,mul_one,one_mul]
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact Prod.ext (Scalar.Cusp.ratInfRingEquiv.injective
    (congrFun (congrFun (congrArg (fun a => a.val) ea) i) j))
    (congrFun (congrFun (congrArg (fun a => a.val) ef) i) j)

theorem move_sheets (r : HeckeConstraint n S) (a : G) (h : pr r.p a = 1)
    (φ : space n) : sheets r (transport a φ) = transport a (sheets r φ) := by
  apply Subtype.ext
  funext g
  change (sheets r (transport a φ)).val g = (sheets r φ).val (g*a)
  rw [read_sheets,read_sheets]
  let _ := localSheetsGLFintype r.p n r.j r.hj
  apply Finset.sum_congr rfl
  intro s _
  let b := s.out.val * glHecke r.p n r.j
  change φ.val (g * matrixAt r.p b * a) = φ.val (g * a * matrixAt r.p b)
  rw [mul_assoc,commute_at _ _ h,mul_assoc]

variable [NeZero n] (w : LocalHecke.Prime)

def Quiet (k : G) := arch n k = 1 ∧ finite n k ∈ integralLevelGL n ∧ pr w k = 1

theorem seed_fixed (k : G) (h : Quiet w k) (g : G) : form w (g*k) = form w g := by
  let γ := intFactor (finite n g)
  have good : ratFinite n γ * finite n (g*k) ∈ integralLevelGL n := by
    rw [map_mul,← mul_assoc]
    exact (integralLevelGL n).mul_mem (intFactor_spec _) h.2.1
  have eq : arch n (g*k) = arch n g := by rw [map_mul,h.1,mul_one]
  unfold form
  rw [glAdelicExtend_eq_of_clear (chart_left w) good,eq,
    glAdelicExtend_eq_of_clear (chart_left w) (intFactor_spec (finite n g))]
  unfold chart
  split
  · unfold localValue
    have away := h.2.2
    unfold pr at away
    dsimp only
    rw [map_mul (finite n),← mul_assoc (ratFinite n γ),← mul_assoc _ _ (finite n k),
      map_mul (projGLAt n w) _ (finite n k),away,mul_one]
  rfl

def cleared (g : G) := ratAdele n (intFactor (finite n g)) * g
omit [NeZero n] in
theorem as_sum (r : HeckeConstraint n S) (φ : space n) (h : IsUnramified r.p φ.val) (g : G) :
    ∑ᶠ y ∈ MulAction.orbit (maximalCompact n r.p)
      (QuotientGroup.mk (heckeMatrix r.ϖ r.j) : LocalGL r.p n ⧸ maximalCompact n r.p),
      φ.val (g * matrixAt r.p y.out) = (sheets r φ).val g := by
  let _ := localSheetsGLFintype r.p n r.j r.hj
  let f := fun a : LocalGL r.p n => φ.val (g * matrixAt r.p a)
  have right (a b : LocalGL r.p n) (hb : b ∈ glK r.p n) : f (a*b) = f a := by
    unfold f
    rw [map_mul,← mul_assoc,h b (by rw [compact_eq]; exact hb)]
  rw [compact_eq,uniformizer_eq _ n r.ϖ r.hϖ r.j,read_sheets]
  exact orbit_sum (glK r.p n) (glHecke r.p n r.j) f right

end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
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

open private unipotent_det_one det_mem_intSubring_of_integralLevelGL continuous_arch continuous_finite
  from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport


def ht (g : G) : ℝ := |(arch n g).det.val| * finiteIdeleNorm ℚ (finite n g).det

theorem ht_mul (a b : G) : ht (a*b) = ht a * ht b := by
  unfold ht
  simp only [map_mul,Units.val_mul,abs_mul]
  exact mul_mul_mul_comm _ _ _ _

theorem ht_cont : Continuous (ht (n:=n)) := by
  have a : Continuous (fun g : G => (arch n g).det.val) :=
    (Units.continuous_val.comp continuous_arch).matrix_det
  have f : Continuous (fun g : G => (finite n g).det) := by
    rw [Units.isInducing_embedProduct.continuous_iff]
    exact Continuous.prodMk ((Units.continuous_val.comp continuous_finite).matrix_det)
      (MulOpposite.continuous_op.comp ((Units.continuous_val.comp
        (continuous_finite.inv)).matrix_det))
  exact a.abs.mul ((finiteIdeleNorm_continuous ℚ).comp f)

theorem rat_det (γ : GL (Fin n) ℚ) :
    (ratArch n γ).det.val = (γ.det.val : ℝ) ∧
    (ratFinite n γ).det = Units.map (algebraMap ℚ 𝔸ᶠ[ℚ]).toMonoidHom γ.det := by
  constructor
  · exact ((algebraMap ℚ ℝ).map_det γ.val).symm
  · exact Units.ext ((algebraMap ℚ 𝔸ᶠ[ℚ]).map_det γ.val).symm

theorem ht_rat (γ : GL (Fin n) ℚ) : ht (ratAdele n γ) = 1 := by
  have eq : Algebra.norm ℚ γ.det.val = γ.det.val := congrArg (fun f : ℚ →* ℚ => f γ.det.val) (Algebra.norm_self ℚ)
  rw [ht,arch_ratAdele,finite_ratAdele,(rat_det γ).1,(rat_det γ).2,
    finiteIdeleNorm_algebraMap]
  change |(γ.det.val : ℝ)| * ((|(Algebra.norm ℚ) γ.det.val|⁻¹ : ℚ) : ℝ) = 1
  rw [eq,Rat.cast_inv,Rat.cast_abs]
  exact mul_inv_cancel₀ (abs_ne_zero.mpr (Rat.cast_ne_zero.mpr γ.det.ne_zero))

theorem ht_compact (g : G) (h : finite n g ∈ integralLevelGL n) :
    ht g = |(arch n g).det.val| := by
  obtain ⟨v,u⟩ := det_mem_intSubring_of_integralLevelGL h
  rw [ht,finiteIdeleNorm_eq_one_of_int ℚ v u,mul_one]

theorem ht_away (p : P) (k : LocalGL p n) (hk : k ∈ maximalCompact n p) :
    ht (matrixAt p k) = 1 := by
  rw [compact_eq] at hk
  have h : finite n (matrixAt p k) ∈ integralLevelGL n := by
    rw [matrix_at]
    exact (embedIntegralGL n p ⟨k,hk⟩).property
  rw [ht_compact _ h,arch_one,map_one,Units.val_one,abs_one]

theorem ht_unip (k : ℕ) (x : Fin n → Fin n → 𝔸[ℚ]) : ht (unipotent k x) = 1 := by
  have h {R : Type} [CommRing R] (f : 𝔸[ℚ] →+* R) :
      (GeneralLinearGroup.map f (unipotent k x)).det = 1 := by
    apply Units.ext
    change (f.mapMatrix (unipotent k x).val).det = 1
    rw [← f.map_det,show (unipotent k x).val.det = 1 from
      congrArg (fun a => a.val) (unipotent_det_one k x),map_one]
  have ha : (arch n (unipotent k x)).det = 1 := h ATG.Phase.inf
  have hf : (finite n (unipotent k x)).det = 1 := h (RingHom.snd (InfiniteAdeleRing ℚ) 𝔸ᶠ[ℚ])
  rw [ht,ha,hf,map_one,Units.val_one,abs_one,mul_one]

end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
