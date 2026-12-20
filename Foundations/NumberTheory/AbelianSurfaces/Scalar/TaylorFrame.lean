/- Ravel Project, various models
The strict residual frame in prop:native-taylor-augmentation.
Lift matrix units and use one specified column of each transported
unit. No scalar root or division by the dimension is required. -/
import Mathlib
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Taylor
open Matrix
variable {R K n G : Type} [CommRing R] [Field K] [Fintype n] [DecidableEq n] [Group G]
abbrev Mat (n R : Type) := Matrix n n R

def coordinates (A : n × n → Mat n R) : Mat (n × n) R :=
  Matrix.of fun ij k => A k ij.1 ij.2

def combination (A : n × n → Mat n R) (v : n × n → R) := ∑ k, v k • A k

theorem coordinates_onto (A : n × n → Mat n R)
    (unit : IsUnit (coordinates A)) (X : Mat n R) : ∃ v, combination A v = X := by
  obtain ⟨v,h⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr unit
    (fun ij => X ij.1 ij.2)
  refine ⟨v,?_⟩
  ext i j
  simpa [coordinates,mulVec,dotProduct,combination,Matrix.sum_apply,mul_comm]
    using congrFun h (i,j)

theorem trace_separates (A : n × n → Mat n R) (unit : IsUnit (coordinates A))
    (X Y : Mat n R) (h : ∀ k, (X*A k).trace = (Y*A k).trace) : X = Y := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro M
  obtain ⟨v,rfl⟩ := coordinates_onto A unit M
  simp only [combination,Finset.mul_sum,mul_smul_comm,trace_sum,trace_smul,h]

/-- The scalar used for a matrix unit is an actual linear combination
of fixed group words, shared between the two representations. -/
def transported (σ : G →* Mat n R) (a : n × n → G) (v : n → n × n → R) (j : n) :=
  combination (σ ∘ a) (v j)

def columnFrame (σ : G →* Mat n R) (a : n × n → G) (v : n → n × n → R) (o : n) :
    Mat n R := Matrix.of fun i j => transported σ a v j i o

theorem transfer_trace (ρ σ : G →* Mat n R) (a : n × n → G) (v : n → n × n → R)
    (same : ∀ g, (ρ g).trace = (σ g).trace) (j : n) (g t : G) :
    (σ g * transported σ a v j * σ t).trace =
    (ρ g * transported ρ a v j * ρ t).trace := by
  simp only [transported,combination,Function.comp_apply,Finset.mul_sum,Finset.sum_mul,
    mul_smul_comm,smul_mul_assoc,trace_sum,trace_smul,← map_mul,same]

theorem frame_intertwines (ρ σ : G →* Mat n R) (a : n × n → G)
    (v : n → n × n → R) (o : n) (basis : IsUnit (coordinates (σ ∘ a)))
    (same : ∀ g, (ρ g).trace = (σ g).trace)
    (lifted : ∀ j, transported ρ a v j = Matrix.single j o 1) (g : G) :
    σ g * columnFrame σ a v o = columnFrame σ a v o * ρ g := by
  have col (j) : ρ g * transported ρ a v j = ∑ k, ρ g k j • transported ρ a v k := by
    simp only [lifted]
    ext i l
    by_cases hl : l = o
    · subst l; simp [Matrix.sum_apply,single,Matrix.mul_apply]
    · simp [Matrix.sum_apply,single,Matrix.mul_apply,Ne.symm hl]
  have pair (k) (t : G) : (transported σ a v k * σ t).trace =
      (transported ρ a v k * ρ t).trace := by
    simpa only [map_one,one_mul] using transfer_trace ρ σ a v same k 1 t
  have tr (j) : σ g * transported σ a v j = ∑ k, ρ g k j • transported σ a v k := by
    apply trace_separates _ basis
    intro k
    simp only [Function.comp_apply,transfer_trace ρ σ a v same,col,Finset.sum_mul,
      smul_mul_assoc,trace_sum,trace_smul,pair]
  ext i j
  have e := congrArg (fun X : Mat n R => X i o) (tr j)
  simpa only [columnFrame,Matrix.mul_apply,of_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,mul_comm] using e

theorem strict_frame (φ : R →+* K) (units : ∀ x, φ x ≠ 0 → IsUnit x)
    (ρ σ : G →* Mat n R) (a : n × n → G) (o : n)
    (basis : ((coordinates (ρ ∘ a)).map φ).det ≠ 0)
    (res : ∀ g, (ρ g).map φ = (σ g).map φ)
    (same : ∀ g, (ρ g).trace = (σ g).trace) :
    ∃ P : (Mat n R)ˣ, P.val.map φ = 1 ∧ ∀ g, σ g * P.val = P.val * ρ g := by
  have invert (X : Mat (n × n) R) (h : (X.map φ).det ≠ 0) : IsUnit X := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply units
    rw [RingHom.map_det]; exact h
  have eq : (coordinates (ρ ∘ a)).map φ = (coordinates (σ ∘ a)).map φ := by
    ext i j
    exact congrArg (fun X : Mat n K => X i.1 i.2) (res (a j))
  have u := invert _ basis
  have w := invert (coordinates (σ ∘ a)) (by rwa [← eq])
  choose v hv using fun j => coordinates_onto (ρ ∘ a) u (Matrix.single j o 1)
  have lift (j) : transported ρ a v j = Matrix.single j o 1 := hv j
  have reduce (j) : (transported σ a v j).map φ = (transported ρ a v j).map φ := by
    ext i l
    have entry (k) : φ (ρ (a k) i l) = φ (σ (a k) i l) :=
      congrArg (fun X : Mat n K => X i l) (res (a k))
    simp only [transported,combination,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul,map_sum,map_mul,Function.comp_apply,entry]
  have red : (columnFrame σ a v o).map φ = 1 := by
    ext i j
    have e := congrArg (fun X : Mat n K => X i o) (reduce j)
    rw [lift] at e
    simpa [columnFrame,Matrix.single_apply,Matrix.one_apply,eq_comm] using e
  have ok : IsUnit (columnFrame σ a v o) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply units
    rw [RingHom.map_det]
    change ((columnFrame σ a v o).map φ).det ≠ 0
    rw [red,det_one]; exact one_ne_zero
  obtain ⟨P,hP⟩ := ok
  exact ⟨P,by rw [hP,red],fun g => by rw [hP]; exact frame_intertwines ρ σ a v o w same lift g⟩
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Taylor
