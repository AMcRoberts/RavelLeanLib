/- Ravel Project, various models
Construct the candidate points by integer sums of the four torsion
points. Check their joint orbit, with no access to p-adic coefficients. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FrameFields
import Foundations.NumberTheory.AbelianSurfaces.Scalar.OrbitFrame
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti CategoryTheory AlgebraicGeometry Spin
open scoped CategoryTheory.MonObj
variable {p : ℕ} [Fact p.Prime]

def candidate {M : Type} [AddCommGroup M] (x : Index → M)
    (X : Four (ZMod p)) (i : Index) := ∑ j, (X i j).val • x j

noncomputable section
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (b : Module.Basis Index ℤ_[p] (Integral A p))

theorem lift_digit (a : ZMod p) :
    Tate.digit (a.val : ℤ_[p]) 1 = a.val := by
  unfold Tate.digit
  rw [map_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (by simpa using a.val_lt)]

theorem row_read (X : Four (ZMod p)) (i j : Index) :
    residueMap p (b.repr (Tate.synth b (fun k => ((X i k).val : ℤ_[p]))) j) = X i j := by
  have e (x : Index → ℤ_[p]) : b.repr (Tate.synth b x) j = x j := by
    change b.repr (∑ k, x k • b k) j = _
    cases j <;> rename_i j <;> fin_cases j <;> simp
  rw [e,map_natCast,ZMod.natCast_zmod_val]

theorem row_eval (X : Four (ZMod p)) (i : Index) :
    (Tate.synth b (fun k => ((X i k).val : ℤ_[p]))).val 1 =
      candidate (Tate.levelOne b) X i := by
  rw [Tate.synth_level]
  simp only [lift_digit,candidate,Tate.levelOne]

theorem frame_iff (g : Galois) (X : Four (ZMod p)) :
    frameAction A b g = X ↔ snapshot A b 1 g⁻¹ = candidate (Tate.levelOne b) X := by
  have rd (i j : Index) : frameAction A b g i j =
      residueMap p (b.repr (integralAction A p g⁻¹ (b i)) j) := by
    change residueMap p (LinearMap.toMatrix b b (integralAction A p g⁻¹) j i) = _
    rw [LinearMap.toMatrix_apply]
  constructor
  · intro e
    funext i
    change (integralAction A p g⁻¹ (b i)).val 1 = _
    rw [recover_level b]
    apply Finset.sum_congr rfl
    intro j _
    rw [← e,rd]
    change _ = ((ZMod.ringEquivCongr (pow_one p) _) : ZMod p).val • _
    rw [ZMod.ringEquivCongr_val]; rfl
  · intro e
    ext i j
    rw [rd,← row_read A b X i j]
    exact congrArg (ZMod.ringEquivCongr (pow_one p)) (coord_eq b 1 _ _
      ((congrFun e i).trans (row_eval A b X i).symm) j)

theorem point_witness (X : Four (ZMod p)) :
    X ∈ Set.range (frameAction A b) ↔
      candidate (Tate.levelOne b) X ∈ Set.range (snapshot A b 1) := by
  constructor
  · rintro ⟨g,e⟩
    exact ⟨g⁻¹,(frame_iff A b g X).mp e⟩
  · rintro ⟨g,e⟩
    exact ⟨g⁻¹,(frame_iff A b _ X).mpr (by rw [inv_inv,e])⟩

theorem frame_mark (g h : Galois) :
    mark A b 1 g = mark A b 1 h ↔
      (frameAction A b).toHomUnits g = (frameAction A b).toHomUnits h := by
  rw [mark_faithful,congruence_iff,Units.ext_iff]
  constructor
  · intro e
    exact congrArg (fun M : Four (ZMod (p^1)) => M.map (ZMod.ringEquivCongr (pow_one p))) e
  · intro e
    ext i j
    exact (ZMod.ringEquivCongr (pow_one p)).injective (congrFun (congrFun e i) j)

theorem orbit_degree :
    Nat.card (Stage A b 1) = Module.finrank ℚ (frameField A b) := by
  let q := (frameAction A b).toHomUnits
  let f : Stage A b 1 → q.range := fun y => q.rangeRestrict y.property.choose
  have ev (g : Galois) : f (mark A b 1 g) = q.rangeRestrict g :=
    Subtype.ext ((frame_mark A b _ _).mp (Subtype.ext (mark A b 1 g).property.choose_spec))
  have inj : Function.Injective f := by
    intro x y e
    obtain ⟨g,rfl⟩ := mark_surj A b 1 x
    obtain ⟨h,rfl⟩ := mark_surj A b 1 y
    rw [ev,ev] at e
    exact (frame_mark A b _ _).mpr (congrArg Subtype.val e)
  have sur : Function.Surjective f := by
    rintro ⟨_,g,rfl⟩
    exact ⟨_,ev g⟩
  rw [frameField,(field_degree (frame_open A b)).2,Subgroup.index_ker]
  exact Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
