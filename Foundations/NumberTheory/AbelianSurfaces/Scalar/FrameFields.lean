/- Ravel Project, various models
Two finite fields of definition and the exact degree identity for
the orbit of a frame over its alternating form. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FrameIndex
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti CategoryTheory AlgebraicGeometry Filter Topology IntermediateField
open scoped CategoryTheory.MonObj
noncomputable section
attribute [local instance] absoluteGalois
variable {p : ℕ} [Fact p.Prime]
abbrev symUnits (p : ℕ) [Fact p.Prime] :=
  (symplecticGroup (Fin 2) (ZMod p)).subtype.toHomUnits

def formGroup (r : Galois →* Four (ZMod p)) :=
  (symUnits p).range.comap r.toHomUnits

theorem form_index (r : Galois →* Four (ZMod p)) :
    (r.toHomUnits.ker).index = Nat.card (frameImage r) * (formGroup r).index := by
  have le : r.toHomUnits.ker ≤ formGroup r :=
    fun g h => show r.toHomUnits g ∈ (symUnits p).range from
      ⟨1, (map_one _).trans (show r.toHomUnits g = 1 from h).symm⟩
  let f : frameImage r → (formGroup r).map r.toHomUnits := fun x =>
    ⟨symUnits p x.val,by
      obtain ⟨g,hg⟩ := x.property
      have e : r.toHomUnits g = symUnits p x.val := Units.ext hg
      exact ⟨g,⟨x.val,e.symm⟩,e⟩⟩
  have inj : Function.Injective f := fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun y => y.val.val) e))
  have sur : Function.Surjective f := by
    rintro ⟨y,g,hg,rfl⟩
    obtain ⟨x,hx⟩ := hg
    exact ⟨⟨x,g,congrArg Units.val hx.symm⟩,Subtype.ext hx⟩
  rw [← Subgroup.relIndex_mul_index le,Subgroup.relIndex_ker,
    Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)]

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (b : Module.Basis Index ℤ_[p] (Integral A p))
abbrev frameAction := reduceFour (integralDual b (action A))
abbrev frameField := fixedField (frameAction A b).toHomUnits.ker
abbrev formField := fixedField (formGroup (frameAction A b))

theorem frame_open : IsOpen ((frameAction A b).toHomUnits.ker : Set Galois) := by
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  filter_upwards [matrix_local A b 1 1] with g hg
  change (frameAction A b).toHomUnits g = 1
  rw [← map_one (frameAction A b).toHomUnits]
  apply Units.ext
  exact congrArg (fun M : Four (ZMod (p^1)) => M.map (ZMod.ringEquivCongr (pow_one p))) hg

theorem form_open : IsOpen (formGroup (frameAction A b) : Set Galois) := by
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  filter_upwards [(frame_open A b).mem_nhds (Subgroup.one_mem _)] with g hg
  exact ⟨1,(map_one _).trans (show (frameAction A b).toHomUnits g = 1 from hg).symm⟩

theorem field_degree {H : Subgroup Galois} (op : IsOpen (H : Set Galois)) :
    FiniteDimensional ℚ (fixedField H) ∧ Module.finrank ℚ (fixedField H) = H.index := by
  have e : (fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H,Subgroup.isClosed_of_isOpen _ op⟩
  have fin : FiniteDimensional ℚ (fixedField H) :=
    (InfiniteGalois.isOpen_iff_finite _).mp (by rw [e]; exact op)
  exact ⟨fin,by rw [IntermediateField.finrank_eq_fixingSubgroup_index Closure,e]⟩

theorem frame_degree :
    Module.finrank ℚ (frameField A b) * (frameImage (frameAction A b)).index =
      Module.finrank ℚ (formField A b) * Nat.card (symplecticGroup (Fin 2) (ZMod p)) := by
  rw [frameField,formField,(field_degree (frame_open A b)).2,(field_degree (form_open A b)).2,
    form_index,mul_comm (Nat.card _),mul_assoc,Subgroup.card_mul_index]

theorem ground_of_degree (large :
    Module.finrank ℚ (formField A b) * Nat.card (symplecticGroup (Fin 2) (ZMod p)) <
    Module.finrank ℚ (frameField A b) * p) : groundFour A b := by
  rw [← frame_degree A b] at large
  exact frame_words (frameAction A b) (Nat.lt_of_mul_lt_mul_left large)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
