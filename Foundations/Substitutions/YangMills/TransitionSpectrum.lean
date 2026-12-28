import Foundations.Substitutions.YangMills.PisotMass

/-! Native velocity and its coupling between energy eigenspaces. -/
namespace NativePisotInterface.Singular.JointSpectral
open Foundations.Substitutions.YangMills Foundations.Substitutions.Model
open Foundations.Substitutions.Model.PisotMassGap PairedOccurrenceEnumeration Matrix
open scoped Classical
noncomputable section

variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    (D : CompletePacket L V ℝ)

def offsets := Matrix.diagonal (fun i : D.NC => separation (D.state i.val))

theorem coupling : velocity D = D.neutralH * offsets D - offsets D * D.neutralH := by
  ext i j
  rw [Matrix.sub_apply,offsets,Matrix.mul_diagonal,Matrix.diagonal_mul,velocity,mul_sub,
    mul_comm (separation (D.state i.val))]

theorem herm : D.neutralH.IsHermitian :=
  (neutral_positive_semidefinite D.system.beta (fun i : D.NC => D.mass i.val)
    D.ncCountMatrix).isHermitian

def modes := Unitary.conjStarAlgAut ℝ _ (star (herm D).eigenvectorUnitary)

theorem entry (i j : D.NC) :
    modes D (velocity D) i j =
      ((herm D).eigenvalues i - (herm D).eigenvalues j) * modes D (offsets D) i j := by
  have diag : modes D D.neutralH = Matrix.diagonal (herm D).eigenvalues :=
    (herm D).conjStarAlgAut_star_eigenvectorUnitary
  rw [coupling,map_sub,map_mul,map_mul,diag,Matrix.sub_apply,Matrix.diagonal_mul,
    Matrix.mul_diagonal,sub_mul,mul_comm ((herm D).eigenvalues j)]

variable [Nonempty D.NC]

theorem mass_energy (moving : velocity D ≠ 0) (i : D.NC) :
    masses D i * speedSquared D = (herm D).eigenvalues i :=
  div_mul_cancel₀ _ ((speedSquared_pos_iff D).mpr moving).ne'

theorem mass_entry (moving : velocity D ≠ 0) (i j : D.NC) :
    modes D (velocity D) i j =
      (masses D i - masses D j) * speedSquared D * modes D (offsets D) i j := by
  rw [entry,sub_mul (masses D i) (masses D j),mass_energy D moving,mass_energy D moving]

theorem selected_iff (moving : velocity D ≠ 0) (i j : D.NC) :
    modes D (velocity D) i j ≠ 0 ↔
    masses D i ≠ masses D j ∧ modes D (offsets D) i j ≠ 0 := by
  rw [mass_entry D moving, mul_ne_zero_iff, mul_ne_zero_iff,sub_ne_zero,
    and_iff_left ((speedSquared_pos_iff D).mpr moving).ne']

theorem some_selected (moving : velocity D ≠ 0) :
    ∃ i j : D.NC, masses D i ≠ masses D j ∧ modes D (offsets D) i j ≠ 0 := by
  by_contra none
  apply moving
  apply (modes D).injective
  rw [map_zero]
  ext i j
  exact Classical.byContradiction fun hit => none ⟨i,j,(selected_iff D moving i j).mp hit⟩


omit [Nonempty D.NC] in
theorem trace_modes (B : Matrix D.NC D.NC ℝ) :
    (modes D B).trace = B.trace := by
  rw [modes,Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self,one_mul]

def propagator (a : D.NC → ℝ) := (modes D).symm (Matrix.diagonal a)

def interactionTrace (a b : D.NC → ℝ) : ℝ :=
  Matrix.trace ((velocity D)ᴴ * (propagator D a * velocity D * propagator D b))

omit [Nonempty D.NC] in
theorem trace_expansion (a b : D.NC → ℝ) :
    interactionTrace D a b =
      ∑ j, ∑ i, (modes D (velocity D) i j)^2 * a i * b j := by
  unfold interactionTrace
  rw [← trace_modes D, map_mul,map_mul,map_mul,propagator,propagator,
    StarAlgEquiv.apply_symm_apply,StarAlgEquiv.apply_symm_apply]
  have adj : modes D (velocity D)ᴴ = (modes D (velocity D))ᴴ :=
    map_star (modes D) (velocity D)
  rw [adj, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_apply,star_trivial,Matrix.mul_diagonal,Matrix.diagonal_mul,
    sq, mul_assoc, mul_assoc, mul_left_comm (a i),← mul_assoc]

end
end NativePisotInterface.Singular.JointSpectral
