/- Ravel Project, various models
Exact zero-gap criteria for complete packets. Keep velocity degeneracy
separate from a zero mode of the neutral Hamiltonian. -/
import Foundations.Substitutions.Model.PisotMassGap
import Foundations.Substitutions.Dynamics.LinearCarrier

namespace Foundations.Substitutions.Model
open Matrix PairedOccurrenceEnumeration
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace CompletePacket
variable {Label Node : Type*} [DecidableEq Label] [Fintype Node] [DecidableEq Node]
  (C : CompletePacket Label Node ℝ) [Nonempty C.NC]

theorem neutral_ground_nonneg : 0 ≤ C.neutralGroundEnergy := by
  have h := neutral_positive_semidefinite C.system.beta (fun j : C.NC => C.mass j.val) C.ncCountMatrix
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ h.isHermitian.eigenvalues Finset.univ_nonempty
  apply le_trans (h.eigenvalues_nonneg i)
  exact Finset.le_inf' Finset.univ_nonempty h.isHermitian.eigenvalues hi


theorem neutral_zero_iff_closed : C.neutralGroundEnergy = 0 ↔ C.HasClosedNCClass := by
  rw [closed_nc_iff_not_all_reach,← neutral_ground_positive_iff_access,not_lt]
  exact ⟨fun h => h.le, fun h => le_antisymm h C.neutral_ground_nonneg⟩

theorem neutral_zero_iff_root :
    C.neutralGroundEnergy = 0 ↔ C.ncCountMatrix.charpoly.eval C.system.beta = 0 := by
  rw [neutral_zero_iff_closed,closed_nc_iff_not_all_reach,
    ← neutral_charpoly_nonzero_iff_all_reach,not_ne_iff]

theorem neutral_zero_iff_mode :
    C.neutralGroundEnergy = 0 ↔ ∃ v : C.NC → ℝ, v ≠ 0 ∧
      C.neutralSurvival *ᵥ v = v ∧ C.neutralH *ᵥ v = 0 := by
  have eq : C.neutralGroundEnergy = 0 ↔ (1-C.neutralSurvival).det = 0 := by
    rw [neutral_zero_iff_closed,closed_nc_iff_not_all_reach,← neutral_posDef_iff_all_reach,
      neutralH,neutral_positive_definite_iff_det,not_ne_iff]
    rfl
  rw [eq,← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v,nz,h⟩
    have fixed := h
    rw [sub_mulVec,one_mulVec,sub_eq_zero] at fixed
    refine ⟨v,nz,fixed.symm,?_⟩
    change ((1-C.neutralSurvival)ᵀ * (1-C.neutralSurvival)) *ᵥ v = 0
    rw [← mulVec_mulVec,h,mulVec_zero]
  · rintro ⟨v,nz,f,_⟩
    exact ⟨v,nz,by rw [sub_mulVec,one_mulVec,f,sub_self]⟩

open PisotMassGap in
theorem native_mass_zero_iff :
    massGap C = 0 ↔ C.HasClosedNCClass ∨ velocity C = 0 := by
  have speed : speedSquared C = 0 ↔ velocity C = 0 := by
    constructor
    · intro h
      by_contra ne
      exact (speedSquared_pos_iff C |>.mpr ne).ne' h
    · intro h
      have z : (velocity_gram C).isHermitian.eigenvalues = 0 :=
        (velocity_gram C).isHermitian.eigenvalues_eq_zero_iff.mpr (by rw [h,Matrix.mul_zero])
      simp [speedSquared,z]
  rw [massGap,div_eq_zero_iff,neutral_zero_iff_closed,speed]

section Source
open PisotSpec PisotSpec.Subst PisotMassGap
variable {n : ℕ} (P : CompletePacket (Fin n) Node ℝ)
  {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}

def readOverlap (i : Node) : Overlap n :=
  ((P.state i).plusLabel,(P.state i).minusLabel,separation (P.state i))

theorem place_readOverlap (i : Node) : place (P.readOverlap i) = P.state i :=
  P.normalised i

def ClosedNC (S : Finset P.NC) : Prop :=
  S.Nonempty ∧ ∀ i ∈ S, ∀ e ∈ P.children i.val, ∃ j ∈ S, P.target i.val e.1 = j.val

variable [Nonempty P.NC]

end Source
end CompletePacket
end
end Foundations.Substitutions.Model
