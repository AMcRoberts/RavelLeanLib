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

theorem carrier_of_closed_real (sys : P.system = data σ β ℓ)
    (pisot : IsPisotPoly σ.mat.charpoly β) (lengths : σ.LengthVec β ℓ)
    {S : Finset P.NC} (closed : P.ClosedNC S)
    (real : ∃ i ∈ S, σ.RealOverlap β ℓ (P.readOverlap i.val)) :
    HasCarrier ℓ := by
  classical
  let T := S.image (fun i => P.readOverlap i.val)
  apply LinearCarrier.linearCarrierPrinciple n σ β ℓ pisot lengths
  refine ⟨T,?_,?_,?_⟩
  · obtain ⟨i,hi,r⟩ := real
    exact ⟨_,Finset.mem_image_of_mem _ hi,r⟩
  · intro o ho
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ho
    have ov := P.overlap i.val
    rw [sys] at ov
    refine ⟨(separation_overlap (σ := σ) (β := β) (ℓ := ℓ) _).mp ov,?_⟩
    have h := i.property
    simpa only [coincidence,decide_eq_false_iff_not,readOverlap,coincident] using h
  · intro o ho c edge
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨e,he,eq⟩ := mem_of_child edge
    rw [place_readOverlap,← sys] at he
    obtain ⟨j,hj,ej⟩ := closed.2 i hi e he
    refine Finset.mem_image.mpr ⟨j,hj,place_injective ?_⟩
    rw [place_readOverlap,← ej,← P.child_normalises i.val e he,eq]

variable [Nonempty P.NC]

theorem zero_gap_to_carrier (sys : P.system = data σ β ℓ)
    (pisot : IsPisotPoly σ.mat.charpoly β) (lengths : σ.LengthVec β ℓ)
    (zero : P.neutralGroundEnergy = 0) :
    HasCarrier ℓ ∨ ∃ S : Finset P.NC, P.ClosedNC S ∧
      ∀ i ∈ S, ¬ σ.RealOverlap β ℓ (P.readOverlap i.val) := by
  classical
  obtain ⟨S,cl⟩ := P.neutral_zero_iff_closed.mp zero
  by_cases r : ∃ i ∈ S, σ.RealOverlap β ℓ (P.readOverlap i.val)
  · exact Or.inl (P.carrier_of_closed_real sys pisot lengths cl r)
  · exact Or.inr ⟨S,cl,fun i hi h => r ⟨i,hi,h⟩⟩

theorem realized_zero_carrier (sys : P.system = data σ β ℓ)
    (pisot : IsPisotPoly σ.mat.charpoly β) (lengths : σ.LengthVec β ℓ)
    (real : ∀ i : P.NC, σ.RealOverlap β ℓ (P.readOverlap i.val))
    (zero : P.neutralGroundEnergy = 0) : HasCarrier ℓ := by
  rcases P.zero_gap_to_carrier sys pisot lengths zero with h|⟨S,cl,miss⟩
  · exact h
  obtain ⟨i,hi⟩ := cl.1
  exact (miss i hi (real i)).elim

theorem realized_mode_carrier (sys : P.system = data σ β ℓ)
    (pisot : IsPisotPoly σ.mat.charpoly β) (lengths : σ.LengthVec β ℓ)
    (real : ∀ i : P.NC, σ.RealOverlap β ℓ (P.readOverlap i.val))
    (v : P.NC → ℝ) (nz : v ≠ 0) (fixed : P.neutralSurvival *ᵥ v = v) : HasCarrier ℓ := by
  apply P.realized_zero_carrier sys pisot lengths real
  refine P.neutral_zero_iff_mode.mpr ⟨v,nz,fixed,?_⟩
  change ((1-P.neutralSurvival)ᵀ * (1-P.neutralSurvival)) *ᵥ v = 0
  rw [← mulVec_mulVec,sub_mulVec,one_mulVec,fixed,sub_self,mulVec_zero]

theorem realized_mass_zero_carrier (sys : P.system = data σ β ℓ)
    (pisot : IsPisotPoly σ.mat.charpoly β) (lengths : σ.LengthVec β ℓ)
    (real : ∀ i : P.NC, σ.RealOverlap β ℓ (P.readOverlap i.val))
    (speed : velocity P ≠ 0) (zero : massGap P = 0) : HasCarrier ℓ :=
  P.realized_zero_carrier sys pisot lengths real
    (P.neutral_zero_iff_closed.mpr ((P.native_mass_zero_iff.mp zero).resolve_right speed))
end Source
end CompletePacket
end
end Foundations.Substitutions.Model
