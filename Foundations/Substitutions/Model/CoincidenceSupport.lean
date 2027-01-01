import Foundations.Logic.CapacityRank
import Foundations.Substitutions.Model.ATGPacketGap

/-! Finite-time support of the original indexed coincidence process.
Keep the transition weights of the full packet, including transfers
into closed classes. Restrict only at the point of measurement. -/
namespace Foundations.Substitutions.Model.CompletePacket
open Foundations.Substitutions.Dynamics.SurvivalMass
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {Label V : Type*} [DecidableEq Label] [Fintype V] [DecidableEq V]
  (C : CompletePacket Label V ℝ)

/-- All noncoincident coordinates, including closed rows. Use this only for
the original transfer, spectral statements and comparisons with the full sum. -/
abbrev unfiltered : Finset C.NC := Finset.univ

/-- The default measurement domain. Test release exactly once at the
requested depth. A positive release already implies eventual escape. -/
def coincidenceSupport (k : ℕ) : Finset C.NC :=
  C.unfiltered.filter fun j => C.ncKernel.survival () k j < 1

theorem mem_coincidenceSupport (k : ℕ) (j : C.NC) :
    j ∈ C.coincidenceSupport k ↔ 0 < 1 - C.ncKernel.survival () k j := by
  rw [coincidenceSupport,Finset.mem_filter,and_iff_right (Finset.mem_univ _),sub_pos]

theorem coincidenceSupport_subset (k : ℕ) : C.coincidenceSupport k ⊆ C.escaping := by
  intro j hj
  by_contra absent
  exact (Finset.mem_filter.mp hj).2.ne ((C.outside_iff_full j).mp absent k)

theorem coincidenceSupport_zero : C.coincidenceSupport 0 = ∅ := by
  exact Finset.eq_empty_of_forall_notMem fun j hit =>
    (lt_irrefl (1:ℝ)) (Finset.mem_filter.mp hit).2

theorem coincidenceSupport_mono : Monotone C.coincidenceSupport := by
  intro k m le j hj
  let : Nonempty C.NC := ⟨j⟩
  obtain ⟨mem,loss⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨mem,(survival_antitone C.ncKernel () k m le j).trans_lt loss⟩

theorem release_zero {k : ℕ} {j : C.NC} (miss : j ∉ C.coincidenceSupport k) :
    1 - C.ncKernel.survival () k j = 0 :=
  le_antisymm (le_of_not_gt (fun pos => miss ((C.mem_coincidenceSupport k j).mpr pos)))
    (sub_nonneg.mpr (C.ncKernel.survival_le_one () k j))

/-- Birth labels retain their own age, measured before the next tick. -/
def birthsAt (k : ℕ) (j : C.NC) (births : Finset ℕ) :=
  births.filter fun b => j ∈ C.coincidenceSupport (k-b-1)

theorem mem_birthsAt (k : ℕ) (j : C.NC) (births : Finset ℕ) (b : ℕ) :
    b ∈ C.birthsAt k j births ↔ b ∈ births ∧ j ∈ C.coincidenceSupport (k-b-1) :=
  Finset.mem_filter

/-- A single cutoff works simultaneously for all rows, including
packets with no accessible row. -/
theorem coincidenceSupport_cutoff :
    ∃ d : ℕ, ∀ k ≥ d, C.coincidenceSupport k = C.escaping := by
  have hit (j : ↥C.escaping) : ∃ k, j.val ∈ C.coincidenceSupport k := by
    let : Nonempty C.NC := ⟨j.val⟩
    have path := (C.mem_escaping j.val).mp j.property
    obtain ⟨k,loss⟩ := reaches_absorption_has_loss C.ncKernel () j.val
      (C.reachesCoincidence_reachesAbsorption _ path)
    exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,loss⟩⟩
  obtain ⟨d,fixed⟩ := Foundations.Logic.CapacityRank.uniform_cut
    (fun k (j : ↥C.escaping) => j.val ∈ C.coincidenceSupport k)
    (fun le _ mem => C.coincidenceSupport_mono le mem)
  exact ⟨d,fun k le => Finset.Subset.antisymm (C.coincidenceSupport_subset k)
    (fun j hj => fixed k le ⟨j,hj⟩ (hit ⟨j,hj⟩))⟩

/-- The immediate exits and continuations use the original row, with
multiplicity. A closed child contributes zero released mass. -/
theorem coincidence_step (k : ℕ) (j : C.NC) :
    1 - C.ncKernel.survival () (k+1) j =
      C.absorptionFraction j +
        ∑ u ∈ C.coincidenceSupport k, C.neutralSurvival j u * (1 - C.ncKernel.survival () k u) := by
  have keep : ∑ u ∈ C.coincidenceSupport k, C.neutralSurvival j u *
      (1 - C.ncKernel.survival () k u) =
      ∑ u, C.neutralSurvival j u * (1 - C.ncKernel.survival () k u) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun u _ missing => ?_
    rw [C.release_zero missing,mul_zero]
  rw [keep,Kernel.survival,Kernel.transfer]
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib]
  change 1 - (∑ u, C.neutralSurvival j u * C.ncKernel.survival () k u) = _
  rw [← add_sub_assoc,add_comm (C.absorptionFraction j),C.survival_absorption_row]

#print axioms mem_coincidenceSupport
#print axioms coincidenceSupport_zero
#print axioms coincidenceSupport_mono
#print axioms coincidenceSupport_cutoff
#print axioms coincidence_step
end
end Foundations.Substitutions.Model.CompletePacket
