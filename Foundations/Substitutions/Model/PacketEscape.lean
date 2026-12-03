import Foundations.Substitutions.Model.PacketGeometry
import Foundations.Substitutions.Model.FiniteEscapeGap

/-! Connect the complete indexed source packet to the finite absorption
proof. Coincidence exits remain in the full row, and path steps retain an
actual occurrence pair even when multiple pairs have the same target. -/
namespace Foundations.Substitutions.Model

open PairedOccurrenceEnumeration
open Foundations.Substitutions.Dynamics.SurvivalMass

variable {Label Node : Type*} [DecidableEq Label] [Fintype Node] [DecidableEq Node]

namespace CompletePacket

variable (C : CompletePacket Label Node ℝ)

theorem count_positive_iff_child (i j : Node) :
    0<C.countMatrix i j ↔ ∃ e∈C.children i, C.target i e.1=j := by
  change 0<(C.targets i).count j ↔ _
  rw [List.count_pos_iff,targets,List.mem_map]

theorem full_entry_positive_of_child (i j : Node)
    (child : ∃ e∈C.children i, C.target i e.1=j) :
    0<survivalMatrix C.system.beta C.mass (fun x y => (C.countMatrix x y:ℝ)) i j := by
  have count : 0<C.countMatrix i j := (C.count_positive_iff_child i j).mpr child
  have positive : (0:ℝ)<C.countMatrix i j := by exact_mod_cast count
  exact div_pos (mul_pos positive (C.mass_positive j))
    (mul_pos (lt_trans zero_lt_one C.beta_gt_one) (C.mass_positive i))

theorem child_of_full_entry_positive (i j : Node)
    (positive : 0<survivalMatrix C.system.beta C.mass (fun x y => (C.countMatrix x y:ℝ)) i j) :
    ∃ e∈C.children i, C.target i e.1=j := by
  apply (C.count_positive_iff_child i j).mp
  by_contra missing
  have zero : C.countMatrix i j=0 := by omega
  simp [survivalMatrix,zero] at positive

noncomputable def ncKernel : Kernel C.NC Unit C.NC where
  target _ _ j := j
  weight i _ j := C.neutralSurvival i j
  nonneg i _ j := C.survival_nonnegative i j
  row_le i _ := C.survival_substochastic i

/-- Legal paths refer to actual indexed overlapping children; coincident
children are included at the exit rather than deleted. -/
inductive ReachesCoincidence : C.NC → Prop
  | exit (i : C.NC) (e : (ℕ × ℕ) × PairState Label ℝ)
      (member : e∈C.children i.val) (coin : C.coincidence (C.target i.val e.1)=true) :
      ReachesCoincidence i
  | step (i j : C.NC) (e : (ℕ × ℕ) × PairState Label ℝ)
      (member : e∈C.children i.val) (target : C.target i.val e.1=j.val)
      (later : ReachesCoincidence j) : ReachesCoincidence i

theorem reachesCoincidence_reachesAbsorption [Nonempty C.NC] (i : C.NC)
    (path : C.ReachesCoincidence i) : ReachesAbsorption C.ncKernel () i := by
  classical
  induction path with
  | exit i e member coin =>
      let j : C.Coin := ⟨C.target i.val e.1,by simp [coin]⟩
      have positive := C.full_entry_positive_of_child i.val j.val ⟨e,member,rfl⟩
      have bounded : survivalMatrix C.system.beta C.mass
          (fun x y => (C.countMatrix x y:ℝ)) i.val j.val ≤ C.absorptionFraction i :=
        Finset.single_le_sum (fun k _ => C.full_entry_nonnegative i.val k.val) (Finset.mem_univ j)
      have loss : 0<C.absorptionFraction i := positive.trans_le bounded
      have row := C.survival_absorption_row i
      apply ReachesAbsorption.atLoss
      change (∑ j : C.NC, C.neutralSurvival i j)<1
      linarith
  | step i j e member target later ih =>
      have positive : 0<C.neutralSurvival i j := by
        apply C.full_entry_positive_of_child i.val j.val
        exact ⟨e,member,target⟩
      exact ReachesAbsorption.previous i j j positive rfl ih

theorem reachesAbsorption_reachesCoincidence [Nonempty C.NC] (i : C.NC)
    (path : ReachesAbsorption C.ncKernel () i) : C.ReachesCoincidence i := by
  classical
  induction path with
  | atLoss i loss =>
      change (∑ j : C.NC, C.neutralSurvival i j)<1 at loss
      have row := C.survival_absorption_row i
      have positive : 0<C.absorptionFraction i := by linarith
      obtain ⟨j,_,entry⟩ := (Finset.sum_pos_iff_of_nonneg
        (fun j _ => C.full_entry_nonnegative i.val j.val)).mp positive
      obtain ⟨e,member,target⟩ := C.child_of_full_entry_positive i.val j.val entry
      have coin : C.coincidence (C.target i.val e.1)=true := by
        rw [target]
        exact Bool.eq_true_of_not_eq_false j.property
      exact ReachesCoincidence.exit i e member coin
  | previous i j e positive target later ih =>
      change e=j at target
      subst j
      change 0<C.neutralSurvival i e at positive
      have entry : 0<survivalMatrix C.system.beta C.mass
          (fun x y => (C.countMatrix x y:ℝ)) i.val e.val := positive
      obtain ⟨edge,member,same⟩ := C.child_of_full_entry_positive i.val e.val entry
      exact ReachesCoincidence.step i e edge member same ih

theorem ncKernel_boundary_eq :
    ((1 : Module.End ℝ (C.NC → ℝ))-kernelLinearTransfer C.ncKernel ())=
      (1-C.neutralSurvival).mulVecLin := by
  classical
  ext f i
  simp [kernelLinearTransfer,ncKernel,Kernel.transfer,Matrix.mulVec,dotProduct,Pi.single_apply]

/-- Full indexed coincidence access proves positivity of the actual
neutral Hamiltonian; it is not assumed for arbitrary substitutions. -/
theorem neutral_posDef_of_all_reach [Nonempty C.NC]
    (paths : ∀ i : C.NC, C.ReachesCoincidence i) : C.neutralH.PosDef := by
  classical
  have bijective := boundary_invertible_of_reachable C.ncKernel ()
    (fun i => C.reachesCoincidence_reachesAbsorption i (paths i))
  rw [C.ncKernel_boundary_eq] at bijective
  have injective : Function.Injective (1-C.neutralSurvival).mulVec := bijective.1
  have unit : IsUnit (1-C.neutralSurvival) := Matrix.mulVec_injective_iff_isUnit.mp injective
  have determinant : (1-C.neutralSurvival).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp unit).ne_zero
  exact (neutral_positive_definite_iff_det C.system.beta (fun i : C.NC => C.mass i.val)
    C.ncCountMatrix).mpr determinant

theorem neutral_posDef_iff_all_reach [Nonempty C.NC] :
    C.neutralH.PosDef ↔ ∀ i : C.NC, C.ReachesCoincidence i := by
  classical
  constructor
  · intro positive
    have determinant := (neutral_positive_definite_iff_det C.system.beta
      (fun i : C.NC => C.mass i.val) C.ncCountMatrix).mp positive
    have unit : IsUnit (1-C.neutralSurvival) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr determinant)
    have injective : Function.Injective (1-C.neutralSurvival).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr unit
    have bijective : Function.Bijective ((1 : Module.End ℝ (C.NC → ℝ))-kernelLinearTransfer C.ncKernel ()) := by
      rw [C.ncKernel_boundary_eq]
      exact ⟨injective,(LinearMap.injective_iff_surjective).mp injective⟩
    have noClosed := (boundary_bijective_iff_no_closed_class C.ncKernel ()).mp bijective
    have all : ∀ i, ReachesAbsorption C.ncKernel () i := by
      by_contra missing
      exact noClosed ((closed_class_iff_not_all_reachable C.ncKernel ()).mpr missing)
    exact fun i => C.reachesAbsorption_reachesCoincidence i (all i)
  · exact C.neutral_posDef_of_all_reach

/-- Closure is checked against EVERY actual indexed child, so an edge to
a coincidence state prevents a set from being a closed NC class. -/
def HasClosedNCClass : Prop :=
  ∃ S : Finset C.NC, S.Nonempty ∧ ∀ i∈S, ∀ e∈C.children i.val,
    ∃ j∈S, C.target i.val e.1=j.val

theorem closed_nc_iff_not_all_reach : C.HasClosedNCClass ↔
    ¬ ∀ i : C.NC, C.ReachesCoincidence i := by
  classical
  constructor
  · rintro ⟨S,nonempty,closed⟩ all
    obtain ⟨i,member⟩ := nonempty
    have impossible : ∀ i, C.ReachesCoincidence i → i∈S → False := by
      intro i path
      induction path with
      | exit i e edge coin =>
          intro hi
          obtain ⟨j,_,same⟩ := closed i hi e edge
          rw [same] at coin
          have different := j.property
          rw [coin] at different
          cases different
      | step i j e edge target later ih =>
          intro hi
          obtain ⟨k,hk,same⟩ := closed i hi e edge
          have equal : k=j := Subtype.ext (same.symm.trans target)
          exact ih (equal ▸ hk)
    exact impossible i (all i) member
  · intro notAll
    have witness : ∃ i : C.NC, ¬ C.ReachesCoincidence i := by simpa using notAll
    let S := Finset.univ.filter (fun i : C.NC => ¬ C.ReachesCoincidence i)
    have nonempty : S.Nonempty := by
      obtain ⟨i,hi⟩ := witness
      exact ⟨i,by simp [S,hi]⟩
    refine ⟨S,nonempty,?_⟩
    intro i hi e edge
    have bad : ¬ C.ReachesCoincidence i := (Finset.mem_filter.mp hi).2
    cases coin : C.coincidence (C.target i.val e.1) with
    | true => exact False.elim (bad (ReachesCoincidence.exit i e edge coin))
    | false =>
      let j : C.NC := ⟨C.target i.val e.1,coin⟩
      have later : ¬ C.ReachesCoincidence j := by
        intro reachable
        exact bad (ReachesCoincidence.step i j e edge rfl reachable)
      exact ⟨j,by simp [S,later],rfl⟩

theorem neutral_posDef_iff_no_closed_nc [Nonempty C.NC] :
    C.neutralH.PosDef ↔ ¬ C.HasClosedNCClass := by
  rw [C.neutral_posDef_iff_all_reach,C.closed_nc_iff_not_all_reach]
  classical
  exact not_not.symm

theorem neutral_charpoly_nonzero_iff_all_reach [Nonempty C.NC] :
    C.ncCountMatrix.charpoly.eval C.system.beta≠0 ↔ ∀ i : C.NC, C.ReachesCoincidence i := by
  rw [← C.neutral_posDef_iff_charpoly_nonzero,C.neutral_posDef_iff_all_reach]

end CompletePacket
end Foundations.Substitutions.Model
