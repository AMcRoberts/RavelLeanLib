/- Ravel Project, various models -/
import Foundations.Substitutions.Evolution.TrackMass
import Foundations.Substitutions.Evolution.CarrierFeedback

/-! Local detector comparisons in a four-axis causal chart. -/
namespace Foundations.Substitutions.Evolution.ObserverMass
open TrackMass CausalSectors BoundaryClock Matrix Foundations.Substitutions.Model
noncomputable section

/-- A complete intake always has a tight face. -/
theorem tight_port {S : Finset (Addr 4)} {u : Fin 4 → ℝ} (cut : ConvexCut S)
    (x : Addr 4) (mem : x ∈ S) (active : 0 < date S u x) :
    ∃ i : Fin 4, x - Pi.single i 1 ∈ S ∧
      date S u x - date S u (x - Pi.single i 1) - u i = 0 := by
  obtain ⟨p,h,i,e,t⟩ := date_no_idle cut u x mem active
  exact ⟨i,by rw [e,add_sub_cancel_right]; exact h,
    by rw [e,add_sub_cancel_right]; rw [e] at t; linarith⟩

/-- A single-port probe at a noncentral lane of each co-moving profile.
These are first moments in the track transfer model. -/
theorem contact_readout :
    energy rail ![0,1] = 5/9 ∧ energy fork ![0,1,0] = 5/9 ∧
    energy fork ![0,0,1] = 5/9 := by
  refine ⟨?_,?_,?_⟩
  · linarith [rail_energy 0 1]
  · linarith [fork_energy 0 1 0]
  · linarith [fork_energy 0 0 1]

def second {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :=
  let b := (neutralHamiltonian 3 (fun _ => 1) C).mulVec v
  dotProduct b b

theorem contact_second :
    second rail ![0,1] = 29/81 ∧ second fork ![0,1,0] = 30/81 := by
  have h : (2 : Fin 3) ≠ 1 := by decide
  constructor <;> norm_num [second,rail,fork,neutralHamiltonian,neutralBoundary,
    survivalMatrix,Matrix.mulVec,Matrix.mul_apply,dotProduct,Fin.sum_univ_succ,Matrix.one_apply,h]

theorem same_mass_readout (s : ℝ) (pos : 0 < s) :
    (energy rail ![0,1] / s) / (energy fork ![0,1,0] / s) = 1 := by
  rw [contact_readout.1,contact_readout.2.1,div_self (by positivity)]

/-- A common calibration cannot change a line ratio. -/
theorem ratio_cancel (a b scale : ℝ) (positive : 0 < scale) :
    (scale*a)/(scale*b)=a/b := by
  exact mul_div_mul_left _ _ positive.ne'

end
end Foundations.Substitutions.Evolution.ObserverMass
