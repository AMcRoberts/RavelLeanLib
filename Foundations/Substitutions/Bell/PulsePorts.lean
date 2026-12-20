import Foundations.Substitutions.Evolution.PulseTransport
import Foundations.Substitutions.Bell.AdelicExchange

namespace Foundations.Substitutions.Bell.FaceRace
noncomputable section

/-- Measuring both ports on a nonzero pulse fixes a common linear gain
if the integrated squared readings reproduce the two input readings. -/
theorem port_balance_iff {g w : ℝ} (hg : 0 ≤ g) (hw : 0 < w) (overlap : ℝ) :
    g^2*(2*w+2*overlap) + g^2*(2*w-2*overlap) = 2*w ↔
    gateScore g = 2*Real.sqrt 2 := by
  rw [← reciprocal_gain g hg]
  constructor
  · intro h a b
    have e : (2*g^2-1)*w = 0 := by linarith
    have t := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right hw.ne')
    rw [transfer_energy,t,one_mul]
  · intro h
    have e := h 1 0
    rw [transfer_energy] at e
    norm_num at e
    linear_combination 2*w*e

/-- The signed amplitudes in the difference port cancel at equal arrival
even when the input energy is nonzero. -/
theorem aligned_ports {g : ℝ} (hg : 0 ≤ g)
    (h : gateScore g = 2*Real.sqrt 2) (a : ℝ) :
    (transfer g a a).1^2 = 2*a^2 ∧ (transfer g a a).2 = 0 := by
  have e := (reciprocal_gain g hg).mpr h a a
  have z : (transfer g a a).2 = 0 := by simp [transfer,gate_corr,spin]
  rw [z] at e
  exact ⟨by linarith,z⟩

end
end Foundations.Substitutions.Bell.FaceRace
