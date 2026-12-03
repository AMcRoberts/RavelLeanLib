import Mathlib.Tactic
import Foundations.Substitutions.Dynamics.BlindNormalizedDescent

namespace PisotSpec.BlindNormalizedDescent
open BlindDescriptionSupports

/-- A Boolean value already determined by a partial role assignment is fixed
for every extension. In particular a rejected prefix has no satisfying
completion, independently of how many further labels are available. -/
theorem partialEval_sound (short full : Array Nat)
    (agrees : ∀ i, i < short.size → full[i]! = short[i]!)
    (p : Constraint) (answer : Bool)
    (h : partialEval short p = some answer) : p.eval full = answer := by
  induction p generalizing answer with
  | truth => simpa [partialEval, Constraint.eval] using h
  | equal a b =>
    by_cases hab : a = b
    · subst b
      simpa [partialEval, Constraint.eval] using h
    · by_cases hr : a < short.size ∧ b < short.size
      · have ha := agrees a hr.1
        have hb := agrees b hr.2
        simpa [partialEval, Constraint.eval, hab, hr, ha, hb] using h
      · simp [partialEval, hab, hr] at h
  | neg p ih =>
    cases hp : partialEval short p with
    | none => simp [partialEval, hp] at h
    | some value =>
      have hv := ih value hp
      simpa [partialEval, Constraint.eval, hp, hv] using h
  | both p q ihp ihq =>
    cases hp : partialEval short p with
    | none =>
      cases hq : partialEval short q with
      | none => simp [partialEval, hp, hq] at h
      | some value =>
        have hv := ihq value hq
        cases value <;> simp_all [partialEval, Constraint.eval]
    | some value =>
      have hv := ihp value hp
      cases hq : partialEval short q with
      | none => cases value <;> simp_all [partialEval, Constraint.eval]
      | some other =>
        have hw := ihq other hq
        cases value <;> cases other <;> simp_all [partialEval, Constraint.eval]

theorem rejected_prefix_excludes_every_completion (short full : Array Nat)
    (agrees : ∀ i, i < short.size → full[i]! = short[i]!)
    (p : Constraint) (h : partialEval short p = some false) :
    p.eval full ≠ true := by
  rw [partialEval_sound short full agrees p false h]
  decide

end PisotSpec.BlindNormalizedDescent
