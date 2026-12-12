import Foundations.Substitutions.GreedySignOracle

/-! A kernel-reducible fast path for the exact total sign oracle. The finite
replay is an optimization, not a precision verdict: exhaustion falls through
to the original total bisection. Returned answers are proved equal to it. -/

namespace Foundations.Substitutions
open Foundations.RootIsolation
variable {n : ℕ}

def bisectSignReplay (p : PolyQ) (v : Fin n → ℤ) (R : ℚ) : ℕ → ℚ → ℚ → Option ℤ
  | 0, _, _ => none
  | fuel+1, lo, hi =>
    match lipTest v R lo hi with
    | some s => some s
    | none =>
      if p.eval ((lo+hi)/2) < 0 then bisectSignReplay p v R fuel ((lo+hi)/2) hi
      else if 0 < p.eval ((lo+hi)/2) then bisectSignReplay p v R fuel lo ((lo+hi)/2)
      else some (rationalSign (vecEval v ((lo+hi)/2)))

theorem bisectSignReplay_eq (p : PolyQ) (v : Fin n → ℤ) (R : ℚ) :
    ∀ fuel lo hi (h : BisectHyp p v R lo hi) s,
      bisectSignReplay p v R fuel lo hi = some s → bisectSign p v R lo hi h = s := by
  intro fuel
  induction fuel with
  | zero => intro lo hi h s hs; simp [bisectSignReplay] at hs
  | succ fuel ih =>
    intro lo hi h s hs
    rw [bisectSign.eq_1]
    cases hl : lipTest v R lo hi with
    | some t =>
      simp [bisectSignReplay,hl] at hs
      simpa [hl] using hs
    | none =>
      simp only [hl]
      simp only [bisectSignReplay,hl] at hs
      by_cases h1 : p.eval ((lo+hi)/2) < 0
      · simp only [dif_pos h1, if_pos h1] at hs ⊢
        exact ih _ _ (h.right h1) _ hs
      · simp only [dif_neg h1, if_neg h1] at hs ⊢
        by_cases h2 : 0 < p.eval ((lo+hi)/2)
        · simp only [dif_pos h2, if_pos h2] at hs ⊢
          exact ih _ _ (h.left h2) _ hs
        · simpa only [dif_neg h2, if_neg h2, Option.some.injEq] using hs

def bisectSignFast (p : PolyQ) (v : Fin n → ℤ) (R lo hi : ℚ)
    (h : BisectHyp p v R lo hi) : ℤ :=
  match bisectSignReplay p v R 64 lo hi with
  | some s => s
  | none => bisectSign p v R lo hi h

theorem bisectSignFast_eq (p : PolyQ) (v : Fin n → ℤ) (R lo hi : ℚ)
    (h : BisectHyp p v R lo hi) : bisectSignFast p v R lo hi h = bisectSign p v R lo hi h := by
  unfold bisectSignFast
  cases hs : bisectSignReplay p v R 64 lo hi with
  | none => rfl
  | some s => exact (bisectSignReplay_eq p v R 64 lo hi h s hs).symm

-- Exact replay samples; the zero vector is handled directly by `certOracle`.
-- #eval bisectSignReplay (quotientRelationPolynomial [1,1])
--   (fun i : Fin 2 => if i.val = 0 then -1 else 1) 2 8 (3/2) (7/4)
-- #eval bisectSignReplay (quotientRelationPolynomial [-1,3])
--   (fun i : Fin 2 => if i.val = 0 then -3 else 1) 3 8 (5/2) (11/4)
-- 
end Foundations.Substitutions
