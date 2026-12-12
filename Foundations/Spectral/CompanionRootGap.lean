import Mathlib

/-!
# Rational roots of companion polynomials

The positive-coefficient spectral gap that used to live here was superseded: the gap
now comes from the internal law's own separation clause. It is archived in
`slop/OldCompanionRootGapPositive.lean`.
-/

namespace Foundations
namespace Spectral

open Finset

/-! ### Why the boundary/degenerate window cases exist at all

The (archived) positive-coefficient gap only separated `β` from every *other*
root. It said nothing about whether `β` itself can be rational. It can:
`rel=[2,1]` gives `X²-X-2=(X-2)(X+1)`, `β=2` exactly. `companion_rational_root_is_integer`
below is the classical fact this is an instance of -- the companion relation
is a monic integer polynomial, so any rational root of it is forced (by the
integral root theorem) to be an *integer*, never a non-integer rational.

This is the actual structural reason the numeric sweep produced honest
"undecided" verdicts for exactly `rel=[2,1]`, `[3,2]`, `[4,3]`, `[6,1]`, and
none of the others: whenever `β` is rational (hence an integer, by this
theorem), *every* `E.value` and every `omega_dual` box edge is a
`ℤ`-linear combination of integer powers of an integer -- an ordinary
integer. Two integers are either apart by a full unit or exactly equal;
there is no infinitesimally-thin-but-nonzero gap for extra bisection
precision to resolve, because there is nothing in between to resolve. An
exact tie there is a real mathematical equality, decidable on the spot by
substituting the known integer root, not a precision shortfall. -/

open Polynomial in
/-- **The companion relation's only rational roots are integers.**
`X^n - Σ rel(j) X^j` is monic over `ℤ`; by the classical integral root
theorem (`Polynomial.exists_integer_of_is_root_of_monic`), any rational root
of a monic integer polynomial is an integer. No dominant-contracting theory, no analytic
argument -- this is pure unique-factorization-domain algebra, and it holds
for every relation in the family, not a hand-picked subset. -/
theorem companion_rational_root_is_integer
    {n : ℕ} (rel : Fin n → ℤ) (r : ℚ)
    (hr : r ^ n = ∑ i : Fin n, (rel i : ℚ) * r ^ (i : ℕ)) :
    ∃ k : ℤ, r = (k : ℚ) := by
  classical
  set q : Polynomial ℤ := ∑ i : Fin n, C (rel i) * X ^ (i : ℕ) with hq_def
  set p : Polynomial ℤ := X ^ n - q with hp_def
  have hqdeg : q.degree < (n : ℕ) := by
    rcases eq_or_ne q 0 with hq0 | hq0
    · rw [hq0]; exact WithBot.bot_lt_coe n
    · have hn0 : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · exfalso; apply hq0; subst h0; simp [hq_def]
        · exact h0
      have hnd : q.natDegree ≤ n - 1 := by
        apply natDegree_sum_le_of_forall_le
        intro i _
        have hilt := i.isLt
        calc (C (rel i) * X ^ (i : ℕ)).natDegree ≤ (i : ℕ) := natDegree_C_mul_X_pow_le _ _
          _ ≤ n - 1 := by omega
      calc q.degree = (q.natDegree : WithBot ℕ) := degree_eq_natDegree hq0
        _ ≤ ((n - 1 : ℕ) : WithBot ℕ) := by exact_mod_cast hnd
        _ < (n : WithBot ℕ) := by
              have hlt : n - 1 < n := Nat.sub_lt hn0 Nat.one_pos
              exact_mod_cast hlt
  have hmonic : p.Monic := monic_X_pow_sub hqdeg
  have hroot : aeval r p = 0 := by
    have : aeval r p = r ^ n - ∑ i : Fin n, (rel i : ℚ) * r ^ (i : ℕ) := by
      simp [hp_def, hq_def, map_sub, map_sum, map_mul, aeval_X_pow, aeval_C]
    rw [this, hr, sub_self]
  obtain ⟨k, hk, -⟩ := exists_integer_of_is_root_of_monic hmonic hroot
  exact ⟨k, hk⟩

end Spectral
end Foundations
