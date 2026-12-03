import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.RingTheory.Ideal.Span

/-!
# Growth of the interaction carrier along a family `χ_M = P · Q₀ · x^k`

With `R = ℤ[β]` (or any integral domain), `q = Q₀(β)` and `G_k = R ⧸ (β^k q)`:

* `card_quot_span_mul`: `|R ⧸ (a b)| = |R ⧸ (a)| · |R ⧸ (b)|` for `a ≠ 0` — the exact sequence
  `0 → R ⧸ (b) → R ⧸ (a b) → R ⧸ (a) → 0`, the kernel identified by multiplication by `a` (cancellation in a
  domain; no Dedekind or maximal-order hypothesis).
* `card_carrier_succ` / `card_carrier_pow`: `|G_{k+1}| = |R ⧸ (β)| · |G_k|`, hence `|G_k| = |R ⧸ (β)|^k · |G_0|`
  (for `R = ℤ[x]/(P)`, `R ⧸ (β) ≅ ℤ/P(0)`): units do not grow the carrier, a nonunit multiplies it by `|P(0)|`.
* `affineRun_sub` / `affineRun_eq_of_pow_mul_eq_zero`: under the driven recurrence `z ↦ β z + d_t` with the same
  digits, two states differ by `β^k (z − z')` after `k` steps; a difference killed by `β^k` is forgotten.

Cardinalities are `Nat.card`, so infinite quotients (value `0`) are covered without a finiteness hypothesis.
(Mathematical content suggested by Codex; formalized here.)
-/

namespace PisotSpec

open Submodule

section Card

variable {R : Type*} [CommRing R] [IsDomain R]

/-- **Exact sequence count.** `|R ⧸ (a b)| = |R ⧸ (a)| · |R ⧸ (b)|` for `a ≠ 0` in an integral domain. -/
theorem card_quot_span_mul (a b : R) (ha : a ≠ 0) :
    Nat.card (R ⧸ Ideal.span {a * b}) =
      Nat.card (R ⧸ Ideal.span {a}) * Nat.card (R ⧸ Ideal.span {b}) := by
  set T : Submodule R R := Ideal.span {a * b} with hT
  set S : Submodule R R := Ideal.span {a} with hS
  have hTS : T ≤ S := Ideal.span_singleton_le_span_singleton.2 (dvd_mul_right a b)
  have hidx := Submodule.card_quotient_mul_card_quotient S T hTS
  -- the kernel of R ⧸ T → R ⧸ S is the image of S; multiplication by a identifies it with R ⧸ (b)
  let f : R →ₗ[R] S.map T.mkQ :=
    { toFun := fun r => ⟨T.mkQ (a * r),
        Submodule.mem_map.2 ⟨a * r, Ideal.mul_mem_right r _ (Ideal.mem_span_singleton_self a), rfl⟩⟩
      map_add' := by intro x y; ext; simp [mul_add]
      map_smul' := by
        intro c x; ext
        show T.mkQ (a * (c * x)) = c • T.mkQ (a * x)
        rw [← map_smul, smul_eq_mul, mul_left_comm] }
  have hf : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    exact ⟨r, by ext; simp [f, mul_comm]⟩
  have hker : LinearMap.ker f = Ideal.span {b} := by
    ext r
    simp only [LinearMap.mem_ker]
    constructor
    · intro h0
      have h1 : T.mkQ (a * r) = 0 := congrArg Subtype.val h0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h1
      exact Ideal.mem_span_singleton'.2 ⟨c, mul_left_cancel₀ ha (by rw [← hc]; ring)⟩
    · intro hr
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hr
      ext
      show T.mkQ (a * (c * b)) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Ideal.mem_span_singleton'.2 ⟨c, by ring⟩
  have e : (R ⧸ Ideal.span {b}) ≃ₗ[R] S.map T.mkQ :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hf)
  rw [← hidx, Nat.card_congr e.toEquiv.symm, mul_comm]

/-- **Carrier growth, one zero factor.** `|R ⧸ (β^{k+1} q)| = |R ⧸ (β)| · |R ⧸ (β^k q)|`. -/
theorem card_carrier_succ (β q : R) (hβ : β ≠ 0) (k : ℕ) :
    Nat.card (R ⧸ Ideal.span {β ^ (k + 1) * q}) =
      Nat.card (R ⧸ Ideal.span {β}) * Nat.card (R ⧸ Ideal.span {β ^ k * q}) := by
  rw [show β ^ (k + 1) * q = β * (β ^ k * q) by ring]
  exact card_quot_span_mul β _ hβ

/-- **Carrier growth law.** `|G_k| = |R ⧸ (β)|^k · |G_0|`. -/
theorem card_carrier_pow (β q : R) (hβ : β ≠ 0) (k : ℕ) :
    Nat.card (R ⧸ Ideal.span {β ^ k * q}) =
      Nat.card (R ⧸ Ideal.span {β}) ^ k * Nat.card (R ⧸ Ideal.span {q}) := by
  induction k with
  | zero => simp
  | succ k ih => rw [card_carrier_succ β q hβ k, ih, pow_succ]; ring

end Card

section Memory

variable {A : Type*} [CommRing A]

/-- The driven recurrence `z_{t+1} = β z_t + d_t` run for `k` steps on the digits `d`. -/
def affineRun (β : A) (d : ℕ → A) : ℕ → A → A
  | 0, z => z
  | k + 1, z => β * affineRun β d k z + d k

/-- **Same digits, difference contracts by `β^k`.** -/
theorem affineRun_sub (β : A) (d : ℕ → A) (k : ℕ) (z z' : A) :
    affineRun β d k z - affineRun β d k z' = β ^ k * (z - z') := by
  induction k with
  | zero => simp [affineRun]
  | succ k ih =>
    simp only [affineRun]
    rw [show β * affineRun β d k z + d k - (β * affineRun β d k z' + d k)
        = β * (affineRun β d k z - affineRun β d k z') by ring, ih]
    ring

/-- **Finite memory of the zero-factor layers.** A difference killed by `β^k` is forgotten after `k` steps under
identical digits. -/
theorem affineRun_eq_of_pow_mul_eq_zero (β : A) (d : ℕ → A) (k : ℕ) (z z' : A)
    (h : β ^ k * (z - z') = 0) : affineRun β d k z = affineRun β d k z' := by
  have := affineRun_sub β d k z z'
  rw [h] at this
  exact sub_eq_zero.1 this

end Memory

end PisotSpec
