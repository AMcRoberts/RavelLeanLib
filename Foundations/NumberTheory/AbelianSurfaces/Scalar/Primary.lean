/- Ravel Project, various models
References in docs/AbelianSurfaces.md. The joint generalized primary
argument of the scalar-two Taylor return in the 11 December draft. -/
import Mathlib

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar
variable {B V W : Type*} [CommRing B] [AddCommGroup V] [Module B V]
  [AddCommGroup W] [Module B W]

/-- Absence of a simultaneous eigenvector excludes every generalized
eigenvector, including on a nonreduced module. -/
theorem exclude_powers (I : Ideal B)
    (exclude : ∀ w : W, (∀ b ∈ I, b • w = 0) → w = 0)
    (n : ℕ) (w : W) (kill : ∀ b ∈ I ^ n, b • w = 0) : w = 0 := by
  induction n generalizing w with
  | zero => simpa using kill 1 (by simp)
  | succ n ih =>
    apply exclude
    intro b hb
    apply ih
    intro a ha
    rw [← mul_smul]
    exact kill _ (by rw [pow_succ]; exact Ideal.mul_mem_mul ha hb)

/-- Obtain a separating idempotent directly in the acting Artin algebra.
No diagonalizability or decomposition of the algebra is needed. -/
theorem primary_projector [IsArtinianRing B] (I : Ideal B) (N : ℕ) :
    ∃ (e : B) (k : ℕ), e * e = e ∧ e - 1 ∈ I^N ∧
      ∀ b ∈ I^k, e*b = 0 := by
  obtain ⟨n,h⟩ := IsArtinian.monotone_stabilizes
    (⟨(I ^ ·), @Ideal.pow_le_pow_right _ _ _⟩ : ℕ →o (Ideal B)ᵒᵈ)
  let k := n+N
  have stable (m : ℕ) (hm : n ≤ m) : I^n = I^m := h m hm
  have eq : I^k * I^k = I^k := by
    rw [← pow_add,← stable (k+k) (by unfold k; omega),← stable k (by unfold k; omega)]
  have fg : (I^k).FG := IsNoetherian.noetherian _
  have hle : (I^k : Ideal B) ≤ I^k • (I^k : Ideal B) := eq.ge
  obtain ⟨e,em,kill⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (I^k) (I^k : Ideal B) fg hle
  have id : e*(e-1)=0 := kill _ em
  rw [mul_sub,mul_one,sub_eq_zero] at id
  exact ⟨e,k,id,Ideal.pow_le_pow_right (by unfold k; omega : N ≤ k) em,kill⟩

/-- Isolate the whole generalized primary of an actual character from
all singleton columns at once. W can be their direct sum. -/
theorem separate [IsArtinianRing B] (I : Ideal B)
    (exclude : ∀ w : W, (∀ b ∈ I, b • w = 0) → w = 0)
    (v : V) (primary : ∃ N : ℕ, ∀ b ∈ I^N, b • v = 0) :
    ∃ e : B, e*e=e ∧ e • v = v ∧ ∀ w : W, e • w = 0 := by
  obtain ⟨N,hN⟩ := primary
  obtain ⟨e,k,id,mem,kill⟩ := primary_projector I N
  have fix := hN _ mem
  rw [sub_smul,one_smul,sub_eq_zero] at fix
  refine ⟨e,id,fix,fun w => exclude_powers I exclude k _ ?_⟩
  intro b hb
  rw [← mul_smul,mul_comm,kill b hb,zero_smul]

/-- Extract an actual joint eigenvector from a nonzero primary vector
using the least annihilating power. This also works for infinitely many tests. -/
theorem last_nonzero (I : Ideal B) (v : V) (nz : v ≠ 0)
    (primary : ∃ N : ℕ, ∀ b ∈ I^N, b • v = 0) :
    ∃ w : V, w ≠ 0 ∧ (∃ b : B, w = b • v) ∧ ∀ a ∈ I, a • w = 0 := by
  classical
  have kill := Nat.find_spec primary
  cases e : Nat.find primary with
  | zero =>
    rw [e] at kill
    exact False.elim (nz (by simpa using kill 1 (by simp)))
  | succ n =>
    have hit := Nat.find_min primary (show n < Nat.find primary by omega)
    push Not at hit
    obtain ⟨b,hb,ne⟩ := hit
    refine ⟨b • v,ne,⟨b,rfl⟩,fun a ha => ?_⟩
    rw [← mul_smul]
    apply kill
    rw [e,pow_succ']
    exact Ideal.mul_mem_mul ha hb

end Foundations.NumberTheory.AbelianSurfaces.Scalar
