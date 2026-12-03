import Foundations.Substitutions.Dynamics.TrapSwapRank
import Foundations.Substitutions.Dynamics.FreeSymmetryGlue

/-!
# A trap forces an even gluing index of its trap matrix

The swap `(x, y, u) ↦ (y, x, −u)` is a fixed-point-free involution of the swap-closed trap `swapClose T`,
commutes with the child-count matrix `trapMat` and preserves the overlap length (`TrapSwapRank`). Transported to
`Fin m`, `free_symmetry_dvd_glue` with `g = 2` gives: every integral splitting constant of the trap matrix is
even (`trap_glue_even`), under the Perron hypotheses (`dim ker f = deg f`, the overlap length nonzero on
`ker f`). This is the d = 2 lift-level divisibility as a theorem about traps, with no class condition.
-/

namespace PisotSpec
namespace Subst

open Polynomial Matrix Module Foundations.Substitutions.Dynamics.SymmetricPerron
  Foundations.Substitutions.Dynamics.FreeSymmetryGlue

variable {n : ℕ} (σ : Subst n)

/-- States of the swap-closed trap, indexed by `Fin m`. -/
noncomputable def trapEqv (T : Finset (Overlap n)) :
    {o // o ∈ swapClose T} ≃ Fin (Fintype.card {o // o ∈ swapClose T}) :=
  Fintype.equivFin _

/-- The trap matrix over `ℚ`, indexed by `Fin m`. -/
noncomputable def trapMatQ (β : ℝ) (ℓ : Fin n → ℝ) (T : Finset (Overlap n)) :
    Matrix (Fin (Fintype.card {o // o ∈ swapClose T})) (Fin (Fintype.card {o // o ∈ swapClose T})) ℚ :=
  fun i j => (σ.trapMat β ℓ T ((trapEqv T).symm i) ((trapEqv T).symm j) : ℚ)

/-- The overlap length, indexed by `Fin m`. -/
noncomputable def trapW (ℓ : Fin n → ℝ) (T : Finset (Overlap n)) :
    Fin (Fintype.card {o // o ∈ swapClose T}) → ℝ :=
  fun i => olen ℓ ((trapEqv T).symm i).1

/-- The swap on the states. -/
def swapState (T : Finset (Overlap n)) : {o // o ∈ swapClose T} ≃ {o // o ∈ swapClose T} where
  toFun o := ⟨swapO o.1, mem_swapClose_swapO o.2⟩
  invFun o := ⟨swapO o.1, mem_swapClose_swapO o.2⟩
  left_inv o := by simp
  right_inv o := by simp

/-- The swap on `Fin m`. -/
noncomputable def trapSwap (T : Finset (Overlap n)) : Equiv.Perm (Fin (Fintype.card {o // o ∈ swapClose T})) :=
  (trapEqv T).symm.trans ((swapState T).trans (trapEqv T))

theorem trapSwap_symm_apply (T : Finset (Overlap n)) (i : Fin (Fintype.card {o // o ∈ swapClose T})) :
    (trapEqv T).symm (trapSwap T i) = swapState T ((trapEqv T).symm i) := by
  simp [trapSwap]

theorem trapSwap_trapSwap (T : Finset (Overlap n)) (i : Fin (Fintype.card {o // o ∈ swapClose T})) :
    trapSwap T (trapSwap T i) = i := by
  apply (trapEqv T).symm.injective
  rw [trapSwap_symm_apply, trapSwap_symm_apply]
  exact (swapState T).left_inv _

/-- **A trap forces an even gluing index of its trap matrix.** -/
theorem trap_glue_even {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : ∀ a, 0 < ℓ a) {T : Finset (Overlap n)}
    (hT : σ.IsTrapSet β ℓ T) (hTne : T.Nonempty) {f : ℚ[X]} (hf : Irreducible f)
    (hdim : finrank ℚ (V (σ.trapMatQ β ℓ T) f) = f.natDegree)
    (hwV : ∃ v ∈ V (σ.trapMatQ β ℓ T) f, ∑ i, trapW ℓ T i * (v i : ℝ) ≠ 0)
    (G : ℕ) (hsplit : ∀ i, ∃ p q : Fin (Fintype.card {o // o ∈ swapClose T}) → ℤ,
      (G : ℤ) • (Pi.single i 1 : _ → ℤ) = p + q ∧ (fun j => (p j : ℚ)) ∈ V (σ.trapMatQ β ℓ T) f ∧
        ∑ j, trapW ℓ T j * (q j : ℝ) = 0) : 2 ∣ G := by
  classical
  set π := trapSwap T with hπdef
  have hcl := (hT.swapClose σ).1
  have hfree : ∀ i, π i ≠ i := by
    intro i h
    have h' := congrArg (fun j => ((trapEqv T).symm j).1) h
    simp only [hπdef, trapSwap_symm_apply, swapState, Equiv.coe_fn_mk] at h'
    exact swapO_ne_self (hcl _ ((trapEqv T).symm i).2).2 h'
  have hinv : ∀ i, π (π i) = i := trapSwap_trapSwap T
  have hπM : ∀ i j, σ.trapMatQ β ℓ T (π i) (π j) = σ.trapMatQ β ℓ T i j := by
    intro i j
    simp only [trapMatQ, hπdef, trapSwap_symm_apply]
    exact_mod_cast σ.trapMat_swap β ℓ T _ _
  have hw : ∀ i, trapW ℓ T (π i) = trapW ℓ T i := by
    intro i
    simp only [trapW, hπdef, trapSwap_symm_apply, swapState, Equiv.coe_fn_mk, olen_swapO]
  -- orbit representatives
  let O : Finset (Fin (Fintype.card {o // o ∈ swapClose T})) := Finset.univ.filter fun i => i < π i
  let e0 : O × Fin 2 → Fin (Fintype.card {o // o ∈ swapClose T}) := fun oj =>
    if oj.2 = 0 then oj.1.1 else π oj.1.1
  have he0 : Function.Bijective e0 := by
    constructor
    · rintro ⟨⟨o, ho⟩, j⟩ ⟨⟨o', ho'⟩, j'⟩ h
      have ho1 : o < π o := (Finset.mem_filter.1 ho).2
      have ho1' : o' < π o' := (Finset.mem_filter.1 ho').2
      fin_cases j <;> fin_cases j' <;> simp only [e0, Fin.zero_eta, Fin.isValue, ↓reduceIte,
        Fin.mk_one, one_ne_zero] at h
      · subst h; rfl
      · exfalso; rw [h, hinv] at ho1; exact absurd (ho1.trans ho1') (lt_irrefl _)
      · exfalso; rw [← h, hinv] at ho1'; exact absurd (ho1.trans ho1') (lt_irrefl _)
      · have := congrArg π h; rw [hinv, hinv] at this; subst this; rfl
    · intro i
      rcases lt_or_gt_of_ne (hfree i).symm with hlt | hgt
      · exact ⟨(⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩⟩, 0), by simp [e0]⟩
      · refine ⟨(⟨π i, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hinv]; exact hgt⟩⟩, 1), ?_⟩
        simp [e0, hinv]
  let e := Equiv.ofBijective e0 he0
  have he : ∀ oj : O × Fin 2, e oj = (π ^ (oj.2 : ℕ)) oj.1 := by
    rintro ⟨o, j⟩
    fin_cases j <;> simp [e, e0]
  have hw0 : ∃ i, trapW ℓ T i ≠ 0 := by
    obtain ⟨o, ho⟩ := hTne
    have hoS : o ∈ swapClose T := by simp [swapClose, ho]
    refine ⟨trapEqv T ⟨o, hoS⟩, ?_⟩
    simp only [trapW, Equiv.symm_apply_apply]
    exact (olen_pos_of_isOverlap hℓ (hT.overlap o ho)).ne'
  exact free_symmetry_dvd_glue (σ.trapMatQ β ℓ T) hf hdim π hπM (trapW ℓ T) hw hwV G hsplit O 2
    (by norm_num) e he hw0

end Subst
end PisotSpec
