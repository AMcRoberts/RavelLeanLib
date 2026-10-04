import Foundations.Spectral.GeneralHNF
import Foundations.Spectral.BetaPrimaryFiniteness

/-!
# The rational β-multiplication is the companion action
-/

namespace Foundations.Spectral

open Foundations.FiniteAdelicCarrier.Executable Foundations.Spectral.BetaPrimary

theorem rationalBetaMul_eq_ratAct (R : ExactPowerBasisRing) (q : QCoordinateState R.rank) :
    rationalBetaMul R q = ratAct (betaCompanionMatrix R) q := by
  funext i
  have hn : 0 < R.rank := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  set last : Fin R.rank := ⟨R.rank - 1, by omega⟩ with hlast
  simp only [ratAct, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    eq_intCast, rationalBetaMul]
  have hsplit : ∀ j : Fin R.rank, ((betaCompanionMatrix R i j : ℤ) : ℚ) * q j =
      (if j = last then -(zcoeff R.relation i.1 : ℚ) * q j else 0) +
      (if j ≠ last ∧ i.1 = j.1 + 1 then q j else 0) := by
    intro j
    rw [betaCompanionMatrix_apply]
    by_cases hj : j = last
    · have hj' : j.1 = R.rank - 1 := by rw [hj]
      rw [if_pos hj', if_pos hj, if_neg (by simp [hj])]
      push_cast; ring
    · have hj' : j.1 ≠ R.rank - 1 := fun h => hj (Fin.ext h)
      by_cases hi : i.1 = j.1 + 1 <;> simp [hj, hj', hi]
  rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib]
  have h1 : ∑ j : Fin R.rank, (if j = last then -(zcoeff R.relation i.1 : ℚ) * q j else 0) =
      -(zcoeff R.relation i.1 : ℚ) * q last := by
    simp
  have h2 : ∑ j : Fin R.rank, (if j ≠ last ∧ i.1 = j.1 + 1 then q j else 0) =
      (if i.1 = 0 then 0 else qcoeff q (i.1 - 1)) := by
    by_cases h0 : i.1 = 0
    · rw [if_pos h0]
      apply Finset.sum_eq_zero
      intro j _
      rw [if_neg]
      rintro ⟨_, h⟩
      omega
    · rw [if_neg h0]
      have hi1 : i.1 - 1 < R.rank := by omega
      rw [Finset.sum_eq_single (⟨i.1 - 1, hi1⟩ : Fin R.rank)]
      · rw [if_pos, qcoeff, dif_pos hi1]
        refine ⟨?_, by simp; omega⟩
        intro h
        have := congrArg Fin.val h
        simp [hlast] at this
        have := i.isLt
        omega
      · intro j _ hne
        rw [if_neg]
        rintro ⟨_, h⟩
        apply hne
        ext
        simp
        omega
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2]
  rw [sub_eq_add_neg]
  have : qcoeff q (R.rank - 1) = q last := by
    rw [qcoeff, dif_pos (by omega)]
  rw [this]
  ring

theorem ratAct_injective {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hdet : A.det ≠ 0) :
    Function.Injective (ratAct A) := by
  intro x y hxy
  have hd : ((A.det : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hdet
  have h1 : (A.adjugate.map (Int.castRingHom ℚ)) * (A.map (Int.castRingHom ℚ)) =
      ((A.det : ℤ) : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
    set f := Int.castRingHom ℚ
    have e1 : A.adjugate.map f = (A.map f).adjugate := f.map_adjugate A
    have e2 : (A.map f).det = f A.det := (RingHom.map_det f A).symm
    rw [e1, Matrix.adjugate_mul, e2]
    simp [f]
  have h2 : ∀ z : Fin n → ℚ, (A.adjugate.map (Int.castRingHom ℚ)).mulVec (ratAct A z) =
      ((A.det : ℤ) : ℚ) • z := by
    intro z
    simp only [ratAct, Matrix.mulVecLin_apply]
    rw [Matrix.mulVec_mulVec, h1, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h3 := h2 x
  rw [hxy, h2 y] at h3
  exact (smul_right_injective _ hd h3).symm

theorem ratAct_iterate_surjective {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hdet : A.det ≠ 0)
    (k : ℕ) : Function.Surjective ((⇑(ratAct A))^[k]) := by
  have hs : Function.Surjective (ratAct A) :=
    LinearMap.injective_iff_surjective.1 (ratAct_injective A hdet)
  induction k with
  | zero => exact Function.surjective_id
  | succ k ih => rw [Function.iterate_succ]; exact ih.comp hs

end Foundations.Spectral
