import Foundations.Substitutions.Dynamics.FormalLift
import Foundations.Substitutions.Dynamics.TrapIntertwining

/-!
# Endpoint-charge rules for consecutive overlap pieces (Codex, 2026-11-17)

Column convention: `formalStep o d j k = M d + c_k(σ y) - c_j(σ x)` with `c_j` the prefix letter count.
For any integer matrix `P` (for instance `p(M)`, `p` the Perron factor), the CHARGE of a letter `a` is
`P e_a`.

* `formalStep_succ_first`, `formalStep_succ_second`, `formalStep_succ_both`: consecutive pieces differ
  by `-e_a`, `+e_b`, `e_b - e_a` for the letters `a`, `b` ending at the cut.
* `cut_first_charge`, `cut_second_charge`: if two pieces adjacent across a cut that advances only one
  sheet both lie in `ker P`, the ending letter has zero charge.
* `cut_both_charge`: across a simultaneous cut, the two ending letters have equal charge.
* `translation_charge`: if `P` commutes with `M` and both parent and child vectors lie in `ker P`, the
  translation lies in `ker P`.

These are identities; that every non-coincident description needs a nonzero charge is NOT claimed.
-/

namespace PisotSpec

namespace Subst

variable {n : ℕ} (σ : Subst n)

theorem count_take_succZ (l : List (Fin n)) (j : ℕ) (hj : j < l.length) (a : Fin n) :
    (((l.take (j + 1)).count a : ℕ) : ℤ) = ((l.take j).count a : ℤ) + if l[j] = a then 1 else 0 := by
  have ht : l.take (j + 1) = l.take j ++ [l[j]] := by
    rw [List.take_succ, List.getElem?_eq_getElem hj]; rfl
  rw [ht, List.count_append]
  by_cases h : l[j] = a
  · subst h; simp
  · simp [h, List.count_cons]

theorem formalStep_succ_first (o : Overlap n) (d : Fin n → ℤ) (j k : ℕ)
    (hj : j < (σ.img o.1).length) :
    σ.formalStep o d (j + 1) k = σ.formalStep o d j k - Pi.single ((σ.img o.1)[j]) 1 := by
  funext a
  simp only [formalStep, Pi.sub_apply, Pi.single_apply]
  rw [count_take_succZ _ _ hj]
  by_cases h : (σ.img o.1)[j] = a
  · subst h; simp; ring
  · have h' : a ≠ (σ.img o.1)[j] := fun e => h e.symm
    simp [h, h']

theorem formalStep_succ_second (o : Overlap n) (d : Fin n → ℤ) (j k : ℕ)
    (hk : k < (σ.img o.2.1).length) :
    σ.formalStep o d j (k + 1) = σ.formalStep o d j k + Pi.single ((σ.img o.2.1)[k]) 1 := by
  funext a
  simp only [formalStep, Pi.add_apply, Pi.single_apply]
  rw [count_take_succZ _ _ hk]
  by_cases h : (σ.img o.2.1)[k] = a
  · subst h; simp; ring
  · have h' : a ≠ (σ.img o.2.1)[k] := fun e => h e.symm
    simp [h, h']

theorem formalStep_succ_both (o : Overlap n) (d : Fin n → ℤ) (j k : ℕ)
    (hj : j < (σ.img o.1).length) (hk : k < (σ.img o.2.1).length) :
    σ.formalStep o d (j + 1) (k + 1) =
      σ.formalStep o d j k + Pi.single ((σ.img o.2.1)[k]) 1 - Pi.single ((σ.img o.1)[j]) 1 := by
  rw [formalStep_succ_first σ o d j (k + 1) hj, formalStep_succ_second σ o d j k hk]

theorem cut_first_charge (P : Matrix (Fin n) (Fin n) ℤ) {o : Overlap n} {d : Fin n → ℤ} {j k : ℕ}
    (hj : j < (σ.img o.1).length) (h1 : P.mulVec (σ.formalStep o d j k) = 0)
    (h2 : P.mulVec (σ.formalStep o d (j + 1) k) = 0) :
    P.mulVec (Pi.single ((σ.img o.1)[j]) 1) = 0 := by
  rw [formalStep_succ_first σ o d j k hj, Matrix.mulVec_sub, h1, zero_sub, neg_eq_zero] at h2
  exact h2

theorem cut_second_charge (P : Matrix (Fin n) (Fin n) ℤ) {o : Overlap n} {d : Fin n → ℤ} {j k : ℕ}
    (hk : k < (σ.img o.2.1).length) (h1 : P.mulVec (σ.formalStep o d j k) = 0)
    (h2 : P.mulVec (σ.formalStep o d j (k + 1)) = 0) :
    P.mulVec (Pi.single ((σ.img o.2.1)[k]) 1) = 0 := by
  rw [formalStep_succ_second σ o d j k hk, Matrix.mulVec_add, h1, zero_add] at h2
  exact h2

theorem cut_both_charge (P : Matrix (Fin n) (Fin n) ℤ) {o : Overlap n} {d : Fin n → ℤ} {j k : ℕ}
    (hj : j < (σ.img o.1).length) (hk : k < (σ.img o.2.1).length)
    (h1 : P.mulVec (σ.formalStep o d j k) = 0)
    (h2 : P.mulVec (σ.formalStep o d (j + 1) (k + 1)) = 0) :
    P.mulVec (Pi.single ((σ.img o.1)[j]) 1) = P.mulVec (Pi.single ((σ.img o.2.1)[k]) 1) := by
  rw [formalStep_succ_both σ o d j k hj hk, Matrix.mulVec_sub, Matrix.mulVec_add, h1, zero_add,
    sub_eq_zero] at h2
  exact h2.symm

theorem formalStep_eq_add (o : Overlap n) (d : Fin n → ℤ) (j k : ℕ) :
    σ.formalStep o d j k = σ.mat.mulVec d + σ.formalStep o 0 j k := by
  funext a
  simp [formalStep]
  ring

theorem translation_charge (P : Matrix (Fin n) (Fin n) ℤ) (hPM : P * σ.mat = σ.mat * P)
    {o : Overlap n} {d : Fin n → ℤ} {j k : ℕ} (hd : P.mulVec d = 0)
    (hc : P.mulVec (σ.formalStep o d j k) = 0) : P.mulVec (σ.formalStep o 0 j k) = 0 := by
  rw [formalStep_eq_add σ o d j k, Matrix.mulVec_add, Matrix.mulVec_mulVec, hPM,
    ← Matrix.mulVec_mulVec, hd, Matrix.mulVec_zero, zero_add] at hc
  exact hc

/-- Codex continuation: the interval vector retains the ORIGINAL endpoint
letters. A zero projected separation does not erase those endpoint charges. -/
theorem ovCoeff_vector (ℓ : Fin n → ℝ) (o : Overlap n) (d : Fin n → ℤ) :
    ovCoeff ℓ o d =
      (if ℓ o.1 ≤ o.2.2 + ℓ o.2.1 then Pi.single o.1 1 else d + Pi.single o.2.1 1) -
      (if 0 ≤ o.2.2 then d else 0) := by
  funext a
  by_cases h1 : ℓ o.1 ≤ o.2.2 + ℓ o.2.1 <;>
    by_cases h2 : 0 ≤ o.2.2 <;> simp [ovCoeff, h1, h2, Pi.single_apply]

theorem interval_charge_of_offset_zero (P : Matrix (Fin n) (Fin n) ℤ)
    (ℓ : Fin n → ℝ) (o : Overlap n) (d : Fin n → ℤ) (hd : P.mulVec d = 0) :
    P.mulVec (ovCoeff ℓ o d) =
      if ℓ o.1 ≤ o.2.2 + ℓ o.2.1 then P.mulVec (Pi.single o.1 1)
      else P.mulVec (Pi.single o.2.1 1) := by
  rw [ovCoeff_vector]
  split_ifs <;> simp [Matrix.mulVec_sub, Matrix.mulVec_add, hd]

/-- A nonzero endpoint charge under a polynomial vanishing at beta is a
sound ORIGINAL-factor certificate. This does not use a factorization of the
original characteristic polynomial or assume that every NC source has such
a charge. The polynomial can be the minimal polynomial of the chosen field. -/
theorem polynomial_charge_not_irreducible {β : ℝ} {ℓ : Fin n → ℝ}
    (lengths : σ.LengthVec β ℓ) (p : Polynomial ℚ)
    (root : (p.map (algebraMap ℚ ℝ)).eval β = 0) (v : Fin n → ℚ)
    (nonzero : (Polynomial.aeval (σ.mat.map (Int.castRingHom ℚ)) p).mulVec v ≠ 0) :
    ¬ Irreducible (σ.mat.charpoly.map (Int.castRingHom ℚ)) := by
  intro irreducible
  apply no_carrier_of_irreducible σ.mat irreducible β ℓ lengths.1 lengths.2
    ((Polynomial.aeval (σ.mat.map (Int.castRingHom ℚ)) p).mulVec v) nonzero
  rw [Lam_aeval σ.mat β ℓ lengths.2, root, zero_mul]

end Subst

end PisotSpec
