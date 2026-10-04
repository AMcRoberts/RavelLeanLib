import Foundations.Substitutions.GreedyIntegerCut
import Foundations.Substitutions.ParryReturnLattice
import Foundations.FiniteAdelicCarrier.ExecutableCompletionTowers

/-!
# The greedy integer vectors transport the Parry substitution

The integer greedy vectors `v_a` satisfy `β v_a = Σ_{b ∈ σ(a)} v_b` in the power
basis of the relation, for the Parry substitution `σ` of the greedy cut:
`ExactWeightTransportValid`. This is `β v_a = d_{a+1} v_0 + v_{a+1}`, with
`v_0 = e_0`, and `v_N` equal to `v_m` (periodic) or `0` (finite), which is the
integer-vector cut.
-/

namespace Foundations.Substitutions

open Foundations.WordSubstitution Foundations.FiniteAdelicCarrier Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.ParryEndpoint Foundations.RootIsolation

section Helpers

theorem zcoeff_ofFn {n : ℕ} (v : Fin n → ℤ) (i : Fin n) :
    zcoeff (List.ofFn v) i.val = v i := by
  simp [zcoeff, List.getD_eq_getElem?_getD, List.getElem?_ofFn]

theorem zcoeff_range_map (n : ℕ) (f : ℕ → ℤ) (i : ℕ) (hi : i < n) :
    zcoeff ((List.range n).map f) i = f i := by
  simp [zcoeff, List.getD_eq_getElem?_getD, hi]

theorem foldl_zadd_zcoeff {A : Type*} (n : ℕ) (w : A → ZVector) :
    ∀ (u : List A) (acc : ZVector) (i : ℕ), i < n →
      zcoeff (u.foldl (fun acc a => zadd n acc (w a)) acc) i =
        zcoeff acc i + (u.map fun b => zcoeff (w b) i).sum := by
  intro u
  induction u with
  | nil => intro acc i hi; simp
  | cons a u ih =>
      intro acc i hi
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih _ i hi]
      unfold zadd
      rw [zcoeff_range_map n _ i hi]
      ring

end Helpers

section Transport

open ParryReturn

variable {rel : List ℤ} (D : GreedyMethodDomain rel)

theorem greedyVec_zero (i : Fin rel.length) :
    greedyVec D 0 i = if i.1 = 0 then 1 else 0 := rfl

theorem greedyVec_succ (k : ℕ) (i : Fin rel.length) :
    greedyVec D (k + 1) i =
      greedyStep rel D.pos ⌊D.β * greedyState D k⌋ (greedyVec D k) i := rfl

/-- The greedy digit is the floor of `β x_k`, as an integer. -/
theorem greedyDigits_getD (k : ℕ) (hk : k < greedyCut D) :
    (((greedyDigits D).getD k 0 : ℕ) : ℤ) = ⌊D.β * greedyState D k⌋ := by
  have hx : 0 ≤ D.β * greedyState D k :=
    mul_nonneg (by linarith [D.one_lt]) (greedyState_mem D k).1
  have : (greedyDigits D).getD k 0 = ⌊D.β * greedyState D k⌋₊ := by
    simp [greedyDigits, hk]
  rw [this]
  exact Int.natCast_floor_eq_floor hx

/-- Multiplication by `β` is the greedy step with digit `0`, coordinatewise. -/
theorem betaMul_greedy (v : Fin rel.length → ℤ) (i : Fin rel.length) :
    zcoeff (ExactPowerBasisRing.betaMul ⟨rel.length, rel.map Neg.neg⟩
      (znormalize rel.length (List.ofFn v))) i.val = greedyStep rel D.pos 0 v i := by
  have hn := D.pos
  unfold ExactPowerBasisRing.betaMul
  rw [zcoeff_range_map _ _ _ i.isLt]
  have htop : zcoeff (znormalize rel.length (List.ofFn v)) (rel.length - 1) =
      v ⟨rel.length - 1, by omega⟩ := by
    rw [zcoeff_znormalize_of_lt _ _ _ (by omega)]
    exact zcoeff_ofFn v ⟨rel.length - 1, by omega⟩
  have hrel : zcoeff (rel.map Neg.neg : ZVector) i.val = -(rel.getD i.val 0) := by
    simp [zcoeff, List.getD_eq_getElem?_getD, i.isLt]
  show ((if i.val = 0 then 0 else
      zcoeff (znormalize rel.length (List.ofFn v)) (i.val - 1)) -
      zcoeff (znormalize rel.length (List.ofFn v)) (rel.length - 1) *
        zcoeff (rel.map Neg.neg : ZVector) i.val) = _
  rw [htop, hrel]
  unfold greedyStep
  by_cases h0 : i.val = 0
  · simp [h0]
  · have hlt : i.val - 1 < rel.length := by have := i.isLt; omega
    rw [zcoeff_znormalize_of_lt _ _ _ hlt]
    have := zcoeff_ofFn v ⟨i.val - 1, hlt⟩
    simp [h0, this]

theorem list_eq_of_zcoeff {n : ℕ} {l1 l2 : ZVector} (h1 : l1.length = n) (h2 : l2.length = n)
    (h : ∀ i, i < n → zcoeff l1 i = zcoeff l2 i) : l1 = l2 := by
  apply List.ext_getElem (h1.trans h2.symm)
  intro i hi1 hi2
  have := h i (h1 ▸ hi1)
  simpa [zcoeff, List.getD_eq_getElem?_getD, hi1, hi2] using this

theorem wordPowerBasisVector_length {A : Type*} (n : ℕ) (w : A → ZVector) (u : List A) :
    (wordPowerBasisVector n w u).length = n := by
  unfold wordPowerBasisVector
  have : ∀ (acc : ZVector), acc.length = n →
      (u.foldl (fun acc a => zadd n acc (w a)) acc).length = n := by
    induction u with
    | nil => intro acc h; simpa using h
    | cons a u ih => intro acc _; simp only [List.foldl_cons]; exact ih _ (by simp [zadd])
  exact this _ (by simp [zzero])

/-- **The greedy integer vectors transport the Parry substitution**:
`β v_a = Σ_{b ∈ σ(a)} v_b` in the power basis of the relation. -/
theorem parry_weightTransport
    (hirr : Irreducible (quotientRelationPolynomial rel).toPolynomial) :
    ExactWeightTransportValid (⟨rel.length, rel.map Neg.neg⟩ : ExactPowerBasisRing)
      (parrySubstitution (greedyDigits D) (greedyCut D) (greedyWrap D) (greedyCut_pos D))
      (fun a : Fin (greedyCut D) => List.ofFn (greedyVec D a.val)) := by
  intro a
  have hn := D.pos
  obtain ⟨hfin, hper, -, -⟩ := greedyVec_cut D hirr
  refine list_eq_of_zcoeff (n := rel.length) ?_ (wordPowerBasisVector_length _ _ _) ?_
  · simp [ExactPowerBasisRing.betaMul]
  intro i hi
  set I : Fin rel.length := ⟨i, hi⟩ with hI
  rw [show i = I.val from rfl, betaMul_greedy D]
  unfold wordPowerBasisVector
  rw [foldl_zadd_zcoeff _ _ _ _ _ hi, zcoeff_zzero_of_lt _ _ hi, zero_add]
  rw [parrySubstitution_formula]
  have hb : ∀ b : Fin (greedyCut D),
      zcoeff (List.ofFn (greedyVec D b.val)) i = greedyVec D b.val I :=
    fun b => zcoeff_ofFn (greedyVec D b.val) I
  simp only [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
    nsmul_eq_mul, hb]
  have hstep := greedyVec_succ D a.val I
  have hd := greedyDigits_getD D a.val a.isLt
  have h0 : greedyVec D 0 I = if I.val = 0 then 1 else 0 := greedyVec_zero D I
  have key : greedyStep rel D.pos 0 (greedyVec D a.val) I =
      (((greedyDigits D).getD a.val 0 : ℕ) : ℤ) * greedyVec D 0 I + greedyVec D (a.val + 1) I := by
    rw [hstep, hd, h0]
    unfold greedyStep
    by_cases hI0 : I.val = 0 <;> simp [hI0]
  rw [key]
  congr 1
  by_cases hj : a.val + 1 < greedyCut D
  · rw [dif_pos hj]; simp
  · have hjN : a.val + 1 = greedyCut D := by have := a.isLt; omega
    rw [dif_neg hj]
    cases hw : greedyWrap D with
    | none =>
        have := hfin hw
        simp [this, hjN]
    | some m =>
        obtain ⟨hm, hv⟩ := hper m hw
        simp [hm, hjN, hv, hb]

end Transport

end Foundations.Substitutions
