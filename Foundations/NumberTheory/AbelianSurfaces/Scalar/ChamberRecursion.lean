/- Ravel Project, various models
Triangular determination on the weakly increasing exponent chamber.
Subtract the first occupied column and order transitions by their
coordinate-weighted height. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.RadialProduct
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Radial
open Matrix
def weight (i : Fin 4) := i.val+1
def height (n : Exponents) := ∑ i, n i * weight i
def occupied (n : Exponents) := Finset.univ.filter (fun i => 0 < n i)
def lower (n : Exponents) : Exponents := fun i => n i - 1

theorem height_step (S : Finset (Fin 4)) (n : Exponents) :
    height (advance S n) = height n + ∑ i ∈ S, weight i := by
  have h (i : Fin 4) : advance S n i * weight i =
      n i * weight i + if i ∈ S then weight i else 0 := by
    by_cases hi : i ∈ S <;> simp [advance,hi,add_mul]
  rw [height]; simp_rw [h]
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  rfl

theorem restore (n : Exponents) : advance (occupied n) (lower n) = n := by
  funext i; simp [advance,occupied,lower]; split <;> omega

theorem lower_lt (n : Exponents) (nz : n ≠ 0) : height (lower n) < height n := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  have mem : i ∈ occupied n := by simpa [occupied,Nat.pos_iff_ne_zero] using hi
  have pos : 0 < ∑ j ∈ occupied n, weight j :=
    Finset.sum_pos (fun j _ => Nat.succ_pos _) ⟨i,mem⟩
  have h := height_step (occupied n) (lower n)
  rw [restore] at h
  omega

theorem cheaper (n : Exponents) (mono : Monotone n) (T : Finset (Fin 4))
    (size : T.card = (occupied n).card) (ne : T ≠ occupied n) :
    height (advance T (lower n)) < height n := by
  let S := occupied n
  have inc : ¬ T ⊆ S := fun h => ne (Finset.eq_of_subset_of_card_le h size.ge)
  obtain ⟨i,hi,ni⟩ := Finset.not_subset.mp inc
  have hcard : (T \ S).card = (S \ T).card := by
    rw [Finset.card_sdiff,Finset.card_sdiff,Finset.inter_comm]
    unfold S; omega
  let e := Fintype.equivOfCardEq (α := ↥(T \ S)) (β := ↥(S \ T)) (by simpa only [Fintype.card_coe] using hcard)
  have diff (x : ↥(T \ S)) : weight x.val < weight (e x).val := by
    have a : x.val ∉ S := (Finset.mem_sdiff.mp x.property).2
    have b : (e x).val ∈ S := (Finset.mem_sdiff.mp (e x).property).1
    simp only [S,occupied,Finset.mem_filter,Finset.mem_univ,true_and] at a b
    have k : x.val < (e x).val := lt_of_not_ge fun le => a (b.trans_le (mono le))
    exact Nat.succ_lt_succ k
  have cut : ∑ j ∈ T \ S, weight j < ∑ j ∈ S \ T, weight j := by
    rw [← Finset.sum_attach,← Finset.sum_attach (S \ T)]
    change (∑ x : ↥(T \ S), weight x.val) < ∑ y : ↥(S \ T), weight y.val
    rw [← Equiv.sum_comp e (fun y => weight y.val)]
    have : Nonempty ↥(T \ S) := ⟨⟨i,Finset.mem_sdiff.mpr ⟨hi,ni⟩⟩⟩
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun x _ => diff x)
  have h : ∑ j ∈ T, weight j < ∑ j ∈ S, weight j := by
    have a := Finset.sum_inter_add_sum_sdiff T S weight
    have b := Finset.sum_inter_add_sum_sdiff S T weight
    rw [Finset.inter_comm S T] at b
    omega
  rw [height_step]
  have a := height_step S (lower n)
  rw [show advance S (lower n) = n from restore n] at a
  omega

variable {K : Type} [CommRing K]
theorem local_unique (f g : Exponents → K) (a : ℕ → K)
    (same : f 0 = g 0)
    (eq : ∀ n, Monotone n → ∀ r : ℕ, r ≤ 4 →
      elementary r f n = a r * f n ∧ elementary r g n = a r * g n)
    (wallEq : ∀ n, Monotone n → ∀ S, ¬ Monotone (advance S n) →
      f (advance S n) = g (advance S n)) :
    ∀ n, Monotone n → f n = g n := by
  intro n
  induction n using (measure height).wf.induction with
  | h n ih =>
    intro mono
    by_cases nz : n = 0
    · exact nz.symm ▸ same
    let S := occupied n
    have ml : Monotone (lower n) := fun _ _ le => Nat.sub_le_sub_right (mono le) 1
    have main := eq (lower n) ml S.card (by simpa using S.card_le_univ)
    have sums : elementary S.card f (lower n) = elementary S.card g (lower n) := by
      rw [main.1,main.2,ih _ (lower_lt n nz) ml]
    have rem : ∀ T ∈ Finset.univ.erase S,
        (if T.card = S.card then f (advance T (lower n)) else 0) =
        (if T.card = S.card then g (advance T (lower n)) else 0) := by
      intro T ht
      split
      · rename_i size
        by_cases m : Monotone (advance T (lower n))
        · exact ih _ (cheaper n mono T size (Finset.ne_of_mem_erase ht)) m
        · exact wallEq _ ml T m
      · rfl
    unfold elementary at sums
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ S),
      ← Finset.add_sum_erase _ (fun T => if T.card = S.card then g (advance T (lower n)) else 0)
        (Finset.mem_univ S),Finset.sum_congr rfl rem] at sums
    simpa [S,restore] using add_right_cancel sums

theorem collision (n : Exponents) (mono : Monotone n) (S : Finset (Fin 4))
    (bad : ¬ Monotone (advance S n)) (C : FourByFour K) :
    value C (origin + advance S n) = 0 := by
  rw [Fin.monotone_iff_le_succ] at bad
  push Not at bad
  obtain ⟨i,hi⟩ := bad
  apply wall C _ (show i.castSucc < i.succ from Fin.castSucc_lt_succ).ne
  have h := mono (show i.castSucc < i.succ from Fin.castSucc_lt_succ).le
  simp only [Pi.add_apply,origin,Fin.val_castSucc,Fin.val_succ,advance] at hi ⊢
  split_ifs at * <;> omega
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Radial
