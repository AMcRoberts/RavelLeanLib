import Mathlib

/-! A cyclic shift detects every proper cut after conjugation over an
integral coefficient ring. The wrap multiplies by the prime once.
Tracking that entry modulo the square prevents loss at the seam. -/
namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open Matrix
set_option autoImplicit false
open scoped Classical
set_option maxHeartbeats 1200000
variable {R : Type} [CommRing R] [IsDomain R] {n : ℕ} [NeZero n]
local notation "V" => Fin n → R
local notation "M" => Matrix (Fin n) (Fin n) R

def last (n : ℕ) [NeZero n] : Fin n := ⟨n-1,Nat.sub_lt (NeZero.pos n) one_pos⟩

def previous (i : Fin n) : Fin n := ⟨i.val - 1,by omega⟩

def shift (p : R) : M := Matrix.of fun i j =>
  if i.val = 0 then if j = last n then p else 0
  else if j = previous i then 1 else 0

omit [IsDomain R] in
theorem read_shift (p : R) (x : V) (i : Fin n) :
    (shift (n := n) p *ᵥ x) i = if i.val = 0 then p*x (last n) else x (previous i) := by
  by_cases h : i.val = 0
  · rw [if_pos h]
    simp only [Matrix.mulVec,dotProduct,shift,Matrix.of_apply,if_pos h,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [if_neg h]
  simp only [Matrix.mulVec,dotProduct,shift,Matrix.of_apply,if_neg h,ite_mul,zero_mul,one_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]

def below (g : M) (k : ℕ) (d : R) (x : V) :=
  ∀ i : Fin n, k ≤ i.val → d ∣ (g *ᵥ x) i

def first (p : R) (x : V) (j : Fin n) :=
  (¬p ∣ x j) ∧ ∀ l : Fin n, l < j → p ∣ x l

omit [IsDomain R] in
theorem advance {p : R} {x : V} {j l : Fin n} (e : l.val = j.val + 1)
    (lead : first p x j) : first p (shift (n := n) p *ᵥ x) l := by
  constructor
  · rw [read_shift,if_neg (by omega),show previous l = j from Fin.ext (by simp [previous,e])]
    exact lead.1
  intro i hi
  rw [read_shift]
  split
  · exact dvd_mul_right _ _
  apply lead.2
  change i.val - 1 < j.val
  omega

omit [IsDomain R] in
theorem advance_to {p : R} {g : M} {k : ℕ} {d : R}
    (carry : ∀ x, below g k d x → below g k d (shift (n := n) p *ᵥ x))
    (j l : Fin n) (le : j ≤ l) (x : V) (mem : below g k d x) (lead : first p x j) :
    ∃ y, below g k d y ∧ first p y l := by
  suffices ∀ m : ℕ, ∀ i : Fin n, i.val = j.val+m → ∃ y, below g k d y ∧ first p y i from
    this (l.val-j.val) l (by omega)
  intro m
  induction m with
  | zero =>
    intro i hi
    rw [show i = j from Fin.ext hi]
    exact ⟨x,mem,lead⟩
  | succ m ih =>
    intro i hi
    let t : Fin n := ⟨j.val + m,by omega⟩
    obtain ⟨y,ok,h⟩ := ih t rfl
    exact ⟨_,carry _ ok,advance (show i.val = t.val+1 from hi) h⟩

omit [IsDomain R] in
theorem carry_cut (p d : R) (g : Mˣ) (k : ℕ)
    (closed : ∀ i j : Fin n, k ≤ i.val → j.val < k →
      d ∣ (g.val * shift (n := n) p * g.inv) i j) :
    ∀ x, below g.val k d x → below g.val k d (shift (n := n) p *ᵥ x) := by
  intro x hx i hi
  have e : g.val *ᵥ (shift (n := n) p *ᵥ x) =
      (g.val * shift (n := n) p * g.inv) *ᵥ (g.val *ᵥ x) := by
    rw [mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc _ g.inv,g.inv_val,Matrix.mul_one]
  rw [e,Matrix.mulVec,dotProduct]
  apply Finset.dvd_sum
  intro j _
  rcases lt_or_ge j.val k with lt|ge
  · exact dvd_mul_of_dvd_left (closed i j hi lt) _
  exact dvd_mul_of_dvd_right (hx j ge) _

theorem unroll (p : R) (hp : Prime p) (g : Mˣ) (k : ℕ) (lo : 0 < k)
    (closed : ∀ i j : Fin n, k ≤ i.val → j.val < k →
      p^2 ∣ (g.val * shift (n := n) p * g.inv) i j) :
    ∃ y, below g.val k p y ∧ first p y 0 := by
  let x := g.inv *ᵥ (Pi.single (0 : Fin n) (1:R))
  have ex : g.val *ᵥ x = Pi.single 0 (1:R) := by
    unfold x
    rw [mulVec_mulVec,g.val_inv,one_mulVec]
  have live : ∃ i, ¬ p ∣ x i := by
    by_contra no
    have div : p ∣ (g.val *ᵥ x) 0 := by
      rw [Matrix.mulVec,dotProduct]
      apply Finset.dvd_sum
      intro i _
      exact
        dvd_mul_of_dvd_right (Classical.byContradiction fun h => no ⟨i,h⟩) _
    rw [ex,Pi.single_eq_same] at div
    exact hp.not_isUnit (isUnit_of_dvd_one div)
  let S := Finset.univ.filter (fun i => ¬ p ∣ x i)
  have has : S.Nonempty := by
    obtain ⟨i,hi⟩ := live
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let j := S.min' has
  have lead : first p x j := by
    refine ⟨(Finset.mem_filter.mp (Finset.min'_mem S has)).2,fun i h => ?_⟩
    by_contra ne
    exact h.not_ge (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩))
  have ok : below g.val k (p^2) x := by
    intro i hi
    rw [ex,Pi.single_eq_of_ne (show i ≠ 0 by intro e; subst i; simp at hi; omega)]
    exact dvd_zero _
  have carry := carry_cut p (p^2) g k closed
  obtain ⟨z,hz,firstZ⟩ := advance_to carry j (last n) (by change j.val ≤ n-1; omega) x ok lead
  have div (i : Fin n) : p ∣ (shift (n := n) p *ᵥ z) i := by
    rw [read_shift]
    split
    · exact dvd_mul_right _ _
    apply firstZ.2
    change i.val - 1 < n-1
    omega
  choose y eq using div
  have mul : shift (n := n) p *ᵥ z = p • y := funext eq
  refine ⟨y,?_,?_,fun i lt => False.elim ((Fin.not_lt_zero i) lt)⟩
  · intro i hi
    have d := carry _ hz i hi
    rw [mul,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,pow_two] at d
    exact (mul_dvd_mul_iff_left hp.ne_zero).mp d
  have y0 := eq 0
  rw [read_shift,if_pos (show (0:Fin n).val = 0 from rfl)] at y0
  rw [← mul_left_cancel₀ hp.ne_zero y0]
  exact firstZ.1

theorem detects (p : R) (hp : Prime p) (g : Mˣ) (k : ℕ) (lo : 0 < k) (hi : k < n) :
    ∃ i j : Fin n, k ≤ i.val ∧ j.val < k ∧
      ¬ p^2 ∣ (g.val * shift (n := n) p * g.inv) i j := by
  classical
  by_contra no
  have closed (i j : Fin n) (a : k ≤ i.val) (b : j.val < k) :
      p^2 ∣ (g.val * shift (n := n) p * g.inv) i j :=
    Classical.byContradiction fun ne => no ⟨i,j,a,b,ne⟩
  obtain ⟨y,ok,h⟩ := unroll p hp g k lo closed
  have carry := carry_cut p p g k (fun i j a b =>
    dvd_trans (dvd_mul_right p p) (by rw [← pow_two]; exact closed i j a b))
  let i : Fin n := ⟨k,hi⟩
  have coord : ∃ j, ¬p ∣ g.val i j := by
    by_contra gone
    have d : p ∣ (g.val * g.inv) i i := by
      rw [Matrix.mul_apply]
      apply Finset.dvd_sum
      intro j _
      exact
        dvd_mul_of_dvd_left (Classical.byContradiction fun ne => gone ⟨j,ne⟩) _
    rw [g.val_inv,Matrix.one_apply_eq] at d
    exact hp.not_isUnit (isUnit_of_dvd_one d)
  let S := Finset.univ.filter fun j => ¬ p ∣ g.val i j
  have has : S.Nonempty := by
    obtain ⟨j,hj⟩ := coord
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let j := S.max' has
  have nz : ¬ p ∣ g.val i j := (Finset.mem_filter.mp (Finset.max'_mem S has)).2
  obtain ⟨z,hz,firstZ⟩ := advance_to carry 0 j (Fin.zero_le _) y ok h
  have d := hz i le_rfl
  rw [Matrix.mulVec,dotProduct,← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at d
  have rest : p ∣ ∑ l ∈ Finset.univ.erase j, g.val i l * z l := by
    apply Finset.dvd_sum
    intro l hl
    rcases (Finset.mem_erase.mp hl).1.lt_or_gt with lt|lt
    · exact dvd_mul_of_dvd_right (firstZ.2 _ lt) _
    apply dvd_mul_of_dvd_left
    by_contra ne
    exact lt.not_ge (Finset.le_max' S l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩))
  exact (hp.dvd_or_dvd ((dvd_add_left rest).mp d)).elim nz firstZ.1

#print axioms detects
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
