import Foundations.Substitutions.Bell.AddressGap
import Foundations.Substitutions.Bell.BinarySelection

/-! # Information cost of an earlier-arrival face switch

Each side either selects the earlier face or, on a tie, follows a fair
independent command bit. The hidden record fixes the two arrival orders.
When the observed setting pair is uniform the conditional probabilities
give both the mutual information and the one-loss CHSH ceiling directly.
-/
namespace Foundations.Substitutions.Bell.FaceRace

noncomputable section
structure Race where
  left : Option Bool
  right : Option Bool

def select (x y : ℝ) : Option Bool :=
  if x < y then some false else if y < x then some true else none

def side : Option Bool → Bool → ℝ
  | none, _ => 1/2
  | some a, x => if a = x then 1 else 0

def prob (r : Race) (c : Fin 4) :=
  side r.left (decide (2 ≤ c.val)) * side r.right (decide (c.val % 2 = 1))

def strict (a : Option Bool) : ℝ := if a.isSome then 1 else 0
def cost (r : Race) := strict r.left + strict r.right
def freeMass (r : Race) : ℝ := if r.left.isSome || r.right.isSome then 0 else 1

theorem total (r : Race) : ∑ c, prob r c = 1 := by
  rcases r with ⟨_|(_|_),_|(_|_)⟩ <;> norm_num [Fin.sum_univ_four,prob,side]

theorem positive (r : Race) (c : Fin 4) : 0 ≤ prob r c := by
  have nn (a : Option Bool) (x : Bool) : 0 ≤ side a x := by
    cases a <;> simp only [side] <;> positivity
  exact mul_nonneg (nn _ _) (nn _ _)

/-- Relative entropy of one setting law with respect to a uniform pair. -/
theorem row_bits (r : Race) :
    ∑ c, prob r c * (Real.log (4 * prob r c) / Real.log 2) = cost r := by
  have nz : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  have four : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    ring
  rcases r with ⟨_|(_|_),_|(_|_)⟩ <;>
    norm_num [Fin.sum_univ_four,cost,strict,prob,side,four,nz]

variable {Y : Type*} [Fintype Y]
def uniform (w : Y → ℝ) (r : Y → Race) :=
  ∀ c : Fin 4, ∑ y, w y * prob (r y) c = 1/4

def posterior (w : Y → ℝ) (r : Y → Race) (c : Fin 4) (y : Y) :=
  4 * w y * prob (r y) c

def information (w : Y → ℝ) (r : Y → Race) :=
  ∑ y, w y * ∑ c, prob (r y) c * (Real.log (4 * prob (r y) c) / Real.log 2)

theorem posterior_sum (w : Y → ℝ) (r : Y → Race) (fair : uniform w r) (c : Fin 4) :
    ∑ y, posterior w r c y = 1 := by
  simp only [posterior,mul_assoc,← Finset.mul_sum,fair c]
  norm_num

theorem bits (w : Y → ℝ) (r : Y → Race) :
    information w r = ∑ y, w y * cost (r y) := by
  simp only [information,row_bits]

theorem budget (w : Y → ℝ) (r : Y → Race) (nn : ∀ y, 0 ≤ w y)
    (norm : ∑ y, w y = 1) (fair : uniform w r) (lose : Y → Fin 4) :
    (∀ c, ∑ y, posterior w r c y = 1) ∧
    chsh (posterior w r) lose ≤ 2 + 2 * information w r := by
  refine ⟨posterior_sum w r fair,?_⟩
  have bound (c : Fin 4) (y : Y) : w y * freeMass (r y) ≤ posterior w r c y := by
    by_cases h : r y = ⟨none,none⟩
    · rw [posterior,h]
      simp [freeMass,prob,side]; ring_nf; exact le_rfl
    have z : freeMass (r y) = 0 := by
      generalize r y = q at h ⊢
      rcases q with ⟨_|a,_|b⟩ <;> simp [freeMass] at h ⊢
    rw [z,mul_zero,posterior]
    exact mul_nonneg (mul_nonneg (by norm_num) (nn _)) (positive _ _)
  have h := chsh_le _ _ bound lose
  have one (q : Race) : 1 ≤ freeMass q + cost q := by
    rcases q with ⟨_|a,_|b⟩ <;> norm_num [freeMass,cost,strict]
  have t := Finset.sum_le_sum (s := Finset.univ) (fun y _ =>
    mul_le_mul_of_nonneg_left (one (r y)) (nn y))
  simp only [mul_one,mul_add,Finset.sum_add_distrib,norm] at t
  rw [bits]
  linarith only [h,t]


open BinarySelection

def contribution (r : Race) (a b c d : Bool) :=
  prob r 0 * (spin a * spin c) + prob r 1 * (spin a * spin d) +
  prob r 2 * (spin b * spin c) - prob r 3 * (spin b * spin d)

theorem by_record (r : Race) (a b c d : Bool) :
    |4 * contribution r a b c d| ≤ 2 + 2 * cost r := by
  by_cases tie : r = ⟨none,none⟩
  · subst r
    have e : 4 * contribution ⟨none,none⟩ a b c d =
        spin a * spin c + spin a * spin d + spin b * spin c - spin b * spin d := by
      simp [contribution,prob,side]
      ring
    rw [e]
    simpa [cost,strict] using deterministic a b c d
  have one : 1 ≤ cost r := by
    rcases r with ⟨_|a,_|b⟩
    · exact (tie rfl).elim
    all_goals norm_num [cost,strict]
  have mag (i) (u v : Bool) : |prob r i * (spin u * spin v)| = prob r i := by
    cases u <;> cases v <;> simp [spin,abs_of_nonneg (positive r i)]
  have bound : |contribution r a b c d| ≤ 1 := by
    unfold contribution
    apply (abs_sub _ _).trans
    apply (add_le_add (abs_add_le _ _) (le_refl _)).trans
    have t := total r
    rw [Fin.sum_univ_four] at t
    rw [mag,mag]
    have q := abs_add_le (prob r 0 * (spin a * spin c)) (prob r 1 * (spin a * spin d))
    rw [mag,mag] at q
    linarith only [q,t]
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  linarith

def correlation (w : Y → ℝ) (r : Y → Race) (A B : Y → Bool → Bool) (c : Fin 4) :=
  ∑ y, posterior w r c y *
    (spin (A y (decide (2 ≤ c.val))) * spin (B y (decide (c.val % 2 = 1))))

/-- For fair face settings the full deterministic local score satisfies
the same budget, without selecting a losing pair per record. -/
theorem local_bound (w : Y → ℝ) (r : Y → Race) (nn : ∀ y, 0 ≤ w y)
    (norm : ∑ y, w y = 1) (fair : uniform w r) (A B : Y → Bool → Bool) :
    let E := correlation w r A B
    (∀ c, ∑ y, posterior w r c y = 1) ∧
    |E 0 + E 1 + E 2 - E 3| ≤ 2 + 2 * information w r := by
  refine ⟨posterior_sum w r fair,?_⟩
  let f (y : Y) := 4 * contribution (r y) (A y false) (A y true) (B y false) (B y true)
  have eq : correlation w r A B 0 + correlation w r A B 1 +
      correlation w r A B 2 - correlation w r A B 3 = ∑ y, w y*f y := by
    unfold correlation
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    norm_num [posterior,f,contribution]
    ring
  rw [eq]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ y, w y*(2+2*cost (r y)) := by
      refine Finset.sum_le_sum fun y _ => ?_
      rw [abs_mul,abs_of_nonneg (nn y)]
      exact mul_le_mul_of_nonneg_left (by_record _ _ _ _ _) (nn y)
    _ = _ := by
      simp only [bits,mul_add,← mul_assoc,Finset.sum_add_distrib,← Finset.sum_mul,norm]
      rw [Finset.mul_sum]
      ring_nf
end
end Foundations.Substitutions.Bell.FaceRace
