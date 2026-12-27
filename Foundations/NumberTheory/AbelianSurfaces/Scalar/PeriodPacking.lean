/- Ravel Project, various models
Left translates in the expanding real root group. The central coordinate
must be rounded after the two horizontal coordinates have been removed. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiWeight

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
noncomputable section

def cell (a b c : ℤ) (x y z : ℝ) : Prop :=
  x - a ∈ Set.Ico (0:ℝ) 1 ∧ y - b ∈ Set.Ico (0:ℝ) 1 ∧
  z + b*x - a*y - c ∈ Set.Ico (0:ℝ) 1

def centers (t : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  let h := Finset.Icc (-(t:ℤ)) t
  let v := Finset.Icc (-3*(t:ℤ)^2) (3*(t:ℤ)^2)
  h ×ˢ h ×ˢ v

theorem centers_card (t : ℕ) :
    (centers t).card = (2*t+1)^2 * (6*t^2+1) := by
  simp only [centers,Finset.card_product,Int.card_Icc]
  rw [show (↑t + 1 - -(↑t) : ℤ) = ((↑(2*t+1 : ℕ)):ℤ) by push_cast; ring,
      show (3*(t:ℤ)^2 + 1 - -3*(t:ℤ)^2) = ((↑(6*t^2+1 : ℕ)):ℤ) by push_cast; ring]
  simp only [Int.toNat_natCast]
  ring

theorem centers_bound (t : ℕ) (ht : 1 ≤ t) : (centers t).card ≤ 63*t^4 := by
  rw [centers_card]
  have a : 2*t+1 ≤ 3*t := by omega
  have b : 6*t^2+1 ≤ 7*t^2 := (Nat.add_le_add_left (Nat.one_le_pow 2 t ht) _).trans_eq (by ring)
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left a 2) b).trans (by ring_nf; exact le_rfl)

private theorem round_cell (x : ℝ) : x - ⌊x⌋ ∈ Set.Ico (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (Int.floor_le x),by linarith [Int.lt_floor_add_one x]⟩

private theorem floor_bounds {x : ℝ} {t : ℤ} (h : |x| ≤ (t:ℝ)) :
    ⌊x⌋ ∈ Finset.Icc (-t) t := by
  rw [Finset.mem_Icc]
  obtain ⟨l,r⟩ := abs_le.mp h
  exact ⟨Int.le_floor.mpr (by simpa using l),Int.floor_le_floor r |>.trans
    (by simp)⟩

theorem cover_dilated (t : ℕ) (x y z : ℝ) (hx : |x| ≤ t) (hy : |y| ≤ t)
    (hz : |z| ≤ (t:ℝ)^2) :
    ∃ i ∈ centers t, cell i.1 i.2.1 i.2.2 x y z := by
  have ax := floor_bounds (t := (t:ℤ)) (x := x) (by simpa using hx)
  have ay := floor_bounds (t := (t:ℤ)) (x := y) (by simpa using hy)
  have ba : |(⌊x⌋:ℝ)| ≤ t := by
    rw [abs_le]; exact_mod_cast Finset.mem_Icc.mp ax
  have bb : |(⌊y⌋:ℝ)| ≤ t := by
    rw [abs_le]; exact_mod_cast Finset.mem_Icc.mp ay
  let w := z + ⌊y⌋*x - ⌊x⌋*y
  have hw : |w| ≤ ((3*(t:ℤ)^2 : ℤ) : ℝ) := by
    unfold w
    apply (abs_sub _ _).trans
    apply (add_le_add_left (abs_add_le _ _) _).trans
    rw [abs_mul,abs_mul]
    push_cast
    linear_combination hz + mul_le_mul bb hx (abs_nonneg _) (by positivity) + mul_le_mul ba hy (abs_nonneg _) (by positivity)
  have az := floor_bounds hw
  refine ⟨(⌊x⌋,⌊y⌋,⌊w⌋),?_,round_cell x,round_cell y,round_cell w⟩
  simp only [centers, Finset.mem_product]
  exact ⟨ax,ay,by simpa using az⟩

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
