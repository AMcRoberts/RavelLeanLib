import Foundations.Substitutions.Dynamics.TrapJumpRegister

/-!
# Lifted child paths and balanced segments

An overlap offset that is a lattice length `Σ ℓ_a D_a` has, for an invertible Pisot substitution, a unique
integer lift `D` (`lam_injective_of_invertiblePisot`). Along a child step `(x, y, u) → (σ(x)_j, σ(y)_k, u')` the
offset becomes `β u + pos k − pos j`, so the lift becomes `M D + ab(σ(y)[<k]) − ab(σ(x)[<j])` (`lift_child`),
and along a child path of length `p` it becomes `M^p D + C` (`path_lift`).

`segment_balanced`: a child path from an aligned state (`u = 0`) to an aligned state has composite `C = 0`:
the plus and minus contents between two common cuts are letter-balanced. The drift certificates of the
reducible traps found by the census are closed walks whose composite has a nonzero component on the
cofactor of the characteristic polynomial; `closed_walk_fixed` is the identity they violate.
-/

open Classical

namespace PisotSpec

namespace Subst

open Matrix

variable {n : ℕ} (σ : Subst n)

/-- Letter counts of a word. -/
def ab (w : List (Fin n)) : Fin n → ℤ := fun a => (w.count a : ℤ)

theorem sum_map_eq_ab (ℓ : Fin n → ℝ) (w : List (Fin n)) :
    (w.map ℓ).sum = ∑ a, ℓ a * (ab w a : ℝ) := by
  induction w with
  | nil => simp [ab]
  | cons x w ih =>
    simp only [List.map_cons, List.sum_cons, ih, ab, List.count_cons]
    have : ∑ a, ℓ a * ((↑(List.count a w + if (x == a) = true then 1 else 0 : ℕ) : ℤ) : ℝ) =
        ∑ a, ℓ a * ((List.count a w : ℤ) : ℝ) + ∑ a, ℓ a * (if a = x then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : a = x
      · subst h; simp; ring
      · have : (x == a) = false := by simpa [beq_iff_eq] using Ne.symm h
        simp [this, h]
    rw [this]
    simp
    ring

theorem pos_eq_ab (ℓ : Fin n → ℝ) (w : List (Fin n)) (i : ℕ) :
    pos ℓ w i = ∑ a, ℓ a * (ab (w.take i) a : ℝ) := sum_map_eq_ab ℓ (w.take i)

variable {σ}

/-- The length functional intertwines the incidence matrix with `β`. -/
theorem length_mulVec {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (D : Fin n → ℤ) :
    ∑ a, ℓ a * ((σ.mat *ᵥ D) a : ℝ) = β * ∑ a, ℓ a * (D a : ℝ) := by
  simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hb := hℓ.2 b
  calc ∑ a, ℓ a * ((σ.mat a b : ℝ) * (D b : ℝ)) = (∑ a, ℓ a * (σ.mat a b : ℝ)) * (D b : ℝ) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
    _ = β * (ℓ b * (D b : ℝ)) := by rw [← hb]; ring

/-- The prefix defect of the child step with indices `j` (plus) and `k` (minus). -/
def stepDefect (o : Overlap n) (j k : ℕ) : Fin n → ℤ :=
  ab ((σ.img o.2.1).take k) - ab ((σ.img o.1).take j)

/-- A lift of the parent offset gives a lift of the child offset. -/
theorem child_lift {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (o : Overlap n) (j k : ℕ)
    (D : Fin n → ℤ) (hD : ∑ a, ℓ a * (D a : ℝ) = o.2.2) :
    ∑ a, ℓ a * ((σ.mat *ᵥ D + σ.stepDefect o j k) a : ℝ) =
      β * o.2.2 + pos ℓ (σ.img o.2.1) k - pos ℓ (σ.img o.1) j := by
  simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib, stepDefect, Pi.sub_apply,
    Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
  rw [length_mulVec hℓ, hD, pos_eq_ab, pos_eq_ab]
  ring

/-- **Lift of a child.** With unique lifts, the child's lift is `M D + ab(σ(y)[<k]) − ab(σ(x)[<j])`. -/
theorem lift_child {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ)
    (inj : ∀ δ : Fin n → ℤ, ∑ a, ℓ a * (δ a : ℝ) = 0 → δ = 0)
    (o : Overlap n) (j k : ℕ) (u' : ℝ) (hu' : u' = β * o.2.2 + pos ℓ (σ.img o.2.1) k - pos ℓ (σ.img o.1) j)
    (D₁ D₂ : Fin n → ℤ) (h₁ : ∑ a, ℓ a * (D₁ a : ℝ) = o.2.2) (h₂ : ∑ a, ℓ a * (D₂ a : ℝ) = u') :
    D₂ = σ.mat *ᵥ D₁ + σ.stepDefect o j k := by
  have key : ∑ a, ℓ a * ((D₂ - (σ.mat *ᵥ D₁ + σ.stepDefect o j k)) a : ℝ) = 0 := by
    have e := child_lift hℓ o j k D₁ h₁
    simp only [Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib] at e ⊢
    rw [h₂, e, hu']; ring
  exact sub_eq_zero.mp (inj _ key)

variable (σ)

/-- Child paths with their occurrence indices; the last two indices are the length `p` and the composite
prefix defect `C`, so that lifts move by `D ↦ M^p D + C`. -/
inductive ChildPath (β : ℝ) (ℓ : Fin n → ℝ) : Overlap n → Overlap n → ℕ → (Fin n → ℤ) → Prop
  | nil (o : Overlap n) : ChildPath β ℓ o o 0 0
  | cons (o c e : Overlap n) (j k p : ℕ) (C : Fin n → ℤ)
      (hj : j < (σ.img o.1).length) (hk : k < (σ.img o.2.1).length)
      (hc : c = ((σ.img o.1)[j], (σ.img o.2.1)[k],
        β * o.2.2 + pos ℓ (σ.img o.2.1) k - pos ℓ (σ.img o.1) j))
      (rest : ChildPath β ℓ c e p C) :
      ChildPath β ℓ o e (p + 1) ((σ.mat ^ p) *ᵥ σ.stepDefect o j k + C)

variable {σ}

/-- **Lifts along a child path.** -/
theorem path_lift {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ)
    (inj : ∀ δ : Fin n → ℤ, ∑ a, ℓ a * (δ a : ℝ) = 0 → δ = 0)
    {o e : Overlap n} {p : ℕ} {C : Fin n → ℤ} (h : σ.ChildPath β ℓ o e p C) :
    ∀ D₁ D₂ : Fin n → ℤ, ∑ a, ℓ a * (D₁ a : ℝ) = o.2.2 → ∑ a, ℓ a * (D₂ a : ℝ) = e.2.2 →
      D₂ = (σ.mat ^ p) *ᵥ D₁ + C := by
  induction h with
  | nil o =>
    intro D₁ D₂ h₁ h₂
    have key : ∑ a, ℓ a * ((D₂ - D₁) a : ℝ) = 0 := by
      simp only [Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib, h₁, h₂, sub_self]
    simpa [sub_eq_zero] using inj _ key
  | cons o c e j k p C hj hk hc rest ih =>
    intro D₁ D₂ h₁ h₂
    have hDc : ∑ a, ℓ a * ((σ.mat *ᵥ D₁ + σ.stepDefect o j k) a : ℝ) = c.2.2 := by
      rw [child_lift hℓ o j k D₁ h₁, hc]
    rw [ih _ D₂ hDc h₂, mulVec_add, mulVec_mulVec, ← pow_succ, add_assoc]

/-- **Balanced segments.** For an invertible Pisot substitution, a child path from an aligned state to an
aligned state has zero composite prefix defect: the contents between two common cuts are letter-balanced. -/
theorem segment_balanced (hσ : σ.InvertiblePisot) {β : ℝ} {ℓ : Fin n → ℝ}
    (hP : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ)
    {o e : Overlap n} {p : ℕ} {C : Fin n → ℤ} (h : σ.ChildPath β ℓ o e p C)
    (ho : o.2.2 = 0) (he : e.2.2 = 0) : C = 0 := by
  have inj := σ.lam_injective_of_invertiblePisot hσ hP hℓ
  have := path_lift hℓ inj h 0 0 (by simp [ho]) (by simp [he])
  simpa using this.symm

/-- **Closed walks fix their lift.** For an invertible Pisot substitution, a closed child walk
`o → … → o` of length `p` with composite `C` satisfies `D = M^p D + C` for the lift `D` of `o`. The drift
certificates of the census's reducible traps exhibit closed walks with `field(M) C ≠ 0` while
`field(M) (M^p − 1) = 0`, which this identity forbids. -/
theorem closed_walk_fixed (hσ : σ.InvertiblePisot) {β : ℝ} {ℓ : Fin n → ℝ}
    (hP : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ)
    {o : Overlap n} {p : ℕ} {C : Fin n → ℤ} (h : σ.ChildPath β ℓ o o p C)
    (D : Fin n → ℤ) (hD : ∑ a, ℓ a * (D a : ℝ) = o.2.2) : D = (σ.mat ^ p) *ᵥ D + C :=
  path_lift hℓ (σ.lam_injective_of_invertiblePisot hσ hP hℓ) h D D hD hD

end Subst

end PisotSpec
