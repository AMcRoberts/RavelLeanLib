import Foundations.Substitutions.Dynamics.TwoLetterGrowth
import Foundations.Substitutions.Dynamics.TrapCharge

/-!
# The two sheets of a seamless two-letter trap as lattice paths

For a state `o = (x, y, u)` of a trap `T` with lattice offset `u = real D`, the level-`k` plus path is the
vertex sequence of `σᵏ(x)` from `0` and the minus path that of `σᵏ(y)` from `Mᵏ D`; real positions of
vertices are `pos` (`real_vert`, `real_mulM_pow`).

* `no_common_vertex`: in a seamless non-coincident trap the two paths share no vertex at which both next
  tiles exist (the tiles starting there overlap, so by `descendant` that state is in `T`: a seam or a
  coincidence).
* `overlap_gap_bounded`: with unique lifts, for every overlapping pair of tiles the vertex difference
  `q_j − p_i` is the lift of a trap offset, hence bounded by a constant depending only on `T`.
-/

namespace PisotSpec

namespace TwoLetter

open Subst

variable (σ : Subst 2) {β : ℝ} {ℓ : Fin 2 → ℝ}

/-- Real position of a lattice vector. -/
def real (ℓ : Fin 2 → ℝ) (v : ℤ × ℤ) : ℝ := ℓ 0 * v.1 + ℓ 1 * v.2

theorem real_add (v w : ℤ × ℤ) : real ℓ (v + w) = real ℓ v + real ℓ w := by
  simp [real, Prod.fst_add, Prod.snd_add]; ring

theorem real_sub (v w : ℤ × ℤ) : real ℓ (v - w) = real ℓ v - real ℓ w := by
  simp [real, Prod.fst_sub, Prod.snd_sub]; ring

theorem real_zero : real ℓ 0 = 0 := by simp [real]

theorem real_step (a : Fin 2) : real ℓ (step a) = ℓ a := by
  fin_cases a <;> simp [real, step]

/-- Real position of the `i`-th vertex of a word path from `0` is `pos`. -/
theorem real_vert (w : List (Fin 2)) (i : ℕ) (hi : i ≤ w.length) : real ℓ (vert 0 w i) = pos ℓ w i := by
  induction i with
  | zero => simp [vert, real, pos]
  | succ i ih =>
    have hi' : i < w.length := by omega
    rw [show vert 0 w (i + 1) = vert 0 w i + step w[i] by simp [vert, hi'], real_add, ih (by omega),
      real_step, pos_succ ℓ w i hi']

/-- The incidence matrix scales real positions by `β`. -/
theorem real_mulM (hℓ : σ.LengthVec β ℓ) (v : ℤ × ℤ) : real ℓ (mulM σ.img v) = β * real ℓ v := by
  have h0 := hℓ.2 0
  have h1 := hℓ.2 1
  simp only [Fin.sum_univ_two] at h0 h1
  simp only [real, mulM, mat2]
  have e : ∀ a b : Fin 2, ((σ.img b).count a : ℝ) = (σ.mat a b : ℝ) := fun a b => by simp [Subst.mat]
  push_cast
  rw [e 0 0, e 0 1, e 1 0, e 1 1]
  linear_combination (-(v.1 : ℝ)) * h0 + (-(v.2 : ℝ)) * h1

def mulMk (k : ℕ) (v : ℤ × ℤ) : ℤ × ℤ := (mulM σ.img)^[k] v

theorem real_mulMk (hℓ : σ.LengthVec β ℓ) (k : ℕ) (v : ℤ × ℤ) :
    real ℓ (mulMk σ k v) = β ^ k * real ℓ v := by
  induction k with
  | zero => simp [mulMk]
  | succ k ih =>
    rw [mulMk, Function.iterate_succ_apply', ← mulMk, real_mulM σ hℓ, ih, pow_succ]; ring

/-- **No common vertex.** -/
theorem no_common_vertex (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β) (T : Set (Overlap 2))
    (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T) (hnc : ∀ o ∈ T, ¬ coincident o)
    (hseam : ∀ a b : Fin 2, (a, b, (0 : ℝ)) ∉ T) (o : Overlap 2) (ho : o ∈ T) (D : ℤ × ℤ)
    (hD : o.2.2 = real ℓ D) (k i j : ℕ) (hi : i < (σ.iter k o.1).length) (hj : j < (σ.iter k o.2.1).length)
    (heq : vert 0 (σ.iter k o.1) i = mulMk σ k D + vert 0 (σ.iter k o.2.1) j) : False := by
  have hoff : β ^ k * o.2.2 + pos ℓ (σ.iter k o.2.1) j - pos ℓ (σ.iter k o.1) i = 0 := by
    rw [← real_vert _ i hi.le, ← real_vert _ j hj.le, hD, ← real_mulMk σ hℓ, heq, real_add]; ring
  have hov : IsOverlap ℓ ((σ.iter k o.1)[i], (σ.iter k o.2.1)[j],
      β ^ k * o.2.2 + pos ℓ (σ.iter k o.2.1) j - pos ℓ (σ.iter k o.1) i) := by
    rw [hoff]; exact ⟨hℓ.1 _, by simpa using hℓ.1 _⟩
  obtain ⟨hmem, -⟩ := σ.descendant hℓ hβ T hT (fun _ => 0) 0 (by intros; simp) o ho k i j hi hj hov
  rw [hoff] at hmem
  exact hseam _ _ hmem

/-- **Bounded gaps.** With unique lifts, every overlapping tile pair at level `k` has vertex difference equal
to the lift of a trap offset; so `‖q_j − p_i‖₁` is bounded by a constant depending only on `T`. -/
theorem overlap_gap_bounded (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β)
    (hinj : ∀ e : ℤ × ℤ, real ℓ e = 0 → e = 0) (T : Finset (Overlap 2))
    (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ (T : Set (Overlap 2)))
    (hlat : ∀ o ∈ T, ∃ e : ℤ × ℤ, o.2.2 = real ℓ e) :
    ∃ K : ℤ, ∀ (o : Overlap 2), o ∈ T → ∀ D : ℤ × ℤ, o.2.2 = real ℓ D → ∀ k i j
      (hi : i < (σ.iter k o.1).length) (hj : j < (σ.iter k o.2.1).length),
      IsOverlap ℓ ((σ.iter k o.1)[i], (σ.iter k o.2.1)[j],
        β ^ k * o.2.2 + pos ℓ (σ.iter k o.2.1) j - pos ℓ (σ.iter k o.1) i) →
      norm1 (mulMk σ k D + vert 0 (σ.iter k o.2.1) j - vert 0 (σ.iter k o.1) i) ≤ K := by
  classical
  choose! lift hlift using hlat
  refine ⟨∑ o ∈ T, norm1 (lift o), ?_⟩
  intro o ho D hD k i j hi hj hov
  obtain ⟨hmem, -⟩ := σ.descendant hℓ hβ (T : Set (Overlap 2)) hT (fun _ => 0) 0 (by intros; simp) o
    (Finset.mem_coe.2 ho) k i j hi hj hov
  set st : Overlap 2 := ((σ.iter k o.1)[i], (σ.iter k o.2.1)[j],
    β ^ k * o.2.2 + pos ℓ (σ.iter k o.2.1) j - pos ℓ (σ.iter k o.1) i) with hst
  have hmem' : st ∈ T := Finset.mem_coe.1 hmem
  have hs := hlift st hmem'
  have hoffeq : st.2.2 = real ℓ (mulMk σ k D + vert 0 (σ.iter k o.2.1) j - vert 0 (σ.iter k o.1) i) := by
    rw [real_sub, real_add, real_mulMk σ hℓ, real_vert _ j hj.le, real_vert _ i hi.le, ← hD]
  have heq : lift st = mulMk σ k D + vert 0 (σ.iter k o.2.1) j - vert 0 (σ.iter k o.1) i := by
    have h0 := hinj (lift st - (mulMk σ k D + vert 0 (σ.iter k o.2.1) j - vert 0 (σ.iter k o.1) i))
      (by rw [real_sub]; linarith)
    exact sub_eq_zero.mp h0
  rw [← heq]
  exact Finset.single_le_sum (f := fun o => norm1 (lift o)) (fun o _ => norm1_nonneg (lift o)) hmem

end TwoLetter

end PisotSpec
