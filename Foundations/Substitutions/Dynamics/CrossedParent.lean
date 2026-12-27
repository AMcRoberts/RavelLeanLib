import Foundations.Substitutions.Dynamics.OverlapLength

/-!
# Crossed parents are free at the archimedean place

Run backward from an observed overlap `c`. Its x-tile is a tile of some `σ(x')` and its y-tile a tile of some
`σ(y')`; the two sheets' parents can be chosen independently. `crossed_parent_overlap`: every such choice gives a
parent that is itself an overlap and has `c` as a child, because `β`-scaled parent tiles contain the child tiles and
the child tiles overlap.

So the archimedean (real-position) constraint never excludes a crossed pairing of parents. A crossed pairing can
only be excluded at the finite places (the crossed parent's offset `(c.u + pos − pos)/β` need not lie in the length
module when `β` is not a unit) or by the seed layer (the crossed parent is never reached from a real seed). The
backward probe (`Scratch/ProbeCross.lean`) found exactly these two kinds of exclusion and no archimedean one.
-/

namespace PisotSpec
namespace Subst

variable {n : ℕ} (σ : Subst n)

theorem pos_mono' {ℓ : Fin n → ℝ} (hpos : ∀ a, 0 < ℓ a) (w : List (Fin n)) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ w.length) : pos ℓ w i ≤ pos ℓ w j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_refl _
  | succ k hik ih =>
    have hk : k < w.length := hj
    rw [pos_succ ℓ w k hk]
    linarith [ih (le_of_lt hk), hpos w[k]]

theorem pos_nonneg_of {ℓ : Fin n → ℝ} (hpos : ∀ a, 0 < ℓ a) (w : List (Fin n)) (j : ℕ) (hj : j ≤ w.length) :
    0 ≤ pos ℓ w j := by
  have := pos_mono' hpos w (Nat.zero_le j) hj
  rwa [pos_zero] at this

theorem pos_add_le {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (b : Fin n) (j : ℕ)
    (hj : j < (σ.img b).length) : pos ℓ (σ.img b) j + ℓ (σ.img b)[j] ≤ β * ℓ b := by
  rw [← pos_succ ℓ _ j hj, ← σ.img_length hℓ b, ← PisotSpec.pos_length]
  exact pos_mono' hℓ.1 _ (by omega) le_rfl

/-- **Crossed parents are overlaps.** -/
theorem crossed_parent_overlap {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β)
    (c : Overlap n) (hc : IsOverlap ℓ c) (x' y' : Fin n) (j k : ℕ) (hj : j < (σ.img x').length)
    (hk : k < (σ.img y').length) (hx : (σ.img x')[j] = c.1) (hy : (σ.img y')[k] = c.2.1) :
    IsOverlap ℓ (x', y', (c.2.2 + pos ℓ (σ.img x') j - pos ℓ (σ.img y') k) / β) ∧
      σ.IsChild β ℓ (x', y', (c.2.2 + pos ℓ (σ.img x') j - pos ℓ (σ.img y') k) / β) c := by
  have ha0 := pos_nonneg_of hℓ.1 (σ.img x') j hj.le
  have hb0 := pos_nonneg_of hℓ.1 (σ.img y') k hk.le
  have ha := σ.pos_add_le hℓ x' j hj
  have hb := σ.pos_add_le hℓ y' k hk
  rw [hx] at ha
  rw [hy] at hb
  have hov : IsOverlap ℓ (x', y', (c.2.2 + pos ℓ (σ.img x') j - pos ℓ (σ.img y') k) / β) := by
    refine ⟨?_, ?_⟩
    · show (c.2.2 + pos ℓ (σ.img x') j - pos ℓ (σ.img y') k) / β < ℓ x'
      rw [div_lt_iff₀ hβ]
      linarith [hc.1]
    · show -ℓ y' < (c.2.2 + pos ℓ (σ.img x') j - pos ℓ (σ.img y') k) / β
      rw [lt_div_iff₀ hβ]
      linarith [hc.2]
  refine ⟨hov, j, k, hj, hk, ?_, hc⟩
  obtain ⟨c1, c2, cu⟩ := c
  simp only at hx hy ⊢
  rw [hx, hy]
  congr 2
  field_simp
  ring

/-- `o` reaches `c` through children. -/
inductive Reach (β : ℝ) (ℓ : Fin n → ℝ) : Overlap n → Overlap n → Prop
  | refl (o : Overlap n) : Reach β ℓ o o
  | step {o p c : Overlap n} : σ.IsChild β ℓ o p → Reach β ℓ p c → Reach β ℓ o c

theorem Reach.snoc {β : ℝ} {ℓ : Fin n → ℝ} {o p c : Overlap n} (h : Reach σ β ℓ o p)
    (hc : σ.IsChild β ℓ p c) : Reach σ β ℓ o c := by
  induction h with
  | refl o => exact Reach.step hc (Reach.refl c)
  | step hop _ ih => exact Reach.step hop (ih hc)

/-- A single-sheet past of letter `a`: parents `(x', i)` with `σ(x')_i` the previous letter. -/
def ValidPast : Fin n → List (Fin n × ℕ) → Prop
  | _, [] => True
  | a, (x', i) :: ls => (∃ h : i < (σ.img x').length, (σ.img x')[i] = a) ∧ ValidPast x' ls

/-- The oldest letter of a past. -/
def rootLetter : Fin n → List (Fin n × ℕ) → Fin n
  | a, [] => a
  | _, (x', _) :: ls => rootLetter x' ls

/-- The offset of the paired backward chain. -/
noncomputable def backOffset (β : ℝ) (ℓ : Fin n → ℝ) : List (Fin n × ℕ) → List (Fin n × ℕ) → ℝ → ℝ
  | (x', i) :: ls, (y', k) :: rs, u => backOffset β ℓ ls rs ((u + pos ℓ (σ.img x') i - pos ℓ (σ.img y') k) / β)
  | _, _, u => u

/-- **The two sheets' pasts are independent at the archimedean place.** Any left past and any right past of the
same depth combine into a backward chain of overlaps whose root reaches the observed overlap `c`. -/
theorem backward_free {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β) :
    ∀ (ls rs : List (Fin n × ℕ)) (c : Overlap n), IsOverlap ℓ c → σ.ValidPast c.1 ls → σ.ValidPast c.2.1 rs →
      ls.length = rs.length →
      IsOverlap ℓ (rootLetter c.1 ls, rootLetter c.2.1 rs, σ.backOffset β ℓ ls rs c.2.2) ∧
        Reach σ β ℓ (rootLetter c.1 ls, rootLetter c.2.1 rs, σ.backOffset β ℓ ls rs c.2.2) c
  | [], [], c, hc, _, _, _ => by
    obtain ⟨c1, c2, cu⟩ := c
    exact ⟨hc, Reach.refl _⟩
  | [], _ :: _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | (x', i) :: ls, (y', k) :: rs, c, hc, hl, hr, hlen => by
    obtain ⟨⟨hi, hx⟩, hl'⟩ := hl
    obtain ⟨⟨hk, hy⟩, hr'⟩ := hr
    obtain ⟨hq, hqc⟩ := σ.crossed_parent_overlap hℓ hβ c hc x' y' i k hi hk hx hy
    obtain ⟨hroot, hreach⟩ := backward_free hℓ hβ ls rs
      (x', y', (c.2.2 + pos ℓ (σ.img x') i - pos ℓ (σ.img y') k) / β) hq hl' hr' (by simpa using hlen)
    exact ⟨hroot, Reach.snoc σ hreach hqc⟩

end Subst
end PisotSpec
