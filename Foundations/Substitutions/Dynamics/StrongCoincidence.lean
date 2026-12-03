import Foundations.Substitutions.Dynamics.FormalLift
import Foundations.Substitutions.Dynamics.TrapOwnership
import Foundations.Substitutions.Dynamics.TrapSubstitution

/-!
# Aligned seeds: the first-tile chain and coincidence

* `head_child`: for an aligned state `(x, y, 0)`, the pair of first letters of `σ(x)`, `σ(y)` at offset `0`
  is a child.
* `reaches_coincidence_of_head_merge`: if the first-letter map `hd` merges `a` and `b` after `k` steps,
  the aligned seed `(a, b, 0)` reaches a coincident state.
-/

namespace PisotSpec

namespace Subst

variable {n : ℕ} (σ : Subst n)

theorem head_child {β : ℝ} {ℓ : Fin n → ℝ} (hpos : ∀ a, 0 < ℓ a) {x y e f : Fin n}
    {w₁ w₂ : List (Fin n)} (hx : σ.img x = e :: w₁) (hy : σ.img y = f :: w₂) :
    σ.IsChild β ℓ (x, y, 0) (e, f, 0) := by
  refine ⟨0, 0, by simp [hx], by simp [hy], ?_, ?_⟩
  · simp [hx, hy, pos]
  · exact ⟨by simpa using hpos e, by simpa using hpos f⟩

theorem reaches_coincidence_of_head_merge {β : ℝ} {ℓ : Fin n → ℝ} (hpos : ∀ a, 0 < ℓ a)
    (hd : Fin n → Fin n) (hhd : ∀ x, ∃ w, σ.img x = hd x :: w) :
    ∀ (k : ℕ) (a b : Fin n), hd^[k] a = hd^[k] b →
      ∃ c, coincident c ∧ Relation.ReflTransGen (σ.IsChild β ℓ) (a, b, 0) c := by
  intro k
  induction k with
  | zero =>
    intro a b h
    exact ⟨(a, b, 0), ⟨by simpa using h, rfl⟩, Relation.ReflTransGen.refl⟩
  | succ k ih =>
    intro a b h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
    obtain ⟨c, hc, hr⟩ := ih (hd a) (hd b) h
    obtain ⟨w₁, hw₁⟩ := hhd a
    obtain ⟨w₂, hw₂⟩ := hhd b
    exact ⟨c, hc, Relation.ReflTransGen.head (σ.head_child hpos hw₁ hw₂) hr⟩

/-- **Parikh-aligned edge.** Proper prefixes of `σ(p)` and `σ(q)` with equal letter counts, followed by
`p'` and `q'`. This is combinatorial: no lengths, offsets or `β`. -/
def ParikhEdge (p q p' q' : Fin n) : Prop :=
  ∃ j k, ∃ hj : j < (σ.img p).length, ∃ hk : k < (σ.img q).length,
    (σ.img p)[j] = p' ∧ (σ.img q)[k] = q' ∧
      ∀ c, ((σ.img p).take j).count c = ((σ.img q).take k).count c

/-- A Parikh-aligned edge is an aligned child (any positive length vector). -/
theorem parikhEdge_child {β : ℝ} {ℓ : Fin n → ℝ} (hpos : ∀ a, 0 < ℓ a) {p q p' q' : Fin n}
    (h : σ.ParikhEdge p q p' q') : σ.IsChild β ℓ (p, q, 0) (p', q', 0) := by
  obtain ⟨j, k, hj, hk, h1, h2, hc⟩ := h
  refine ⟨j, k, hj, hk, ?_, ⟨by simpa using hpos p', by simpa using hpos q'⟩⟩
  have hposeq : pos ℓ (σ.img q) k = pos ℓ (σ.img p) j := by
    rw [pos_eq_countZ, pos_eq_countZ]
    exact Finset.sum_congr rfl fun c _ => by rw [hc c]
  simp only [Prod.mk.injEq]
  exact ⟨h1.symm, h2.symm, by rw [hposeq]; ring⟩

/-- Under `ℓ`-injectivity on `ℤⁿ` (given by irreducibility), an aligned child is a Parikh-aligned
edge. -/
theorem child_parikhEdge {β : ℝ} {ℓ : Fin n → ℝ}
    (hinj : ∀ v : Fin n → ℤ, ∑ a, ℓ a * (v a : ℝ) = 0 → v = 0) {p q p' q' : Fin n}
    (h : σ.IsChild β ℓ (p, q, 0) (p', q', 0)) : σ.ParikhEdge p q p' q' := by
  obtain ⟨j, k, hj, hk, hc, -⟩ := h
  simp only [Prod.mk.injEq] at hc
  obtain ⟨h1, h2, h3⟩ := hc
  refine ⟨j, k, hj, hk, h1.symm, h2.symm, fun c => ?_⟩
  have e : pos ℓ (σ.img q) k = pos ℓ (σ.img p) j := by linarith [h3]
  rw [pos_eq_countZ, pos_eq_countZ] at e
  have hsum : ∑ a, ℓ a * ((((σ.img q).take k).count a : ℤ) - (((σ.img p).take j).count a : ℤ) : ℤ) = 0 := by
    simp only [Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
    linarith [e]
  have hv := congrFun (hinj _ hsum) c
  simp only [Pi.zero_apply, sub_eq_zero] at hv
  exact_mod_cast hv.symm

/-- **Coincidence by a Parikh-aligned path.** If the Parikh-aligned graph reaches the diagonal from
`(a, b)`, the aligned seed `(a, b, 0)` reaches a coincident state. -/
theorem reaches_coincidence_of_parikh {β : ℝ} {ℓ : Fin n → ℝ} (hpos : ∀ a, 0 < ℓ a) {a b c : Fin n}
    (h : Relation.ReflTransGen (fun x y : Fin n × Fin n => σ.ParikhEdge x.1 x.2 y.1 y.2) (a, b) (c, c)) :
    Relation.ReflTransGen (σ.IsChild β ℓ) (a, b, 0) (c, c, 0) := by
  have key : ∀ y : Fin n × Fin n,
      Relation.ReflTransGen (fun x y : Fin n × Fin n => σ.ParikhEdge x.1 x.2 y.1 y.2) (a, b) y →
      Relation.ReflTransGen (σ.IsChild β ℓ) (a, b, 0) (y.1, y.2, 0) := by
    intro y hy
    induction hy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ he ih => exact ih.tail (σ.parikhEdge_child hpos he)
  exact key (c, c) h

/-! ### Boundaries of coincident runs in the sweep -/

/-- **After a coincidence comes an aligned piece.** If `o₁` is coincident and `o₂` follows it across one
cut, `o₂` has offset `0` (an aligned seed when its letters differ). -/
theorem adj_aligned_of_coincident {ℓ : Fin n → ℝ} {o₁ o₂ : Overlap n} (h : Adj ℓ o₁ o₂)
    (hc : coincident o₁) : o₂.2.2 = 0 := by
  obtain ⟨⟨h1, h2⟩, hT | hS | hC⟩ := h
  · obtain ⟨-, -, hlt⟩ := hT
    rw [hc.2, zero_add, ← hc.1] at hlt
    exact absurd hlt (lt_irrefl _)
  · obtain ⟨-, -, hlt⟩ := hS
    rw [hc.2, zero_add, ← hc.1] at hlt
    exact absurd hlt (lt_irrefl _)
  · exact hC.2

/-- **Before a coincidence comes a right-aligned piece.** If `o₂` is coincident and follows `o₁` across
one cut, both tiles of `o₁` end at the same point. -/
theorem adj_right_aligned_of_coincident {ℓ : Fin n → ℝ} (hpos : ∀ a, 0 < ℓ a) {o₁ o₂ : Overlap n}
    (h : Adj ℓ o₁ o₂) (hc : coincident o₂) : ℓ o₁.1 = o₁.2.2 + ℓ o₁.2.1 := by
  obtain ⟨⟨h1, h2⟩, hT | hS | hC⟩ := h
  · obtain ⟨-, hu, -⟩ := hT
    rw [hc.2] at hu
    have := hpos o₁.1
    linarith [hpos o₁.2.1, h2]
  · obtain ⟨-, hu, -⟩ := hS
    rw [hc.2] at hu
    linarith [hpos o₁.2.1, h1]
  · exact hC.1

end Subst

end PisotSpec
