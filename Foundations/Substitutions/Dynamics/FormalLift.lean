import Foundations.Substitutions.Dynamics.TrapOwnership
import Foundations.Substitutions.Dynamics.PisotCarrier

/-!
# Formal integer offsets and the ghost rule

Every state reached from an aligned seed `(a, b, 0)`, `a ≠ b`, carries a formal offset vector in `ℤⁿ`:
`0` at the seed, and `M d + (prefix counts of the second image) - (prefix counts of the first image)`
at a child. Its real offset is the pairing of that vector with the letter lengths.

* `formalReach_offset`: the formal vector computes the offset.
* `formalReach_unique`: for an irreducible Pisot substitution a state has at most one formal vector.
* `ghost_not_invertiblePisot`: a ghost (one state reached with two different formal vectors) makes the
  source reducible-owned. Irrational `β` is allowed; nothing here is restricted to integer `β`.
-/

namespace PisotSpec

namespace Subst

variable {n : ℕ} (σ : Subst n)

/-- Formal offset of the `(j, k)` child of a state with formal offset `d`. -/
def formalStep (o : Overlap n) (d : Fin n → ℤ) (j k : ℕ) : Fin n → ℤ :=
  fun a => σ.mat.mulVec d a + (((σ.img o.2.1).take k).count a : ℤ)
    - (((σ.img o.1).take j).count a : ℤ)

theorem formalStep_offset {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (o : Overlap n)
    (d : Fin n → ℤ) (j k : ℕ) (hd : o.2.2 = ∑ a, ℓ a * (d a : ℝ)) :
    β * o.2.2 + pos ℓ (σ.img o.2.1) k - pos ℓ (σ.img o.1) j =
      ∑ a, ℓ a * (σ.formalStep o d j k a : ℝ) := by
  rw [pos_eq_countZ, pos_eq_countZ, hd]
  have hb : β * ∑ b, ℓ b * (d b : ℝ) = ∑ a, ℓ a * ((σ.mat.mulVec d a : ℤ) : ℝ) := by
    simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := hℓ.2 b
    calc β * (ℓ b * (d b : ℝ)) = (ℓ b * β) * (d b : ℝ) := by ring
      _ = (∑ a, ℓ a * ((σ.mat a b : ℤ) : ℝ)) * (d b : ℝ) := by rw [this]
      _ = ∑ a, ℓ a * (((σ.mat a b : ℤ) : ℝ) * (d b : ℝ)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_; ring
  rw [hb]
  simp only [formalStep, Int.cast_add, Int.cast_sub, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  all_goals (push_cast; try ring)

/-- States reached from an aligned seed, with their formal offset vectors. -/
inductive FormalReach (β : ℝ) (ℓ : Fin n → ℝ) : Overlap n → (Fin n → ℤ) → Prop
  | seed (a b : Fin n) (h : a ≠ b) : FormalReach β ℓ (a, b, 0) 0
  | step {o : Overlap n} {d : Fin n → ℤ} (j k : ℕ) (hj : j < (σ.img o.1).length)
      (hk : k < (σ.img o.2.1).length)
      (hov : IsOverlap ℓ ((σ.img o.1)[j], (σ.img o.2.1)[k],
        β * o.2.2 + pos ℓ (σ.img o.2.1) k - pos ℓ (σ.img o.1) j)) :
      FormalReach β ℓ o d →
      FormalReach β ℓ ((σ.img o.1)[j], (σ.img o.2.1)[k],
        β * o.2.2 + pos ℓ (σ.img o.2.1) k - pos ℓ (σ.img o.1) j) (σ.formalStep o d j k)

/-- The formal vector computes the offset. -/
theorem formalReach_offset {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) {o : Overlap n}
    {d : Fin n → ℤ} (h : σ.FormalReach β ℓ o d) : o.2.2 = ∑ a, ℓ a * (d a : ℝ) := by
  induction h with
  | seed a b _ => simp
  | step j k _ _ _ _ ih => exact σ.formalStep_offset hℓ _ _ j k ih

/-- **Ghost-free rigidity.** For an invertible Pisot substitution a state has at most one formal
offset vector. -/
theorem formalReach_unique (hσ : σ.InvertiblePisot) {β : ℝ} {ℓ : Fin n → ℝ}
    (hP : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ) {o : Overlap n}
    {d d' : Fin n → ℤ} (h : σ.FormalReach β ℓ o d) (h' : σ.FormalReach β ℓ o d') : d = d' := by
  have e := σ.formalReach_offset hℓ h
  have e' := σ.formalReach_offset hℓ h'
  apply sub_eq_zero.mp
  apply σ.lam_injective_of_invertiblePisot hσ hP hℓ
  simp only [Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
  rw [← e, ← e', sub_self]

/-- **The ghost rule.** A state reached from aligned seeds with two different formal offset vectors
forces the source to be reducible-owned. -/
theorem ghost_not_invertiblePisot {β : ℝ} {ℓ : Fin n → ℝ} (hP : IsPisotPoly σ.mat.charpoly β)
    (hℓ : σ.LengthVec β ℓ) {o : Overlap n} {d d' : Fin n → ℤ}
    (h : σ.FormalReach β ℓ o d) (h' : σ.FormalReach β ℓ o d') (hne : d ≠ d') :
    ¬ σ.InvertiblePisot :=
  fun hσ => hne (σ.formalReach_unique hσ hP hℓ h h')

/-- Codex continuation: the actual nonzero ORIGINAL length relation from
two histories. This uses no Pisot condition on the whole characteristic
polynomial, so irrational Perron owners with additional factors are covered.
It detects a relation; it does not assert that every NC outcome has a ghost. -/
theorem ghost_hasCarrier {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ)
    {o : Overlap n} {d d' : Fin n → ℤ}
    (h : σ.FormalReach β ℓ o d) (h' : σ.FormalReach β ℓ o d') (hne : d ≠ d') :
    HasCarrier ℓ := by
  refine ⟨d - d', sub_ne_zero.mpr hne, ?_⟩
  simp only [Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
  rw [← σ.formalReach_offset hℓ h, ← σ.formalReach_offset hℓ h', sub_self]

/-- Original characteristic-polynomial exclusion without imposing the
Pisot-root condition on the ENTIRE original polynomial. This is a sound
ownership certificate when a generated NC source also has the two histories. -/
theorem ghost_charpoly_not_irreducible {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ)
    {o : Overlap n} {d d' : Fin n → ℤ}
    (h : σ.FormalReach β ℓ o d) (h' : σ.FormalReach β ℓ o d') (hne : d ≠ d') :
    ¬ Irreducible (σ.mat.charpoly.map (Int.castRingHom ℚ)) := by
  intro irreducible
  obtain ⟨c, hc, hz⟩ := σ.ghost_hasCarrier hℓ h h' hne
  apply no_carrier_of_irreducible σ.mat irreducible β ℓ hℓ.1 hℓ.2 (fun a => (c a : ℚ))
  · intro hzero
    apply hc
    funext a
    have := congrFun hzero a
    simpa using this
  · simpa [Lam] using hz

/-- **Boundary-event certificate.** If a reached state has formal vector `d` and its offset is the
pairing of `ℓ` with a different integer vector `e` (a tangency `e = e_a`, a right alignment
`e = e_a - e_b`, or a coincidence `e = 0`), the lengths carry a nonzero integer relation. -/
theorem boundary_hasCarrier {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) {o : Overlap n}
    {d e : Fin n → ℤ} (h : σ.FormalReach β ℓ o d) (he : o.2.2 = ∑ a, ℓ a * (e a : ℝ))
    (hne : d ≠ e) : HasCarrier ℓ := by
  refine ⟨d - e, sub_ne_zero.mpr hne, ?_⟩
  simp only [Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
  rw [← σ.formalReach_offset hℓ h, ← he, sub_self]

/-- A tangent child candidate: the `(j, k)` child of a reached state, overlapping or not, has formal
vector `formalStep o d j k`; if its offset equals a different integer combination `e` of the lengths,
the lengths carry a nonzero integer relation. -/
theorem tangent_hasCarrier {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) {o : Overlap n}
    {d e : Fin n → ℤ} (h : σ.FormalReach β ℓ o d) (j k : ℕ)
    (he : β * o.2.2 + pos ℓ (σ.img o.2.1) k - pos ℓ (σ.img o.1) j = ∑ a, ℓ a * (e a : ℝ))
    (hne : σ.formalStep o d j k ≠ e) : HasCarrier ℓ := by
  refine ⟨σ.formalStep o d j k - e, sub_ne_zero.mpr hne, ?_⟩
  simp only [Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
  rw [← σ.formalStep_offset hℓ o d j k (σ.formalReach_offset hℓ h), ← he, sub_self]

end Subst

end PisotSpec
