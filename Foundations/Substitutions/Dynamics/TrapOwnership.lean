import Foundations.Substitutions.Dynamics.TrapSubstitution

/-!
# Source-owned obstructions

An obstruction is *owned* by the source `σ` when it consists of the descendants of a real overlap
(an overlap realised in a supertile against a same-type return vector), every state reachable from
that overlap through children. Owned obstructions have source-generated offsets: every offset is an
integer combination of letter lengths.
-/

namespace PisotSpec

namespace Subst

variable {n : ℕ} (σ : Subst n)

/-- `o` is reachable from `o₀` through children. -/
def Descends (β : ℝ) (ℓ : Fin n → ℝ) (o₀ o : Overlap n) : Prop :=
  Relation.ReflTransGen (σ.IsChild β ℓ) o₀ o

/-- `T` is owned by the source: it contains a real overlap from which every state descends. -/
def OwnedTrap (β : ℝ) (ℓ : Fin n → ℝ) (T : Finset (Overlap n)) : Prop :=
  ∃ o₀ ∈ T, σ.RealOverlap β ℓ o₀ ∧ ∀ o ∈ T, σ.Descends β ℓ o₀ o

/-- **Trap relation lemma, owned form (proof obligation (O)).** Every owned, non-coincident,
child-closed obstruction forces a nonzero integer relation among the lengths of the letters it uses. -/
def TrapRelationOwned : Prop :=
  ∀ {β : ℝ} {ℓ : Fin n → ℝ}, IsPisotPoly σ.mat.charpoly β → σ.LengthVec β ℓ →
    ∀ T : Finset (Overlap n), σ.OwnedTrap β ℓ T →
    (∀ o ∈ T, IsOverlap ℓ o ∧ ¬ coincident o) → (∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T) →
    ∃ c : Fin n → ℤ, c ≠ 0 ∧ (∀ a, c a ≠ 0 → ∃ o ∈ T, o.1 = a ∨ o.2.1 = a) ∧
      ∑ a, ℓ a * (c a : ℝ) = 0

/-- `pos` is an integer combination of letter lengths. -/
theorem pos_eq_countZ (ℓ : Fin n → ℝ) (w : List (Fin n)) (j : ℕ) :
    pos ℓ w j = ∑ a, ℓ a * (((w.take j).count a : ℤ) : ℝ) := by
  have := len_eq_count ℓ (w.take j)
  simp only [len] at this
  simp only [pos, this, Int.cast_natCast]

/-- A real overlap has a source-generated offset. -/
theorem realOverlap_offset {β : ℝ} {ℓ : Fin n → ℝ} {o : Overlap n} (h : σ.RealOverlap β ℓ o) :
    ∃ d : Fin n → ℤ, o.2.2 = ∑ a, ℓ a * (d a : ℝ) := by
  obtain ⟨k, a, i, j, r₁, r₂, hi, hj, h₁, h₂, -, -, -, hu, -⟩ := h
  set w := σ.iter k a
  refine ⟨fun c => ((w.take j).count c : ℤ) - (((w.take r₁).count c : ℤ) - ((w.take r₂).count c : ℤ))
    - ((w.take i).count c : ℤ), ?_⟩
  rw [hu, pos_eq_countZ, pos_eq_countZ, pos_eq_countZ, pos_eq_countZ]
  simp only [Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
  all_goals (push_cast; try ring)

/-- Children of a state with a source-generated offset have source-generated offsets. -/
theorem child_offset {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) {o c : Overlap n}
    (hc : σ.IsChild β ℓ o c) (d : Fin n → ℤ) (hd : o.2.2 = ∑ a, ℓ a * (d a : ℝ)) :
    ∃ d' : Fin n → ℤ, c.2.2 = ∑ a, ℓ a * (d' a : ℝ) := by
  obtain ⟨j, k, hj, hk, rfl, -⟩ := hc
  refine ⟨fun a => σ.mat.mulVec d a + (((σ.img o.2.1).take k).count a : ℤ)
    - (((σ.img o.1).take j).count a : ℤ), ?_⟩
  simp only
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
  simp only [Int.cast_add, Int.cast_sub, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  all_goals (push_cast; try ring)

/-- **Owned obstructions have source-generated offsets.** -/
theorem owned_offset {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) {T : Finset (Overlap n)}
    (hown : σ.OwnedTrap β ℓ T) : ∀ o ∈ T, ∃ d : Fin n → ℤ, o.2.2 = ∑ a, ℓ a * (d a : ℝ) := by
  obtain ⟨o₀, -, hreal, hdesc⟩ := hown
  have key : ∀ o, σ.Descends β ℓ o₀ o → ∃ d : Fin n → ℤ, o.2.2 = ∑ a, ℓ a * (d a : ℝ) := by
    intro o h
    induction h with
    | refl => exact σ.realOverlap_offset hreal
    | tail _ hc ih =>
      obtain ⟨d, hd⟩ := ih
      exact σ.child_offset hℓ hc d hd
  exact fun o ho => key o (hdesc o ho)

end Subst

/-- **The owned trap relation lemma implies the Pisot conjecture (trap form).** A real trap contains a
real overlap; its descendants inside the trap form an owned, closed, non-coincident obstruction. -/
theorem pisotConjectureTrap_of_trapRelationOwned
    (h : ∀ (n : ℕ) (σ : Subst n), σ.IrredPisot → σ.TrapRelationOwned) : PisotConjectureTrap := by
  classical
  rintro n σ hσ ⟨β, ℓ, hP, hℓ, T, ⟨o₀, ho₀, hreal⟩, hTo, hT⟩
  set T' := T.filter (fun o => σ.Descends β ℓ o₀ o) with hT'
  have hsub : ∀ o ∈ T', o ∈ T := fun o ho => (Finset.mem_filter.1 ho).1
  have hown : σ.OwnedTrap β ℓ T' :=
    ⟨o₀, Finset.mem_filter.2 ⟨ho₀, Relation.ReflTransGen.refl⟩, hreal,
      fun o ho => (Finset.mem_filter.1 ho).2⟩
  have hclosed : ∀ o ∈ T', ∀ c, σ.IsChild β ℓ o c → c ∈ T' := by
    intro o ho c hc
    exact Finset.mem_filter.2 ⟨hT o (hsub o ho) c hc, (Finset.mem_filter.1 ho).2.tail hc⟩
  obtain ⟨c, hc0, -, hsum⟩ := h n σ hσ hP hℓ T' hown (fun o ho => hTo o (hsub o ho)) hclosed
  exact hc0 (σ.lam_injective_of_irredPisot hσ hP hℓ c hsum)

end PisotSpec

namespace PisotSpec

namespace Subst

variable {n : ℕ} (σ : Subst n)

/-- **Common cuts are balanced.** For an irreducible Pisot substitution, if `σ(x)` and `σ(y)` have a cut
at the same position, the two prefixes before it have identical letter counts. -/
theorem commonCut_balanced (hσ : σ.IrredPisot) {β : ℝ} {ℓ : Fin n → ℝ}
    (hP : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ) (x y : Fin n) (j k : ℕ)
    (hcut : pos ℓ (σ.img x) j = pos ℓ (σ.img y) k) :
    ∀ a, ((σ.img x).take j).count a = ((σ.img y).take k).count a := by
  classical
  have h0 := σ.lam_injective_of_irredPisot hσ hP hℓ
    (fun a => (((σ.img x).take j).count a : ℤ) - (((σ.img y).take k).count a : ℤ)) (by
      have := hcut
      rw [pos_eq_countZ, pos_eq_countZ] at this
      simp only [Int.cast_sub, mul_sub, Finset.sum_sub_distrib, this, sub_self])
  intro a
  have := congrFun h0 a
  simp only [Pi.zero_apply, sub_eq_zero] at this
  exact_mod_cast this

variable {β : ℝ} {ℓ : Fin n → ℝ}

/-- **The letters after a common cut differ.** In a non-coincident child-closed set containing the
aligned node `(x, y, 0)`, the tiles starting at a common cut of `σ(x)` and `σ(y)` carry different
letters (their child has offset `0` and lies in the set). -/
theorem commonCut_next_ne (hℓ : σ.LengthVec β ℓ) (T : Finset (Overlap n))
    (hTo : ∀ o ∈ T, IsOverlap ℓ o ∧ ¬ coincident o) (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    {x y : Fin n} (hxy : (x, y, (0 : ℝ)) ∈ T) {j k : ℕ} (hj : j < (σ.img x).length)
    (hk : k < (σ.img y).length) (hcut : pos ℓ (σ.img x) j = pos ℓ (σ.img y) k) :
    (σ.img x)[j] ≠ (σ.img y)[k] := by
  have hc : σ.IsChild β ℓ (x, y, 0) ((σ.img x)[j], (σ.img y)[k], 0) := by
    refine ⟨j, k, hj, hk, ?_, hℓ.1 _, ?_⟩
    · simp only [mul_zero, zero_add, hcut, sub_self]
    · simp only; linarith [hℓ.1 (σ.img y)[k]]
  intro heq
  exact (hTo _ (hT _ hxy _ hc)).2 ⟨heq, rfl⟩

/-- **The letters before a common cut differ.** The two tiles ending at a common cut of `σ(x)` and
`σ(y)` (an aligned node of a non-coincident child-closed set) carry different letters: equal letters
would have equal lengths, hence equal starts, and their child would be a coincidence. -/
theorem commonCut_prev_ne (hℓ : σ.LengthVec β ℓ) (T : Finset (Overlap n))
    (hTo : ∀ o ∈ T, IsOverlap ℓ o ∧ ¬ coincident o) (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    {x y : Fin n} (hxy : (x, y, (0 : ℝ)) ∈ T) {j k : ℕ} (hj : j < (σ.img x).length)
    (hk : k < (σ.img y).length)
    (hcut : pos ℓ (σ.img x) (j + 1) = pos ℓ (σ.img y) (k + 1)) :
    (σ.img x)[j] ≠ (σ.img y)[k] := by
  have hpj := pos_succ ℓ (σ.img x) j hj
  have hpk := pos_succ ℓ (σ.img y) k hk
  have hc : σ.IsChild β ℓ (x, y, 0)
      ((σ.img x)[j], (σ.img y)[k], pos ℓ (σ.img y) k - pos ℓ (σ.img x) j) := by
    refine ⟨j, k, hj, hk, ?_, ?_, ?_⟩
    · simp only [mul_zero, zero_add]
    · simp only; linarith [hℓ.1 (σ.img y)[k]]
    · simp only; linarith [hℓ.1 (σ.img x)[j]]
  intro heq
  apply (hTo _ (hT _ hxy _ hc)).2
  refine ⟨heq, ?_⟩
  simp only
  rw [heq] at hpj
  linarith

end Subst

end PisotSpec
