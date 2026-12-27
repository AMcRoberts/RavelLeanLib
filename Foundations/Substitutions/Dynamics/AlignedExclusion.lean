import Foundations.Substitutions.Dynamics.TrapSubstitution

/-!
# No aligned trap for invertible Pisot substitutions

An *aligned* trap is a finite, nonempty set of non-coincident overlaps, closed under children, all of
whose offsets are `0` (both sheets start together). This is the aligned half of the component
dichotomy found by the integer-chain census: in an aligned closed component every edge carries zero
geometric translation, so `x_child = β x_parent`, and finiteness with `β > 1` forces every offset to `0`.

Argument (Codex's, made formal here). Take `(x, y, 0) ∈ T` maximising the overlap length
`min (ℓ x) (ℓ y)`. The first tiles `A₀` of `σ(x)` and `B₀` of `σ(y)` both start at `0`, so `(A₀, B₀, 0)`
is a child, hence in `T`, hence non-coincident: `A₀ ≠ B₀`, so `ℓ A₀ ≠ ℓ B₀` by length injectivity. Let
the shorter first tile have length `m`. Maximality gives `m ≤ min (ℓ x) (ℓ y) < β ℓ` of its sheet, so
that sheet has a second tile, starting at `m`, which still overlaps the longer first tile. That child
has offset `± m ≠ 0`, contradicting alignment.
-/

namespace PisotSpec

namespace Subst

variable {n : ℕ} (σ : Subst n)

/-- **No aligned trap.** An invertible Pisot substitution has no finite nonempty set of
non-coincident overlaps, closed under children, all of whose offsets vanish. -/
theorem no_aligned_trap (hσ : σ.InvertiblePisot) {β : ℝ} {ℓ : Fin n → ℝ}
    (hP : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ) (T : Finset (Overlap n))
    (hTo : ∀ o ∈ T, IsOverlap ℓ o ∧ ¬ coincident o)
    (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    (hz : ∀ o ∈ T, o.2.2 = 0) (hne : T.Nonempty) : False := by
  have hβ1 : 1 < β := hP.2.1
  have hβ : 0 < β := by linarith
  have hinj := σ.length_injective_of_invertiblePisot hσ hP hℓ
  have hpos := hℓ.1
  obtain ⟨⟨x, y, u⟩, hoT, hmax⟩ := T.exists_max_image (fun o => min (ℓ o.1) (ℓ o.2.1)) hne
  have hu : u = 0 := hz _ hoT
  subst hu
  have hAl : 0 < (σ.img x).length := σ.len_img_pos hℓ hβ x
  have hBl : 0 < (σ.img y).length := σ.len_img_pos hℓ hβ y
  -- the aligned first child
  have hc0 : σ.IsChild β ℓ (x, y, 0) ((σ.img x)[0], (σ.img y)[0], 0) :=
    ⟨0, 0, hAl, hBl, by simp [pos_zero], hpos _, by simp only; linarith [hpos (σ.img y)[0]]⟩
  have hc0T := hT _ hoT _ hc0
  have hneq : (σ.img x)[0] ≠ (σ.img y)[0] := fun h => (hTo _ hc0T).2 ⟨h, rfl⟩
  have hlen : ℓ (σ.img x)[0] ≠ ℓ (σ.img y)[0] := fun h => hneq (hinj h)
  have hm := hmax _ hc0T
  simp only at hm
  -- a sheet whose first tile is no longer than the maximal overlap has a second tile
  have second (z : Fin n) (hzl : 0 < (σ.img z).length) (hle : ℓ (σ.img z)[0] ≤ ℓ z) :
      1 < (σ.img z).length := by
    by_contra h1
    have h1' : (σ.img z).length = 1 := by omega
    have htot := σ.len_img hℓ z
    rw [← pos_length, h1', pos_succ ℓ _ 0 hzl, pos_zero, zero_add] at htot
    nlinarith [hpos z]
  rcases lt_or_gt_of_ne hlen with h | h
  · -- `σ(x)` has the shorter first tile: its second tile starts at `ℓ A₀` inside `B₀`
    have hmin : ℓ (σ.img x)[0] ≤ ℓ x := by
      rw [min_eq_left h.le] at hm; exact le_trans hm (min_le_left _ _)
    have hA2 := second x hAl hmin
    have hc1 : σ.IsChild β ℓ (x, y, 0) ((σ.img x)[1], (σ.img y)[0], -ℓ (σ.img x)[0]) := by
      refine ⟨1, 0, hA2, hBl, ?_, ?_, ?_⟩
      · simp [pos_zero, pos_succ ℓ _ 0 hAl]
      · simp only; linarith [hpos (σ.img x)[0], hpos (σ.img x)[1]]
      · simp only; linarith
    have := hz _ (hT _ hoT _ hc1)
    simp only at this
    linarith [hpos (σ.img x)[0]]
  · -- `σ(y)` has the shorter first tile: its second tile starts at `ℓ B₀` inside `A₀`
    have hmin : ℓ (σ.img y)[0] ≤ ℓ y := by
      rw [min_eq_right h.le] at hm; exact le_trans hm (min_le_right _ _)
    have hB2 := second y hBl hmin
    have hc1 : σ.IsChild β ℓ (x, y, 0) ((σ.img x)[0], (σ.img y)[1], ℓ (σ.img y)[0]) := by
      refine ⟨0, 1, hAl, hB2, ?_, ?_, ?_⟩
      · simp [pos_zero, pos_succ ℓ _ 0 hBl]
      · simp only; linarith
      · simp only; linarith [hpos (σ.img y)[0], hpos (σ.img y)[1]]
    have := hz _ (hT _ hoT _ hc1)
    simp only at this
    linarith [hpos (σ.img y)[0]]

/-- **Aligned edges force zero offsets.** If every child edge inside a finite, nonempty, closed set of
overlaps carries zero geometric translation (`offset(child) = β · offset(parent)`), then every offset is
`0`: the state of largest `|offset|` has a child in the set whose offset is `β > 1` times larger. -/
theorem offsets_zero_of_scaling {β : ℝ} {ℓ : Fin n → ℝ} (hP : IsPisotPoly σ.mat.charpoly β)
    (hℓ : σ.LengthVec β ℓ) (T : Finset (Overlap n)) (hTo : ∀ o ∈ T, IsOverlap ℓ o)
    (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T) (hne : T.Nonempty)
    (hscale : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c.2.2 = β * o.2.2) : ∀ o ∈ T, o.2.2 = 0 := by
  have hβ1 : 1 < β := hP.2.1
  have hβ : 0 < β := by linarith
  obtain ⟨o, hoT, hmax⟩ := T.exists_max_image (fun o => |o.2.2|) hne
  -- the first child of `o`
  have hhead := σ.trapSub_head hℓ hβ (hTo o hoT)
  have hmem : σ.pairChild β ℓ o (σ.startJ β ℓ o) (σ.startK β ℓ o) ∈ σ.trapSub β ℓ o :=
    List.mem_of_mem_head? hhead
  have hch := σ.trapSub_mem hℓ hβ (hTo o hoT) hmem
  have hcT := hT _ hoT _ hch
  have hc := hscale _ hoT _ hch
  have hle := hmax _ hcT
  rw [hc, abs_mul, abs_of_pos hβ] at hle
  have h0 : |o.2.2| = 0 := by nlinarith [abs_nonneg o.2.2]
  intro o' ho'
  have := hmax _ ho'
  exact abs_eq_zero.mp (le_antisymm (h0 ▸ this) (abs_nonneg _))

/-- **No aligned trap (edge form).** An invertible Pisot substitution has no finite nonempty set of
non-coincident overlaps, closed under children, in which every child edge carries zero geometric
translation. This is the aligned branch of the census dichotomy. -/
theorem no_aligned_trap_of_scaling (hσ : σ.InvertiblePisot) {β : ℝ} {ℓ : Fin n → ℝ}
    (hP : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ) (T : Finset (Overlap n))
    (hTo : ∀ o ∈ T, IsOverlap ℓ o ∧ ¬ coincident o)
    (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T) (hne : T.Nonempty)
    (hscale : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c.2.2 = β * o.2.2) : False :=
  σ.no_aligned_trap hσ hP hℓ T hTo hT
    (σ.offsets_zero_of_scaling hP hℓ T (fun o ho => (hTo o ho).1) hT hne hscale) hne

/-- **No aligned trap, local form.** Irreducibility is not needed: it suffices that inside every
state of the trap, distinct letters have distinct lengths (implied by `ℚ`-independence of the lengths
of the letters the trap uses). Any length vector of a substitution with `β > 1`. -/
theorem no_aligned_trap_local {β : ℝ} {ℓ : Fin n → ℝ} (hβ1 : 1 < β)
    (hℓ : σ.LengthVec β ℓ) (T : Finset (Overlap n))
    (hTo : ∀ o ∈ T, IsOverlap ℓ o ∧ ¬ coincident o)
    (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    (hinjT : ∀ o ∈ T, ℓ o.1 = ℓ o.2.1 → o.1 = o.2.1)
    (hz : ∀ o ∈ T, o.2.2 = 0) (hne : T.Nonempty) : False := by
  have hβ : 0 < β := by linarith
  have hpos := hℓ.1
  obtain ⟨⟨x, y, u⟩, hoT, hmax⟩ := T.exists_max_image (fun o => min (ℓ o.1) (ℓ o.2.1)) hne
  have hu : u = 0 := hz _ hoT
  subst hu
  have hAl : 0 < (σ.img x).length := σ.len_img_pos hℓ hβ x
  have hBl : 0 < (σ.img y).length := σ.len_img_pos hℓ hβ y
  have hc0 : σ.IsChild β ℓ (x, y, 0) ((σ.img x)[0], (σ.img y)[0], 0) :=
    ⟨0, 0, hAl, hBl, by simp [pos_zero], hpos _, by simp only; linarith [hpos (σ.img y)[0]]⟩
  have hc0T := hT _ hoT _ hc0
  have hneq : (σ.img x)[0] ≠ (σ.img y)[0] := fun h => (hTo _ hc0T).2 ⟨h, rfl⟩
  have hlen : ℓ (σ.img x)[0] ≠ ℓ (σ.img y)[0] := fun h => hneq (hinjT _ hc0T h)
  have hm := hmax _ hc0T
  simp only at hm
  have second (z : Fin n) (hzl : 0 < (σ.img z).length) (hle : ℓ (σ.img z)[0] ≤ ℓ z) :
      1 < (σ.img z).length := by
    by_contra h1
    have h1' : (σ.img z).length = 1 := by omega
    have htot := σ.len_img hℓ z
    rw [← pos_length, h1', pos_succ ℓ _ 0 hzl, pos_zero, zero_add] at htot
    nlinarith [hpos z]
  rcases lt_or_gt_of_ne hlen with h | h
  · have hmin : ℓ (σ.img x)[0] ≤ ℓ x := by
      rw [min_eq_left h.le] at hm; exact le_trans hm (min_le_left _ _)
    have hA2 := second x hAl hmin
    have hc1 : σ.IsChild β ℓ (x, y, 0) ((σ.img x)[1], (σ.img y)[0], -ℓ (σ.img x)[0]) := by
      refine ⟨1, 0, hA2, hBl, ?_, ?_, ?_⟩
      · simp [pos_zero, pos_succ ℓ _ 0 hAl]
      · simp only; linarith [hpos (σ.img x)[0], hpos (σ.img x)[1]]
      · simp only; linarith
    have := hz _ (hT _ hoT _ hc1)
    simp only at this
    linarith [hpos (σ.img x)[0]]
  · have hmin : ℓ (σ.img y)[0] ≤ ℓ y := by
      rw [min_eq_right h.le] at hm; exact le_trans hm (min_le_right _ _)
    have hB2 := second y hBl hmin
    have hc1 : σ.IsChild β ℓ (x, y, 0) ((σ.img x)[0], (σ.img y)[1], ℓ (σ.img y)[0]) := by
      refine ⟨0, 1, hAl, hB2, ?_, ?_, ?_⟩
      · simp [pos_zero, pos_succ ℓ _ 0 hBl]
      · simp only; linarith
      · simp only; linarith [hpos (σ.img y)[0], hpos (σ.img y)[1]]
    have := hz _ (hT _ hoT _ hc1)
    simp only at this
    linarith [hpos (σ.img y)[0]]

end Subst

end PisotSpec

namespace PisotSpec

namespace Subst

variable {n : ℕ} (σ : Subst n)

/-- **Trap relation lemma (target statement).** Every finite, nonempty, non-coincident overlap set
closed under children forces a nonzero integer relation among the lengths of the letters it uses.
For an irreducible Pisot substitution the lengths admit no nonzero integer relation
(`lam_injective_of_invertiblePisot`), so this statement implies `PisotConjectureTrap`.
WARNING: as stated (all offsets, not only lattice lengths) this is FALSE for irreducible Pisot substitutions:
virtual traps (`VirtualTrapCounterexample.trapRelation_for_all_invertiblePisot_false`). The correct target is the
owned form `TrapRelationOwned` (`TrapOwnership.lean`). -/
def TrapRelation (σ : Subst n) : Prop :=
  ∀ {β : ℝ} {ℓ : Fin n → ℝ}, 1 < β → σ.LengthVec β ℓ → ∀ T : Finset (Overlap n),
    (∀ o ∈ T, IsOverlap ℓ o ∧ ¬ coincident o) → (∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T) →
    T.Nonempty →
    ∃ c : Fin n → ℤ, c ≠ 0 ∧ (∀ a, c a ≠ 0 → ∃ o ∈ T, o.1 = a ∨ o.2.1 = a) ∧
      ∑ a, ℓ a * (c a : ℝ) = 0

/-- **Aligned case of the trap relation lemma.** An aligned trap forces the relation `e_a - e_b` for a
trap state `(a, b, 0)` with `a ≠ b` and `ℓ a = ℓ b`. -/
theorem trapRelation_of_aligned {β : ℝ} {ℓ : Fin n → ℝ} (hβ1 : 1 < β) (hℓ : σ.LengthVec β ℓ)
    (T : Finset (Overlap n)) (hTo : ∀ o ∈ T, IsOverlap ℓ o ∧ ¬ coincident o)
    (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T) (hz : ∀ o ∈ T, o.2.2 = 0) (hne : T.Nonempty) :
    ∃ c : Fin n → ℤ, c ≠ 0 ∧ (∀ a, c a ≠ 0 → ∃ o ∈ T, o.1 = a ∨ o.2.1 = a) ∧
      ∑ a, ℓ a * (c a : ℝ) = 0 := by
  classical
  by_contra hno
  apply σ.no_aligned_trap_local hβ1 hℓ T hTo hT _ hz hne
  intro o ho hlen
  by_contra hab
  apply hno
  refine ⟨fun a => (if a = o.1 then 1 else 0) - (if a = o.2.1 then 1 else 0), ?_, ?_, ?_⟩
  · intro h0
    have := congrFun h0 o.1
    simp [hab] at this
  · intro a ha
    refine ⟨o, ho, ?_⟩
    by_cases h1 : a = o.1
    · exact Or.inl h1.symm
    · by_cases h2 : a = o.2.1
      · exact Or.inr h2.symm
      · simp [h1, h2] at ha
  · simp only [Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_sub, mul_ite,
      mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hlen]; ring

end Subst

end PisotSpec

namespace PisotSpec

/-- **The trap relation lemma implies the Pisot conjecture (trap form).** -/
theorem pisotConjectureTrap_of_trapRelation
    (h : ∀ (n : ℕ) (σ : Subst n), σ.InvertiblePisot → σ.TrapRelation) : PisotConjectureTrap := by
  rintro n σ hσ ⟨β, ℓ, hP, hℓ, T, ⟨o, hoT, -⟩, hTo, hT⟩
  obtain ⟨c, hc0, -, hsum⟩ := h n σ hσ hP.2.1 hℓ T hTo hT ⟨o, hoT⟩
  exact hc0 (σ.lam_injective_of_invertiblePisot hσ hP hℓ c hsum)

end PisotSpec
