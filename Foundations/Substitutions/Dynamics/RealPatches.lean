import Foundations.Substitutions.Dynamics.TrapCharge

/-!
# Real overlaps are overlaps whose two sheets can be completed to share a tile

`RealOverlap` asks for one supertile `w = σᵏ(a)` holding `x`, `y` and a same-letter return
pair `r₁, r₂`.  Unwinding `u = pos j - (pos r₁ - pos r₂) - pos i`: put `x` at `0` and `y`
at `u`.  The `b`-tile at `r₂` (seen from `x`) and the `b`-tile at `r₁` (seen from `y`) land at
the same place.  So an overlap is real exactly when there are two legal patches, one around
`x` and one around `y`, that agree on a common tile `b` at a common position.

`realOverlap_iff_patches` (primitive `σ`, nonempty images): `RealOverlap` ⇔ `PatchReal`.

Reading: realness is a *contact* — a coincidence supplied from outside the overlap (a tile `b`
both sheets can legally hold at the same spot).  A trap whose overlaps admit no such contact is
one where coincidence is withheld; it is not formed by `σ`.
-/

namespace PisotSpec

namespace Subst

variable {n : ℕ} (σ : Subst n)

/-- `w` is legal: a factor of some supertile. -/
def LegalWord (w : List (Fin n)) : Prop := ∃ k c, w <:+: σ.iter k c

/-- Two legal patches around `x` (word `w₁`, index `i`) and `y` (word `w₂`, index `j`) with a
common letter `b` (at `r₂` in `w₁`, at `r₁` in `w₂`) placed at the same position. -/
def PatchReal (_β : ℝ) (ℓ : Fin n → ℝ) (o : Overlap n) : Prop :=
  ∃ (w₁ w₂ : List (Fin n)) (i r₂ j r₁ : ℕ),
    ∃ (hi : i < w₁.length) (h₂ : r₂ < w₁.length) (hj : j < w₂.length) (h₁ : r₁ < w₂.length),
      σ.LegalWord w₁ ∧ σ.LegalWord w₂ ∧ w₁[r₂] = w₂[r₁] ∧ o.1 = w₁[i] ∧ o.2.1 = w₂[j] ∧
      o.2.2 = (pos ℓ w₂ j - pos ℓ w₂ r₁) - (pos ℓ w₁ i - pos ℓ w₁ r₂) ∧ IsOverlap ℓ o

theorem pos_infix (ℓ : Fin n → ℝ) (s v t : List (Fin n)) {i : ℕ} (hi : i ≤ v.length) :
    pos ℓ (s ++ v ++ t) (s.length + i) = pos ℓ (s ++ v ++ t) s.length + pos ℓ v i := by
  have h1 : (s ++ v ++ t).take (s.length + i) = s ++ v.take i := by
    rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega)]
    simp [List.take_append_of_le_length hi]
  have h2 : (s ++ v ++ t).take s.length = s := by
    rw [List.append_assoc]; simp
  simp only [pos, h1, h2, List.map_append, List.sum_append]

/-- Every letter occurs in every iterate of exponent at least the primitivity exponent. -/
theorem mem_iter_ge (hne : ∀ a, σ.img a ≠ []) {p : ℕ} (hprim : ∀ a b, a ∈ σ.iter p b)
    {m : ℕ} (hm : p ≤ m) (a b : Fin n) : a ∈ σ.iter m b := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm, σ.iter_add]
  have hne' : ∀ k c, σ.iter k c ≠ [] := by
    intro k
    induction k with
    | zero => intro c; simp [iter]
    | succ k ih =>
      intro c
      rw [σ.iter_succ]
      obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ (ih c)
      intro h
      have := List.flatMap_eq_nil_iff.1 h d hd
      exact hne d this
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ (hne' q b)
  exact List.mem_flatMap.2 ⟨d, hd, hprim a d⟩

/-- A legal word sits in every sufficiently deep supertile. -/
theorem legal_infix_deep (hne : ∀ a, σ.img a ≠ []) {p : ℕ} (hprim : ∀ a b, a ∈ σ.iter p b)
    {w : List (Fin n)} (hw : σ.LegalWord w) :
    ∃ K, ∀ m, K ≤ m → ∀ a, w <:+: σ.iter m a := by
  obtain ⟨k, c, hkc⟩ := hw
  refine ⟨p + k, fun m hm a => ?_⟩
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ m by omega)
  rw [show k + q = q + k by omega, σ.iter_add]
  have hc : c ∈ σ.iter q a := σ.mem_iter_ge hne hprim (by omega) c a
  obtain ⟨s, t, hst⟩ := List.append_of_mem hc
  refine hkc.trans ⟨s.flatMap (σ.iter k), t.flatMap (σ.iter k), ?_⟩
  rw [hst]; simp

/-- **Real overlaps are the patch-real ones.** -/
theorem realOverlap_iff_patches (hne : ∀ a, σ.img a ≠ []) {p : ℕ}
    (hprim : ∀ a b, a ∈ σ.iter p b) (β : ℝ) (ℓ : Fin n → ℝ) (o : Overlap n) :
    σ.RealOverlap β ℓ o ↔ σ.PatchReal β ℓ o := by
  constructor
  · rintro ⟨k, a, i, j, r₁, r₂, hi, hj, h₁, h₂, hb, hx, hy, hu, hov⟩
    refine ⟨σ.iter k a, σ.iter k a, i, r₂, j, r₁, hi, h₂, hj, h₁,
      ⟨k, a, List.infix_refl _⟩, ⟨k, a, List.infix_refl _⟩, hb.symm, hx, hy, ?_, hov⟩
    rw [hu]; ring
  · rintro ⟨w₁, w₂, i, r₂, j, r₁, hi, h₂, hj, h₁, hw₁, hw₂, hb, hx, hy, hu, hov⟩
    obtain ⟨K₁, hK₁⟩ := σ.legal_infix_deep hne hprim hw₁
    obtain ⟨K₂, hK₂⟩ := σ.legal_infix_deep hne hprim hw₂
    let a : Fin n := o.1
    obtain ⟨s₁, t₁, e₁⟩ := hK₁ (max K₁ K₂) (le_max_left _ _) a
    obtain ⟨s₂, t₂, e₂⟩ := hK₂ (max K₁ K₂) (le_max_right _ _) a
    have hl₁ : (s₁ ++ w₁ ++ t₁).length = (σ.iter (max K₁ K₂) a).length := by rw [e₁]
    have hl₂ : (s₂ ++ w₂ ++ t₂).length = (σ.iter (max K₁ K₂) a).length := by rw [e₂]
    simp only [List.length_append] at hl₁ hl₂
    have get₁ : ∀ q (hq : q < w₁.length), (σ.iter (max K₁ K₂) a)[s₁.length + q]'(by omega) = w₁[q] := by
      intro q hq
      simp only [← e₁]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
      simp
    have get₂ : ∀ q (hq : q < w₂.length), (σ.iter (max K₁ K₂) a)[s₂.length + q]'(by omega) = w₂[q] := by
      intro q hq
      simp only [← e₂]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
      simp
    have pos₁ : ∀ q, q ≤ w₁.length → pos ℓ (σ.iter (max K₁ K₂) a) (s₁.length + q) = pos ℓ (σ.iter (max K₁ K₂) a) s₁.length + pos ℓ w₁ q := by
      intro q hq; rw [← e₁]; exact pos_infix ℓ s₁ w₁ t₁ hq
    have pos₂ : ∀ q, q ≤ w₂.length → pos ℓ (σ.iter (max K₁ K₂) a) (s₂.length + q) = pos ℓ (σ.iter (max K₁ K₂) a) s₂.length + pos ℓ w₂ q := by
      intro q hq; rw [← e₂]; exact pos_infix ℓ s₂ w₂ t₂ hq
    refine ⟨max K₁ K₂, a, s₁.length + i, s₂.length + j, s₂.length + r₁, s₁.length + r₂,
      by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, hov⟩
    · rw [get₂ r₁ h₁, get₁ r₂ h₂, hb]
    · rw [get₁ i hi, hx]
    · rw [get₂ j hj, hy]
    · rw [pos₁ i hi.le, pos₂ j hj.le, pos₂ r₁ h₁.le, pos₁ r₂ h₂.le, hu]; ring

theorem legalWord_flatMap {w : List (Fin n)} (hw : σ.LegalWord w) : σ.LegalWord (w.flatMap σ.img) := by
  obtain ⟨k, c, s, t, h⟩ := hw
  exact ⟨k + 1, c, s.flatMap σ.img, t.flatMap σ.img, by rw [σ.iter_succ, ← h]; simp⟩

/-- **Realness passes to children**: substitute both patches; the common tile `b` becomes the
common block `σ(b)`, whose first tile is again common. -/
theorem patchReal_child (hne : ∀ a, σ.img a ≠ []) {β : ℝ} {ℓ : Fin n → ℝ}
    (hℓ : σ.LengthVec β ℓ) {o c : Overlap n} (ho : σ.PatchReal β ℓ o) (hc : σ.IsChild β ℓ o c) :
    σ.PatchReal β ℓ c := by
  obtain ⟨w₁, w₂, i, r₂, j, r₁, hi, h₂, hj, h₁, hw₁, hw₂, hb, hx, hy, hu, _⟩ := ho
  obtain ⟨j', k', hj', hk', rfl, hov⟩ := hc
  have hf := σ.len_img hℓ
  have hx' : j' < (σ.img w₁[i]).length := by rw [← hx]; exact hj'
  have hy' : k' < (σ.img w₂[j]).length := by rw [← hy]; exact hk'
  have hb₁ : 0 < (σ.img w₁[r₂]).length := List.length_pos_iff.2 (hne _)
  have hb₂ : 0 < (σ.img w₂[r₁]).length := List.length_pos_iff.2 (hne _)
  obtain ⟨I, hI, eI, pI⟩ := flatMap_tile_mk ℓ σ.img β hf w₁ i j' hi hx'
  obtain ⟨R₂, hR₂, eR₂, pR₂⟩ := flatMap_tile_mk ℓ σ.img β hf w₁ r₂ 0 h₂ hb₁
  obtain ⟨J, hJ, eJ, pJ⟩ := flatMap_tile_mk ℓ σ.img β hf w₂ j k' hj hy'
  obtain ⟨R₁, hR₁, eR₁, pR₁⟩ := flatMap_tile_mk ℓ σ.img β hf w₂ r₁ 0 h₁ hb₂
  refine ⟨w₁.flatMap σ.img, w₂.flatMap σ.img, I, R₂, J, R₁, hI, hR₂, hJ, hR₁,
    σ.legalWord_flatMap hw₁, σ.legalWord_flatMap hw₂, ?_, ?_, ?_, ?_, hov⟩
  · rw [eR₂, eR₁]; simp only [hb]
  · rw [eI]; simp only [hx]
  · rw [eJ]; simp only [hy]
  · rw [pI, pR₂, pJ, pR₁, pos_zero, pos_zero]
    simp only [hx, hy, hu]; ring

/-- The descendants of a real overlap are real. -/
theorem patchReal_descendant (hne : ∀ a, σ.img a ≠ []) {β : ℝ} {ℓ : Fin n → ℝ}
    (hℓ : σ.LengthVec β ℓ) {o c : Overlap n} (ho : σ.PatchReal β ℓ o)
    (hc : Relation.ReflTransGen (σ.IsChild β ℓ) o c) : σ.PatchReal β ℓ c := by
  induction hc with
  | refl => exact ho
  | tail _ hstep ih => exact σ.patchReal_child hne hℓ ih hstep

/-- **Formation criterion.** A finite child-closed non-coincident set with one real node is a
real trap. -/
theorem hasRealTrap_of_patchReal (hne : ∀ a, σ.img a ≠ []) {p : ℕ}
    (hprim : ∀ a b, a ∈ σ.iter p b) {β : ℝ} {ℓ : Fin n → ℝ}
    (hβ : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ) (T : Finset (Overlap n))
    (hT : ∀ o ∈ T, IsOverlap ℓ o ∧ ¬ coincident o)
    (hcl : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    {o : Overlap n} (ho : o ∈ T) (hreal : σ.PatchReal β ℓ o) : σ.HasRealTrap :=
  ⟨β, ℓ, hβ, hℓ, T, ⟨o, ho, (σ.realOverlap_iff_patches hne hprim β ℓ o).2 hreal⟩, hT, hcl⟩

end Subst

end PisotSpec
