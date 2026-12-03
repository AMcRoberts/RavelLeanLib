import Foundations.Substitutions.Dynamics.PisotTrapSpec

/-!
# Rotation of a factorisation preserves non-coincident traps

For substitutions `τ, ρ` on one alphabet put `σ = τ ∘ ρ` (`σ(a) = τ(ρ(a))`) and `σ' = ρ ∘ τ`. Their
incidence matrices are `M_τ M_ρ` and `M_ρ M_τ`: same characteristic polynomial, same Perron root, same
irreducibility. This is the ownership-preserving move of the counting induction.

* `tiles ℓ w s`: the letters of `w` with their left endpoints when `w` is laid out from `s`.
* `Piece φ λ ℓ o c`: split both tiles of `o` by `φ`, the second placed at `λ u`; `c` is an overlapping
  pair of subtiles. `isChild_iff`: `σ.IsChild β ℓ = Piece σ.img β ℓ`.
* `piece_comp`: pieces under `z ↦ φ(ψ(z))` at scale `λ_φ λ_ψ` are `ψ`-pieces followed by `φ`-pieces.
* `rotation_trap`: the `τ`-pieces of a finite closed non-coincident set of `σ'` (lengths
  `ℓ'(a) = |τ(a)|_ℓ`) form a finite closed non-coincident set of `σ` (lengths `ℓ`).
-/

namespace PisotSpec.Rotation

open PisotSpec.Subst Classical

noncomputable section

variable {n : ℕ}

/-- Length of a word. -/
def len (ℓ : Fin n → ℝ) (w : List (Fin n)) : ℝ := (w.map ℓ).sum

@[simp] theorem len_nil (ℓ : Fin n → ℝ) : len ℓ [] = 0 := by simp [len]

@[simp] theorem len_cons (ℓ : Fin n → ℝ) (a : Fin n) (w : List (Fin n)) :
    len ℓ (a :: w) = ℓ a + len ℓ w := by simp [len]

theorem len_append (ℓ : Fin n → ℝ) (u v : List (Fin n)) : len ℓ (u ++ v) = len ℓ u + len ℓ v := by
  simp [len]

theorem len_flatMap (ℓ : Fin n → ℝ) (φ : Fin n → List (Fin n)) (w : List (Fin n)) :
    len ℓ (w.flatMap φ) = len (fun a => len ℓ (φ a)) w := by
  induction w with
  | nil => simp
  | cons a w ih => rw [List.flatMap_cons, len_append, ih, len_cons]

theorem len_nonneg {ℓ : Fin n → ℝ} (hℓ : ∀ a, 0 ≤ ℓ a) (w : List (Fin n)) : 0 ≤ len ℓ w := by
  induction w with
  | nil => simp
  | cons a w ih => rw [len_cons]; linarith [hℓ a]

theorem len_pos {ℓ : Fin n → ℝ} (hℓ : ∀ a, 0 < ℓ a) {w : List (Fin n)} (hw : w ≠ []) :
    0 < len ℓ w := by
  obtain ⟨a, w, rfl⟩ := List.exists_cons_of_ne_nil hw
  rw [len_cons]; linarith [hℓ a, len_nonneg (fun b => (hℓ b).le) w]

/-- Letters of `w` with their left endpoints, `w` laid out from `s`. -/
def tiles (ℓ : Fin n → ℝ) : List (Fin n) → ℝ → List (Fin n × ℝ)
  | [], _ => []
  | a :: w, s => (a, s) :: tiles ℓ w (s + ℓ a)

theorem tiles_append (ℓ : Fin n → ℝ) (u v : List (Fin n)) (s : ℝ) :
    tiles ℓ (u ++ v) s = tiles ℓ u s ++ tiles ℓ v (s + len ℓ u) := by
  induction u generalizing s with
  | nil => simp [tiles]
  | cons a u ih => simp [tiles, ih, add_assoc]

theorem tiles_flatMap (ℓm ℓt : Fin n → ℝ) (φ : Fin n → List (Fin n)) (lam : ℝ)
    (hφ : ∀ z, len ℓt (φ z) = lam * ℓm z) (w : List (Fin n)) (s : ℝ) :
    tiles ℓt (w.flatMap φ) (lam * s) =
      (tiles ℓm w s).flatMap (fun t => tiles ℓt (φ t.1) (lam * t.2)) := by
  induction w generalizing s with
  | nil => simp [tiles]
  | cons a w ih =>
    rw [List.flatMap_cons, tiles_append, hφ, ← mul_add, ih]
    simp [tiles]

theorem mem_tiles_shift {ℓ : Fin n → ℝ} {w : List (Fin n)} {s t : ℝ} {a : Fin n} {p : ℝ} :
    (a, p) ∈ tiles ℓ w (s + t) ↔ (a, p - t) ∈ tiles ℓ w s := by
  induction w generalizing s with
  | nil => simp [tiles]
  | cons b w ih =>
    simp only [tiles, List.mem_cons, Prod.mk.injEq, sub_eq_iff_eq_add]
    rw [show s + t + ℓ b = (s + ℓ b) + t by ring, ih]

theorem mem_tiles_iff {ℓ : Fin n → ℝ} {w : List (Fin n)} {s : ℝ} {a : Fin n} {p : ℝ} :
    (a, p) ∈ tiles ℓ w s ↔ ∃ j, ∃ h : j < w.length, w[j] = a ∧ p = s + pos ℓ w j := by
  induction w generalizing s with
  | nil => simp [tiles]
  | cons b w ih =>
    simp only [tiles, List.mem_cons, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨j, hj, h1, h2⟩)
      · exact ⟨0, by simp, rfl, by simp [pos]⟩
      · refine ⟨j + 1, by simpa using hj, by simpa using h1, ?_⟩
        rw [h2]
        simp only [pos, List.take_succ_cons, List.map_cons, List.sum_cons]
        ring
    · rintro ⟨j, hj, h1, h2⟩
      cases j with
      | zero =>
        left
        simp only [List.getElem_cons_zero] at h1
        simp only [pos, List.take_zero, List.map_nil, List.sum_nil, add_zero] at h2
        exact ⟨h1.symm, h2⟩
      | succ j =>
        right
        refine ⟨j, by simpa using hj, by simpa using h1, ?_⟩
        rw [h2]
        simp only [pos, List.take_succ_cons, List.map_cons, List.sum_cons]
        ring

theorem mem_tiles_bounds {ℓ : Fin n → ℝ} (hℓ : ∀ a, 0 ≤ ℓ a) {w : List (Fin n)} {s : ℝ}
    {a : Fin n} {p : ℝ} (h : (a, p) ∈ tiles ℓ w s) : s ≤ p ∧ p + ℓ a ≤ s + len ℓ w := by
  induction w generalizing s with
  | nil => simp [tiles] at h
  | cons b w ih =>
    have hw := len_nonneg hℓ w
    simp only [tiles, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · rw [len_cons]; constructor <;> linarith
    · obtain ⟨h1, h2⟩ := ih h
      rw [len_cons]; constructor <;> linarith [hℓ b]

/-- `c` is an overlapping pair of `φ`-subtiles of `o`, the second tile placed at `lam * u`. -/
def Piece (φ : Fin n → List (Fin n)) (lam : ℝ) (ℓt : Fin n → ℝ) (o c : Overlap n) : Prop :=
  ∃ p q : ℝ, (c.1, p) ∈ tiles ℓt (φ o.1) 0 ∧ (c.2.1, q) ∈ tiles ℓt (φ o.2.1) (lam * o.2.2) ∧
    c.2.2 = q - p ∧ IsOverlap ℓt c

theorem isChild_iff (σ : Subst n) (β : ℝ) (ℓ : Fin n → ℝ) (o c : Overlap n) :
    σ.IsChild β ℓ o c ↔ Piece σ.img β ℓ o c := by
  obtain ⟨c1, c2, c3⟩ := c
  constructor
  · rintro ⟨j, k, hj, hk, hc, hov⟩
    simp only [Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    exact ⟨pos ℓ (σ.img o.1) j, β * o.2.2 + pos ℓ (σ.img o.2.1) k,
      mem_tiles_iff.mpr ⟨j, hj, rfl, by ring⟩, mem_tiles_iff.mpr ⟨k, hk, rfl, rfl⟩, by ring, hov⟩
  · rintro ⟨p, q, hp, hq, hc, hov⟩
    obtain ⟨j, hj, h1, h2⟩ := mem_tiles_iff.mp hp
    obtain ⟨k, hk, h3, h4⟩ := mem_tiles_iff.mp hq
    refine ⟨j, k, hj, hk, ?_, hov⟩
    simp only [Prod.mk.injEq]
    refine ⟨h1.symm, h3.symm, ?_⟩
    simp only at hc
    rw [hc, h2, h4]
    ring

/-- **Composition of pieces.** -/
theorem piece_comp (ψ φ : Fin n → List (Fin n)) (lψ lφ : ℝ) (ℓm ℓt : Fin n → ℝ)
    (hφ : ∀ z, len ℓt (φ z) = lφ * ℓm z) (hlφ : 0 < lφ) (hℓt : ∀ a, 0 ≤ ℓt a) (o c : Overlap n) :
    Piece (fun z => (ψ z).flatMap φ) (lφ * lψ) ℓt o c ↔
      ∃ q, Piece ψ lψ ℓm o q ∧ Piece φ lφ ℓt q c := by
  constructor
  · rintro ⟨p, q, hp, hq, hc, hov⟩
    have hp' : (c.1, p) ∈ tiles ℓt ((ψ o.1).flatMap φ) (lφ * 0) := by rw [mul_zero]; exact hp
    rw [tiles_flatMap ℓm ℓt φ lφ hφ] at hp'
    obtain ⟨⟨z1, P1⟩, hz1, hp1⟩ := List.mem_flatMap.mp hp'
    have hq' : (c.2.1, q) ∈ tiles ℓt ((ψ o.2.1).flatMap φ) (lφ * (lψ * o.2.2)) := by
      rw [← mul_assoc]; exact hq
    rw [tiles_flatMap ℓm ℓt φ lφ hφ] at hq'
    obtain ⟨⟨z2, P2⟩, hz2, hq2⟩ := List.mem_flatMap.mp hq'
    simp only at hp1 hq2
    obtain ⟨b1, b2⟩ := mem_tiles_bounds hℓt hp1
    obtain ⟨b3, b4⟩ := mem_tiles_bounds hℓt hq2
    rw [hφ] at b2 b4
    obtain ⟨o1, o2⟩ := hov
    rw [hc] at o1 o2
    have e1 : lφ * P2 < lφ * (P1 + ℓm z1) := by rw [mul_add]; linarith
    have e2 : lφ * P1 < lφ * (P2 + ℓm z2) := by rw [mul_add]; linarith
    have f1 := lt_of_mul_lt_mul_left e1 hlφ.le
    have f2 := lt_of_mul_lt_mul_left e2 hlφ.le
    refine ⟨(z1, z2, P2 - P1), ⟨P1, P2, hz1, hz2, rfl, by constructor <;> simp <;> linarith⟩,
      ⟨p - lφ * P1, q - lφ * P1, ?_, ?_, ?_, ?_⟩⟩
    · rw [show lφ * P1 = 0 + lφ * P1 by ring] at hp1
      exact mem_tiles_shift.mp hp1
    · rw [show lφ * P2 = lφ * (P2 - P1) + lφ * P1 by ring] at hq2
      exact mem_tiles_shift.mp hq2
    · rw [hc]; ring
    · exact ⟨by rw [hc]; exact o1, by rw [hc]; exact o2⟩
  · rintro ⟨⟨z1, z2, v⟩, ⟨P1, P2, hz1, hz2, hv, -⟩, ⟨p, q, hp, hq, hc, hov⟩⟩
    simp only at hz1 hz2 hv hp hq
    refine ⟨p + lφ * P1, q + lφ * P1, ?_, ?_, ?_, hov⟩
    · rw [show (0 : ℝ) = lφ * 0 by ring, tiles_flatMap ℓm ℓt φ lφ hφ]
      refine List.mem_flatMap.mpr ⟨(z1, P1), hz1, ?_⟩
      show (c.1, p + lφ * P1) ∈ tiles ℓt (φ z1) (lφ * P1)
      have h := (mem_tiles_shift (ℓ := ℓt) (w := φ z1) (s := 0) (t := lφ * P1) (a := c.1)
        (p := p + lφ * P1)).mpr (by rw [add_sub_cancel_right]; exact hp)
      rwa [zero_add] at h
    · rw [mul_assoc, tiles_flatMap ℓm ℓt φ lφ hφ]
      refine List.mem_flatMap.mpr ⟨(z2, P2), hz2, ?_⟩
      show (c.2.1, q + lφ * P1) ∈ tiles ℓt (φ z2) (lφ * P2)
      rw [show lφ * P2 = lφ * v + lφ * P1 by rw [hv]; ring, mem_tiles_shift, add_sub_cancel_right]
      exact hq
    · rw [hc]; ring

/-- `σ = τ ∘ ρ`. -/
def comp (τ ρ : Subst n) : Subst n := ⟨fun a => (ρ.img a).flatMap τ.img⟩

/-- The finite set of `τ`-pieces of a finite set of overlaps. -/
def pieces (φ : Fin n → List (Fin n)) (lam : ℝ) (ℓ : Fin n → ℝ) (T' : Finset (Overlap n)) :
    Finset (Overlap n) :=
  T'.biUnion fun o =>
    (((tiles ℓ (φ o.1) 0).flatMap fun t =>
        (tiles ℓ (φ o.2.1) (lam * o.2.2)).map fun t' => ((t.1, t'.1, t'.2 - t.2) : Overlap n)).toFinset).filter
      fun c => IsOverlap ℓ c

theorem mem_pieces {φ : Fin n → List (Fin n)} {lam : ℝ} {ℓ : Fin n → ℝ} {T' : Finset (Overlap n)} {c : Overlap n} :
    c ∈ pieces φ lam ℓ T' ↔ ∃ o ∈ T', Piece φ lam ℓ o c := by
  simp only [pieces, Finset.mem_biUnion, Finset.mem_filter, List.mem_toFinset, List.mem_flatMap,
    List.mem_map]
  constructor
  · rintro ⟨o, ho, ⟨⟨a, p⟩, hp, ⟨b, q⟩, hq, rfl⟩, hov⟩
    exact ⟨o, ho, p, q, hp, hq, rfl, hov⟩
  · rintro ⟨o, ho, p, q, hp, hq, hc, hov⟩
    obtain ⟨c1, c2, c3⟩ := c
    simp only at hp hq hc
    exact ⟨o, ho, ⟨⟨c1, p⟩, hp, ⟨c2, q⟩, hq, by rw [hc]⟩, hov⟩

/-- **Rotation transfers traps.** `σ = τ ∘ ρ` with lengths `ℓ` and Perron root `β`, `σ' = ρ ∘ τ` with
lengths `ℓ'(a) = |τ(a)|_ℓ`. The `τ`-pieces of a finite `σ'`-closed non-coincident set are a finite
`σ`-closed non-coincident set. -/
theorem rotation_trap (τ ρ : Subst n) (β : ℝ) (ℓ : Fin n → ℝ) (hβ : 0 < β) (hℓ : ∀ a, 0 < ℓ a)
    (hτ : ∀ a, τ.img a ≠ []) (hlen : ∀ z, len ℓ ((comp τ ρ).img z) = β * ℓ z)
    (T' : Finset (Overlap n)) (hT'nc : ∀ o ∈ T', ¬ coincident o)
    (hT'cl : ∀ o ∈ T', ∀ c, (comp ρ τ).IsChild β (fun a => len ℓ (τ.img a)) o c → c ∈ T') :
    (∀ c ∈ pieces τ.img 1 ℓ T', IsOverlap ℓ c ∧ ¬ coincident c) ∧
      (∀ c ∈ pieces τ.img 1 ℓ T', ∀ e, (comp τ ρ).IsChild β ℓ c e → e ∈ pieces τ.img 1 ℓ T') := by
  set ℓ' : Fin n → ℝ := fun a => len ℓ (τ.img a) with hℓ'
  have hℓ0 : ∀ a, 0 ≤ ℓ a := fun a => (hℓ a).le
  have hℓ'pos : ∀ a, 0 < ℓ' a := fun a => len_pos hℓ (hτ a)
  have hτlen : ∀ z, len ℓ (τ.img z) = 1 * ℓ' z := fun z => by simp [hℓ']
  have hρlen : ∀ z, len ℓ' (ρ.img z) = β * ℓ z := fun z => by
    rw [← hlen z]; simp only [comp]; rw [len_flatMap]
  -- σ-pieces split as ρ then τ; σ'-pieces as τ then ρ
  have hσ : ∀ o c, (comp τ ρ).IsChild β ℓ o c ↔
      ∃ q, Piece ρ.img β ℓ' o q ∧ Piece τ.img 1 ℓ q c := fun o c => by
    rw [isChild_iff, ← piece_comp ρ.img τ.img β 1 ℓ' ℓ hτlen one_pos hℓ0, one_mul]; rfl
  have hσ' : ∀ o c, (comp ρ τ).IsChild β ℓ' o c ↔
      ∃ q, Piece τ.img 1 ℓ o q ∧ Piece ρ.img β ℓ' q c := fun o c => by
    rw [isChild_iff, ← piece_comp τ.img ρ.img 1 β ℓ ℓ' hρlen hβ (fun a => (hℓ'pos a).le), mul_one]
    rfl
  refine ⟨fun c hc => ?_, fun c hc e he => ?_⟩
  · obtain ⟨o, ho, hpc⟩ := mem_pieces.mp hc
    obtain ⟨-, -, -, -, -, hovc⟩ := id hpc
    refine ⟨hovc, ?_⟩
    rintro ⟨h1, h2⟩
    -- a coincident τ-piece has a coincident ρ-piece, a σ'-child of `o`
    have hne : ρ.img c.1 ≠ [] := by
      intro h
      have := hlen c.1
      simp only [comp, h, List.flatMap_nil, len_nil] at this
      nlinarith [hℓ c.1]
    obtain ⟨w0, w, hw⟩ := List.exists_cons_of_ne_nil hne
    have hd : Piece ρ.img β ℓ' c (w0, w0, 0) := by
      refine ⟨0, 0, ?_, ?_, by simp, ⟨by simpa using hℓ'pos w0, by simpa using hℓ'pos w0⟩⟩
      · rw [hw]; simp [tiles]
      · rw [← h1, h2, mul_zero, hw]; simp [tiles]
    have hmem := hT'cl o ho _ ((hσ' o _).mpr ⟨c, hpc, hd⟩)
    exact hT'nc _ hmem ⟨rfl, rfl⟩
  · obtain ⟨o, ho, hpc⟩ := mem_pieces.mp hc
    obtain ⟨q, hq1, hq2⟩ := (hσ c e).mp he
    have hqT : q ∈ T' := hT'cl o ho q ((hσ' o q).mpr ⟨c, hpc, hq1⟩)
    exact mem_pieces.mpr ⟨q, hqT, hq2⟩

/-! ### Nonemptiness and seed provenance -/

theorem exists_tile_at {ℓ : Fin n → ℝ} (hℓ : ∀ a, 0 ≤ ℓ a) (w : List (Fin n)) (s t : ℝ)
    (h1 : s ≤ t) (h2 : t < s + len ℓ w) : ∃ a p, (a, p) ∈ tiles ℓ w s ∧ p ≤ t ∧ t < p + ℓ a := by
  induction w generalizing s with
  | nil => simp at h2; linarith
  | cons b w ih =>
    rw [len_cons] at h2
    by_cases hb : t < s + ℓ b
    · exact ⟨b, s, by simp [tiles], h1, hb⟩
    · obtain ⟨a, p, hp, h3, h4⟩ := ih (s + ℓ b) (by linarith) (by linarith)
      exact ⟨a, p, by simp [tiles, hp], h3, h4⟩

/-- An overlapping pair of tiles has an overlapping pair of `φ`-subtiles. -/
theorem piece_nonempty (φ : Fin n → List (Fin n)) (lam : ℝ) {ℓm ℓt : Fin n → ℝ}
    (hℓt : ∀ a, 0 ≤ ℓt a) (hφ : ∀ z, len ℓt (φ z) = lam * ℓm z) (hlam : 0 < lam)
    {o : Overlap n} (hpos : 0 < ℓm o.1) (hpos' : 0 < ℓm o.2.1) (ho : IsOverlap ℓm o) :
    ∃ c, Piece φ lam ℓt o c := by
  obtain ⟨h1, h2⟩ := ho
  set t := max 0 (lam * o.2.2)
  have hx : t < 0 + len ℓt (φ o.1) := by
    rw [hφ, zero_add]
    exact max_lt (mul_pos hlam hpos) (mul_lt_mul_of_pos_left h1 hlam)
  have hy : t < lam * o.2.2 + len ℓt (φ o.2.1) := by
    rw [hφ]
    have h3 : 0 < lam * (o.2.2 + ℓm o.2.1) := mul_pos hlam (by linarith)
    have h4 : 0 < lam * ℓm o.2.1 := mul_pos hlam hpos'
    rw [mul_add] at h3
    exact max_lt (by linarith) (by linarith)
  obtain ⟨a, p, hp, hp1, hp2⟩ := exists_tile_at hℓt _ 0 t (le_max_left _ _) hx
  obtain ⟨b, q, hq, hq1, hq2⟩ := exists_tile_at hℓt _ _ t (le_max_right _ _) hy
  exact ⟨(a, b, q - p), p, q, hp, hq, rfl, ⟨by simp; linarith, by simp; linarith⟩⟩

/-- Reachability transfer along a piece relation `P` between two child relations, assuming
"pieces of children are children of pieces" (`h₂`). -/
theorem reach_pieces_back {α β : Type*} {R₁ : β → β → Prop} {R₂ : α → α → Prop} {P : α → β → Prop}
    (h₂ : ∀ o q e, R₂ o q → P q e → ∃ c, P o c ∧ R₁ c e) {o v : α}
    (h : Relation.ReflTransGen R₂ o v) {e : β} (he : P v e) :
    ∃ c, P o c ∧ Relation.ReflTransGen R₁ c e := by
  induction h generalizing e with
  | refl => exact ⟨e, he, Relation.ReflTransGen.refl⟩
  | tail _ hqv ih =>
    obtain ⟨c, hc, hce⟩ := h₂ _ _ _ hqv he
    obtain ⟨c', hc', hc'c⟩ := ih hc
    exact ⟨c', hc', hc'c.tail hce⟩

/-- **Seed provenance, forward half.** If an aligned `σ'`-letter seed `s'` reaches a finite closed
non-coincident set `T'` of `σ'`, then some `τ`-PIECE of `s'` (a pair of letters from the word pair
`(τ a, τ b)`, not in general an aligned letter seed of `σ`) reaches the finite closed non-coincident
`σ`-set `pieces τ.img 1 ℓ T'`. -/
theorem census_transfer (τ ρ : Subst n) (β : ℝ) (ℓ : Fin n → ℝ) (hβ : 0 < β) (hℓ : ∀ a, 0 < ℓ a)
    (hτ : ∀ a, τ.img a ≠ []) (hlen : ∀ z, len ℓ ((comp τ ρ).img z) = β * ℓ z)
    (T' : Finset (Overlap n)) (hT'ov : ∀ o ∈ T', IsOverlap (fun a => len ℓ (τ.img a)) o)
    (hT'nc : ∀ o ∈ T', ¬ coincident o)
    (hT'cl : ∀ o ∈ T', ∀ c, (comp ρ τ).IsChild β (fun a => len ℓ (τ.img a)) o c → c ∈ T')
    {s' v : Overlap n} (hv : v ∈ T')
    (hreach : Relation.ReflTransGen ((comp ρ τ).IsChild β (fun a => len ℓ (τ.img a))) s' v) :
    (∃ c e, Piece τ.img 1 ℓ s' c ∧ e ∈ pieces τ.img 1 ℓ T' ∧
      Relation.ReflTransGen ((comp τ ρ).IsChild β ℓ) c e) ∧
    (∀ c ∈ pieces τ.img 1 ℓ T', IsOverlap ℓ c ∧ ¬ coincident c) ∧
      (∀ c ∈ pieces τ.img 1 ℓ T', ∀ e, (comp τ ρ).IsChild β ℓ c e → e ∈ pieces τ.img 1 ℓ T') := by
  refine ⟨?_, rotation_trap τ ρ β ℓ hβ hℓ hτ hlen T' hT'nc hT'cl⟩
  set ℓ' : Fin n → ℝ := fun a => len ℓ (τ.img a) with hℓ'
  have hℓ0 : ∀ a, 0 ≤ ℓ a := fun a => (hℓ a).le
  have hℓ'pos : ∀ a, 0 < ℓ' a := fun a => len_pos hℓ (hτ a)
  have hτlen : ∀ z, len ℓ (τ.img z) = 1 * ℓ' z := fun z => by simp [hℓ']
  have hρlen : ∀ z, len ℓ' (ρ.img z) = β * ℓ z := fun z => by
    rw [← hlen z]; simp only [comp]; rw [len_flatMap]
  have hσ : ∀ o c, (comp τ ρ).IsChild β ℓ o c ↔
      ∃ q, Piece ρ.img β ℓ' o q ∧ Piece τ.img 1 ℓ q c := fun o c => by
    rw [isChild_iff, ← piece_comp ρ.img τ.img β 1 ℓ' ℓ hτlen one_pos hℓ0, one_mul]; rfl
  have hσ' : ∀ o c, (comp ρ τ).IsChild β ℓ' o c ↔
      ∃ q, Piece τ.img 1 ℓ o q ∧ Piece ρ.img β ℓ' q c := fun o c => by
    rw [isChild_iff, ← piece_comp τ.img ρ.img 1 β ℓ ℓ' hρlen hβ (fun a => (hℓ'pos a).le), mul_one]
    rfl
  obtain ⟨e, he⟩ :=
    piece_nonempty τ.img 1 hℓ0 hτlen one_pos (hℓ'pos v.1) (hℓ'pos v.2.1) (hT'ov v hv)
  have h₂ : ∀ o q e, (comp ρ τ).IsChild β ℓ' o q → Piece τ.img 1 ℓ q e →
      ∃ c, Piece τ.img 1 ℓ o c ∧ (comp τ ρ).IsChild β ℓ c e := by
    intro o q e hoq hqe
    obtain ⟨c, hoc, hcq⟩ := (hσ' o q).mp hoq
    exact ⟨c, hoc, (hσ c e).mpr ⟨q, hcq, hqe⟩⟩
  obtain ⟨c, hc, hce⟩ := reach_pieces_back h₂ hreach he
  exact ⟨c, e, hc, mem_pieces.mpr ⟨v, hv, he⟩, hce⟩

/-- **Seed provenance, converse half.** If a `τ`-piece `c` of a `σ'`-overlap `s'` reaches a finite
closed non-coincident `σ`-set `T`, then `s'` itself reaches the finite closed non-coincident
`σ'`-set `pieces ρ.img β ℓ' T` (the `ρ`-pieces of `T`, second tile at `β u`). -/
theorem census_transfer_back (τ ρ : Subst n) (β : ℝ) (ℓ : Fin n → ℝ) (hβ : 0 < β)
    (hℓ : ∀ a, 0 < ℓ a) (hτ : ∀ a, τ.img a ≠ []) (hlen : ∀ z, len ℓ ((comp τ ρ).img z) = β * ℓ z)
    (T : Finset (Overlap n)) (hTov : ∀ o ∈ T, IsOverlap ℓ o) (hTnc : ∀ o ∈ T, ¬ coincident o)
    (hTcl : ∀ o ∈ T, ∀ c, (comp τ ρ).IsChild β ℓ o c → c ∈ T)
    {s' c e : Overlap n} (hc : Piece τ.img 1 ℓ s' c) (he : e ∈ T)
    (hreach : Relation.ReflTransGen ((comp τ ρ).IsChild β ℓ) c e) :
    (∃ z ∈ pieces ρ.img β (fun a => len ℓ (τ.img a)) T,
      Relation.ReflTransGen ((comp ρ τ).IsChild β (fun a => len ℓ (τ.img a))) s' z) ∧
    (∀ z ∈ pieces ρ.img β (fun a => len ℓ (τ.img a)) T,
      IsOverlap (fun a => len ℓ (τ.img a)) z ∧ ¬ coincident z) ∧
    (∀ z ∈ pieces ρ.img β (fun a => len ℓ (τ.img a)) T, ∀ z',
      (comp ρ τ).IsChild β (fun a => len ℓ (τ.img a)) z z' →
        z' ∈ pieces ρ.img β (fun a => len ℓ (τ.img a)) T) := by
  set ℓ' : Fin n → ℝ := fun a => len ℓ (τ.img a) with hℓ'
  have hℓ0 : ∀ a, 0 ≤ ℓ a := fun a => (hℓ a).le
  have hℓ'pos : ∀ a, 0 < ℓ' a := fun a => len_pos hℓ (hτ a)
  have hτlen : ∀ z, len ℓ (τ.img z) = 1 * ℓ' z := fun z => by simp [hℓ']
  have hρlen : ∀ z, len ℓ' (ρ.img z) = β * ℓ z := fun z => by
    rw [← hlen z]; simp only [comp]; rw [len_flatMap]
  have hσ : ∀ o c, (comp τ ρ).IsChild β ℓ o c ↔
      ∃ q, Piece ρ.img β ℓ' o q ∧ Piece τ.img 1 ℓ q c := fun o c => by
    rw [isChild_iff, ← piece_comp ρ.img τ.img β 1 ℓ' ℓ hτlen one_pos hℓ0, one_mul]; rfl
  have hσ' : ∀ o c, (comp ρ τ).IsChild β ℓ' o c ↔
      ∃ q, Piece τ.img 1 ℓ o q ∧ Piece ρ.img β ℓ' q c := fun o c => by
    rw [isChild_iff, ← piece_comp τ.img ρ.img 1 β ℓ ℓ' hρlen hβ (fun a => (hℓ'pos a).le), mul_one]
    rfl
  refine ⟨?_, fun z hz => ?_, fun z hz z' hzz' => ?_⟩
  · obtain ⟨ze, hze⟩ :=
      piece_nonempty ρ.img β (fun a => (hℓ'pos a).le) hρlen hβ (hℓ e.1) (hℓ e.2.1) (hTov e he)
    have h₂ : ∀ o q e, (comp τ ρ).IsChild β ℓ o q → Piece ρ.img β ℓ' q e →
        ∃ c, Piece ρ.img β ℓ' o c ∧ (comp ρ τ).IsChild β ℓ' c e := by
      intro o q e hoq hqe
      obtain ⟨y, hoy, hyq⟩ := (hσ o q).mp hoq
      exact ⟨y, hoy, (hσ' y e).mpr ⟨q, hyq, hqe⟩⟩
    obtain ⟨zc, hzc, hzce⟩ := reach_pieces_back h₂ hreach hze
    exact ⟨ze, mem_pieces.mpr ⟨e, he, hze⟩,
      Relation.ReflTransGen.head ((hσ' s' zc).mpr ⟨c, hc, hzc⟩) hzce⟩
  · obtain ⟨t, ht, hpz⟩ := mem_pieces.mp hz
    obtain ⟨-, -, -, -, -, hovz⟩ := id hpz
    refine ⟨hovz, ?_⟩
    rintro ⟨h1, h2⟩
    obtain ⟨w0, w, hw⟩ := List.exists_cons_of_ne_nil (hτ z.1)
    have hd : Piece τ.img 1 ℓ z (w0, w0, 0) := by
      refine ⟨0, 0, ?_, ?_, by simp, ⟨by simpa using hℓ w0, by simpa using hℓ w0⟩⟩
      · rw [hw]; simp [tiles]
      · rw [← h1, h2, mul_zero, hw]; simp [tiles]
    exact hTnc _ (hTcl t ht _ ((hσ t _).mpr ⟨z, hpz, hd⟩)) ⟨rfl, rfl⟩
  · obtain ⟨t, ht, hpz⟩ := mem_pieces.mp hz
    obtain ⟨y, hzy, hyz'⟩ := (hσ' z z').mp hzz'
    exact mem_pieces.mpr ⟨y, hTcl t ht y ((hσ t y).mpr ⟨z, hpz, hzy⟩), hyz'⟩

/-! ### Owner transfer: rotation preserves the characteristic polynomial -/

theorem sum_map_count (l : List (Fin n)) (g : Fin n → ℤ) :
    (l.map g).sum = ∑ c, (l.count c : ℤ) * g c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.count_cons, beq_iff_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    ring

/-- The incidence matrix of `τ ∘ ρ` is `M_τ M_ρ`. -/
theorem comp_mat (τ ρ : Subst n) : (comp τ ρ).mat = τ.mat * ρ.mat := by
  ext a b
  simp only [Subst.mat, comp, Matrix.mul_apply, List.count_flatMap]
  push_cast
  rw [List.map_map, show ((Nat.cast : ℕ → ℤ) ∘ (List.count a ∘ τ.img)) =
      (fun c => ((τ.img c).count a : ℤ)) from rfl, sum_map_count]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- **Owner transfer.** `τ ∘ ρ` and `ρ ∘ τ` have the same characteristic polynomial, hence the same
Perron root and the same irreducibility; their incidence matrices `M_τ M_ρ`, `M_ρ M_τ` are in general
different original owners, and the inventory must record the transfer. -/
theorem rotation_charpoly (τ ρ : Subst n) :
    (comp τ ρ).mat.charpoly = (comp ρ τ).mat.charpoly := by
  rw [comp_mat, comp_mat, Matrix.charpoly_mul_comm]

/-! ### Census witnesses at first letters -/

/-- **First-letter census transfer.** For an aligned `σ`-seed `(a, b, 0)`, the aligned pair of first
letters `(e, f, 0)` of `ρ(a)`, `ρ(b)` is a `ρ`-piece. If the census of `σ' = ρ ∘ τ` is witnessed at
`(e, f, 0)` (it reaches a finite closed non-coincident `σ'`-set), then `(a, b, 0)` reaches a finite
closed non-coincident `σ`-set: census witnesses pass from first letters of `ρ`-images to `σ`-seeds. -/
theorem census_first_letters (τ ρ : Subst n) (β : ℝ) (ℓ : Fin n → ℝ) (hβ : 0 < β)
    (hℓ : ∀ a, 0 < ℓ a) (hτ : ∀ a, τ.img a ≠ []) (hlen : ∀ z, len ℓ ((comp τ ρ).img z) = β * ℓ z)
    (T' : Finset (Overlap n)) (hT'ov : ∀ o ∈ T', IsOverlap (fun a => len ℓ (τ.img a)) o)
    (hT'nc : ∀ o ∈ T', ¬ coincident o)
    (hT'cl : ∀ o ∈ T', ∀ c, (comp ρ τ).IsChild β (fun a => len ℓ (τ.img a)) o c → c ∈ T')
    {a b e f : Fin n} {w₁ w₂ : List (Fin n)} (ha : ρ.img a = e :: w₁) (hb : ρ.img b = f :: w₂)
    {v : Overlap n} (hv : v ∈ T')
    (hreach : Relation.ReflTransGen ((comp ρ τ).IsChild β (fun a => len ℓ (τ.img a))) (e, f, 0) v) :
    ∃ t ∈ pieces τ.img 1 ℓ T', Relation.ReflTransGen ((comp τ ρ).IsChild β ℓ) (a, b, 0) t := by
  set ℓ' : Fin n → ℝ := fun a => len ℓ (τ.img a) with hℓ'
  have hℓ0 : ∀ a, 0 ≤ ℓ a := fun a => (hℓ a).le
  have hℓ'pos : ∀ a, 0 < ℓ' a := fun a => len_pos hℓ (hτ a)
  have hτlen : ∀ z, len ℓ (τ.img z) = 1 * ℓ' z := fun z => by simp [hℓ']
  have hσ : ∀ o c, (comp τ ρ).IsChild β ℓ o c ↔
      ∃ q, Piece ρ.img β ℓ' o q ∧ Piece τ.img 1 ℓ q c := fun o c => by
    rw [isChild_iff, ← piece_comp ρ.img τ.img β 1 ℓ' ℓ hτlen one_pos hℓ0, one_mul]; rfl
  obtain ⟨⟨c, t, hc, ht, hct⟩, -⟩ :=
    census_transfer τ ρ β ℓ hβ hℓ hτ hlen T' hT'ov hT'nc hT'cl hv hreach
  have hpiece : Piece ρ.img β ℓ' (a, b, 0) (e, f, 0) := by
    refine ⟨0, 0, ?_, ?_, by simp, ⟨by simpa using hℓ'pos e, by simpa using hℓ'pos f⟩⟩
    · show (e, (0 : ℝ)) ∈ tiles ℓ' (ρ.img a) 0
      rw [ha]; simp [tiles]
    · show (f, (0 : ℝ)) ∈ tiles ℓ' (ρ.img b) (β * 0)
      rw [hb, mul_zero]; simp [tiles]
  exact ⟨t, ht, Relation.ReflTransGen.head ((hσ (a, b, 0) c).mpr ⟨(e, f, 0), hpiece, hc⟩) hct⟩

end

end PisotSpec.Rotation
