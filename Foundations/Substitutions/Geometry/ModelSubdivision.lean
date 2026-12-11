import Foundations.Substitutions.Geometry.CompactModel

/-! # Subdivision of model tilings and the substitution read from the tile equation

A `SelfReplicatingTiling` knows, for each edge `e`, the supertile type `parent e`, the child type
`letter e` and the prefix digit `dq e`, but not the *order* of the children inside a supertile.
A `Presentation` supplies that order: for each type `c` an ordered list of the edges with parent
`c`, whose digits are the prefix lengths (`v (dq e_i) = Σ_{j<i} w (letter e_j)`).  This is
proof-carrying data; a concrete substitution supplies it from its own prefix--suffix steps.

Under the ambient inflation `(z, s) ↦ (Φ z, λ s)` every tile `(X, c)` of a point produces its
children `(λ X + v(dq e), letter e)`, `e` running over the presented word of `c`; the children are
consecutive and fill the inflated parent interval `[λ X, λ X + λ w c)`.  The substitution
`subst c = (word c).map letter` is the one whose language the model tilings speak. -/
namespace Foundations.Substitutions.Geometry
open Foundations.FiniteAdelicCarrier.Executable

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B] [DecidableEq B] [Fintype E]
  [DecidableEq E] [AddCommGroup Q] (S : SelfReplicatingTiling T B E Q)

namespace SelfReplicatingTiling

/-- An ordered presentation of the supertiles, with digits equal to prefix lengths. -/
structure Presentation where
  word : B → List E
  mem_word : ∀ c e, e ∈ word c ↔ S.parent e = c
  nodup : ∀ c, (word c).Nodup
  digit : ∀ c (i : ℕ) (h : i < (word c).length),
    S.v (S.dq ((word c)[i])) = (((word c).take i).map fun e => S.w (S.letter e)).sum

/-- The ambient inflation `(z, s) ↦ (Φ z, λ s)`. -/
def inflate (x : T × ℝ) : T × ℝ := (S.Φ x.1, S.lam * x.2)

/-- **Children are tiles.**  Every edge `e` with parent `c` turns a tile `(X, c)` of `x` into the tile
`(λ X + v(dq e), letter e)` of the inflated point. -/
theorem child_mem {x : T × ℝ} {r : ℝ × B} (hr : r ∈ S.ambientTileSet x) {e : E}
    (he : S.parent e = r.2) :
    (S.lam * r.1 + S.v (S.dq e), S.letter e) ∈ S.ambientTileSet (S.inflate x) := by
  obtain ⟨q, hq, hrq⟩ := hr
  refine ⟨S.A q - S.dq e, ?_, ?_⟩
  · apply S.branch_sub e
    refine ⟨x.1 - S.γ q, by rw [he]; exact hq, ?_⟩
    simp only [inflate, map_sub, S.A_γ]
    abel
  · simp only [inflate, map_sub, S.A_v]
    rw [hrq]; ring

/-- Two tiles of a pairwise-disjoint tile set whose intervals share a point are equal. -/
theorem eq_of_common_point {Y : Set (ℝ × B)}
    (hdisj : ∀ t ∈ Y, ∀ t' ∈ Y, t ≠ t' → Disjoint (S.tileInterval t) (S.tileInterval t'))
    {t t' : ℝ × B} (ht : t ∈ Y) (ht' : t' ∈ Y) {a : ℝ} (ha : a ∈ S.tileInterval t)
    (ha' : a ∈ S.tileInterval t') : t = t' := by
  by_contra hne
  exact Set.disjoint_left.mp (hdisj t ht t' ht' hne) ha ha'

theorem left_mem_tileInterval (t : ℝ × B) : t.1 ∈ S.tileInterval t :=
  ⟨le_rfl, by linarith [S.w_pos t.2]⟩

/-- An indexed run of consecutive tiles. -/
structure IndexedRun (Y : Set (ℝ × B)) where
  endpoint : ℤ → ℝ
  label : ℤ → B
  step : ∀ i, endpoint (i + 1) = endpoint i + S.w (label i)
  mem : ∀ i, (endpoint i, label i) ∈ Y

theorem IndexedRun.lt_succ {S : SelfReplicatingTiling T B E Q} {Y : Set (ℝ × B)}
    (I : S.IndexedRun Y) (i : ℤ) : ∀ m : ℕ, I.endpoint i < I.endpoint (i + ((m + 1 : ℕ) : ℤ)) := by
  intro m
  induction m with
  | zero =>
    have h := I.step i
    have hw := S.w_pos (I.label i)
    have hidx : i + ((0 + 1 : ℕ) : ℤ) = i + 1 := by push_cast; ring
    rw [hidx]
    linarith
  | succ m ih =>
    have h := I.step (i + ((m + 1 : ℕ) : ℤ))
    have hw := S.w_pos (I.label (i + ((m + 1 : ℕ) : ℤ)))
    have hidx : i + ((m + 1 + 1 : ℕ) : ℤ) = i + ((m + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
    rw [hidx]
    linarith

theorem IndexedRun.lt_of_pos {S : SelfReplicatingTiling T B E Q} {Y : Set (ℝ × B)}
    (I : S.IndexedRun Y) (i : ℤ) (m : ℕ) (hm : 0 < m) :
    I.endpoint i < I.endpoint (i + (m : ℤ)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact I.lt_succ i k

namespace Presentation
variable {S} (P : S.Presentation)

/-- The substitution read from the presentation. -/
def subst (c : B) : List B := (P.word c).map S.letter

/-- The prefix length of the `i`-th child. -/
def prefixLen (c : B) (i : ℕ) : ℝ := (((P.word c).take i).map fun e => S.w (S.letter e)).sum

theorem prefixLen_zero (c : B) : P.prefixLen c 0 = 0 := by simp [prefixLen]

theorem prefixLen_succ (c : B) (i : ℕ) (h : i < (P.word c).length) :
    P.prefixLen c (i + 1) = P.prefixLen c i + S.w (S.letter ((P.word c)[i])) := by
  simp only [prefixLen, List.take_succ, List.map_append, List.sum_append]
  rw [List.getElem?_eq_getElem h]
  simp

/-- The children of a type-`c` supertile have total length `λ w c`. -/
theorem prefixLen_length (c : B) : P.prefixLen c (P.word c).length = S.lam * S.w c := by
  rw [← S.pf c]
  simp only [prefixLen, List.take_length]
  rw [← List.sum_toFinset _ (P.nodup c)]
  congr 1
  ext e
  simp [P.mem_word]

theorem prefixLen_mono (c : B) {i j : ℕ} (hij : i ≤ j) : P.prefixLen c i ≤ P.prefixLen c j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    by_cases h : j < (P.word c).length
    · rw [P.prefixLen_succ c j h]; linarith [S.w_pos (S.letter ((P.word c)[j]))]
    · have : P.prefixLen c (j + 1) = P.prefixLen c j := by
        simp only [prefixLen]
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      rw [this]; exact ih

theorem prefixLen_le_total (c : B) (i : ℕ) : P.prefixLen c i ≤ S.lam * S.w c := by
  rw [← P.prefixLen_length c]
  by_cases h : i ≤ (P.word c).length
  · exact P.prefixLen_mono c h
  · have : P.prefixLen c i = P.prefixLen c (P.word c).length := by
      simp only [prefixLen, List.take_length]
      rw [List.take_of_length_le (by omega)]
    rw [this]

/-- The `i`-th child of the tile `r`, with its position. -/
def child (r : ℝ × B) (i : ℕ) (h : i < (P.word r.2).length) : ℝ × B :=
  (S.lam * r.1 + P.prefixLen r.2 i, S.letter ((P.word r.2)[i]))

theorem child_mem_tileSet {x : T × ℝ} {r : ℝ × B} (hr : r ∈ S.ambientTileSet x) (i : ℕ)
    (h : i < (P.word r.2).length) : P.child r i h ∈ S.ambientTileSet (S.inflate x) := by
  have he : S.parent ((P.word r.2)[i]) = r.2 :=
    (P.mem_word r.2 _).1 (List.getElem_mem h)
  have := S.child_mem hr he
  rw [P.digit r.2 i h] at this
  exact this

/-- Consecutive children abut. -/
theorem child_succ (r : ℝ × B) (i : ℕ) (h : i + 1 < (P.word r.2).length) :
    (P.child r (i + 1) h).1 = (P.child r i (by omega)).1 + S.w (P.child r i (by omega)).2 := by
  simp only [child]
  rw [P.prefixLen_succ r.2 i (by omega)]
  ring

/-- Every point of the inflated parent interval lies in some child interval. -/
theorem exists_child_containing (r : ℝ × B) {t : ℝ} (h0 : S.lam * r.1 ≤ t)
    (h1 : t < S.lam * r.1 + S.lam * S.w r.2) :
    ∃ i, ∃ h : i < (P.word r.2).length, t ∈ S.tileInterval (P.child r i h) := by
  classical
  -- the last child whose start is ≤ t
  have hex : ∃ i, i < (P.word r.2).length ∧ S.lam * r.1 + P.prefixLen r.2 i ≤ t := by
    refine ⟨0, ?_, by rw [P.prefixLen_zero]; linarith⟩
    rcases Nat.eq_zero_or_pos (P.word r.2).length with hl | hl
    · exfalso
      have := P.prefixLen_length r.2
      rw [hl, P.prefixLen_zero] at this
      have hw := S.w_pos r.2
      have hlam : 0 < S.lam := by linarith [S.lam_gt]
      nlinarith
    · exact hl
  let good : Finset ℕ := (Finset.range (P.word r.2).length).filter
    (fun i => S.lam * r.1 + P.prefixLen r.2 i ≤ t)
  have hne : good.Nonempty := by
    obtain ⟨i, hi, hit⟩ := hex
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hit⟩⟩
  set i := good.max' hne with hidef
  have himem := Finset.max'_mem good hne
  rw [← hidef] at himem
  obtain ⟨hilt, hit⟩ := Finset.mem_filter.1 himem
  have hilt' : i < (P.word r.2).length := Finset.mem_range.1 hilt
  refine ⟨i, hilt', ⟨hit, ?_⟩⟩
  -- the next start exceeds `t`
  by_cases hnext : i + 1 < (P.word r.2).length
  · have hnot : ¬ (S.lam * r.1 + P.prefixLen r.2 (i + 1) ≤ t) := by
      intro hle
      have : i + 1 ∈ good := Finset.mem_filter.2 ⟨Finset.mem_range.2 hnext, hle⟩
      have := Finset.le_max' good (i + 1) this
      omega
    simp only [child]
    rw [P.prefixLen_succ r.2 i hilt'] at hnot
    linarith
  · have hlast : i + 1 = (P.word r.2).length := by omega
    have := P.prefixLen_length r.2
    rw [← hlast, P.prefixLen_succ r.2 i hilt'] at this
    simp only [child, tileInterval, Set.mem_Ico]
    linarith

/-- **One-level legality.**  If the fine tiles form a pairwise-disjoint set, a run of `n`
consecutive fine tiles lying inside the inflated interval of a coarse tile `r` spells an infix of
the substitution word of `r`'s type. -/
theorem run_infix_subst {x : T × ℝ}
    (hdisj : ∀ t ∈ S.ambientTileSet (S.inflate x), ∀ t' ∈ S.ambientTileSet (S.inflate x), t ≠ t' →
      Disjoint (S.tileInterval t) (S.tileInterval t'))
    (I : S.IndexedRun (S.ambientTileSet (S.inflate x))) {r : ℝ × B} (hr : r ∈ S.ambientTileSet x)
    (i : ℤ) (n : ℕ) (hlo : S.lam * r.1 ≤ I.endpoint i)
    (hhi : I.endpoint (i + n) ≤ S.lam * r.1 + S.lam * S.w r.2) :
    ((List.range n).map fun m : ℕ => I.label (i + (m : ℤ))) <:+: P.subst r.2 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  have hilt : I.endpoint i < S.lam * r.1 + S.lam * S.w r.2 :=
    lt_of_lt_of_le (I.lt_of_pos i n hn) hhi
  obtain ⟨j0, hj0, hmem⟩ := P.exists_child_containing r hlo hilt
  -- the run follows the children from `j0`
  have key : ∀ m : ℕ, m < n → ∃ h : j0 + m < (P.word r.2).length,
      I.endpoint (i + m) = (P.child r (j0 + m) h).1 ∧
      I.label (i + m) = (P.child r (j0 + m) h).2 := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨by simpa using hj0, ?_⟩
      have heq := S.eq_of_common_point hdisj (I.mem i) (P.child_mem_tileSet hr j0 hj0)
        (S.left_mem_tileInterval _) hmem
      simp only [Nat.cast_zero, add_zero]
      exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
    | succ m ih =>
      intro hm
      obtain ⟨hlt, hend, hlab⟩ := ih (by omega)
      have hnext : I.endpoint (i + (m + 1 : ℕ)) =
          S.lam * r.1 + P.prefixLen r.2 (j0 + m + 1) := by
        have hs := I.step (i + m)
        push_cast
        rw [← add_assoc, hs, hend, hlab]
        simp only [child]
        rw [P.prefixLen_succ r.2 (j0 + m) hlt]
        ring
      have hlt' : j0 + (m + 1) < (P.word r.2).length := by
        by_contra hge
        have htot : P.prefixLen r.2 (j0 + m + 1) = S.lam * S.w r.2 := by
          rw [← P.prefixLen_length r.2]
          simp only [prefixLen]
          rw [List.take_of_length_le (by omega), List.take_length]
        have hlt2 : I.endpoint (i + (m + 1 : ℕ)) < I.endpoint (i + n) := by
          have := I.lt_of_pos (i + (m + 1 : ℕ)) (n - (m + 1)) (by omega)
          have hidx : i + ((m + 1 : ℕ) : ℤ) + ((n - (m + 1) : ℕ) : ℤ) = i + (n : ℤ) := by
            push_cast [show m + 1 ≤ n by omega]; ring
          rw [hidx] at this; exact this
        rw [hnext, htot] at hlt2
        linarith
      refine ⟨hlt', ?_⟩
      have hchild : (P.child r (j0 + (m + 1)) hlt').1 = I.endpoint (i + (m + 1 : ℕ)) := by
        rw [hnext]; simp only [child]; congr 2
      have heq := S.eq_of_common_point hdisj (I.mem (i + (m + 1 : ℕ)))
        (P.child_mem_tileSet hr (j0 + (m + 1)) hlt')
        (S.left_mem_tileInterval _) (by rw [← hchild]; exact S.left_mem_tileInterval _)
      exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  -- the run is a slice of the substitution word
  have hlen : n ≤ (P.word r.2).length - j0 := by
    obtain ⟨h, -⟩ := key (n - 1) (by omega)
    omega
  have hslice : ((List.range n).map fun m : ℕ => I.label (i + (m : ℤ))) =
      (((P.word r.2).map S.letter).drop j0).take n := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, List.length_take, List.length_drop]
      omega
    · intro m h1 h2
      simp only [List.length_map, List.length_range] at h1
      obtain ⟨h, -, hlab⟩ := key m h1
      simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
      rw [hlab]; rfl
  rw [hslice]
  exact (List.take_prefix n _).isInfix.trans (List.drop_suffix j0 _).isInfix

end Presentation

end SelfReplicatingTiling

end Foundations.Substitutions.Geometry
