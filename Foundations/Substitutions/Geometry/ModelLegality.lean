import Foundations.Substitutions.Geometry.ModelSubdivision

/-! # Legality of model tilings at every level

A *chain* from `a` to `b` is a list of consecutive tiles: the first starts at `a`, each next tile
starts where the previous ends, and the last ends at `b`.  If the tiles of a pairwise-disjoint tile
set contain a chain, any indexed run of tiles lying between its ends spells an infix of the chain's
labels.

The `k`-level descendants of a tile `r` (children of children, `k` times, under the presentation)
form a chain from `λ^k X` to `λ^k (X + w c)` of tiles of the `k`-fold inflated point, and their labels
are exactly `σ^k [c]`.  Hence every run of tiles inside an inflated level-`k` supertile is a word of
the substitution's language: **model tilings are legal** wherever every window lies inside some
supertile. -/
namespace Foundations.Substitutions.Geometry
open Foundations.FiniteAdelicCarrier.Executable

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B] [DecidableEq B] [Fintype E]
  [DecidableEq E] [AddCommGroup Q] (S : SelfReplicatingTiling T B E Q)

namespace SelfReplicatingTiling

/-- A list of consecutive tiles from `a` to `b`. -/
def IsChain (S : SelfReplicatingTiling T B E Q) : List (ℝ × B) → ℝ → ℝ → Prop
  | [], a, b => a = b
  | t :: L, a, b => t.1 = a ∧ S.IsChain L (t.1 + S.w t.2) b

theorem IsChain.append {L M : List (ℝ × B)} {a b c : ℝ} (hL : S.IsChain L a b)
    (hM : S.IsChain M b c) : S.IsChain (L ++ M) a c := by
  induction L generalizing a with
  | nil => simp only [IsChain] at hL; subst hL; simpa using hM
  | cons t L ih =>
    obtain ⟨ht, hL'⟩ := hL
    exact ⟨ht, ih hL'⟩

theorem IsChain.le {L : List (ℝ × B)} {a b : ℝ} (hL : S.IsChain L a b) : a ≤ b := by
  induction L generalizing a with
  | nil => simp only [IsChain] at hL; exact hL.le
  | cons t L ih =>
    obtain ⟨ht, hL'⟩ := hL
    have := ih hL'
    linarith [S.w_pos t.2]

/-- A run starting at the start of a chain spells a prefix of its labels. -/
theorem run_prefix_chain {Y : Set (ℝ × B)}
    (hdisj : ∀ t ∈ Y, ∀ t' ∈ Y, t ≠ t' → Disjoint (S.tileInterval t) (S.tileInterval t'))
    (I : S.IndexedRun Y) :
    ∀ (L : List (ℝ × B)) (a b : ℝ), S.IsChain L a b → (∀ t ∈ L, t ∈ Y) →
      ∀ (i : ℤ) (n : ℕ), I.endpoint i = a → I.endpoint (i + (n : ℤ)) ≤ b →
        ((List.range n).map fun m : ℕ => I.label (i + (m : ℤ))) <+: L.map Prod.snd := by
  intro L
  induction L with
  | nil =>
    intro a b hL _ i n hia hib
    simp only [IsChain] at hL
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    · have := I.lt_of_pos i n hn
      linarith
  | cons t L ih =>
    intro a b hL hY i n hia hib
    obtain ⟨ht, hL'⟩ := hL
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    · -- the run's first tile is `t`
      have heq : (I.endpoint i, I.label i) = t :=
        S.eq_of_common_point hdisj (I.mem i) (hY t (by simp)) (S.left_mem_tileInterval _)
          (by rw [hia, ← ht]; exact S.left_mem_tileInterval _)
      have hlab : I.label i = t.2 := congrArg Prod.snd heq
      have hnext : I.endpoint (i + 1) = t.1 + S.w t.2 := by
        rw [I.step, hlab, ← congrArg Prod.fst heq]
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have hrest := ih (t.1 + S.w t.2) b hL' (fun u hu => hY u (by simp [hu])) (i + 1) k hnext
        (by
          have : i + 1 + (k : ℤ) = i + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [this]; exact hib)
      have hsplit : ((List.range (k + 1)).map fun m : ℕ => I.label (i + (m : ℤ))) =
          I.label i :: ((List.range k).map fun m : ℕ => I.label (i + 1 + (m : ℤ))) := by
        rw [List.range_succ_eq_map]
        simp only [List.map_cons, List.map_map, Nat.cast_zero, add_zero, Function.comp_def,
          Nat.cast_succ]
        congr 1
        apply List.map_congr_left
        intro m _
        congr 1; ring
      rw [hsplit, hlab, List.map_cons]
      exact (List.prefix_cons_inj _).2 hrest

/-- **A run lying inside a chain spells an infix of its labels.** -/
theorem run_infix_chain {Y : Set (ℝ × B)}
    (hdisj : ∀ t ∈ Y, ∀ t' ∈ Y, t ≠ t' → Disjoint (S.tileInterval t) (S.tileInterval t'))
    (I : S.IndexedRun Y) :
    ∀ (L : List (ℝ × B)) (a b : ℝ), S.IsChain L a b → (∀ t ∈ L, t ∈ Y) →
      ∀ (i : ℤ) (n : ℕ), a ≤ I.endpoint i → I.endpoint (i + (n : ℤ)) ≤ b →
        ((List.range n).map fun m : ℕ => I.label (i + (m : ℤ))) <:+: L.map Prod.snd := by
  intro L
  induction L with
  | nil =>
    intro a b hL _ i n hia hib
    simp only [IsChain] at hL
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    · have := I.lt_of_pos i n hn
      linarith
  | cons t L ih =>
    intro a b hL hY i n hia hib
    obtain ⟨ht, hL'⟩ := hL
    by_cases hin : I.endpoint i < t.1 + S.w t.2
    · -- the run starts inside `t`, hence at `t`
      have heq : (I.endpoint i, I.label i) = t :=
        S.eq_of_common_point hdisj (I.mem i) (hY t (by simp)) (S.left_mem_tileInterval _)
          ⟨by rw [ht]; exact hia, hin⟩
      have hpre := S.run_prefix_chain hdisj I (t :: L) a b ⟨ht, hL'⟩ hY i n
        (by rw [← ht, ← congrArg Prod.fst heq]) hib
      exact hpre.isInfix
    · push Not at hin
      have hrest := ih (t.1 + S.w t.2) b hL' (fun u hu => hY u (by simp [hu])) i n hin hib
      rw [List.map_cons]
      exact hrest.trans (List.suffix_cons _ _).isInfix

/-- The inflation iterate. -/
def inflateIter (S : SelfReplicatingTiling T B E Q) : ℕ → T × ℝ → T × ℝ
  | 0, x => x
  | k + 1, x => S.inflate (S.inflateIter k x)

namespace Presentation
variable {S} (P : S.Presentation)

/-- The children of a tile, in order. -/
def children (r : ℝ × B) : List (ℝ × B) :=
  List.ofFn fun i : Fin (P.word r.2).length => P.child r i i.2

theorem children_labels (r : ℝ × B) : (P.children r).map Prod.snd = P.subst r.2 := by
  simp only [children, subst, child, List.map_ofFn]
  apply List.ext_getElem <;> simp

theorem children_mem {x : T × ℝ} {r : ℝ × B} (hr : r ∈ S.ambientTileSet x) :
    ∀ t ∈ P.children r, t ∈ S.ambientTileSet (S.inflate x) := by
  intro t ht
  simp only [children, List.mem_ofFn] at ht
  obtain ⟨i, rfl⟩ := ht
  exact P.child_mem_tileSet hr i i.2

theorem children_chain_from (r : ℝ × B) :
    ∀ j : ℕ, j ≤ (P.word r.2).length →
      S.IsChain ((P.children r).drop j) (S.lam * r.1 + P.prefixLen r.2 j)
        (S.lam * r.1 + S.lam * S.w r.2) := by
  intro j hj
  induction h : (P.word r.2).length - j generalizing j with
  | zero =>
    have hj' : j = (P.word r.2).length := by omega
    subst hj'
    have : (P.children r).drop (P.word r.2).length = [] := by
      simp [children]
    rw [this]
    simp only [IsChain]
    rw [P.prefixLen_length]
  | succ d ih =>
    have hlt : j < (P.word r.2).length := by omega
    have hdrop : (P.children r).drop j = P.child r j hlt :: (P.children r).drop (j + 1) := by
      simp only [children]
      rw [List.drop_eq_getElem_cons (by simpa using hlt)]
      simp
    rw [hdrop]
    refine ⟨by simp [child], ?_⟩
    have hnext : (P.child r j hlt).1 + S.w (P.child r j hlt).2 =
        S.lam * r.1 + P.prefixLen r.2 (j + 1) := by
      simp only [child]
      rw [P.prefixLen_succ r.2 j hlt]; ring
    rw [hnext]
    exact ih (j + 1) (by omega) (by omega)

theorem children_chain (r : ℝ × B) :
    S.IsChain (P.children r) (S.lam * r.1) (S.lam * (r.1 + S.w r.2)) := by
  have := P.children_chain_from r 0 (Nat.zero_le _)
  simp only [List.drop_zero, P.prefixLen_zero, add_zero] at this
  rwa [mul_add]

/-- Chains subdivide into chains. -/
theorem chain_flatMap_children {L : List (ℝ × B)} {a b : ℝ} (hL : S.IsChain L a b) :
    S.IsChain (L.flatMap P.children) (S.lam * a) (S.lam * b) := by
  induction L generalizing a with
  | nil => simp only [IsChain] at hL; subst hL; simp [IsChain]
  | cons t L ih =>
    obtain ⟨ht, hL'⟩ := hL
    rw [List.flatMap_cons]
    have h1 := P.children_chain t
    rw [ht] at h1
    have h2 := ih hL'
    rw [ht, mul_add] at h2
    exact IsChain.append S h1 (by rwa [mul_add])

/-- The `k`-fold substitution of a word. -/
def substIter (P : S.Presentation) : ℕ → List B → List B
  | 0, w => w
  | k + 1, w => (P.substIter k w).flatMap P.subst

/-- The `k`-level descendants of a tile. -/
def descendants (P : S.Presentation) : ℕ → ℝ × B → List (ℝ × B)
  | 0, r => [r]
  | k + 1, r => (P.descendants k r).flatMap P.children

theorem descendants_labels (k : ℕ) (r : ℝ × B) :
    (P.descendants k r).map Prod.snd = P.substIter k [r.2] := by
  induction k with
  | zero => simp [descendants, substIter]
  | succ k ih =>
    simp only [descendants, substIter, List.map_flatMap, ← ih, List.flatMap_map]
    congr 1
    funext t
    exact P.children_labels t

theorem descendants_mem {x : T × ℝ} {r : ℝ × B} (hr : r ∈ S.ambientTileSet x) (k : ℕ) :
    ∀ t ∈ P.descendants k r, t ∈ S.ambientTileSet (S.inflateIter k x) := by
  induction k with
  | zero => intro t ht; simp only [descendants, List.mem_singleton] at ht; subst ht; exact hr
  | succ k ih =>
    intro t ht
    simp only [descendants, List.mem_flatMap] at ht
    obtain ⟨u, hu, htu⟩ := ht
    exact P.children_mem (ih u hu) t htu

theorem descendants_chain (k : ℕ) (r : ℝ × B) :
    S.IsChain (P.descendants k r) (S.lam ^ k * r.1) (S.lam ^ k * (r.1 + S.w r.2)) := by
  induction k with
  | zero =>
    simp [descendants, IsChain]
  | succ k ih =>
    have := P.chain_flatMap_children ih
    simp only [descendants]
    rw [pow_succ, mul_comm (S.lam ^ k) S.lam, mul_assoc, mul_assoc]
    exact this

/-- **Legality at every level.**  If the tiles of the `k`-fold inflated point are pairwise
disjoint, every run of them lying inside the inflated interval of a tile `r` of `x` spells an infix
of `σ^k [r.2]`. -/
theorem run_infix_substIter {x : T × ℝ} (k : ℕ)
    (hdisj : ∀ t ∈ S.ambientTileSet (S.inflateIter k x), ∀ t' ∈ S.ambientTileSet (S.inflateIter k x),
      t ≠ t' → Disjoint (S.tileInterval t) (S.tileInterval t'))
    (I : S.IndexedRun (S.ambientTileSet (S.inflateIter k x))) {r : ℝ × B}
    (hr : r ∈ S.ambientTileSet x) (i : ℤ) (n : ℕ)
    (hlo : S.lam ^ k * r.1 ≤ I.endpoint i)
    (hhi : I.endpoint (i + (n : ℤ)) ≤ S.lam ^ k * (r.1 + S.w r.2)) :
    ((List.range n).map fun m : ℕ => I.label (i + (m : ℤ))) <:+: P.substIter k [r.2] := by
  rw [← P.descendants_labels]
  exact S.run_infix_chain hdisj I (P.descendants k r) _ _ (P.descendants_chain k r)
    (P.descendants_mem hr k) i n hlo hhi

end Presentation

end SelfReplicatingTiling

end Foundations.Substitutions.Geometry
