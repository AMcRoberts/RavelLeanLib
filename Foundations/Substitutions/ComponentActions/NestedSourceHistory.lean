import Foundations.Substitutions.ComponentActions.PointedHistory
import Foundations.FiniteAdelicCarrier.PrefixSuffixPath

/-! Outward ancestor histories for physical realization. These extend an
existing marked word on both sides; they do not substitute away the leaf
letter. Every level is an actual substitution iterate of its ancestor. -/
namespace Foundations.Substitutions.ComponentActions.NestedSourceHistory
open Foundations.WordSubstitution
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.ComponentActions.PointedHistory

variable {A : Type*}

def expandWord (σ : Substitution A) (n : ℕ) (w : List A) : List A :=
  (substituteWord σ)^[n] w

theorem expandWord_append (σ : Substitution A) (n : ℕ) (u v : List A) :
    expandWord σ n (u++v) = expandWord σ n u ++ expandWord σ n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [expandWord, Function.iterate_succ_apply'] at *
    rw [ih, substituteWord_append]

theorem expandWord_singleton (σ : Substitution A) (n : ℕ) (a : A) :
    expandWord σ n [a] = substituteIterate σ n a :=
  (substituteIterate_eq_iterate σ n a).symm

def extend (s : MarkedWord A) (left right : List A) : MarkedWord A :=
  ⟨left++s.pre,s.label,s.post++right⟩

theorem extend_full (s : MarkedWord A) (left right : List A) :
    (extend s left right).full = left ++ s.full ++ right := by
  simp [extend, MarkedWord.full, List.append_assoc]

structure History (σ : Substitution A) where
  ancestor : ℕ → A
  occurrence : ℕ → PrefixSuffixStep A
  actual : ∀ n, (occurrence n).Valid σ
  parent : ∀ n, (occurrence n).parent = ancestor (n+1)
  child : ∀ n, (occurrence n).letter = ancestor n

def History.level {σ : Substitution A} (H : History σ) : ℕ → MarkedWord A
  | 0 => ⟨[],H.ancestor 0,[]⟩
  | n+1 => extend (H.level n) (expandWord σ n (H.occurrence n).pre)
      (expandWord σ n (H.occurrence n).suffix)

theorem History.level_full {σ : Substitution A} (H : History σ) (n : ℕ) :
    (H.level n).full = substituteIterate σ n (H.ancestor n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [History.level, extend_full, ih]
    have actual := H.actual n
    change σ (H.occurrence n).parent =
      (H.occurrence n).pre ++ [(H.occurrence n).letter] ++ (H.occurrence n).suffix at actual
    rw [H.parent n,H.child n] at actual
    rw [substituteIterate_eq_iterate σ (n+1) (H.ancestor (n+1)),
      Function.iterate_succ_apply, substituteWord_singleton, actual]
    change _ = expandWord σ n (((H.occurrence n).pre ++ [H.ancestor n]) ++ (H.occurrence n).suffix)
    rw [expandWord_append, expandWord_append, expandWord_singleton]

/-- Observe a signed position relative to the retained leaf tile. -/
def centeredAt (s : MarkedWord A) : ℤ → Option A
  | .ofNat n => (s.label :: s.post)[n]?
  | .negSucc n => s.pre.reverse[n]?

theorem getElem_append_preserves_some (u v : List A) (i : ℕ) (a : A)
    (present : u[i]? = some a) : (u++v)[i]? = some a := by
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp present
  rw [List.getElem?_append_left bound]
  exact present

theorem centeredAt_extend (s : MarkedWord A) (left right : List A) (i : ℤ) (a : A)
    (present : centeredAt s i = some a) : centeredAt (extend s left right) i = some a := by
  cases i with
  | ofNat n =>
    change (s.label :: (s.post++right))[n]? = some a
    rw [← List.cons_append]
    exact getElem_append_preserves_some _ right n a present
  | negSucc n =>
    change (left++s.pre).reverse[n]? = some a
    rw [List.reverse_append]
    exact getElem_append_preserves_some _ left.reverse n a present

theorem History.observation_persists {σ : Substitution A} (H : History σ)
    (n m : ℕ) (ordered : n ≤ m) (i : ℤ) (a : A)
    (present : centeredAt (H.level n) i = some a) :
    centeredAt (H.level m) i = some a := by
  induction m, ordered using Nat.le_induction with
  | base => exact present
  | succ m _ ih => exact centeredAt_extend _ _ _ i a ih

/-- A seed supplies a finite level for every requested radius. This is a
cofinality condition on the history, not a fixed resource-budget condition. -/
structure CofinalHistory (σ : Substitution A) extends History σ where
  depthForRadius : ℕ → ℕ
  fills : ∀ r, r ≤ (toHistory.level (depthForRadius r)).pre.length ∧
    r ≤ (toHistory.level (depthForRadius r)).post.length

def CofinalHistory.selectedDepth {σ : Substitution A} (H : CofinalHistory σ) : ℤ → ℕ
  | .ofNat n => H.depthForRadius n
  | .negSucc n => H.depthForRadius (n+1)

/-- Decode each physical letter by finite access to an actual source word. -/
def CofinalHistory.label {σ : Substitution A} (H : CofinalHistory σ) : ℤ → A
  | .ofNat n =>
    ((H.toHistory.level (H.depthForRadius n)).label ::
      (H.toHistory.level (H.depthForRadius n)).post)[n]'(by have h := (H.fills n).2; simp; omega)
  | .negSucc n =>
    (H.toHistory.level (H.depthForRadius (n+1))).pre.reverse[n]'(by
      have h := (H.fills (n+1)).1
      simp only [List.length_reverse]
      omega)

theorem CofinalHistory.selectedLevel_decodes {σ : Substitution A} (H : CofinalHistory σ) (i : ℤ) :
    centeredAt (H.toHistory.level (H.selectedDepth i)) i = some (H.label i) := by
  cases i with
  | ofNat n =>
    dsimp only [CofinalHistory.selectedDepth, CofinalHistory.label, centeredAt]
    exact List.getElem?_eq_getElem (by have h := (H.fills n).2; simp; omega)
  | negSucc n =>
    dsimp only [CofinalHistory.selectedDepth, CofinalHistory.label, centeredAt]
    exact List.getElem?_eq_getElem (by
      have h := (H.fills (n+1)).1
      simp only [List.length_reverse]
      omega)

/-- All finite source observations agree with the decoded bi-infinite word,
including observations made at levels other than the decoding level. -/
theorem CofinalHistory.agrees_with_every_level {σ : Substitution A} (H : CofinalHistory σ)
    (n : ℕ) (i : ℤ) (a : A) (present : centeredAt (H.toHistory.level n) i = some a) :
    H.label i = a := by
  let m := max n (H.selectedDepth i)
  have old := H.toHistory.observation_persists n m (Nat.le_max_left _ _) i a present
  have decoded := H.toHistory.observation_persists (H.selectedDepth i) m
    (Nat.le_max_right _ _) i (H.label i) (H.selectedLevel_decodes i)
  exact Option.some.inj (decoded.symm.trans old)

theorem expandWord_nonempty (σ : Substitution A) (nonerasing : ∀ a, σ a ≠ [])
    (w : List A) (present : w ≠ []) (n : ℕ) : expandWord σ n w ≠ [] := by
  have substitute_nonempty : ∀ u : List A, u ≠ [] → substituteWord σ u ≠ [] := by
    intro u nonempty zero
    cases u with
    | nil => exact nonempty rfl
    | cons a u =>
      simp only [substituteWord, List.flatMap_cons, List.append_eq_nil_iff] at zero
      exact nonerasing a zero.1
  induction n with
  | zero => exact present
  | succ n ih =>
    change (substituteWord σ)^[n+1] w ≠ []
    rw [Function.iterate_succ_apply']
    exact substitute_nonempty _ ih

/-- An interior ancestor chain supplies a concrete cofinality function.
Other cofinal seeds need not use an interior occurrence at every level. -/
def History.cofinalOfInterior {σ : Substitution A} (H : History σ)
    (nonerasing : ∀ a, σ a ≠ [])
    (left : ∀ n, (H.occurrence n).pre ≠ [])
    (right : ∀ n, (H.occurrence n).suffix ≠ []) : CofinalHistory σ where
  toHistory := H
  depthForRadius r := r
  fills r := by
    induction r with
    | zero => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    | succ r ih =>
      have hl := List.length_pos_of_ne_nil (expandWord_nonempty σ nonerasing _ (left r) r)
      have hr := List.length_pos_of_ne_nil (expandWord_nonempty σ nonerasing _ (right r) r)
      simp only [History.level,extend,List.length_append]
      omega

#print axioms History.level_full
#print axioms CofinalHistory.agrees_with_every_level
end Foundations.Substitutions.ComponentActions.NestedSourceHistory
