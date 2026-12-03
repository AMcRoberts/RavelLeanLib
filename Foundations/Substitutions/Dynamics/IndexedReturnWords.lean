import Foundations.Substitutions.Dynamics.TrapSwapRank
import Foundations.Substitutions.Dynamics.TrapCharge

/-! Literal prefix words of indexed overlap walks. The words come from the
actual two supertiles and retain the order of the occurrences. -/

namespace PisotSpec.Subst

variable {n : ℕ} (σ : Subst n)

def sheetLabel (plus : Bool) (s : Overlap n) : Fin n :=
  if plus then s.1 else s.2.1

def sheetPrefix (plus : Bool) (e : Overlap n × (ℕ × ℕ)) : List (Fin n) :=
  if plus then (σ.img e.1.1).take e.2.1 else (σ.img e.1.2.1).take e.2.2

def indexedPrefixWord (σ : Subst n) (plus : Bool) : List (Overlap n × (ℕ × ℕ)) → List (Fin n)
  | [] => []
  | e :: rest => (σ.sheetPrefix plus e).flatMap (σ.iter rest.length) ++
      indexedPrefixWord σ plus rest

private theorem iter_split_at_occurrence (w : List (Fin n)) (j : ℕ)
    (hj : j < w.length) (r : ℕ) (pre tail : List (Fin n)) (a : Fin n)
    (h : σ.iter r w[j] = pre ++ a :: tail) :
    ∃ suffix, w.flatMap (σ.iter r) =
      ((w.take j).flatMap (σ.iter r) ++ pre) ++ a :: suffix := by
  refine ⟨tail ++ (w.drop (j + 1)).flatMap (σ.iter r), ?_⟩
  have split : w = w.take j ++ w[j] :: w.drop (j + 1) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  conv_lhs => rw [split]
  simp only [List.flatMap_append, List.flatMap_cons, h, List.append_assoc, List.cons_append]

/-- Every retained prefix really ends at the claimed occurrence in the
literal substituted word. -/
theorem IndexedOverlapWalk.iter_eq_indexedPrefixWord_append {β : ℝ} {ℓ : Fin n → ℝ}
    {s t : Overlap n} {es : List (Overlap n × (ℕ × ℕ))}
    (walk : σ.IndexedOverlapWalk β ℓ s es t) (plus : Bool) :
    ∃ tail, σ.iter es.length (sheetLabel plus s) =
      σ.indexedPrefixWord plus es ++ sheetLabel plus t :: tail := by
  induction walk with
  | nil => exact ⟨[], rfl⟩
  | @cons s t j k rest hj hk _ walk ih =>
    obtain ⟨tail, ih⟩ := ih
    have iterStep (a : Fin n) :
        σ.iter (rest.length + 1) a = (σ.img a).flatMap (σ.iter rest.length) := by
      rw [Nat.add_comm, σ.iter_add]
      simp [iter]
    cases plus
    · change σ.iter rest.length (σ.childAt β ℓ s j k).2.1 =
        σ.indexedPrefixWord false rest ++ t.2.1 :: tail at ih
      rw [childAt, List.getD_eq_getElem _ _ hk] at ih
      change ∃ suffix, σ.iter (rest.length + 1) s.2.1 =
        (((σ.img s.2.1).take k).flatMap (σ.iter rest.length) ++
          σ.indexedPrefixWord false rest) ++ t.2.1 :: suffix
      rw [iterStep]
      exact σ.iter_split_at_occurrence _ _ hk _ _ _ _ ih
    · change σ.iter rest.length (σ.childAt β ℓ s j k).1 =
        σ.indexedPrefixWord true rest ++ t.1 :: tail at ih
      rw [childAt, List.getD_eq_getElem _ _ hj] at ih
      change ∃ suffix, σ.iter (rest.length + 1) s.1 =
        (((σ.img s.1).take j).flatMap (σ.iter rest.length) ++
          σ.indexedPrefixWord true rest) ++ t.1 :: suffix
      rw [iterStep]
      exact σ.iter_split_at_occurrence _ _ hj _ _ _ _ ih

/-- Concatenating two walks inflates the first literal prefix and then
appends the second. -/
theorem indexedPrefixWord_append (plus : Bool)
    (u v : List (Overlap n × (ℕ × ℕ))) :
    σ.indexedPrefixWord plus (u ++ v) =
      (σ.indexedPrefixWord plus u).flatMap (σ.iter v.length) ++ σ.indexedPrefixWord plus v := by
  induction u with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.cons_append, indexedPrefixWord, List.length_append,
      List.flatMap_append, List.flatMap_assoc, List.append_assoc]
    have hi : σ.iter (rest.length + v.length) =
        fun a => (σ.iter rest.length a).flatMap (σ.iter v.length) :=
      funext (σ.iter_add rest.length v.length)
    rw [ih, hi]

theorem len_indexedPrefixWord {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ)
    (plus : Bool) (es : List (Overlap n × (ℕ × ℕ))) :
    len ℓ (σ.indexedPrefixWord plus es) =
      prefixTranslation β (fun e => len ℓ (σ.sheetPrefix plus e)) es := by
  induction es with
  | nil => simp [indexedPrefixWord, prefixTranslation, len]
  | cons e rest ih =>
    simp only [indexedPrefixWord, prefixTranslation]
    rw [show ∀ a b : List (Fin n), len ℓ (a ++ b) = len ℓ a + len ℓ b from by
      intro a b
      simp [len]]
    rw [len_flatMap _ _ _ (σ.len_iter hℓ rest.length), ih]

/-- The free group element read from a positive word. -/
def orderedWordElement (w : List (Fin n)) : FreeGroup (Fin n) :=
  (w.map FreeGroup.of).prod

@[simp] theorem orderedWordElement_append (u v : List (Fin n)) :
    orderedWordElement (u ++ v) = orderedWordElement u * orderedWordElement v := by
  simp [orderedWordElement]

/-- Read the two sheet endpoints in a common marked frame. -/
def orderedRelative (u v : List (Fin n)) (base : FreeGroup (Fin n)) : FreeGroup (Fin n) :=
  (orderedWordElement u)⁻¹ * base * orderedWordElement v

/-- Physical length on the free group is the original tile length
homomorphism. -/
def orderedLength (ℓ : Fin n → ℝ) : FreeGroup (Fin n) →* Multiplicative ℝ :=
  FreeGroup.lift (fun a => Multiplicative.ofAdd (ℓ a))

@[simp] theorem orderedLength_word (ℓ : Fin n → ℝ) (u : List (Fin n)) :
    (orderedLength ℓ (orderedWordElement u)).toAdd = len ℓ u := by
  induction u with
  | nil => simp [orderedWordElement, len]
  | cons a u ih =>
    change (orderedLength ℓ (FreeGroup.of a * orderedWordElement u)).toAdd = ℓ a + len ℓ u
    rw [map_mul, toAdd_mul, ih]
    simp [orderedLength]

theorem orderedLength_relative (ℓ : Fin n → ℝ) (u v : List (Fin n))
    (base : FreeGroup (Fin n)) :
    (orderedLength ℓ (orderedRelative u v base)).toAdd =
      (orderedLength ℓ base).toAdd + len ℓ v - len ℓ u := by
  simp only [orderedRelative, map_mul, map_inv, toAdd_mul,
    toAdd_inv, orderedLength_word]
  ring

/-- The signed global return witness supplies the base translation of
the minus sheet. Reading both actual positions gives its ordered lift. -/
theorem exists_realOverlap_orderedLift {β : ℝ} {ℓ : Fin n → ℝ} {o : Overlap n}
    (realized : σ.RealOverlap β ℓ o) :
    ∃ base : FreeGroup (Fin n), (orderedLength ℓ base).toAdd = o.2.2 := by
  obtain ⟨depth, root, i, j, r₁, r₂, _, _, _, _, _, _, _, offset, _⟩ := realized
  let w := σ.iter depth root
  let shift := orderedWordElement (w.take r₂) * (orderedWordElement (w.take r₁))⁻¹
  refine ⟨orderedRelative (w.take i) (w.take j) shift, ?_⟩
  rw [orderedLength_relative]
  simp only [shift, map_mul, map_inv, toAdd_mul, toAdd_inv,
    orderedLength_word]
  change len ℓ (w.take r₂) + -len ℓ (w.take r₁) + len ℓ (w.take j) - len ℓ (w.take i) = o.2.2
  rw [offset]
  unfold pos len
  ring

/-- Substitution on the ordered carrier substitutes each positive
letter by its literal supertile. -/
def orderedInflate (r : ℕ) : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.lift fun a => orderedWordElement (σ.iter r a)

theorem orderedLength_inflate {β : ℝ} {ℓ : Fin n → ℝ}
    (hℓ : σ.LengthVec β ℓ) (r : ℕ) (g : FreeGroup (Fin n)) :
    (orderedLength ℓ (σ.orderedInflate r g)).toAdd =
      β ^ r * (orderedLength ℓ g).toAdd := by
  let scale : Multiplicative ℝ →* Multiplicative ℝ :=
    { toFun := fun x => Multiplicative.ofAdd (β ^ r * x.toAdd)
      map_one' := by change Multiplicative.ofAdd (β ^ r * 0) = _; rw [mul_zero]; rfl
      map_mul' := by
        intro x y
        change Multiplicative.ofAdd (β ^ r * (x.toAdd + y.toAdd)) =
          Multiplicative.ofAdd (β ^ r * x.toAdd + β ^ r * y.toAdd)
        rw [mul_add] }
  let f (a : Fin n) := Multiplicative.ofAdd (β ^ r * ℓ a)
  have h₁ : ((orderedLength ℓ).comp (σ.orderedInflate r)) g = FreeGroup.lift f g := by
    apply FreeGroup.lift_unique
    intro a
    change orderedLength ℓ (σ.orderedInflate r (FreeGroup.of a)) = f a
    apply Multiplicative.toAdd.injective
    simp [orderedInflate, f, σ.len_iter hℓ]
  have h₂ : (scale.comp (orderedLength ℓ)) g = FreeGroup.lift f g := by
    apply FreeGroup.lift_unique
    intro a
    change scale (orderedLength ℓ (FreeGroup.of a)) = f a
    simp [orderedLength, scale, f]
  exact congrArg Multiplicative.toAdd (h₁.trans h₂.symm)

/-- The ordered descendant keeps the complete words on both sides. -/
def orderedIndexedOutcome (es : List (Overlap n × (ℕ × ℕ))) (base : FreeGroup (Fin n)) :
    FreeGroup (Fin n) :=
  orderedRelative (σ.indexedPrefixWord true es) (σ.indexedPrefixWord false es)
    (σ.orderedInflate es.length base)

theorem IndexedOverlapWalk.orderedOutcome_has_native_offset {β : ℝ} {ℓ : Fin n → ℝ}
    (hℓ : σ.LengthVec β ℓ) {s t : Overlap n} {es : List (Overlap n × (ℕ × ℕ))}
    (walk : σ.IndexedOverlapWalk β ℓ s es t) (base : FreeGroup (Fin n))
    (hbase : (orderedLength ℓ base).toAdd = s.2.2) :
    (orderedLength ℓ (σ.orderedIndexedOutcome es base)).toAdd = t.2.2 := by
  rw [orderedIndexedOutcome, orderedLength_relative, σ.orderedLength_inflate hℓ, hbase,
    σ.len_indexedPrefixWord hℓ, σ.len_indexedPrefixWord hℓ]
  exact (walk.offset_eq_prefixTranslations σ).symm

theorem orderedInflate_word (r : ℕ) (w : List (Fin n)) :
    σ.orderedInflate r (orderedWordElement w) = orderedWordElement (w.flatMap (σ.iter r)) := by
  induction w with
  | nil => simp [orderedWordElement]
  | cons a w ih =>
    change σ.orderedInflate r (FreeGroup.of a * orderedWordElement w) =
      orderedWordElement (σ.iter r a ++ w.flatMap (σ.iter r))
    rw [map_mul, ih, orderedWordElement_append]
    simp [orderedInflate]

theorem orderedInflate_add (r s : ℕ) (z : FreeGroup (Fin n)) :
    σ.orderedInflate (r + s) z = σ.orderedInflate s (σ.orderedInflate r z) := by
  change FreeGroup.lift (fun a => orderedWordElement (σ.iter (r + s) a)) z =
    ((σ.orderedInflate s).comp (σ.orderedInflate r)) z
  symm
  apply FreeGroup.lift_unique
  intro a
  change σ.orderedInflate s (σ.orderedInflate r (FreeGroup.of a)) = _
  rw [show σ.orderedInflate r (FreeGroup.of a) = orderedWordElement (σ.iter r a) by simp [orderedInflate],
    orderedInflate_word, σ.iter_add]

/-- The ordered witness is a transport along actual indexed walks.
Appending a continuation cannot substitute a different starting lift. -/
theorem orderedIndexedOutcome_append (u v : List (Overlap n × (ℕ × ℕ)))
    (base : FreeGroup (Fin n)) :
    σ.orderedIndexedOutcome (u ++ v) base =
      σ.orderedIndexedOutcome v (σ.orderedIndexedOutcome u base) := by
  simp only [orderedIndexedOutcome, orderedRelative, List.length_append,
    indexedPrefixWord_append, orderedWordElement_append, orderedInflate_add,
    mul_inv_rev, map_mul, map_inv, orderedInflate_word, mul_assoc]

/-- The two native prefix words are interchanged by exchanging the sheets. -/
theorem indexedPrefixWord_swap (plus : Bool) (w : List (Overlap n × (ℕ × ℕ))) :
    σ.indexedPrefixWord plus (w.map swapOverlapEdge) = σ.indexedPrefixWord (!plus) w := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    simp only [List.map_cons, indexedPrefixWord, List.length_map, ih]
    cases plus <;> rfl

theorem orderedIndexedOutcome_swap (w : List (Overlap n × (ℕ × ℕ))) (base : FreeGroup (Fin n)) :
    σ.orderedIndexedOutcome (w.map swapOverlapEdge) base⁻¹ =
      (σ.orderedIndexedOutcome w base)⁻¹ := by
  simp only [orderedIndexedOutcome, List.length_map, indexedPrefixWord_swap, Bool.not_true,
    Bool.not_false, orderedRelative, map_inv, mul_inv_rev, inv_inv, mul_assoc]

/-- Equality of two shifted endpoint readouts is equivalent to the
intervening literal words being conjugated by the first readout. -/
theorem orderedRelative_append_eq_iff
    (u v x y : List (Fin n)) (base : FreeGroup (Fin n)) :
    orderedRelative (u ++ x) (v ++ y) base = orderedRelative u v base ↔
      orderedWordElement x * orderedRelative u v base =
        orderedRelative u v base * orderedWordElement y := by
  have h :
      orderedRelative (u ++ x) (v ++ y) base =
        (orderedWordElement x)⁻¹ * orderedRelative u v base * orderedWordElement y := by
    simp [orderedRelative, mul_inv_rev, mul_assoc]
  rw [h]
  constructor
  · intro he
    have hh := congrArg (fun z => orderedWordElement x * z) he
    simpa only [← mul_assoc, mul_inv_cancel, one_mul] using hh.symm
  · intro he
    have hh := congrArg (fun z => (orderedWordElement x)⁻¹ * z) he
    simpa only [← mul_assoc, inv_mul_cancel, one_mul] using hh.symm

end PisotSpec.Subst
