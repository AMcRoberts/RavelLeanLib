import Foundations.Substitutions.Dynamics.PhysicalCycleRecutting
import Foundations.Substitutions.Dynamics.IndexedReturnWords

/-! Ordered holonomy of two same-period return strips. The exact recut
acts by *conjugation* of the substituted holonomy, so the first
surviving central layer has no additive recutting term. -/

namespace PisotSpec.Subst

open Matrix

variable {n : ℕ} (σ : Subst n)

def stripHolonomy (x y : List (Fin n)) (D : FreeGroup (Fin n)) : FreeGroup (Fin n) :=
  orderedWordElement x * D * (orderedWordElement y)⁻¹ * D⁻¹

private theorem word_recut_conjugation (c x x' : List (Fin n))
    (recut : c ++ x' = x ++ c) :
    orderedWordElement x' = (orderedWordElement c)⁻¹ * orderedWordElement x * orderedWordElement c := by
  have eq := congrArg orderedWordElement recut
  simp only [orderedWordElement_append] at eq
  have shift := congrArg (fun v => (orderedWordElement c)⁻¹ * v) eq
  simpa only [← mul_assoc, inv_mul_cancel, one_mul] using shift

/-- For two literal recuts, both prefix words disappear except for
the outer conjugation by the plus prefix. -/
theorem stripHolonomy_recut (x y x' y' c e : List (Fin n)) (D : FreeGroup (Fin n))
    (plus : c ++ x' = x ++ c) (minus : e ++ y' = y ++ e) :
    stripHolonomy x' y' (orderedRelative c e D) =
      (orderedWordElement c)⁻¹ * stripHolonomy x y D * orderedWordElement c := by
  unfold stripHolonomy orderedRelative
  rw [word_recut_conjugation c x x' plus, word_recut_conjugation e y y' minus]
  group

/-- Along actual common indexed continuations, the holonomy is the
substituted preceding holonomy up to a single literal conjugation.
No truncation of word order is made. -/
theorem indexed_stripHolonomy_transport
    (U V R : List (Overlap n × (ℕ × ℕ))) (x y x' y' : List (Fin n))
    (D : FreeGroup (Fin n))
    (plus : σ.indexedPrefixWord true V = σ.indexedPrefixWord true U ++ x)
    (minus : σ.indexedPrefixWord false V = σ.indexedPrefixWord false U ++ y)
    (plus' : σ.indexedPrefixWord true (V ++ R) = σ.indexedPrefixWord true (U ++ R) ++ x')
    (minus' : σ.indexedPrefixWord false (V ++ R) = σ.indexedPrefixWord false (U ++ R) ++ y') :
    let C := orderedWordElement (σ.indexedPrefixWord true R)
    stripHolonomy x' y' (σ.orderedIndexedOutcome R D) =
      C⁻¹ * σ.orderedInflate R.length (stripHolonomy x y D) * C := by
  dsimp only
  unfold orderedIndexedOutcome
  rw [stripHolonomy_recut _ _ _ _ _ _ _
    (σ.indexed_return_common_recut true U V R x x' plus plus')
    (σ.indexed_return_common_recut false U V R y y' minus minus')]
  simp only [stripHolonomy, map_mul, map_inv, orderedInflate_word]

/-- In any group-valued observable on which conjugation acts trivially
on this cycle value, there is no cut-dependent term at any depth. -/
theorem indexed_stripHolonomy_central_readout {K : Type*} [Group K]
    (read : FreeGroup (Fin n) →* K)
    (U V R : List (Overlap n × (ℕ × ℕ))) (x y x' y' : List (Fin n))
    (D : FreeGroup (Fin n))
    (plus : σ.indexedPrefixWord true V = σ.indexedPrefixWord true U ++ x)
    (minus : σ.indexedPrefixWord false V = σ.indexedPrefixWord false U ++ y)
    (plus' : σ.indexedPrefixWord true (V ++ R) = σ.indexedPrefixWord true (U ++ R) ++ x')
    (minus' : σ.indexedPrefixWord false (V ++ R) = σ.indexedPrefixWord false (U ++ R) ++ y')
    (central : Commute (read (σ.orderedInflate R.length (stripHolonomy x y D)))
      (read (orderedWordElement (σ.indexedPrefixWord true R)))) :
    read (stripHolonomy x' y' (σ.orderedIndexedOutcome R D)) =
      read (σ.orderedInflate R.length (stripHolonomy x y D)) := by
  rw [σ.indexed_stripHolonomy_transport U V R x y x' y' D plus minus plus' minus']
  simp only [map_mul, map_inv]
  rw [mul_assoc, central.eq, ← mul_assoc, inv_mul_cancel, one_mul]

section CircleWitness

open Finset

noncomputable local instance {p : ℝ} : DecidableEq (Multiplicative (AddCircle p)) :=
  Classical.decEq _

private theorem read_circle_position (p : ℝ) (ℓ : Fin n → ℝ) (D : FreeGroup (Fin n)) :
    (FiniteReturnChain.readOrdered (circleStep p ℓ) D).right =
      Multiplicative.ofAdd ((orderedLength ℓ D).toAdd : AddCircle p) := by
  rw [FiniteReturnChain.base_read]
  let q := QuotientAddGroup.mk' (AddSubgroup.zmultiples p)
  change FreeGroup.lift (circleStep p ℓ) D = (q.toMultiplicative.comp (orderedLength ℓ)) D
  symm
  apply FreeGroup.lift_unique
  intro a
  simp [q, circleStep, orderedLength]

private theorem parity_circle_sum (p : ℝ) (ℓ : Fin n → ℝ) (s : ℝ) (w : List (Fin n)) :
    FiniteReturnChain.wordChain (circleStep p ℓ) (Multiplicative.ofAdd (s : AddCircle p)) w =
      ∑ i : Fin w.length, Pi.single
        (Multiplicative.ofAdd ((s + pos ℓ w i : ℝ) : AddCircle p), w[i]) (1 : ZMod 2) := by
  classical
  induction w generalizing s with
  | nil => simp [FiniteReturnChain.wordChain]
  | cons a w ih =>
    let term (i : Fin (w.length + 1)) : FiniteReturnChain.Chain (Fin n) (Multiplicative (AddCircle p)) :=
      Pi.single (Multiplicative.ofAdd ((s + pos ℓ (a :: w) i : ℝ) : AddCircle p),
        (a :: w)[i]) (1 : ZMod 2)
    change _ = ∑ i, term i
    rw [Fin.sum_univ_succ term]
    change Pi.single (Multiplicative.ofAdd (s : AddCircle p), a) 1 +
      FiniteReturnChain.wordChain (circleStep p ℓ) (Multiplicative.ofAdd ((s + ℓ a : ℝ) : AddCircle p)) w =
        term 0 + ∑ j : Fin w.length, term j.succ
    have first : term 0 = Pi.single (Multiplicative.ofAdd (s : AddCircle p), a) 1 := by
      simp [term, pos_zero]
    rw [first, ih (s + ℓ a)]
    congr 1
    apply sum_congr rfl
    intro j _
    have letter : (a :: w)[j.succ] = w[j] := by rfl
    have offset : s + pos ℓ (a :: w) j.succ = (s + ℓ a) + pos ℓ w j := by
      change s + ((List.take (j.val + 1) (a :: w)).map ℓ).sum = _
      simp [pos, add_assoc]
    simp only [term, letter, offset]

private theorem parity_circle_detects {p : ℝ} (hp : 0 < p) {ℓ : Fin n → ℝ}
    (positive : ∀ a, 0 < ℓ a) {w : List (Fin n)} (width : len ℓ w = p)
    (s : ℝ) (z : AddCircle p) (a : Fin n) :
    FiniteReturnChain.wordChain (circleStep p ℓ) (Multiplicative.ofAdd (s : AddCircle p)) w
      (Multiplicative.ofAdd z,a) = 1 ↔ (z,a) ∈ physicalCycleSupport p ℓ s w := by
  classical
  let _ : Fact (0 < p) := ⟨hp⟩
  let key (i : Fin w.length) :=
    (Multiplicative.ofAdd ((s + pos ℓ w i : ℝ) : AddCircle p), w[i])
  let point := (Multiplicative.ofAdd z, a)
  have injective : Function.Injective key := by
    intro i j eq
    have ptr : ((s + pos ℓ w i : ℝ) : AddCircle p) = ((s + pos ℓ w j : ℝ) : AddCircle p) :=
      congrArg (fun u : Multiplicative (AddCircle p) × Fin n => u.1.toAdd) eq
    have region (k : Fin w.length) : s + pos ℓ w k ∈ Set.Ico s (s + p) := by
      have bounds := position_in_period positive width k
      exact ⟨by linarith [bounds.1], by linarith [bounds.2]⟩
    have eqpos := add_left_cancel ((AddCircle.coe_eq_coe_iff_of_mem_Ico (region i) (region j)).mp ptr)
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact False.elim ((pos_strictMono ℓ positive w h j.isLt.le).ne eqpos)
    · exact h
    · exact False.elim ((pos_strictMono ℓ positive w h i.isLt.le).ne eqpos.symm)
  have membership : (z,a) ∈ physicalCycleSupport p ℓ s w ↔ ∃ i, key i = point := by
    unfold physicalCycleSupport
    rw [mem_image]
    simp only [mem_univ, true_and]
    constructor
    · rintro ⟨i,h⟩
      exact ⟨i, congrArg (fun u : AddCircle p × Fin n => (Multiplicative.ofAdd u.1,u.2)) h⟩
    · rintro ⟨i,h⟩
      exact ⟨i, congrArg (fun u : Multiplicative (AddCircle p) × Fin n => (u.1.toAdd,u.2)) h⟩
  rw [membership, parity_circle_sum]
  change (∑ i : Fin w.length, (Pi.single (key i) (1 : ZMod 2) : FiniteReturnChain.Chain (Fin n) (Multiplicative (AddCircle p)))) point = 1 ↔ _
  rw [Finset.sum_apply]
  by_cases hit : ∃ i, key i = point
  · obtain ⟨i,hi⟩ := hit
    refine iff_of_true ?_ ⟨i,hi⟩
    rw [sum_eq_single i]
    · simp [hi]
    · intro j _ ne
      have jmiss : point ≠ key j := by
        intro bad
        exact ne ((injective (bad.symm.trans hi.symm)))
      simp [jmiss]
    · simp
  · have zero : (∑ i : Fin w.length, (Pi.single (key i) (1 : ZMod 2) : FiniteReturnChain.Chain (Fin n) (Multiplicative (AddCircle p))) point) = 0 := by
      apply sum_eq_zero
      intro i _
      have miss : point ≠ key i := fun h => hit ⟨i,h.symm⟩
      simp [miss]
    rw [zero]
    exact iff_of_false zero_ne_one hit

/-- The marked cut register detects exactly equality of the two
translated literal supports. A discrepancy of the raw word frame
alone carries no additional obstruction in this register. -/
theorem stripHolonomy_read_eq_one_iff_support {p d : ℝ} (hp : 0 < p) {ℓ : Fin n → ℝ}
    (positive : ∀ a, 0 < ℓ a) (x y : List (Fin n)) (D : FreeGroup (Fin n))
    (hx : len ℓ x = p) (hy : len ℓ y = p)
    (position : (orderedLength ℓ D).toAdd = d) :
    FiniteReturnChain.readOrdered (circleStep p ℓ) (stripHolonomy x y D) = 1 ↔
      physicalCycleSupport p ℓ 0 x = physicalCycleSupport p ℓ d y := by
  classical
  let R := FiniteReturnChain.readOrdered (circleStep p ℓ)
  have period (w : List (Fin n)) (hw : len ℓ w = p) :
      (R (FiniteReturnChain.positiveWord w)).right = 1 := by
    rw [read_circle_position]
    change Multiplicative.ofAdd ((orderedLength ℓ (orderedWordElement w)).toAdd : AddCircle p) = 1
    rw [orderedLength_word, hw, AddCircle.coe_period]
    rfl
  have chain :
      R (orderedWordElement x) * R D = R D * R (orderedWordElement y) ↔
      FiniteReturnChain.wordChain (circleStep p ℓ) 1 x =
        FiniteReturnChain.wordChain (circleStep p ℓ) (R D).right y :=
    FiniteReturnChain.ordered_intertwines_iff_shifted_chains
      (circleStep p ℓ) x y D (period x hx) (period y hy)
  have groupEq : R (stripHolonomy x y D) = 1 ↔
      R (orderedWordElement x) * R D = R D * R (orderedWordElement y) := by
    simp only [stripHolonomy,map_mul,map_inv]
    constructor
    · intro e
      calc
        R (orderedWordElement x) * R D =
            (R (orderedWordElement x) * R D * (R (orderedWordElement y))⁻¹ *
              (R D)⁻¹) * (R D * R (orderedWordElement y)) := by group
        _ = _ := by rw [e,one_mul]
    · intro e
      rw [e]
      group
  change R (stripHolonomy x y D) = 1 ↔ _
  rw [groupEq,chain,read_circle_position,position]
  constructor
  · intro same
    ext point
    obtain ⟨z,a⟩ := point
    rw [← parity_circle_detects hp positive hx 0, ← parity_circle_detects hp positive hy d]
    exact iff_of_eq (congrArg (fun f : FiniteReturnChain.Chain (Fin n)
      (Multiplicative (AddCircle p)) => f (Multiplicative.ofAdd z,a) = 1) same)
  · intro same
    funext point
    obtain ⟨z,a⟩ := point
    have hits := (parity_circle_detects hp positive hx 0 z.toAdd a).trans
      ((congrArg (fun f => (z.toAdd,a) ∈ f) same).to_iff.trans
        (parity_circle_detects hp positive hy d z.toAdd a).symm)
    change FiniteReturnChain.wordChain (circleStep p ℓ) 1 x (z,a) = 1 ↔
      FiniteReturnChain.wordChain (circleStep p ℓ)
        (Multiplicative.ofAdd (d : AddCircle p)) y (z,a) = 1 at hits
    generalize FiniteReturnChain.wordChain (circleStep p ℓ) 1 x (z,a) = k at hits ⊢
    generalize FiniteReturnChain.wordChain (circleStep p ℓ)
      (Multiplicative.ofAdd (d : AddCircle p)) y (z,a) = l at hits ⊢
    fin_cases k <;> fin_cases l
    · rfl
    · exact False.elim ((by decide : (0 : ZMod 2) ≠ 1) (hits.mpr rfl))
    · exact False.elim ((by decide : (0 : ZMod 2) ≠ 1) (hits.mp rfl))
    · rfl

/-- A common labelled period stays trivial in the cut register
for every choice of raw frame having the correct physical phase. -/
theorem stripHolonomy_read_aligned_eq_one {p : ℝ} (hp : 0 < p) {ℓ : Fin n → ℝ}
    (positive : ∀ a, 0 < ℓ a) (x : List (Fin n)) (D : FreeGroup (Fin n))
    (width : len ℓ x = p) (position : (orderedLength ℓ D).toAdd = 0) :
    FiniteReturnChain.readOrdered (circleStep p ℓ) (stripHolonomy x x D) = 1 :=
  (stripHolonomy_read_eq_one_iff_support hp positive x x D width width position).mpr rfl

/-- Distinct labelled circular supports give a nontrivial ordered
holonomy even when the two strips have the same original counts. -/
theorem stripHolonomy_ne_one_of_distinct_support {p d : ℝ} (hp : 0 < p) {ℓ : Fin n → ℝ}
    (positive : ∀ a, 0 < ℓ a) (x y : List (Fin n)) (D : FreeGroup (Fin n))
    (hx : len ℓ x = p) (hy : len ℓ y = p)
    (position : (orderedLength ℓ D).toAdd = d)
    (different : physicalCycleSupport p ℓ 0 x ≠ physicalCycleSupport p ℓ d y) :
    stripHolonomy x y D ≠ 1 := by
  intro identical
  apply different
  apply (stripHolonomy_read_eq_one_iff_support hp positive x y D hx hy position).mp
  rw [identical,map_one]

end CircleWitness

/-- Original count-vector readout of a free-group history. -/
def orderedCount (n : ℕ) : FreeGroup (Fin n) →* Multiplicative (Fin n → ℤ) :=
  FreeGroup.lift (fun a : Fin n => Multiplicative.ofAdd (Pi.single a 1))

theorem orderedCount_word (w : List (Fin n)) :
    orderedCount n (orderedWordElement w) = Multiplicative.ofAdd (ab w) := by
  induction w with
  | nil => simp [orderedWordElement, ab_nil]
  | cons a w ih =>
    change orderedCount n (FreeGroup.of a * orderedWordElement w) = _
    rw [map_mul, ih, ab_cons]
    simp only [orderedCount, FreeGroup.lift_apply_of]
    rfl

theorem balanced_stripHolonomy_count_zero (x y : List (Fin n)) (D : FreeGroup (Fin n))
    (balanced : ab x = ab y) : orderedCount n (stripHolonomy x y D) = 1 := by
  simp only [stripHolonomy, map_mul, map_inv, orderedCount_word, balanced]
  rw [mul_comm (Multiplicative.ofAdd (ab y)) (orderedCount n D)]
  group

/-- Every lower-central layer of the ordered return witness has
homogeneous transport in its next quotient. In particular this holds
at the first layer where the witness can be detected. -/
theorem indexed_stripHolonomy_lowerCentral_readout (k : ℕ)
    (U V R : List (Overlap n × (ℕ × ℕ))) (x y x' y' : List (Fin n))
    (D : FreeGroup (Fin n))
    (plus : σ.indexedPrefixWord true V = σ.indexedPrefixWord true U ++ x)
    (minus : σ.indexedPrefixWord false V = σ.indexedPrefixWord false U ++ y)
    (plus' : σ.indexedPrefixWord true (V ++ R) = σ.indexedPrefixWord true (U ++ R) ++ x')
    (minus' : σ.indexedPrefixWord false (V ++ R) = σ.indexedPrefixWord false (U ++ R) ++ y')
    (layer : stripHolonomy x y D ∈ (⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries k) :
    let quotient := QuotientGroup.mk' ((⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries (k + 1))
    quotient (stripHolonomy x' y' (σ.orderedIndexedOutcome R D)) =
      quotient (σ.orderedInflate R.length (stripHolonomy x y D)) := by
  let S : Subgroup (FreeGroup (Fin n)) := ⊤
  let F := σ.orderedInflate R.length
  let H := stripHolonomy x y D
  let C := orderedWordElement (σ.indexedPrefixWord true R)
  let quotient := QuotientGroup.mk' (S.lowerCentralSeries (k + 1))
  have stays : F H ∈ S.lowerCentralSeries k := by
    have mapped : F H ∈ (S.lowerCentralSeries k).map F := ⟨H, layer, rfl⟩
    rw [Subgroup.map_lowerCentralSeries] at mapped
    exact Subgroup.lowerCentralSeries_mono k le_top mapped
  have comm : Commute (quotient (F H)) (quotient C) := by
    apply commutatorElement_eq_one_iff_commute.mp
    rw [← map_commutatorElement, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
      Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_mem_commutator stays (show C ∈ S from Subgroup.mem_top C)
  exact σ.indexed_stripHolonomy_central_readout quotient U V R x y x' y' D plus minus plus' minus' comm

end PisotSpec.Subst
