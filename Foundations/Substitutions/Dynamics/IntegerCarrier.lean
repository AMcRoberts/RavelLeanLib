import Foundations.Substitutions.Dynamics.SourceChoiceInventory

/-!
# An explicit complete carrier for integer inflation and integer lengths

For `β = m ∈ ℤ` and integer-valued letter lengths bounded by `N`, the states with integer offset in
`(-N, N)` form an explicit finite carrier that is CLOSED under children for every choice of image
words. Hence on this carrier nothing exits, the bounded machine decides the census predicate exactly,
and the signed product sum on this explicit carrier is the census count — a computable carrier, not
only the existence statement `exists_complete_carrier`.

This covers the integer-β owners only. It says nothing about irrational β.
-/

namespace PisotSpec.SubstGraph

open PisotSpec.SourceChoiceCounting PisotSpec.Subst Classical

noncomputable section

variable {n : ℕ} {B : Type*} [Fintype B] [DecidableEq B]

/-- States with integer offset strictly between `-N` and `N`. -/
def intCarrier (n : ℕ) (N : ℤ) : Finset (Overlap n) :=
  ((Finset.univ : Finset (Fin n × Fin n)) ×ˢ Finset.Ioo (-N) N).image
    fun q => ((q.1.1, q.1.2, (q.2 : ℝ)) : Overlap n)

theorem mem_intCarrier {N : ℤ} {o : Overlap n} :
    o ∈ intCarrier n N ↔ ∃ z : ℤ, -N < z ∧ z < N ∧ o.2.2 = z := by
  constructor
  · intro h
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
    have hz := Finset.mem_Ioo.mp (Finset.mem_product.mp hq).2
    exact ⟨q.2, hz.1, hz.2, rfl⟩
  · rintro ⟨z, h1, h2, h3⟩
    refine Finset.mem_image.mpr ⟨((o.1, o.2.1), z),
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Ioo.mpr ⟨h1, h2⟩⟩, ?_⟩
    show ((o.1, o.2.1, (z : ℝ)) : Overlap n) = o
    rw [← h3]

theorem pos_int {ℓ : Fin n → ℝ} (hℓ : ∀ a, ∃ k : ℤ, ℓ a = k) (w : List (Fin n)) (i : ℕ) :
    ∃ z : ℤ, pos ℓ w i = z := by
  unfold pos
  generalize w.take i = l
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨k, hk⟩ := hℓ a
    exact ⟨k + z, by simp [hz, hk]⟩

/-- **The integer carrier is closed under children**, for every pair of image words. -/
theorem intCarrier_closed {β : ℝ} {ℓ : Fin n → ℝ} {N m : ℤ} (hβ : β = m)
    (hℓ : ∀ a, ∃ k : ℤ, ℓ a = k) (hN : ∀ a, ℓ a ≤ N) {o c : Overlap n}
    (ho : o ∈ intCarrier n N) (w₁ w₂ : List (Fin n)) (hc : ChildW β ℓ o c w₁ w₂) :
    c ∈ intCarrier n N := by
  obtain ⟨z, -, -, hz⟩ := mem_intCarrier.mp ho
  obtain ⟨j, k, hj, hk, rfl, h1, h2⟩ := hc
  obtain ⟨p₁, hp₁⟩ := pos_int hℓ w₁ j
  obtain ⟨p₂, hp₂⟩ := pos_int hℓ w₂ k
  have hu : β * o.2.2 + pos ℓ w₂ k - pos ℓ w₁ j = ((m * z + p₂ - p₁ : ℤ) : ℝ) := by
    rw [hβ, hz, hp₁, hp₂]
    push_cast
    ring
  dsimp only at h1 h2
  rw [hu] at h1 h2
  refine mem_intCarrier.mpr ⟨m * z + p₂ - p₁, ?_, ?_, hu⟩
  · have hb := hN (w₂[k])
    have h : -(N : ℝ) < ((m * z + p₂ - p₁ : ℤ) : ℝ) := by linarith
    exact_mod_cast h
  · have ha := hN (w₁[j])
    have h : ((m * z + p₂ - p₁ : ℤ) : ℝ) < N := by linarith
    exact_mod_cast h

/-- **Explicit completeness.** On the integer carrier the bounded machine decides the census predicate
for every source. -/
theorem intCarrier_complete (word : B → List (Fin n)) {β : ℝ} {ℓ : Fin n → ℝ} {N m : ℤ}
    (hβ : β = m) (hℓ : ∀ a, ∃ k : ℤ, ℓ a = k) (hN : ∀ a, ℓ a ≤ N) (hN0 : 0 < N)
    (x : Source (Fin n) B) :
    OwnedTrapIn word β ℓ (intCarrier n N) (seedsOf (intCarrier n N) designSeed) x ↔
      OwnedTrapU word β ℓ designSeed x := by
  refine ⟨ownedTrapU_of_in word β ℓ (intCarrier n N) designSeed x, ?_⟩
  rintro ⟨T, hTo, hT, v, hv, s, hs, hpath⟩
  have hclosed : ∀ o ∈ intCarrier n N, ∀ c, (substOf word x).IsChild β ℓ o c →
      c ∈ intCarrier n N :=
    fun o ho c hc => intCarrier_closed hβ hℓ hN ho (word (x o.1)) (word (x o.2.1)) hc
  have hsC : s ∈ intCarrier n N :=
    mem_intCarrier.mpr ⟨0, by omega, hN0, by simp [hs.2]⟩
  have key : ∀ a b : Overlap n, Relation.ReflTransGen ((substOf word x).IsChild β ℓ) a b →
      ∀ ha : a ∈ intCarrier n N, ∃ hb : b ∈ intCarrier n N,
        Relation.ReflTransGen
          (fun p q : (intCarrier n N : Finset (Overlap n)) =>
            (substOf word x).IsChild β ℓ p.1 q.1) ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b hab ha
    induction hab with
    | refl => exact ⟨ha, Relation.ReflTransGen.refl⟩
    | tail _ hstep ih =>
      obtain ⟨hb, hp⟩ := ih
      exact ⟨hclosed _ hb _ hstep, hp.tail hstep⟩
  obtain ⟨hvC, hsv⟩ := key s v hpath hsC
  refine ⟨T.filter (fun o => Relation.ReflTransGen ((substOf word x).IsChild β ℓ) v o),
    ?_, ?_, ?_, ⟨v, hvC⟩, ?_, ⟨s, hsC⟩, (eval_ofPred _ x).mpr hs, hsv⟩
  · intro o ho
    exact (key v o (Finset.mem_filter.mp ho).2 hvC).1
  · intro o ho
    exact hTo o (Finset.mem_filter.mp ho).1
  · intro o ho c hc
    exact Finset.mem_filter.mpr ⟨hT o (Finset.mem_filter.mp ho).1 c hc,
      (Finset.mem_filter.mp ho).2.tail hc⟩
  · exact Finset.mem_filter.mpr ⟨hv, Relation.ReflTransGen.refl⟩

/-- **Census count on an explicit carrier** (integer inflation, integer lengths). -/
theorem int_census_count (word : B → List (Fin n)) {β : ℝ} {ℓ : Fin n → ℝ} {N m : ℤ}
    (hβ : β = m) (hℓ : ∀ a, ∃ k : ℤ, ℓ a = k) (hN : ∀ a, ℓ a ≤ N) (hN0 : 0 < N) :
    ((Finset.univ.filter fun x : Source (Fin n) B =>
        OwnedTrapU word β ℓ designSeed x).card : ℤ) =
      mass (expand (ownedExpr (edge word β ℓ (intCarrier n N)) (bad word β ℓ (intCarrier n N))
        (seedsOf (intCarrier n N) designSeed))) := by
  have heq := Finset.filter_congr (s := (Finset.univ : Finset (Source (Fin n) B)))
    (fun x _ => (intCarrier_complete word hβ hℓ hN hN0 x).symm)
  rw [heq]
  exact owned_count word β ℓ (intCarrier n N) (seedsOf (intCarrier n N) designSeed)

end

end PisotSpec.SubstGraph
