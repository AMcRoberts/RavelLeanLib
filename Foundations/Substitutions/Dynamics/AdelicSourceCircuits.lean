import Foundations.Substitutions.Dynamics.ReversePrefixCircuits
import Foundations.Substitutions.Dynamics.NonunitReturnSeparation
import Foundations.Substitutions.Dynamics.NativePhaseCoupling

/-! The latest k original occurrence indices, with their parent labels,
determine the part of a cut's count vector visible modulo M^k. A circuit
that shares those addresses cannot draw bounded nonzero integer charge
from comparisons of different recent histories. -/
namespace PisotSpec.AdelicSourceCircuits

open Matrix ReversePrefixCircuits NonunitReturnSeparation

variable {n : ℕ}

abbrev Address (n : ℕ) := List (Fin n × ℕ)

def sheetAddress (plus : Bool) (W : List (Subst.Overlap n × (ℕ × ℕ))) : Address n :=
  W.map fun e => (Subst.sheetLabel plus e.1, if plus then e.2.1 else e.2.2)

def addressPrefix (sigma : Subst n) : Address n → List (Fin n)
  | [] => []
  | (a,j) :: tail =>
      ((sigma.img a).take j).flatMap (sigma.iter tail.length) ++ addressPrefix sigma tail

theorem sheetAddress_reads_prefix (sigma : Subst n) (plus : Bool)
    (W : List (Subst.Overlap n × (ℕ × ℕ))) :
    addressPrefix sigma (sheetAddress plus W) = sigma.indexedPrefixWord plus W := by
  induction W with
  | nil => rfl
  | cons e W ih =>
    cases plus <;>
      simp [sheetAddress,addressPrefix,Subst.sheetLabel,Subst.sheetPrefix,
        Subst.indexedPrefixWord] at ih ⊢
    all_goals exact ih

/-- An indexed comparison over k steps contributes the difference of
the two actual k-step trailing source addresses. -/
def AddressEdge (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ) (k : ℕ)
    (l r : Address n) (phase : (Fin n → ℤ) × (Fin n → ℤ)) : Prop :=
  ∃ (o t : Subst.Overlap n) (W : List (Subst.Overlap n × (ℕ × ℕ))),
    sigma.IndexedOverlapWalk beta ell o W t ∧ W.length = k ∧
    sheetAddress true W = l ∧ sheetAddress false W = r ∧
    phase.2 = (sigma.mat ^ k) *ᵥ phase.1 +
      Subst.ab (sigma.indexedPrefixWord false W) - Subst.ab (sigma.indexedPrefixWord true W)

/-- Realized indexed histories supply edges with the same source
witness throughout the block. -/
theorem addressEdge_of_real_history (sigma : Subst n) {beta : ℝ}
    {ell : Fin n → ℝ}
    {o t : Subst.Overlap n} {W : List (Subst.Overlap n × (ℕ × ℕ))} {D : Fin n → ℤ}
    (origin : Foundations.FiniteAdelicCarrier.Fourier.HistoryPhase sigma
      (β := beta) (ℓ := ell) o D)
    (walk : sigma.IndexedOverlapWalk beta ell o W t) :
    let E := Foundations.FiniteAdelicCarrier.Fourier.indexedPhaseOutcome sigma W D
    AddressEdge sigma beta ell W.length (sheetAddress true W) (sheetAddress false W) (D,E) ∧
      Foundations.FiniteAdelicCarrier.Fourier.HistoryPhase sigma (β := beta) (ℓ := ell) t E := by
  exact ⟨⟨o,t,W,walk,rfl,rfl,rfl,rfl⟩,
    Foundations.FiniteAdelicCarrier.Fourier.historyPhase_append sigma origin walk⟩

theorem addressEdge_forces_prefix_difference {sigma : Subst n} {beta : ℝ}
    {ell : Fin n → ℝ} {k : ℕ} {l r : Address n} {phase : (Fin n → ℤ) × (Fin n → ℤ)}
    (e : AddressEdge sigma beta ell k l r phase) :
    phase.2 - (sigma.mat ^ k) *ᵥ phase.1 =
      Subst.ab (addressPrefix sigma r) - Subst.ab (addressPrefix sigma l) := by
  obtain ⟨o,t,W,walk,depth,plus,minus,rule⟩ := e
  rw [← plus, ← minus, sheetAddress_reads_prefix, sheetAddress_reads_prefix,rule]
  abel

/-- The definition retains both signs so that loops may use equality
constraints in either direction. -/
def SignedAddressEdge (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ) (k : ℕ)
    (l r : Address n) (phase : (Fin n → ℤ) × (Fin n → ℤ)) : Prop :=
  AddressEdge sigma beta ell k l r phase ∨ AddressEdge sigma beta ell k r l (-phase)

/-- The outgoing charge of a circuit through the true k-step source
addresses is divisible by M^k, irrespective of how many earlier
source slots were exchanged. -/
theorem address_circuit_divisibility (sigma : Subst n) (beta : ℝ)
    (ell : Fin n → ℝ) (k : ℕ) {root : Address n} {phase : (Fin n → ℤ) × (Fin n → ℤ)}
    (trace : Route (SignedAddressEdge sigma beta ell k) root root phase) :
    (sigma.mat ^ k) *ᵥ phase.1 = phase.2 := by
  let M := (sigma.mat ^ k).mulVecLin
  symm
  apply source_circuit_no_fresh_emission M _ (fun a => Subst.ab (addressPrefix sigma a)) _ trace
  intro s t p h
  change p.2 - (sigma.mat ^ k) *ᵥ p.1 = _
  rcases h with direct | reverse
  · exact addressEdge_forces_prefix_difference direct
  · have back := addressEdge_forces_prefix_difference reverse
    change -p.2 - (sigma.mat ^ k) *ᵥ (-p.1) = _ at back
    rw [Matrix.mulVec_neg] at back
    calc
      p.2-(sigma.mat ^ k)*ᵥ p.1 = -(-p.2 - -((sigma.mat ^ k)*ᵥ p.1)) := by abel
      _ = _ := by rw [back]; abel

/-- Once k is chosen using a finite charge envelope, every circuit
that survives true suffix sharing has exactly zero outgoing charge.
No recurrence of a specific circuit is needed. -/
theorem deep_address_circuits_zero (sigma : Subst n) (beta : ℝ)
    (ell : Fin n → ℝ)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (nonunit : 1 < |sigma.mat.det|) (envelope : Finset (Fin n → ℤ)) :
    ∃ k : ℕ, ∀ {root : Address n} {phase : (Fin n → ℤ) × (Fin n → ℤ)},
      Route (SignedAddressEdge sigma beta ell k) root root phase →
      phase.2 ∈ envelope → phase.2 = 0 := by
  obtain ⟨k,test⟩ := finite_envelope_alignment sigma.mat irreducible nonunit envelope
  refine ⟨k,?_⟩
  intro root phase trace bounded
  exact (test _ bounded).1 ⟨phase.1,address_circuit_divisibility sigma beta ell k trace⟩

open scoped BigOperators

private theorem det_le_of_entries (A : Matrix (Fin n) (Fin n) ℤ) (B : ℤ)
    (entry : ∀ i j, |A i j| ≤ B) :
    |A.det| ≤ (n.factorial : ℤ) * B ^ n := by
  classical
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ p : Equiv.Perm (Fin n),
        |((Equiv.Perm.sign p : ℤˣ) : ℤ) * ∏ i, A (p i) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : Equiv.Perm (Fin n), B ^ n := by
      apply Finset.sum_le_sum
      intro p _
      rw [abs_mul, Equiv.Perm.sign_abs, one_mul, Finset.abs_prod]
      calc
        _ ≤ ∏ _i : Fin n, B := Finset.prod_le_prod
          (fun i _ => abs_nonneg (A (p i) i)) (fun i _ => entry (p i) i)
        _ = _ := by simp
    _ = _ := by simp [Fintype.card_perm]

private theorem orbit_sum_entries (M : Matrix (Fin n) (Fin n) ℤ)
    (legs : List (Fin n → ℤ)) (B : ℤ)
    (entry : ∀ D ∈ legs, ∀ i j, |orbitMatrix M D i j| ≤ B) :
    ∀ i j, |orbitMatrix M legs.sum i j| ≤ (legs.length : ℤ) * B := by
  induction legs with
  | nil => simp [orbitMatrix]
  | cons D rest ih =>
    intro i j
    have headBound := entry D (List.mem_cons_self ..) i j
    have tailBound := ih (fun E h => entry E (List.mem_cons_of_mem _ h)) i j
    have split : orbitMatrix M (D+rest.sum) i j =
        orbitMatrix M D i j+orbitMatrix M rest.sum i j := by
      simp [orbitMatrix,Matrix.mulVec_add]
    rw [List.sum_cons,split]
    calc
      _ ≤ |orbitMatrix M D i j|+|orbitMatrix M rest.sum i j| := abs_add_le _ _
      _ ≤ B+(rest.length : ℤ)*B := add_le_add headBound tailBound
      _ = _ := by simp only [List.length_cons, Int.natCast_add,Int.natCast_one]; ring

/-- A surviving nonzero circuit through k-step source addresses needs
more legs as k increases. The bound is on original count vectors,
including the integer growth at finite places. -/
theorem address_circuit_length_constraint (sigma : Subst n) (beta : ℝ)
    (ell : Fin n → ℝ) (k : ℕ)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    {root : Address n} {phase : (Fin n → ℤ) × (Fin n → ℤ)}
    (trace : Route (SignedAddressEdge sigma beta ell k) root root phase)
    (nonzero : phase.2 ≠ 0) (legs : List (Fin n → ℤ)) (total : legs.sum = phase.2)
    (B : ℤ)
    (entry : ∀ D ∈ legs, ∀ i j, |orbitMatrix sigma.mat D i j| ≤ B) :
    |sigma.mat.det| ^ k ≤ (n.factorial : ℤ) * ((legs.length : ℤ)*B) ^ n := by
  have bound : |(orbitMatrix sigma.mat phase.2).det| ≤
      (n.factorial : ℤ) * ((legs.length : ℤ)*B) ^ n := by
    rw [← total]
    exact det_le_of_entries _ _ (orbit_sum_entries sigma.mat legs B entry)
  apply le_trans _ bound
  by_contra! small
  apply nonzero
  exact zero_of_deep_divisibility sigma.mat irreducible phase.2 k small
    ⟨phase.1,address_circuit_divisibility sigma beta ell k trace⟩

/-- The overlap graph of two ordered tracks has no simple bipartite
circuit when positive overlap admits no inverted edges. The vertices
here are occurrences, with no identification of equal local slots. -/
theorem ordered_occurrences_have_no_simple_circuit {I J V : Type*}
    [LinearOrder I] [LinearOrder J] [Fintype V] [Nonempty V]
    (edge : I → J → Prop)
    (noncrossing : ∀ {i i' j j'}, i < i' → j < j' → edge i j' → edge i' j → False)
    (plus : V → I) (minus : V → J)
    (plusDistinct : Function.Injective plus) (minusDistinct : Function.Injective minus)
    (next : Equiv.Perm V) (nontrivial : ∀ v, next v ≠ v)
    (oneSide : ∀ v, edge (plus v) (minus v))
    (otherSide : ∀ v, edge (plus (next v)) (minus v)) : False := by
  classical
  obtain ⟨v,_,least⟩ := Finset.univ.exists_min_image plus Finset.univ_nonempty
  let previous := next.symm v
  have previousStep : next previous = v := next.apply_symm_apply v
  have preceding : previous ≠ v := by
    intro same
    exact nontrivial v (by rw [← same,previousStep,same])
  have prevPlus : plus v < plus previous :=
    lt_of_le_of_ne (least previous (Finset.mem_univ _))
      (fun same => preceding (plusDistinct same.symm))
  have nextPlus : plus v < plus (next v) :=
    lt_of_le_of_ne (least (next v) (Finset.mem_univ _))
      (fun same => nontrivial v (plusDistinct same.symm))
  rcases lt_or_gt_of_ne (fun same => preceding (minusDistinct same.symm) :
    minus v ≠ minus previous) with order | order
  · have other := otherSide previous
    rw [previousStep] at other
    exact noncrossing nextPlus order other (otherSide v)
  · exact noncrossing prevPlus order (oneSide v) (oneSide previous)

/-- Two literal subdivided words at any global translation satisfy
the no-inversion law. This application remains valid when the words
are any chosen depth of an actual return witness. -/
theorem literal_overlap_edges_do_not_cross {ell : Fin n → ℝ}
    (positive : ∀ a, 0 < ell a) (x y : List (Fin n)) (shift : ℝ)
    {i i' : Fin x.length} {j j' : Fin y.length} (plusOrder : i < i') (minusOrder : j < j')
    (a : Subst.IsOverlap ell
      (x[i],y[j'],shift+Subst.pos ell y j'-Subst.pos ell x i))
    (b : Subst.IsOverlap ell
      (x[i'],y[j],shift+Subst.pos ell y j-Subst.pos ell x i')) : False := by
  have left := Subst.pos_mono ell positive x (Nat.succ_le_of_lt plusOrder)
  have right := Subst.pos_mono ell positive y (Nat.succ_le_of_lt minusOrder)
  rw [Subst.pos_succ ell x i i.isLt] at left
  rw [Subst.pos_succ ell y j j.isLt] at right
  have ac := a.1
  have bc := b.2
  dsimp only at ac bc
  exact inverted_children_impossible (Subst.pos ell x i + ell x[i])
    (Subst.pos ell x i') (shift+Subst.pos ell y j+ell y[j]) (shift+Subst.pos ell y j')
    left (by simpa only [add_assoc,Fin.getElem_fin] using add_le_add_right right shift)
    ⟨by linarith only [ac],by linarith only [bc]⟩

/-- Occurrence-level acyclicity for two literal words at a fixed
translation, with each actual occurrence retained as a vertex. -/
theorem literal_overlap_has_no_simple_circuit {ell : Fin n → ℝ}
    (positive : ∀ a, 0 < ell a) (x y : List (Fin n)) (shift : ℝ)
    {V : Type*} [Fintype V] [Nonempty V] (plus : V → Fin x.length) (minus : V → Fin y.length)
    (hp : Function.Injective plus) (hm : Function.Injective minus)
    (next : Equiv.Perm V) (moves : ∀ v, next v ≠ v)
    (oneSide : ∀ v, Subst.IsOverlap ell
      (x[plus v],y[minus v],shift+Subst.pos ell y (minus v)-Subst.pos ell x (plus v)))
    (otherSide : ∀ v, Subst.IsOverlap ell
      (x[plus (next v)],y[minus v],shift+Subst.pos ell y (minus v)-Subst.pos ell x (plus (next v)))) :
    False :=
  ordered_occurrences_have_no_simple_circuit
    (fun (i : Fin x.length) (j : Fin y.length) =>
      Subst.IsOverlap ell (x[i],y[j],shift+Subst.pos ell y j-Subst.pos ell x i))
    (fun {_ _ _ _} h₁ h₂ e₁ e₂ => literal_overlap_edges_do_not_cross positive x y shift h₁ h₂ e₁ e₂)
    plus minus hp hm next moves oneSide otherSide

end PisotSpec.AdelicSourceCircuits

