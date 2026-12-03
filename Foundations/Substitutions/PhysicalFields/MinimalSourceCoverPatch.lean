import Mathlib
import Foundations.Substitutions.PhysicalFields.StableSourceTransfer

/-! A single ACTUAL original-language patch containing every source
adjacent pair, constructed from minimality and finite original alphabet.
No adjacency-graph path is asserted to be a legal word. -/
namespace MinimalSourceCoverPatch
open Set StableSourceTransfer Foundations.WordSubstitution
open scoped Topology BigOperators
variable {X A : Type*} [TopologicalSpace X] [AddAction ℤ X]

@[simp] theorem sourceWord_length (label : X → A) (n : ℕ) (x : X) :
    (sourceWord label n x).length=n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simpa [sourceWord] using congrArg Nat.succ (ih ((1:ℤ) +ᵥ x))

theorem sourceWord_getElem (label : X → A) (n : ℕ) (x : X)
    (i : ℕ) (hi : i < (sourceWord label n x).length) :
    (sourceWord label n x)[i]=label ((i:ℤ) +ᵥ x) := by
  induction n generalizing x i with
  | zero => simp [sourceWord] at hi
  | succ n ih =>
    cases i with
    | zero => simp [sourceWord]
    | succ i =>
      have hi' : i < (sourceWord label n ((1:ℤ) +ᵥ x)).length := by
        simpa only [sourceWord,List.length_cons,Nat.succ_lt_succ_iff] using hi
      change (sourceWord label n ((1:ℤ) +ᵥ x))[i]'hi'=_
      rw [ih]
      congr 1
      simp [Nat.cast_add,add_vadd]

/-- Every actually realized adjacent pair recurs somewhere on the chosen
source orbit, because its two-letter cylinder is open. -/
theorem pair_on_orbit [TopologicalSpace A] [DiscreteTopology A]
    [ContinuousConstVAdd ℤ X] [AddAction.IsMinimal ℤ X]
    (label : X → A) (hlabel : Continuous label) (x₀ x : X) :
    ∃ k : ℤ, label (k +ᵥ x₀)=label x ∧
      label ((1:ℤ) +ᵥ (k +ᵥ x₀))=label ((1:ℤ) +ᵥ x) := by
  let pair : X → A×A := fun x => (label x,label ((1:ℤ) +ᵥ x))
  have hp : Continuous pair := hlabel.prodMk (hlabel.comp (continuous_const_vadd (1:ℤ)))
  have hu : IsOpen (pair ⁻¹' {pair x}) := hp.isOpen_preimage _ (isOpen_discrete _)
  obtain ⟨k,hk⟩ := (denseRange_vadd ℤ x₀).exists_mem_open hu ⟨x,rfl⟩
  exact ⟨k,Prod.mk.inj hk⟩

/-- Finiteness of ORIGINAL realized adjacent pairs gives one finite
source window containing them all. The bound is an integer sum of the
absolute chosen occurrence positions, not a depth cutoff. -/
theorem finite_orbit_cover [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [ContinuousConstVAdd ℤ X] [AddAction.IsMinimal ℤ X]
    (label : X → A) (hlabel : Continuous label) (x₀ : X) :
    ∃ y : X, ∃ n : ℕ, ∀ x, ∃ (i : ℕ) (hi : i+1 < (sourceWord label n y).length),
      (sourceWord label n y)[i]=label x ∧
      (sourceWord label n y)[i+1]=label ((1:ℤ) +ᵥ x) := by
  classical
  let pair : X → A×A := fun x => (label x,label ((1:ℤ) +ᵥ x))
  let P : Set (A×A) := range pair
  have hex (p : P) : ∃ k : ℤ, pair (k +ᵥ x₀)=p.val := by
    obtain ⟨x,hx⟩ := p.property
    obtain ⟨k,ha,hb⟩ := pair_on_orbit label hlabel x₀ x
    exact ⟨k,(Prod.ext ha hb).trans hx⟩
  choose k hk using hex
  let B : ℤ := ∑ p : P, |k p|
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hb (p : P) : -B ≤ k p ∧ k p ≤ B := by
    have h : |k p| ≤ B := by
      change |k p| ≤ ∑ q : P, |k q|
      exact Finset.single_le_sum (fun q _ => abs_nonneg (k q)) (Finset.mem_univ p)
    exact abs_le.mp h
  let y : X := (-B) +ᵥ x₀
  let n : ℕ := (2*B).toNat+2
  refine ⟨y,n,?_⟩
  intro x
  let p : P := ⟨pair x,mem_range_self x⟩
  let i : ℕ := (k p+B).toNat
  have hi : i+1 < (sourceWord label n y).length := by
    rw [sourceWord_length]
    dsimp [i,n]
    have := hb p
    omega
  have hik : (i:ℤ)-B=k p := by
    dsimp [i]
    have := hb p
    omega
  have hpt : pair (k p +ᵥ x₀)=pair x := hk p
  refine ⟨i,hi,?_,?_⟩
  · rw [sourceWord_getElem label n y i (by omega)]
    have he : (i:ℤ) +ᵥ y=k p +ᵥ x₀ := by
      dsimp [y]
      rw [←add_vadd]
      apply congrArg (fun z : ℤ => z +ᵥ x₀)
      omega
    rw [he]
    exact congrArg Prod.fst hpt
  · rw [sourceWord_getElem label n y (i+1) hi]
    have he : ((i+1:ℕ):ℤ) +ᵥ y=(1:ℤ) +ᵥ (k p +ᵥ x₀) := by
      dsimp [y]
      rw [←add_vadd,←add_vadd]
      apply congrArg (fun z : ℤ => z +ᵥ x₀)
      push_cast
      omega
    rw [he]
    exact congrArg Prod.snd hpt

/-- Original-language realization moves the finite orbit cover into one
ACTUAL substitution iterate, with exact occurrence indices. -/
theorem actual_iterate_cover [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [ContinuousConstVAdd ℤ X] [AddAction.IsMinimal ℤ X]
    (sigma : A → List A) (label : X → A) (hlabel : Continuous label) (x₀ : X)
    (hlegal : ∀ n x, ∃ N a p q,
      substituteIterate sigma N a=p++sourceWord label n x++q) :
    ∃ N a, ∀ x, ∃ (i : ℕ) (hi : i+1 < (substituteIterate sigma N a).length),
      (substituteIterate sigma N a)[i]=label x ∧
      (substituteIterate sigma N a)[i+1]=label ((1:ℤ) +ᵥ x) := by
  obtain ⟨y,n,hcover⟩ := finite_orbit_cover label hlabel x₀
  obtain ⟨N,a,p,q,he⟩ := hlegal n y
  refine ⟨N,a,?_⟩
  have hc : ∀ x, ∃ (i : ℕ) (hi : i+1 < (p++sourceWord label n y++q).length),
      (p++sourceWord label n y++q)[i]=label x ∧
      (p++sourceWord label n y++q)[i+1]=label ((1:ℤ) +ᵥ x) := by
    intro x
    obtain ⟨i,hi,ha,hb⟩ := hcover x
    refine ⟨p.length+i,?_,?_,?_⟩
    · simp only [List.length_append]
      omega
    · rw [List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_right (by omega)]
      simpa using ha
    · rw [List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_right (by omega)]
      simpa [Nat.add_assoc] using hb
  simpa only [he] using hc

/-- If the source uses every original letter, the same actual iterate
also contains every letter. No separate hand-picked patch is assumed. -/
theorem complete_actual_iterate_cover [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [ContinuousConstVAdd ℤ X] [AddAction.IsMinimal ℤ X]
    (sigma : A → List A) (label : X → A) (hlabel : Continuous label) (x₀ : X)
    (hsurj : Function.Surjective label)
    (hlegal : ∀ n x, ∃ N a p q,
      substituteIterate sigma N a=p++sourceWord label n x++q) :
    ∃ N a,
      (∀ b, ∃ (i : ℕ) (hi : i < (substituteIterate sigma N a).length),
        (substituteIterate sigma N a)[i]=b) ∧
      (∀ x, ∃ (i : ℕ) (hi : i+1 < (substituteIterate sigma N a).length),
        (substituteIterate sigma N a)[i]=label x ∧
        (substituteIterate sigma N a)[i+1]=label ((1:ℤ) +ᵥ x)) := by
  obtain ⟨N,a,hcover⟩ := actual_iterate_cover sigma label hlabel x₀ hlegal
  refine ⟨N,a,?_,hcover⟩
  intro b
  obtain ⟨x,hx⟩ := hsurj b
  obtain ⟨i,hi,ha,hb⟩ := hcover x
  exact ⟨i,by omega,ha.trans hx⟩

#print axioms sourceWord_length
#print axioms sourceWord_getElem
#print axioms pair_on_orbit
#print axioms finite_orbit_cover
#print axioms actual_iterate_cover
#print axioms complete_actual_iterate_cover
end MinimalSourceCoverPatch
