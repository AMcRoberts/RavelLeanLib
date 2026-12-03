import Mathlib
import Foundations.Substitutions.Dynamics.BalancedPair
import Foundations.Substitutions.Dynamics.BalancedPairEnumeration
import Foundations.Substitutions.Dynamics.TileReduce

/-!
# Obstructions to coincidence for arbitrary substitutions

Two general mechanisms, stated for an arbitrary substitution `σ : A → List A` (no family hypothesis):

* `no_coincidence_of_symmetry` — if `σ` commutes with a letter permutation `τ` without fixed letters,
  the balanced pair `(w, τ w)` never reaches a coincidence under the offspring relation
  `BalancedChild σ`.
* `no_coincidence_of_factor` — if `π : A → B` is a letter-merging map with `σ' ∘ π = map π ∘ σ`
  (`σ'` on `B`) and the image pair `(π u, π v)` never reaches a coincidence under `σ'`, then neither
  does `(u, v)` under `σ`.

The second rests on the refinement lemma `reducePair_map`: applying a letter map to a balanced pair
refines its earliest-cut decomposition, i.e. `reducePair (π X) (π Y)` is the concatenation of the
`reducePair (π c.1) (π c.2)` over the components `c` of `reducePair X Y`.
-/

namespace Foundations.Substitutions.Dynamics.CoincidenceObstruction

open Foundations Foundations.WordSubstitution Foundations.Substitutions.Dynamics
  Foundations.Substitutions.Dynamics.BalancedEnumeration
  Foundations.Substitutions.Dynamics.TileAlignment

section reduce

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem go_acc : ∀ (us vs curU curV : List A) (acc : List (List A × List A)),
    reducePair.go us vs curU curV acc = acc.reverse ++ reducePair.go us vs curU curV [] := by
  intro us
  induction us with
  | nil => intro vs curU curV acc; cases vs <;> simp [reducePair.go]
  | cons a us ih =>
    intro vs curU curV acc
    cases vs with
    | nil => simp [reducePair.go]
    | cons b vs =>
      simp only [reducePair.go]
      by_cases hp : parikh (curU ++ [a]) = parikh (curV ++ [b])
      · rw [if_pos hp, if_pos hp]
        have h1 := ih vs [] [] ((curU ++ [a], curV ++ [b]) :: acc)
        have h2 := ih vs [] [] [(curU ++ [a], curV ++ [b])]
        rw [h1, h2]
        simp
      · rw [if_neg hp, if_neg hp, ih vs (curU ++ [a]) (curV ++ [b]) acc]

theorem go_append : ∀ (us vs X Y curU curV : List A) (acc : List (List A × List A)),
    us.length = vs.length → CurOk curU curV →
    ParikhEquivalent (curU ++ us) (curV ++ vs) →
    reducePair.go (us ++ X) (vs ++ Y) curU curV acc =
      reducePair.go X Y [] [] (reducePair.go us vs curU curV acc).reverse := by
  intro us
  induction us with
  | nil =>
    intro vs X Y curU curV acc hl hcur hbal
    have hvs : vs = [] := List.length_eq_zero_iff.1 (by simpa using hl.symm)
    subst hvs
    have hcn : curU = [] ∧ curV = [] := by
      rcases hcur with h | ⟨_, hne⟩
      · exact h
      · exfalso; apply hne; simpa [ParikhEquivalent] using hbal
    obtain ⟨rfl, rfl⟩ := hcn
    simp [reducePair.go]
  | cons a us ih =>
    intro vs X Y curU curV acc hl hcur hbal
    cases vs with
    | nil => simp at hl
    | cons b vs =>
      have hl' : us.length = vs.length := by simpa using hl
      simp only [List.cons_append, reducePair.go]
      by_cases hp : parikh (curU ++ [a]) = parikh (curV ++ [b])
      · rw [if_pos hp, if_pos hp]
        have hbal' : ParikhEquivalent ([] ++ us) ([] ++ vs) := by
          unfold ParikhEquivalent at hbal ⊢
          have h1 : parikh (curU ++ a :: us) = parikh (curU ++ [a]) + parikh us := by
            have e : curU ++ a :: us = (curU ++ [a]) ++ us := by simp
            funext x
            simp only [parikh, Pi.add_apply]
            rw [e, List.count_append]
          have h2 : parikh (curV ++ b :: vs) = parikh (curV ++ [b]) + parikh vs := by
            have e : curV ++ b :: vs = (curV ++ [b]) ++ vs := by simp
            funext x
            simp only [parikh, Pi.add_apply]
            rw [e, List.count_append]
          rw [h1, h2, hp] at hbal
          funext x
          have := congrFun hbal x
          simp only [Pi.add_apply] at this
          simpa using Nat.add_left_cancel this
        exact ih vs X Y [] [] ((curU ++ [a], curV ++ [b]) :: acc) hl' (Or.inl ⟨rfl, rfl⟩) hbal'
      · rw [if_neg hp, if_neg hp]
        exact ih vs X Y (curU ++ [a]) (curV ++ [b]) acc hl' (Or.inr ⟨by simp, hp⟩)
          (by simpa [ParikhEquivalent] using hbal)

theorem reducePair_append (c1 c2 X Y : List A) (hb : ParikhEquivalent c1 c2) :
    reducePair (c1 ++ X) (c2 ++ Y) = reducePair c1 c2 ++ reducePair X Y := by
  have hl : c1.length = c2.length := (List.perm_iff_count.mpr (fun a => congrFun hb a)).length_eq
  unfold reducePair
  rw [go_append c1 c2 X Y [] [] [] hl (Or.inl ⟨rfl, rfl⟩) (by simpa using hb)]
  rw [go_acc X Y [] [] _]
  simp

@[simp] theorem reducePair_nil : reducePair ([] : List A) [] = [] := by
  simp [reducePair, reducePair.go]

/-- A map of words that commutes with concatenation and preserves balance refines the decomposition. -/
theorem reducePair_image {B : Type*} [Fintype B] [DecidableEq B] (F : List A → List B)
    (hF : ∀ x y, F (x ++ y) = F x ++ F y) (hF0 : F [] = [])
    (hbal : ∀ x y, ParikhEquivalent x y → ParikhEquivalent (F x) (F y)) :
    ∀ (L : List (List A × List A)), (∀ c ∈ L, ParikhEquivalent c.1 c.2) →
      reducePair (F (L.map Prod.fst).flatten) (F (L.map Prod.snd).flatten) =
        L.flatMap (fun c => reducePair (F c.1) (F c.2)) := by
  intro L
  induction L with
  | nil => intro _; simp [hF0]
  | cons c L ih =>
    intro hL
    have hc := hL c (List.mem_cons_self ..)
    simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, hF]
    rw [reducePair_append _ _ _ _ (hbal _ _ hc), ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))]

theorem parikhEquivalent_flatMap {B : Type*} (g : A → List B) [Fintype B] [DecidableEq B]
    {u v : List A} (h : ParikhEquivalent u v) : ParikhEquivalent (u.flatMap g) (v.flatMap g) := by
  have hperm : u.Perm v := List.perm_iff_count.mpr (fun a => congrFun h a)
  have := List.Perm.flatMap_right g hperm
  exact funext (fun a => this.count_eq a)

theorem parikhEquivalent_map {B : Type*} (π : A → B) [Fintype B] [DecidableEq B]
    {u v : List A} (h : ParikhEquivalent u v) : ParikhEquivalent (u.map π) (v.map π) := by
  have hperm : u.Perm v := List.perm_iff_count.mpr (fun a => congrFun h a)
  have := hperm.map π
  exact funext (fun a => this.count_eq a)

theorem go_nonempty : ∀ (us vs curU curV : List A) (acc : List (List A × List A)),
    (∀ c ∈ acc, c.1 ≠ []) → ∀ c ∈ reducePair.go us vs curU curV acc, c.1 ≠ [] := by
  intro us
  induction us with
  | nil =>
    intro vs curU curV acc hacc c hc
    cases vs <;> simp only [reducePair.go, List.mem_reverse] at hc <;> exact hacc c hc
  | cons a us ih =>
    intro vs curU curV acc hacc c hc
    cases vs with
    | nil => simp only [reducePair.go, List.mem_reverse] at hc; exact hacc c hc
    | cons b vs =>
      simp only [reducePair.go] at hc
      by_cases hp : parikh (curU ++ [a]) = parikh (curV ++ [b])
      · rw [if_pos hp] at hc
        refine ih vs [] [] _ ?_ c hc
        intro d hd
        rcases List.mem_cons.1 hd with rfl | hd
        · simp
        · exact hacc d hd
      · rw [if_neg hp] at hc
        exact ih vs _ _ acc hacc c hc

theorem reducePair_nonempty (U V : List A) : ∀ c ∈ reducePair U V, c.1 ≠ [] := by
  intro c hc
  exact go_nonempty U V [] [] [] (by simp) c hc

end reduce

/-! ## Mechanism 1: a symmetry without fixed letters -/

section symmetry

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem go_tau (τ : A → A) :
    ∀ (us curU curV : List A) (acc : List (List A × List A)),
      curV = curU.map τ → (∀ c ∈ acc, c.2 = c.1.map τ) →
      ∀ c ∈ reducePair.go us (us.map τ) curU curV acc, c.2 = c.1.map τ := by
  intro us
  induction us with
  | nil =>
    intro curU curV acc _ hacc c hc
    simp only [List.map_nil, reducePair.go, List.mem_reverse] at hc
    exact hacc c hc
  | cons a us ih =>
    intro curU curV acc hcur hacc c hc
    simp only [List.map_cons, reducePair.go] at hc
    by_cases hp : parikh (curU ++ [a]) = parikh (curV ++ [τ a])
    · rw [if_pos hp] at hc
      refine ih [] [] _ rfl ?_ c hc
      intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · simp [hcur]
      · exact hacc d hd
    · rw [if_neg hp] at hc
      exact ih (curU ++ [a]) (curV ++ [τ a]) acc (by simp [hcur]) hacc c hc

theorem reducePair_tau (τ : A → A) (x : List A) :
    ∀ c ∈ reducePair x (x.map τ), c.2 = c.1.map τ := by
  intro c hc
  exact go_tau τ x [] [] [] rfl (by simp) c hc

theorem substituteWord_map_tau (σ : Substitution A) (τ : A → A)
    (hcomm : ∀ a, σ (τ a) = (σ a).map τ) (w : List A) :
    substituteWord σ (w.map τ) = (substituteWord σ w).map τ := by
  induction w with
  | nil => simp [substituteWord]
  | cons a w ih =>
    simp only [substituteWord, List.map_cons, List.flatMap_cons, List.map_append, hcomm] at ih ⊢
    rw [ih]

/-- **Symmetry obstruction.**  If `σ` commutes with a letter map `τ` having no fixed letter, the
pair `(w, τ w)` never reaches a coincidence. -/
theorem no_coincidence_of_symmetry (σ : Substitution A) (τ : A → A)
    (hcomm : ∀ a, σ (τ a) = (σ a).map τ) (hfree : ∀ a, τ a ≠ a) (w : List A) :
    ¬ ReachesCoincidence σ (w, w.map τ) := by
  have key : ∀ q, Relation.ReflTransGen (BalancedChild σ) (w, w.map τ) q → q.2 = q.1.map τ := by
    intro q hq
    induction hq with
    | refl => rfl
    | @tail b c _ hstep ih =>
      unfold BalancedChild at hstep
      rw [ih, substituteWord_map_tau σ τ hcomm] at hstep
      exact reducePair_tau τ _ c hstep
  rintro ⟨q, hq, a, rfl⟩
  have := key _ hq
  simp at this
  exact hfree a this.symm

end symmetry

/-! ## The method's own law, and what it excludes

A *law* is only a predicate on substitutions.  The obstruction analysis needs one structural fact about
the incidence matrix `M` of `σ`: it acts irreducibly on `ℚ^A`.  That is recorded as `InternalLaw`; a
provided law is usable exactly when it covers `InternalLaw` (`SubstLaw.Covers`), which is checked
separately and never assumed inline. -/

section law

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- A law on substitutions over `A` is only a predicate. -/
abbrev SubstLaw (A : Type*) := Substitution A → Prop

/-- `provided` covers `required`. -/
def SubstLaw.Covers (provided required : SubstLaw A) : Prop :=
  ∀ σ, provided σ → required σ

/-- Rational incidence matrix: column `b` is the Parikh vector of `σ b`. -/
def incQ (σ : Substitution A) : Matrix A A ℚ := fun a b => ((σ b).count a : ℚ)

/-- Push-forward of coordinates along a letter map. -/
def pushMat {B : Type*} [Fintype B] [DecidableEq B] (π : A → B) : Matrix B A ℚ :=
  fun c a => if π a = c then 1 else 0

theorem count_map_eq_sum {B : Type*} [DecidableEq B] (π : A → B) (c : B) (l : List A) :
    ((l.map π).count c : ℚ) = ∑ a, (if π a = c then (1 : ℚ) else 0) * (l.count a : ℚ) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.count_cons, Nat.cast_add, ih, mul_add, Finset.sum_add_distrib]
    congr 1
    simp [beq_iff_eq]

/-- A letter-merging map intertwines the incidence matrices. -/
theorem pushMat_intertwines {B : Type*} [Fintype B] [DecidableEq B]
    (σ : Substitution A) (σ' : Substitution B) (π : A → B)
    (hπ : ∀ a, σ' (π a) = (σ a).map π) :
    pushMat π * incQ σ = incQ σ' * pushMat π := by
  ext c b
  simp only [Matrix.mul_apply, pushMat, incQ]
  rw [Finset.sum_eq_single (π b)]
  · simp [hπ, count_map_eq_sum π c (σ b)]
  · intro d _ hd
    simp [Ne.symm hd]
  · simp

/-! ### The derivation: an obstruction produces a proper invariant subspace -/

/-- A subspace of `ℚ^A` invariant under the incidence matrix of `σ`. -/
def InvariantSub (σ : Substitution A) (W : Submodule ℚ (A → ℚ)) : Prop :=
  ∀ v ∈ W, (incQ σ).mulVec v ∈ W

/-- **Derivation 1.** A non-injective letter-merging factor of `σ` yields a proper nonzero invariant
subspace of the incidence matrix (the kernel of the push-forward). -/
theorem factor_gives_invariant_subspace {B : Type*} [Fintype B] [DecidableEq B]
    (σ : Substitution A) (σ' : Substitution B) (π : A → B)
    (hπ : ∀ a, σ' (π a) = (σ a).map π) {a a' : A} (hne : a ≠ a') (hπeq : π a = π a') :
    ∃ W : Submodule ℚ (A → ℚ), InvariantSub σ W ∧ W ≠ ⊥ ∧ W ≠ ⊤ := by
  have hI := pushMat_intertwines σ σ' π hπ
  refine ⟨LinearMap.ker (pushMat π).mulVecLin, ?_, ?_, ?_⟩
  · intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, hI, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  · intro h
    have hmem : (Pi.single a (1 : ℚ) - Pi.single a' (1 : ℚ) : A → ℚ) ∈ LinearMap.ker (pushMat π).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub]
      funext c
      simp [Matrix.mulVec_single, pushMat, hπeq]
    rw [h, Submodule.mem_bot] at hmem
    have := congrFun hmem a
    simp [Pi.single_apply, hne] at this
  · intro h
    have hmem : (Pi.single a (1 : ℚ) : A → ℚ) ∈ LinearMap.ker (pushMat π).mulVecLin := by
      rw [h]; trivial
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hmem
    have := congrFun hmem (π a)
    simp [Matrix.mulVec_single, pushMat] at this

/-- **Derivation 2.** A fixed-point-moving letter permutation commuting with `σ` yields a proper
nonzero invariant subspace (the fixed space of the permutation matrix, which contains the all-ones
vector). -/
theorem symmetry_gives_invariant_subspace (σ : Substitution A) (τ : Equiv.Perm A)
    (hcomm : ∀ a, σ (τ a) = (σ a).map τ) {a : A} (ha : τ a ≠ a) :
    ∃ W : Submodule ℚ (A → ℚ), InvariantSub σ W ∧ W ≠ ⊥ ∧ W ≠ ⊤ := by
  have hI := pushMat_intertwines σ σ τ hcomm
  refine ⟨LinearMap.ker ((pushMat τ).mulVecLin - LinearMap.id), ?_, ?_, ?_⟩
  · intro v hv
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.mulVecLin_apply, LinearMap.id_apply, sub_eq_zero] at hv ⊢
    rw [Matrix.mulVec_mulVec, hI, ← Matrix.mulVec_mulVec, hv]
  · intro h
    have hmem : (fun _ => (1 : ℚ) : A → ℚ) ∈ LinearMap.ker ((pushMat τ).mulVecLin - LinearMap.id) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.mulVecLin_apply, LinearMap.id_apply]
      funext c
      simp only [Matrix.mulVec, dotProduct, pushMat, Pi.sub_apply, mul_one, Pi.zero_apply]
      rw [Finset.sum_eq_single (τ.symm c)]
      · simp
      · intro b _ hb
        have : τ b ≠ c := fun hh => hb (by rw [← hh]; simp)
        simp [this]
      · simp
    rw [h, Submodule.mem_bot] at hmem
    have := congrFun hmem a
    simp at this
  · intro h
    have hmem : (Pi.single a (1 : ℚ) : A → ℚ) ∈ LinearMap.ker ((pushMat τ).mulVecLin - LinearMap.id) := by
      rw [h]; trivial
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.mulVecLin_apply, LinearMap.id_apply] at hmem
    have := congrFun hmem (τ a)
    simp [Matrix.mulVec_single, pushMat, Pi.single_apply, ha] at this

/-- **The derived law.**  Not stipulated: it is the exact negation of what the two derivations above
output.  A substitution is in the derived law when the construction never produces a proper nonzero
invariant rational subspace of its incidence matrix. -/
def DerivedLaw : SubstLaw A := fun σ =>
  ¬ ∃ W : Submodule ℚ (A → ℚ), InvariantSub σ W ∧ W ≠ ⊥ ∧ W ≠ ⊤

/-- Under the derived law no letter-merging factor identifies two letters. -/
theorem factor_injective_of_derivedLaw {B : Type*} [Fintype B] [DecidableEq B]
    {σ : Substitution A} (hσ : DerivedLaw σ) (σ' : Substitution B) (π : A → B)
    (hπ : ∀ a, σ' (π a) = (σ a).map π) : Function.Injective π := by
  intro a a' h
  by_contra hne
  exact hσ (factor_gives_invariant_subspace σ σ' π hπ hne h)

/-- Under the derived law every letter permutation commuting with `σ` is the identity. -/
theorem symmetry_trivial_of_derivedLaw {σ : Substitution A} (hσ : DerivedLaw σ)
    (τ : Equiv.Perm A) (hcomm : ∀ a, σ (τ a) = (σ a).map τ) : ∀ a, τ a = a := by
  intro a
  by_contra ha
  exact hσ (symmetry_gives_invariant_subspace σ τ hcomm ha)

/-- Combined with the symmetry obstruction: a substitution in the derived law has no balanced pair
`(w, τ w)` that is blocked by a fixed-point-free symmetry, because no such symmetry exists. -/
theorem no_fixed_point_free_symmetry_of_derivedLaw {σ : Substitution A} (hσ : DerivedLaw σ)
    [Nonempty A] (τ : Equiv.Perm A) (hcomm : ∀ a, σ (τ a) = (σ a).map τ)
    (hfree : ∀ a, τ a ≠ a) : False := by
  obtain ⟨a⟩ := ‹Nonempty A›
  exact hfree a (symmetry_trivial_of_derivedLaw hσ τ hcomm a)

end law

/-! ## Mechanism 2: a letter-merging factor -/

section factor

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem substituteWord_map_factor (σ : Substitution A) (σ' : Substitution B) (π : A → B)
    (hπ : ∀ a, σ' (π a) = (σ a).map π) (w : List A) :
    substituteWord σ' (w.map π) = (substituteWord σ w).map π := by
  induction w with
  | nil => simp [substituteWord]
  | cons a w ih =>
    simp only [substituteWord, List.map_cons, List.flatMap_cons, List.map_append, hπ] at ih ⊢
    rw [ih]

/-- Concatenations of nonempty balanced pairs that never reach a coincidence. -/
def Blk (σ' : Substitution B) (p : List B × List B) : Prop :=
  ∃ L : List (List B × List B),
    (∀ r ∈ L, ¬ ReachesCoincidence σ' r ∧ ParikhEquivalent r.1 r.2 ∧ r.1 ≠ []) ∧
    p = ((L.map Prod.fst).flatten, (L.map Prod.snd).flatten)

theorem bad_child {σ' : Substitution B} {p q : List B × List B}
    (hp : ¬ ReachesCoincidence σ' p) (h : BalancedChild σ' p q) : ¬ ReachesCoincidence σ' q :=
  fun ⟨r, hr, hc⟩ => hp ⟨r, Relation.ReflTransGen.head h hr, hc⟩

theorem blk_child (σ : Substitution A) (σ' : Substitution B) (π : A → B)
    (hπ : ∀ a, σ' (π a) = (σ a).map π) (p : List A × List A)
    (hbal : ParikhEquivalent p.1 p.2) (hb : Blk σ' (p.1.map π, p.2.map π))
    {q : List A × List A} (hq : BalancedChild σ p q) :
    ParikhEquivalent q.1 q.2 ∧ Blk σ' (q.1.map π, q.2.map π) := by
  have hXY : ParikhEquivalent (substituteWord σ p.1) (substituteWord σ p.2) :=
    ParikhEquivalent.substituteWord σ hbal
  obtain ⟨hs1, hs2, hs3⟩ := reducePair_spec (substituteWord σ p.1) (substituteWord σ p.2) hXY
  have hq' : q ∈ reducePair (substituteWord σ p.1) (substituteWord σ p.2) := hq
  have hqbal := hs3 q hq'
  refine ⟨hqbal, ?_⟩
  obtain ⟨L, hL, hpL⟩ := hb
  have hp1 : p.1.map π = (L.map Prod.fst).flatten := congrArg Prod.fst hpL
  have hp2 : p.2.map π = (L.map Prod.snd).flatten := congrArg Prod.snd hpL
  have hLbal : ∀ c ∈ L, ParikhEquivalent c.1 c.2 := fun c hc => (hL c hc).2.1
  -- identity from the pieces `L`
  have I1 := reducePair_image (fun w => w.flatMap σ')
    (fun x y => List.flatMap_append) rfl (fun x y h => parikhEquivalent_flatMap σ' h) L hLbal
  -- identity from the components of `reducePair X Y`
  have I2 := reducePair_image (List.map π) (fun x y => List.map_append) rfl
    (fun x y h => parikhEquivalent_map π h) _ hs3
  rw [hs1, hs2] at I2
  have hX : (substituteWord σ p.1).map π = ((L.map Prod.fst).flatten).flatMap σ' := by
    rw [← hp1]; exact (substituteWord_map_factor σ σ' π hπ p.1).symm
  have hY : (substituteWord σ p.2).map π = ((L.map Prod.snd).flatten).flatMap σ' := by
    rw [← hp2]; exact (substituteWord_map_factor σ σ' π hπ p.2).symm
  rw [hX, hY] at I2
  have hπq : ParikhEquivalent (q.1.map π) (q.2.map π) := parikhEquivalent_map π hqbal
  obtain ⟨t1, t2, t3⟩ := reducePair_spec (q.1.map π) (q.2.map π) hπq
  refine ⟨reducePair (q.1.map π) (q.2.map π), ?_, ?_⟩
  · intro x hx
    have hxK : x ∈ ((reducePair (substituteWord σ p.1) (substituteWord σ p.2)).flatMap
        (fun c => reducePair (c.1.map π) (c.2.map π))) :=
      List.mem_flatMap.2 ⟨q, hq', hx⟩
    rw [← I2, I1] at hxK
    obtain ⟨r, hr, hxr⟩ := List.mem_flatMap.1 hxK
    have hchild : BalancedChild σ' r x := hxr
    exact ⟨bad_child (hL r hr).1 hchild, t3 x hx, reducePair_nonempty _ _ x hx⟩
  · simp [t1, t2]

/-- **Factor obstruction.**  If `π` is a letter-merging map from `σ` to `σ'` and the image pair of a
balanced pair never reaches a coincidence under `σ'`, then the pair never reaches a coincidence under
`σ`. -/
theorem no_coincidence_of_factor (σ : Substitution A) (σ' : Substitution B) (π : A → B)
    (hπ : ∀ a, σ' (π a) = (σ a).map π) {u v : List A} (hbal : ParikhEquivalent u v) (hu : u ≠ [])
    (h : ¬ ReachesCoincidence σ' (u.map π, v.map π)) : ¬ ReachesCoincidence σ (u, v) := by
  have key : ∀ q, Relation.ReflTransGen (BalancedChild σ) (u, v) q →
      ParikhEquivalent q.1 q.2 ∧ Blk σ' (q.1.map π, q.2.map π) := by
    intro q hq
    induction hq with
    | refl =>
      refine ⟨hbal, [(u.map π, v.map π)], ?_, by simp⟩
      intro r hr
      rw [List.mem_singleton] at hr
      subst hr
      exact ⟨h, parikhEquivalent_map π hbal, by simpa using hu⟩
    | @tail b c _ hstep ih =>
      exact blk_child σ σ' π hπ b ih.1 ih.2 hstep
  rintro ⟨q, hq, a, rfl⟩
  obtain ⟨_, L, hL, hpL⟩ := key _ hq
  simp only [List.map_cons, List.map_nil, Prod.mk.injEq] at hpL
  obtain ⟨h1, h2⟩ := hpL
  match L, hL, h1, h2 with
  | [], _, h1, _ => simp at h1
  | [r], hL, h1, h2 =>
    simp at h1 h2
    exact (hL r (by simp)).1 ⟨r, Relation.ReflTransGen.refl, π a, Prod.ext h1.symm h2.symm⟩
  | r :: r' :: L', hL, h1, _ =>
    have hr := (hL r (by simp)).2.2
    have hr' := (hL r' (by simp)).2.2
    have := congrArg List.length h1
    simp at this
    have h1pos : 0 < r.1.length := List.length_pos_iff.2 hr
    have h2pos : 0 < r'.1.length := List.length_pos_iff.2 hr'
    omega

end factor

/-! ## A unit-modulus eigenvalue does NOT by itself block coincidence

If all images begin with the same letter, every pair of nonempty words reaches a coincidence in one
step (the first components agree).  The substitution `0 ↦ 001, 1 ↦ 011` has incidence matrix
`[[2,1],[1,2]]` with the eigenvalue `1`, so a unit-modulus eigenvalue cannot be what blocks coincidence;
the empirical "unit root ⇒ unresolved" holds only among substitutions with a finite balanced-pair graph. -/

section head

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem reducePair_cons_cons (c : A) (x y : List A) :
    reducePair (c :: x) (c :: y) = ([c], [c]) :: reducePair x y := by
  have h := reducePair_append [c] [c] x y rfl
  simpa [reducePair, reducePair.go, parikh] using h

/-- **Common head letter.**  If every image starts with the same letter `c`, every pair of nonempty
words reaches a coincidence (in one step). -/
theorem reaches_of_common_head (σ : Substitution A) (c : A) (hhead : ∀ a, ∃ t, σ a = c :: t)
    {u v : List A} (hu : u ≠ []) (hv : v ≠ []) : ReachesCoincidence σ (u, v) := by
  obtain ⟨a, u', rfl⟩ := List.exists_cons_of_ne_nil hu
  obtain ⟨b, v', rfl⟩ := List.exists_cons_of_ne_nil hv
  obtain ⟨t, ht⟩ := hhead a
  obtain ⟨s, hs⟩ := hhead b
  refine ⟨([c], [c]), Relation.ReflTransGen.single ?_, c, rfl⟩
  show ([c], [c]) ∈ reducePair (substituteWord σ (a :: u')) (substituteWord σ (b :: v'))
  simp only [substituteWord, List.flatMap_cons, ht, hs, List.cons_append]
  rw [reducePair_cons_cons]
  exact List.mem_cons_self ..

/-- The explicit substitution `0 ↦ 001`, `1 ↦ 011`. -/
def headExample : Substitution (Fin 2) := fun a => if a = 0 then [0, 0, 1] else [0, 1, 1]

theorem headExample_eigenvalue_one :
    ∃ v : Fin 2 → ℚ, v ≠ 0 ∧ (incQ headExample).mulVec v = v := by
  refine ⟨![1, -1], ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp at this
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, incQ, headExample, Fin.sum_univ_two] <;> norm_num

/-- A unit-modulus eigenvalue and yet every pair of nonempty words reaches a coincidence. -/
theorem unit_eigenvalue_does_not_block :
    (∃ v : Fin 2 → ℚ, v ≠ 0 ∧ (incQ headExample).mulVec v = v) ∧
      ∀ u v : List (Fin 2), u ≠ [] → v ≠ [] → ReachesCoincidence headExample (u, v) := by
  refine ⟨headExample_eigenvalue_one, fun u v hu hv => ?_⟩
  refine reaches_of_common_head headExample 0 ?_ hu hv
  intro a
  fin_cases a
  · exact ⟨[0, 1], rfl⟩
  · exact ⟨[1, 1], rfl⟩

end head

/-! ## Closed families: the executable form of every obstruction -/

section family

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- **Soundness of closed families.**  A set of pairs closed under offspring and containing no
coincidence consists of pairs that never reach a coincidence. -/
theorem no_coincidence_of_closed_family (σ : Substitution A) (S : Set (List A × List A))
    (hclosed : ∀ p ∈ S, ∀ q, BalancedChild σ p q → q ∈ S)
    (hnc : ∀ p ∈ S, ¬ IsCoincidence p) : ∀ p ∈ S, ¬ ReachesCoincidence σ p := by
  rintro p hp ⟨q, hq, hc⟩
  have : q ∈ S := by
    clear hc
    induction hq with
    | refl => exact hp
    | tail _ hstep ih => exact hclosed _ ih _ hstep
  exact hnc q this hc

/-- Decidable check: every offspring of every listed pair is listed, and no listed pair is a
coincidence. -/
def closedFamilyCheck (σ : Substitution A) (L : List (List A × List A)) : Bool :=
  L.all fun p =>
    (reducePair (substituteWord σ p.1) (substituteWord σ p.2)).all (fun q => decide (q ∈ L)) &&
    !(match p with | ([a], [b]) => decide (a = b) | _ => false)

theorem closedFamilyCheck_sound (σ : Substitution A) (L : List (List A × List A))
    (h : closedFamilyCheck σ L = true) : ∀ p ∈ L, ¬ ReachesCoincidence σ p := by
  apply no_coincidence_of_closed_family σ {p | p ∈ L}
  · intro p hp q hq
    have := List.all_eq_true.1 h p hp
    simp only [Bool.and_eq_true] at this
    exact of_decide_eq_true (List.all_eq_true.1 this.1 q hq)
  · intro p hp hc
    obtain ⟨a, rfl⟩ := hc
    have := List.all_eq_true.1 h _ hp
    simp [closedFamilyCheck] at this

end family

/-! ## The two-letter cores that have no letter symmetry, certified by closed families -/

section cores

/-- `0 ↦ 10`, `1 ↦ 0011` (incidence polynomial `x(x-3)`). -/
def coreA : Substitution (Fin 2) := ![[1, 0], [0, 0, 1, 1]]

def familyA : List (List (Fin 2) × List (Fin 2)) :=
  [([0, 1], [1, 0]), ([1, 0, 0], [0, 0, 1]), ([0, 1, 1], [1, 1, 0]), ([0, 0, 1, 1], [1, 0, 1, 0]),
   ([1, 0, 1, 0], [0, 0, 1, 1]), ([1, 0], [0, 1]), ([0, 0, 1], [1, 0, 0]), ([1, 1, 0], [0, 1, 1])]

theorem coreA_certified : closedFamilyCheck coreA familyA = true := by decide

/-- No balanced pair of the family `familyA` ever reaches a coincidence under `0 ↦ 10, 1 ↦ 0011`. -/
theorem coreA_no_coincidence : ∀ p ∈ familyA, ¬ ReachesCoincidence coreA p :=
  closedFamilyCheck_sound coreA familyA coreA_certified

/-- `0 ↦ 1`, `1 ↦ 010` (incidence polynomial `x² - x - 2`). -/
def coreB : Substitution (Fin 2) := ![[1], [0, 1, 0]]

def familyB : List (List (Fin 2) × List (Fin 2)) := [([0, 1], [1, 0]), ([1, 0], [0, 1])]

theorem coreB_certified : closedFamilyCheck coreB familyB = true := by decide

theorem coreB_no_coincidence : ∀ p ∈ familyB, ¬ ReachesCoincidence coreB p :=
  closedFamilyCheck_sound coreB familyB coreB_certified

/-- `core A` with the two letters exchanged: `0 ↦ 1100`, `1 ↦ 01`. -/
def coreA' : Substitution (Fin 2) := ![[1, 1, 0, 0], [0, 1]]

def familyA' : List (List (Fin 2) × List (Fin 2)) :=
  [([0, 1], [1, 0]), ([0, 1, 1], [1, 1, 0]), ([1, 0, 0], [0, 0, 1]), ([1, 1, 0, 0], [0, 1, 0, 1]),
   ([0, 1, 0, 1], [1, 1, 0, 0]), ([1, 0], [0, 1]), ([1, 1, 0], [0, 1, 1]), ([0, 0, 1], [1, 0, 0])]

theorem coreA'_certified : closedFamilyCheck coreA' familyA' = true := by decide

theorem coreA'_no_coincidence : ∀ p ∈ familyA', ¬ ReachesCoincidence coreA' p :=
  closedFamilyCheck_sound coreA' familyA' coreA'_certified

/-- `0 ↦ 10`, `1 ↦ 2`, `2 ↦ 102` (incidence polynomial `x²(x-2)`, three letters).  The seed `(01,10)` goes to
`(A, B)` with `A = 102`, `B = 210`; `σ A = B A`, `σ B = A B` (Thue–Morse on the blocks `A, B`), and `A`, `B` differ
at every position, so the strands never agree. -/
def coreC : Substitution (Fin 3) := ![[1, 0], [2], [1, 0, 2]]

def familyC : List (List (Fin 3) × List (Fin 3)) :=
  [([0, 1], [1, 0]), ([1, 0, 2], [2, 1, 0]), ([2, 1, 0], [1, 0, 2])]

theorem coreC_certified : closedFamilyCheck coreC familyC = true := by decide

theorem coreC_no_coincidence : ∀ p ∈ familyC, ¬ ReachesCoincidence coreC p :=
  closedFamilyCheck_sound coreC familyC coreC_certified

end cores

/-! ## Word level: substitution preserves conjugacy (rotation pairs) -/

section conj

variable {A : Type*}

/-- Substituting a rotation of `u` is a rotation of the substituted word, by the length of the
substituted prefix.  So the family of rotation pairs `(u, rot_k u)` is invariant under `σ`. -/
theorem substituteWord_rotate (σ : Substitution A) (u : List A) (k : ℕ) (hk : k ≤ u.length) :
    substituteWord σ (u.rotate k) =
      (substituteWord σ u).rotate (substituteWord σ (u.take k)).length := by
  have h1 : substituteWord σ u = substituteWord σ (u.take k) ++ substituteWord σ (u.drop k) := by
    rw [← substituteWord_append, List.take_append_drop]
  rw [List.rotate_eq_drop_append_take hk, substituteWord_append, h1,
    List.rotate_eq_drop_append_take (by simp)]
  simp

end conj

/-! ## Partial head letter: a subset of letters whose images share a first letter -/

section partialhead

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- **Partial common head.**  If the images of `a` and `b` both begin with the letter `c`, then any pair of words
beginning with `a` and with `b` reaches a coincidence in one step (the first components agree).  This
generalizes `reaches_of_common_head`, which needs the condition for every letter. -/
theorem reaches_of_head_pair (σ : Substitution A) (c : A) {a b : A} {u v : List A}
    (ha : ∃ t, σ a = c :: t) (hb : ∃ t, σ b = c :: t) :
    ReachesCoincidence σ (a :: u, b :: v) := by
  obtain ⟨t, ht⟩ := ha
  obtain ⟨s, hs⟩ := hb
  refine ⟨([c], [c]), Relation.ReflTransGen.single ?_, c, rfl⟩
  show ([c], [c]) ∈ reducePair (substituteWord σ (a :: u)) (substituteWord σ (b :: v))
  simp only [substituteWord, List.flatMap_cons, ht, hs, List.cons_append]
  rw [reducePair_cons_cons]
  exact List.mem_cons_self ..

end partialhead

/-! ## The one statement behind every obstruction: invariant sets are exactly the unresolved pairs -/

section maximal

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- A set of pairs is an *obstruction* when it is closed under offspring and contains no coincidence. -/
def IsObstruction (σ : Substitution A) (S : Set (List A × List A)) : Prop :=
  (∀ p ∈ S, ∀ q, BalancedChild σ p q → q ∈ S) ∧ ∀ p ∈ S, ¬ IsCoincidence p

/-- The pairs that never reach a coincidence form an obstruction. -/
theorem unresolved_isObstruction (σ : Substitution A) :
    IsObstruction σ {p | ¬ ReachesCoincidence σ p} := by
  refine ⟨fun p hp q hq hr => hp ?_, fun p hp hc => hp ⟨p, Relation.ReflTransGen.refl, hc⟩⟩
  obtain ⟨r, hr, hc⟩ := hr
  exact ⟨r, Relation.ReflTransGen.head hq hr, hc⟩

/-- **Characterization.**  A pair never reaches a coincidence iff it lies in some obstruction; the
unresolved pairs are the largest obstruction.  Every mechanism (letter symmetry, letter-merging
factor, closed finite family, a cone of the fibre invariant under the cocycle) is one way of
exhibiting an obstruction, and each is a special case of this single statement. -/
theorem not_reaches_iff_mem_obstruction (σ : Substitution A) (p : List A × List A) :
    ¬ ReachesCoincidence σ p ↔ ∃ S, IsObstruction σ S ∧ p ∈ S := by
  constructor
  · intro h; exact ⟨_, unresolved_isObstruction σ, h⟩
  · rintro ⟨S, hS, hp⟩
    exact no_coincidence_of_closed_family σ S hS.1 hS.2 p hp

/-- Resolution of every pair of a set is the absence of an obstruction inside it. -/
theorem resolved_iff_no_obstruction (σ : Substitution A) (T : Set (List A × List A)) :
    (∀ p ∈ T, ReachesCoincidence σ p) ↔ ∀ S, IsObstruction σ S → ∀ p ∈ S, p ∉ T := by
  constructor
  · intro h S hS p hp hpT
    exact (not_reaches_iff_mem_obstruction σ p).2 ⟨S, hS, hp⟩ (h p hpT)
  · intro h p hp
    by_contra hn
    obtain ⟨S, hS, hpS⟩ := (not_reaches_iff_mem_obstruction σ p).1 hn
    exact h S hS p hpS hp

end maximal

end Foundations.Substitutions.Dynamics.CoincidenceObstruction

#print axioms Foundations.Substitutions.Dynamics.CoincidenceObstruction.resolved_iff_no_obstruction
