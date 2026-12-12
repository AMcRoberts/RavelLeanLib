import Mathlib

/-! Signals crossing cells, refinement by blocks, and cuts.

A cell `u` and a signal `v` that cross become `l u v` and `r u v`. A cut is the list of cells and
signals it meets, read from left to right; moving it over one crossing replaces `u, v` by
`r u v, l u v`. The final state does not depend on the order in which the cut is moved. If the
crossing respects products, blocks of cells and blocks of signals cross as single ones. -/

namespace Foundations.Substitutions.Evolution

variable {U V : Type*}

section Pass

variable (l : U → V → U) (r : U → V → V)

/-- A signal passes a list of cells. -/
def pass : List U → V → List U × V
  | [], v => ([],v)
  | u :: us, v => (l u v :: (pass us (r u v)).1,(pass us (r u v)).2)

/-- Signals pass one after another. -/
def passAll : List U → List V → List U × List V
  | us, [] => (us,[])
  | us, v :: vs => ((passAll (pass l r us v).1 vs).1,(pass l r us v).2 :: (passAll (pass l r us v).1 vs).2)

theorem pass_append (us us' : List U) (v : V) :
    pass l r (us ++ us') v = ((pass l r us v).1 ++ (pass l r us' (pass l r us v).2).1,(pass l r us' (pass l r us v).2).2) := by
  induction us generalizing v with
  | nil => rfl
  | cons u us ih => simp only [List.cons_append,pass,ih]

theorem pass_length (us : List U) (v : V) : (pass l r us v).1.length = us.length := by
  induction us generalizing v with
  | nil => rfl
  | cons u us ih => simp only [pass,List.length_cons,ih]

end Pass

section Cuts

variable (l : U → V → U) (r : U → V → V)

/-- A cut moves over one crossing. -/
inductive Move : List (U ⊕ V) → List (U ⊕ V) → Prop
  | here (u : U) (v : V) (c : List (U ⊕ V)) : Move (.inl u :: .inr v :: c) (.inr (r u v) :: .inl (l u v) :: c)
  | later (a : U ⊕ V) {c d : List (U ⊕ V)} : Move c d → Move (a :: c) (a :: d)

theorem move_diamond {a b c : List (U ⊕ V)} (hb : Move l r a b) (hc : Move l r a c) :
    b = c ∨ ∃ d, Move l r b d ∧ Move l r c d := by
  induction hb generalizing c with
  | here u v w =>
    cases hc with
    | here => exact Or.inl rfl
    | later _ h =>
      cases h with
      | later _ h =>
        rename_i d
        exact Or.inr ⟨_,.later _ (.later _ h),.here u v d⟩
  | later x h ih =>
    cases hc with
    | here u v w =>
      cases h with
      | later _ h =>
        rename_i d
        exact Or.inr ⟨_,.here u v d,.later _ (.later _ h)⟩
    | later _ h' =>
      rcases ih h' with e | ⟨d,h₁,h₂⟩
      · exact Or.inl (by rw [e])
      · exact Or.inr ⟨_,.later x h₁,.later x h₂⟩

/-- Two ways of moving a cut can be continued to a common cut. -/
theorem cuts_meet {a b c : List (U ⊕ V)} (hb : Relation.ReflTransGen (Move l r) a b) (hc : Relation.ReflTransGen (Move l r) a c) :
    Relation.Join (Relation.ReflTransGen (Move l r)) b c := by
  refine Relation.church_rosser (fun a b c hb hc => ?_) hb hc
  rcases move_diamond l r hb hc with e | ⟨d,h₁,h₂⟩
  · exact ⟨b,.refl,e ▸ .refl⟩
  · exact ⟨d,.single h₁,.single h₂⟩

/-- The final cut is the same whichever intermediate cut is used. -/
theorem final_cut_unique {a b c : List (U ⊕ V)} (hb : Relation.ReflTransGen (Move l r) a b) (hc : Relation.ReflTransGen (Move l r) a c)
    (eb : ∀ d, ¬ Move l r b d) (ec : ∀ d, ¬ Move l r c d) : b = c := by
  obtain ⟨d,h₁,h₂⟩ := cuts_meet l r hb hc
  have stay {x y : List (U ⊕ V)} (h : Relation.ReflTransGen (Move l r) x y) (e : ∀ d, ¬ Move l r x d) : x = y := by
    cases h.cases_head with
    | inl h => exact h
    | inr h => exact (e _ h.choose_spec.1).elim
  rw [stay h₁ eb,stay h₂ ec]

theorem one_move {G : Type*} [Monoid G] (i : U → G) (j : V → G) (cross : ∀ u v, i u * j v = j (r u v) * i (l u v))
    {a b : List (U ⊕ V)} (m : Move l r a b) : (a.map (Sum.elim i j)).prod = (b.map (Sum.elim i j)).prod := by
  induction m with
  | here u v c => simp only [List.map_cons,Sum.elim_inl,Sum.elim_inr,List.prod_cons,← mul_assoc,cross]
  | later x _ ih => simp only [List.map_cons,List.prod_cons,ih]

/-- The ordered product along a cut does not change, when crossing is commutation in a monoid. -/
theorem product_along_cut {G : Type*} [Monoid G] (i : U → G) (j : V → G) (cross : ∀ u v, i u * j v = j (r u v) * i (l u v))
    {a b : List (U ⊕ V)} (h : Relation.ReflTransGen (Move l r) a b) :
    (a.map (Sum.elim i j)).prod = (b.map (Sum.elim i j)).prod := by
  induction h with
  | refl => rfl
  | tail _ m ih =>
    rw [ih]
    exact one_move l r i j cross m

theorem move_context (p q : List (U ⊕ V)) {a b : List (U ⊕ V)} (m : Move l r a b) : Move l r (p ++ (a ++ q)) (p ++ (b ++ q)) := by
  induction p with
  | nil =>
    induction m with
    | here u v c => exact .here u v (c ++ q)
    | later x _ ih => exact .later x ih
  | cons x p ih => exact .later x ih

/-- A signal passing all cells is a sequence of moves of the cut. The cells are listed from the farthest. -/
theorem pass_moves (us : List U) (v : V) (q : List (U ⊕ V)) :
    Relation.ReflTransGen (Move l r) ((us.reverse.map Sum.inl) ++ (.inr v :: q))
      (.inr (pass l r us v).2 :: (((pass l r us v).1.reverse.map Sum.inl) ++ q)) := by
  induction us generalizing v q with
  | nil => exact .refl
  | cons u us ih =>
    have m := move_context l r (us.reverse.map Sum.inl) [] (Move.here (l := l) (r := r) u v q)
    have t := ih (r u v) (.inl (l u v) :: q)
    simp only [List.append_nil] at m
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.singleton_append,pass]
    exact Relation.ReflTransGen.head m t

/-- Summing over every state of a cut gives the uncut kernel. -/
theorem cut_sum {A B C : Type*} [Fintype B] [DecidableEq B] [DecidableEq C] (f : A → B) (g : B → C) (a : A) (c : C) :
    (∑ b : B, (if f a = b then (1:ℂ) else 0) * (if g b = c then 1 else 0)) = if g (f a) = c then 1 else 0 := by
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hb
    simp [hb.symm]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Cuts

section Blocks

variable [Monoid U] [Monoid V]

/-- The crossing respects products of cells and of signals. -/
structure Pasting (l : U → V → U) (r : U → V → V) : Prop where
  l_one : ∀ v, l 1 v = 1
  r_one : ∀ v, r 1 v = v
  l_mul : ∀ u u' v, l (u*u') v = l u v * l u' (r u v)
  r_mul : ∀ u u' v, r (u*u') v = r u' (r u v)
  l_unit : ∀ u, l u 1 = u
  r_unit : ∀ u, r u 1 = 1
  l_act : ∀ u v v', l u (v*v') = l (l u v) v'
  r_act : ∀ u v v', r u (v*v') = r u v * r (l u v) v'

variable {l : U → V → U} {r : U → V → V}

/-- A block of cells crosses as its product. -/
theorem pass_prod (P : Pasting l r) (us : List U) (v : V) :
    (pass l r us v).1.prod = l us.prod v ∧ (pass l r us v).2 = r us.prod v := by
  induction us generalizing v with
  | nil => simp [pass,P.l_one,P.r_one]
  | cons u us ih =>
    simp only [pass,List.prod_cons,P.l_mul,P.r_mul]
    exact ⟨by rw [(ih _).1],(ih _).2⟩

/-- Refining the cells commutes with passing a signal. -/
theorem pass_blocks (P : Pasting l r) (Bs : List (List U)) (v : V) : ∃ Cs : List (List U),
    Cs.map List.length = Bs.map List.length ∧ (pass l r Bs.flatten v).1 = Cs.flatten ∧
      Cs.map List.prod = (pass l r (Bs.map List.prod) v).1 ∧ (pass l r Bs.flatten v).2 = (pass l r (Bs.map List.prod) v).2 := by
  induction Bs generalizing v with
  | nil => exact ⟨[],rfl,rfl,rfl,rfl⟩
  | cons B Bs ih =>
    obtain ⟨Cs,h₁,h₂,h₃,h₄⟩ := ih (pass l r B v).2
    obtain ⟨p₁,p₂⟩ := pass_prod P B v
    refine ⟨(pass l r B v).1 :: Cs,?_,?_,?_,?_⟩
    · simp [h₁,pass_length]
    · rw [List.flatten_cons,pass_append,h₂,List.flatten_cons]
    · simp only [List.map_cons,pass,p₁,h₃,p₂]
    · rw [List.flatten_cons,pass_append,h₄]
      simp only [List.map_cons,pass,p₂]

theorem pass_act (P : Pasting l r) (us : List U) (v v' : V) :
    pass l r us (v*v') = ((pass l r (pass l r us v).1 v').1,(pass l r us v).2 * (pass l r (pass l r us v).1 v').2) := by
  induction us generalizing v v' with
  | nil => simp [pass]
  | cons u us ih => simp only [pass,P.l_act,P.r_act,ih]

/-- Refining cells and signals together: the fine signals of one block, passing the fine cells, act on the
coarse cells as one coarse signal. The number of fine signals is the length of the block. -/
theorem refinement_square (P : Pasting l r) (Bs : List (List U)) (vs : List V) : ∃ Cs : List (List U),
    Cs.map List.length = Bs.map List.length ∧ (passAll l r Bs.flatten vs).1 = Cs.flatten ∧
      Cs.map List.prod = (pass l r (Bs.map List.prod) vs.prod).1 ∧
      (passAll l r Bs.flatten vs).2.prod = (pass l r (Bs.map List.prod) vs.prod).2 := by
  have unit (us : List U) : pass l r us 1 = (us,1) := by
    induction us with
    | nil => rfl
    | cons u us ih => simp only [pass,P.l_unit,P.r_unit,ih]
  induction vs generalizing Bs with
  | nil => exact ⟨Bs,rfl,rfl,by rw [List.prod_nil,unit],by rw [List.prod_nil,unit]; rfl⟩
  | cons v vs ih =>
    obtain ⟨As,a₁,a₂,a₃,a₄⟩ := pass_blocks P Bs v
    obtain ⟨Cs,c₁,c₂,c₃,c₄⟩ := ih As
    refine ⟨Cs,c₁.trans a₁,?_,?_,?_⟩
    · simp only [passAll]
      rw [a₂]
      exact c₂
    · rw [List.prod_cons,pass_act P,c₃,a₃]
    · simp only [passAll,List.prod_cons]
      rw [a₂,c₄,pass_act P,a₃,a₄]

end Blocks

section Kick

variable {R : Type*} [CommRing R]

/-- A conserved charge and a record that is kicked by the product of the two charges. -/
abbrev Reg (R : Type*) := Multiplicative (R × R)

def mk (x s : R) : Reg R := Multiplicative.ofAdd (x,s)
def charge (u : Reg R) : R := u.toAdd.1
def record (u : Reg R) : R := u.toAdd.2

def kick (u v : Reg R) : Reg R := mk (charge u) (record u + charge u * charge v)
def back (u v : Reg R) : Reg R := mk (charge v) (record v + charge u * charge v)

/-- The kick respects blocks. -/
theorem kick_pasting : Pasting (kick (R := R)) back := by
  constructor <;> intros <;> refine Multiplicative.toAdd.injective (Prod.ext ?_ ?_) <;>
    simp [kick,back,mk,charge,record] <;> ring

theorem kick_invertible : Function.Injective fun p : Reg R × Reg R => (back p.1 p.2,kick p.1 p.2) := by
  rintro ⟨u,v⟩ ⟨u',v'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h₁,h₂⟩ := h
  have a : charge u = charge u' := by simpa [kick,mk,charge] using congrArg (fun z : Reg R => charge z) h₂
  have b : charge v = charge v' := by simpa [back,mk,charge] using congrArg (fun z : Reg R => charge z) h₁
  have c : record u + charge u * charge v = record u' + charge u' * charge v' := by
    simpa [kick,mk,record] using congrArg (fun z : Reg R => record z) h₂
  have d : record v + charge u * charge v = record v' + charge u' * charge v' := by
    simpa [back,mk,record] using congrArg (fun z : Reg R => record z) h₁
  rw [a,b,add_left_inj] at c d
  exact Prod.ext (Multiplicative.toAdd.injective (Prod.ext a c)) (Multiplicative.toAdd.injective (Prod.ext b d))

/-- The exact defect law: the record of a cell responds to the two changes of charge and to their product. -/
theorem defect (x s y t ξ η : R) : record (kick (mk (x+ξ) s) (mk (y+η) t)) - record (kick (mk x s) (mk y t)) =
    x*η + ξ*y + ξ*η := by
  simp [kick,mk,charge,record]
  ring

/-- The record of a signal after cells of charges `xs`. -/
theorem signal_record (us : List (Reg R)) (v : Reg R) :
    charge (pass kick back us v).2 = charge v ∧
      record (pass kick back us v).2 = record v + (us.map charge).sum * charge v := by
  induction us generalizing v with
  | nil => simp [pass]
  | cons u us ih =>
    simp only [pass,List.map_cons,List.sum_cons]
    obtain ⟨a,b⟩ := ih (back u v)
    rw [a,b]
    simp [back,mk,charge,record]
    ring

/-- A signal leaves in each cell its charge times the charge of the cell, and no charge moves. -/
theorem cell_records (us : List (Reg R)) (v : Reg R) :
    (pass kick back us v).1 = us.map fun u => mk (charge u) (record u + charge u * charge v) := by
  induction us generalizing v with
  | nil => rfl
  | cons u us ih =>
    simp only [pass,List.map_cons,ih]
    rfl

end Kick

end Foundations.Substitutions.Evolution
