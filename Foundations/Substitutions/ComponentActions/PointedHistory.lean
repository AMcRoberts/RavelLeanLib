-- Directly maintained Lean proof of actual pointed-word histories.
import Foundations.Substitutions.Dynamics.ProperReturnProcess
namespace Foundations.Substitutions.ComponentActions.PointedHistory
open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics.ProperReturnProcess
variable {A : Type*} [Fintype A] [DecidableEq A]

structure MarkedWord (A : Type*) where
  pre : List A
  label : A
  post : List A

def MarkedWord.full (s : MarkedWord A) : List A := s.pre ++ s.label :: s.post
def MarkedWord.prefix (s : MarkedWord A) : Coord A := word s.pre
def MarkedWord.edge (s : MarkedWord A) (I : Input A)
    (i : Fin (I.substitution s.label).length) : Edge I := ⟨s.label, i⟩
def MarkedWord.descend (s : MarkedWord A) (I : Input A)
    (i : Fin (I.substitution s.label).length) : MarkedWord A where
  pre := substituteWord I.substitution s.pre ++ (I.substitution s.label).take i.val
  label := (I.substitution s.label).get i
  post := (I.substitution s.label).drop (i.val + 1) ++ substituteWord I.substitution s.post

omit [Fintype A] [DecidableEq A] in
theorem descend_full (I : Input A) (s : MarkedWord A)
    (i : Fin (I.substitution s.label).length) :
    (s.descend I i).full = substituteWord I.substitution s.full := by
  have hs := List.take_append_drop (i.val + 1) (I.substitution s.label)
  rw [List.take_succ_eq_append_getElem i.isLt] at hs
  have hsplit : (I.substitution s.label).take i.val ++
      (I.substitution s.label).get i :: (I.substitution s.label).drop (i.val + 1) =
      I.substitution s.label := by
    simpa only [List.get_eq_getElem, List.append_assoc, List.singleton_append] using hs
  simp only [MarkedWord.full, MarkedWord.descend, substituteWord_append]
  change (substituteWord I.substitution s.pre ++ (I.substitution s.label).take i.val) ++
      (I.substitution s.label).get i ::
        ((I.substitution s.label).drop (i.val + 1) ++ substituteWord I.substitution s.post) =
    substituteWord I.substitution s.pre ++
      (I.substitution s.label ++ substituteWord I.substitution s.post)
  simpa only [List.append_assoc, List.cons_append] using
    congrArg (fun w => substituteWord I.substitution s.pre ++ w ++ substituteWord I.substitution s.post) hsplit

theorem descend_prefix (I : Input A) (s : MarkedWord A)
    (i : Fin (I.substitution s.label).length) :
    (s.descend I i).prefix = act I s.prefix + (s.edge I i).digit I := by
  change word (substituteWord I.substitution s.pre ++ (I.substitution s.label).take i.val) = _
  rw [word_append, word_substitute]
  rfl

inductive LegalHistory (I : Input A) : MarkedWord A → List (Edge I) → MarkedWord A → Prop
  | nil (s : MarkedWord A) : LegalHistory I s [] s
  | cons (s : MarkedWord A) (i : Fin (I.substitution s.label).length)
      {es : List (Edge I)} {t : MarkedWord A}
      (h : LegalHistory I (s.descend I i) es t) :
      LegalHistory I s (s.edge I i :: es) t

def run (I : Input A) (s : MarkedWord A) : List (Edge I) → Option (MarkedWord A)
  | [] => some s
  | e :: es =>
      if h : s.label = e.source then
        run I (s.descend I ⟨e.position.val, by simpa only [h] using e.position.isLt⟩) es
      else none

omit [Fintype A] in
theorem run_append (I : Input A) (u v : List (Edge I)) (s : MarkedWord A) :
    run I s (u ++ v) = (run I s u).bind (fun t => run I t v) := by
  induction u generalizing s with
  | nil => rfl
  | cons e u ih =>
      by_cases h : s.label = e.source
      · simp only [List.cons_append, run, dif_pos h, Option.bind_some]
        exact ih _
      · simp only [List.cons_append, run, dif_neg h, Option.bind_none]

omit [Fintype A] in
theorem LegalHistory.run_some (I : Input A) {s t : MarkedWord A}
    {es : List (Edge I)} (h : LegalHistory I s es t) : run I s es = some t := by
  induction h with
  | nil s => rfl
  | @cons s i es t h ih =>
      simp only [run]
      split
      · exact ih
      · rename_i hne
        exact False.elim (hne rfl)

omit [Fintype A] [DecidableEq A] in
theorem LegalHistory.source_legal (I : Input A) {s t : MarkedWord A}
    {es : List (Edge I)} (h : LegalHistory I s es t) :
    Legal I s.label es t.label := by
  induction h with
  | nil s => exact Legal.nil s.label
  | @cons s i es t h ih => exact Legal.cons (s.edge I i) ih

omit [Fintype A] [DecidableEq A] in
theorem reconstruct_every_source_history (I : Input A) {a b : A}
    {es : List (Edge I)} (h : Legal I a es b) (s : MarkedWord A)
    (source : s.label = a) :
    ∃ t, LegalHistory I s es t ∧ t.label = b := by
  induction h generalizing s with
  | nil a => exact ⟨s, LegalHistory.nil s, source⟩
  | @cons e es b h ih =>
      let i : Fin (I.substitution s.label).length :=
        ⟨e.position.val, by simpa only [source] using e.position.isLt⟩
      have he : s.edge I i = e := by
        rcases e with ⟨a, position⟩
        dsimp at source
        subst a
        rfl
      have hl : (s.descend I i).label = e.target I := by rw [← he]; rfl
      obtain ⟨t, ht, hb⟩ := ih (s.descend I i) hl
      refine ⟨t, ?_, hb⟩
      simpa only [he] using LegalHistory.cons s i ht

theorem run_covers_every_source_history (I : Input A) {a b : A}
    {es : List (Edge I)} (h : Legal I a es b) (s : MarkedWord A)
    (source : s.label = a) :
    ∃ t, run I s es = some t ∧ t.label = b := by
  obtain ⟨t, ht, hb⟩ := reconstruct_every_source_history I h s source
  exact ⟨t, ht.run_some I, hb⟩

structure StateModel (I : Input A) (S : Type*) where
  observe : MarkedWord A → S
  advance : S → S
  commute : ∀ (s : MarkedWord A) (i : Fin (I.substitution s.label).length),
    observe (s.descend I i) = advance (observe s)

theorem StateModel.history (I : Input A) {S : Type*} (M : StateModel I S)
    {s t : MarkedWord A} {es : List (Edge I)} (h : LegalHistory I s es t) :
    M.observe t = M.advance^[es.length] (M.observe s) := by
  induction h with
  | nil s => rfl
  | @cons s i es t h ih =>
      rw [ih, M.commute]
      simp only [List.length_cons, Function.iterate_succ_apply]

omit [Fintype A] [DecidableEq A] in
theorem LegalHistory.full_word (I : Input A) {s t : MarkedWord A}
    {es : List (Edge I)} (h : LegalHistory I s es t) :
    t.full = (substituteWord I.substitution)^[es.length] s.full := by
  induction h with
  | nil s => rfl
  | @cons s i es t h ih =>
      rw [ih, descend_full]
      simp only [List.length_cons, Function.iterate_succ_apply]

theorem LegalHistory.prefix_formula (I : Input A) {s t : MarkedWord A}
    {es : List (Edge I)} (h : LegalHistory I s es t) :
    t.prefix = value I es.reverse + iterate I es.length s.prefix := by
  induction h with
  | nil s => simp
  | @cons s i es t h ih =>
      rw [ih, descend_prefix, iterate_add, iterate_act_right]
      simp only [List.reverse_cons, value_append, List.length_reverse, List.length_cons]
      have hone : value I [s.edge I i] = (s.edge I i).digit I := by
        simp [value, act_zero]
      rw [hone]
      abel

theorem LegalHistory.paired_prefix_formula (I : Input A)
    {s t u v : MarkedWord A} {es fs : List (Edge I)}
    (left : LegalHistory I s es t) (right : LegalHistory I u fs v)
    (lengths : es.length = fs.length) :
    t.prefix - v.prefix = displacement I es.reverse fs.reverse +
      iterate I es.length (s.prefix - u.prefix) := by
  rw [left.prefix_formula I, right.prefix_formula I, ← lengths]
  unfold displacement
  rw [iterate_sub]
  abel

theorem paired_forward_is_actual_displacement (I : Input A)
    (ps : List (PairedStep I)) :
    pairedForwardValue I ps =
      displacement I (ps.map Prod.fst).reverse (ps.map Prod.snd).reverse := by
  rw [pairedForwardValue_reverse, pairedValue_eq_displacement]
  simp only [List.map_reverse]

theorem LegalHistory.actual_contact_formula (I : Input A)
    {s t u v : MarkedWord A} (ps : List (PairedStep I))
    (left : LegalHistory I s (ps.map Prod.fst) t)
    (right : LegalHistory I u (ps.map Prod.snd) v) :
    t.prefix - v.prefix = pairedForwardValue I ps +
      iterate I ps.length (s.prefix - u.prefix) := by
  have h := left.paired_prefix_formula I right (by simp)
  simpa only [List.length_map, ← paired_forward_is_actual_displacement] using h

def singleton (a : A) : MarkedWord A := ⟨[], a, []⟩

theorem realize_every_phase_history (I : Input A) (R : List (List A))
    {s t : PhaseContact I R} {es : List (PhaseContactStep I R)}
    (h : PhaseContactLegal I R s es t) :
    ∃ l r : MarkedWord A,
      LegalHistory I (singleton (s.endpoints I R).1)
        ((es.map (PhaseContactStep.projected I R)).map Prod.fst) l ∧
      LegalHistory I (singleton (s.endpoints I R).2)
        ((es.map (PhaseContactStep.projected I R)).map Prod.snd) r ∧
      l.label = (t.endpoints I R).1 ∧ r.label = (t.endpoints I R).2 ∧
      l.prefix - r.prefix = phaseHistoryValue I R es ∧
      t.contact = l.prefix - r.prefix + iterate I es.length s.contact := by
  have hp := (h.projected I R).projections I
  obtain ⟨l, hl, hlabel⟩ := reconstruct_every_source_history I hp.1
    (singleton (s.endpoints I R).1) rfl
  obtain ⟨r, hr, hrlabel⟩ := reconstruct_every_source_history I hp.2
    (singleton (s.endpoints I R).2) rfl
  have hv := hl.actual_contact_formula I (es.map (PhaseContactStep.projected I R)) hr
  have hz : (singleton (s.endpoints I R).1).prefix -
      (singleton (s.endpoints I R).2).prefix = 0 := by
    simp [singleton, MarkedWord.prefix]
  rw [hz, iterate_zero_vector, add_zero] at hv
  have hprefix : l.prefix - r.prefix = phaseHistoryValue I R es :=
    hv.trans (phaseHistoryValue_projected I R es).symm
  refine ⟨l, r, hl, hr, hlabel, hrlabel, hprefix, ?_⟩
  rw [h.contact_formula I R, ← hprefix]

def fibInput : Input (Fin 2) := ⟨![[0,1],[0]]⟩
def fibStart : MarkedWord (Fin 2) := ⟨[],0,[]⟩
def fibFirst : MarkedWord (Fin 2) := fibStart.descend fibInput ⟨1, by decide⟩
def fibSecond : MarkedWord (Fin 2) := fibFirst.descend fibInput ⟨0, by decide⟩
def fibEdges : List (Edge fibInput) :=
  [fibStart.edge fibInput ⟨1, by decide⟩, fibFirst.edge fibInput ⟨0, by decide⟩]
theorem fib_actual_prefix : fibSecond.pre = [0,1] := by decide
theorem fib_chronological_prefix : fibSecond.prefix = value fibInput fibEdges.reverse := by
  have h : LegalHistory fibInput fibStart fibEdges fibSecond :=
    LegalHistory.cons fibStart ⟨1, by decide⟩
      (LegalHistory.cons fibFirst ⟨0, by decide⟩ (LegalHistory.nil fibSecond))
  simpa [fibStart, MarkedWord.prefix, word_nil, iterate_zero_vector] using h.prefix_formula fibInput
theorem fib_backward_fold_differs : fibSecond.prefix ≠ value fibInput fibEdges := by
  intro h
  have hv := congrFun h (1 : Fin 2)
  norm_num [fibSecond, fibFirst, fibStart, fibEdges, fibInput,
    MarkedWord.prefix, MarkedWord.descend, MarkedWord.edge,
    word, parikh, value, Edge.digit, Edge.prefix, act, incidence,
    Fin.sum_univ_two] at hv
#eval fibSecond.pre
#eval (run fibInput fibStart fibEdges).map fun s => (s.pre, s.label, s.post)
#print axioms LegalHistory.full_word
#print axioms LegalHistory.prefix_formula
#print axioms LegalHistory.paired_prefix_formula
#print axioms run_covers_every_source_history
#print axioms realize_every_phase_history
#print axioms run_append
end Foundations.Substitutions.ComponentActions.PointedHistory
