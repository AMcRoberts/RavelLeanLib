import Foundations.Substitutions.Evolution.FaceOracleProof

/-! # The oracle view is exactly the CA view

The CA view: the state of the universe at a level is a field over every
site and face. One tick applies one directive to the whole field at once.
Each site reads the previous field only at itself and at the sites reached
by subtracting partial sums of the previous columns, so the rule is local
and reads only the causal past.

The oracle view: evaluate the final field at one site by descent, never
building it elsewhere.

`history_eq`: the CA history is the compiled oracle program, column for
column and value for value. `ca_exact`: with the seed's boundary test,
the CA history at every site is the fully unfolded evolution.
-/

namespace Foundations.Substitutions.Evolution.FaceOracle

variable {n : Nat}

/-- The state of the universe at one level: for each site and face, the
first seed hit, with its occurrence path. -/
abbrev Field (n : Nat) := Vec n → Fin n → Option (Hit n)

/-- The local tick at one site for one directive word: read the previous
field at the site, or skip the whole subword and move to the site below it. -/
def tickAt (col : Fin n → Vec n) (F : Field n) (p : Vec n → Bool) (x : Vec n) (k : Nat) :
    List (Fin n) → Option (Hit n)
  | [] => none
  | i :: w => if p (minus x (col i)) then (F x i).map (Hit.enter k)
      else tickAt col F p (minus x (col i)) (k+1) w

/-- One synchronous tick: new columns and the new field at every site. -/
def step (p : Vec n → Bool) (s : Rule n) (st : (Fin n → Vec n) × Field n) :
    (Fin n → Vec n) × Field n :=
  (fun i => width st.1 (s i), fun x i => tickAt st.1 st.2 p x 0 (s i))

/-- The CA history from the seed through a chronological list of directives. -/
def history (p : Vec n → Bool) (seq : List (Rule n)) : (Fin n → Vec n) × Field n :=
  seq.foldl (fun st s => step p s st) ((base n).col, (base n).read p)

theorem seek_eq (P : Program n) (p : Vec n → Bool) :
    ∀ (w : List (Fin n)) (x : Vec n) (k : Nat), seek P p x k w = tickAt P.col (P.read p) p x k w
  | [], _, _ => rfl
  | i :: w, x, k => by
    simp only [seek, tickAt, cache_eq]
    by_cases h : p (minus x (P.col i)) = true
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
      exact seek_eq P p w _ _

theorem step_eq (P : Program n) (p : Vec n → Bool) (s : Rule n) :
    step p s (P.col, P.read p) = ((extend P s).col, (extend P s).read p) := by
  refine Prod.ext ?_ ?_
  · funext i
    simp only [step, extend, cache_eq]
  · funext x i
    exact (seek_eq P p (s i) x 0).symm

theorem foldl_eq (p : Vec n → Bool) :
    ∀ (seq : List (Rule n)) (P : Program n),
      seq.foldl (fun st s => step p s st) (P.col, P.read p) =
        ((seq.foldl extend P).col, (seq.foldl extend P).read p)
  | [], _ => rfl
  | s :: seq, P => by
    rw [List.foldl_cons, List.foldl_cons, step_eq]
    exact foldl_eq p seq (extend P s)

/-- The CA history is the compiled oracle program. -/
theorem history_eq (p : Vec n → Bool) (seq : List (Rule n)) :
    history p seq = ((compile n seq).col, (compile n seq).read p) :=
  foldl_eq p seq (base n)

/-- The CA history read through the seed's face test is the fully
unfolded evolution at every site and face. -/
theorem ca_exact (seq : List (Rule n)) (I : Seed n) (h : I.closed = true) (x : Vec n) (i : Fin n) :
    (if I.below x || !(I.below (minus x ((history I.below seq).1 i))) then none
      else ((history I.below seq).2 x i).filter fun a => I.face a.origin a.kind) =
    (if I.below x then none else (scan I.below x (unfolded n seq i)).filter
      (fun a => I.face a.origin a.kind)) := by
  rw [history_eq]
  exact checked_observe seq I h x i

/-! ## Locality and causality of the tick -/

/-- The sites a tick reads at one site. -/
def reads (col : Fin n → Vec n) (x : Vec n) : List (Fin n) → List (Vec n)
  | [] => []
  | i :: w => x :: reads col (minus x (col i)) w

/-- A tick at one site depends on the previous field only at the sites it reads. -/
theorem tick_local (col : Fin n → Vec n) (F G : Field n) (p : Vec n → Bool) :
    ∀ (w : List (Fin n)) (x : Vec n) (k : Nat),
      (∀ y ∈ reads col x w, ∀ j, F y j = G y j) → tickAt col F p x k w = tickAt col G p x k w
  | [], _, _, _ => rfl
  | i :: w, x, k, agree => by
    simp only [tickAt]
    have here := agree x (List.mem_cons_self ..) i
    have rest : ∀ y ∈ reads col (minus x (col i)) w, ∀ j, F y j = G y j :=
      fun y hy => agree y (List.mem_cons_of_mem _ hy)
    rw [here, tick_local col F G p w _ (k+1) rest]

/-- With nonnegative columns every site a tick reads is in the causal past. -/
theorem reads_prior {col : Fin n → Vec n} (nn : ∀ i j, 0 ≤ col i j) :
    ∀ (w : List (Fin n)) (x y : Vec n), y ∈ reads col x w → prior y x
  | [], _, _, h => absurd h (List.not_mem_nil)
  | i :: w, x, y, h => by
    rcases List.mem_cons.mp h with e | tail
    · rw [e]
      exact fun _ => Int.le_refl _
    · have up := reads_prior nn w _ y tail
      intro j
      have hj := up j
      have c := nn i j
      change y j ≤ x j - col i j at hj
      omega

theorem width_nonneg {col : Fin n → Vec n} (nn : ∀ i j, 0 ≤ col i j) (w : List (Fin n)) (j : Fin n) :
    0 ≤ width col w j := by
  unfold width
  induction w with
  | nil => exact Int.le_refl 0
  | cons a w ih =>
    rw [List.map_cons, List.sum_cons]
    exact Int.add_nonneg (nn a j) ih

/-- Every column of the CA history is nonnegative. -/
theorem history_nonneg (p : Vec n → Bool) (seq : List (Rule n)) :
    ∀ i j, 0 ≤ (history p seq).1 i j := by
  rw [history_eq]
  suffices h : ∀ (seq : List (Rule n)) (P : Program n), (∀ i j, 0 ≤ P.col i j) →
      ∀ i j, 0 ≤ (seq.foldl extend P).col i j from
    h seq (base n) fun i j => by
      change 0 ≤ unit i j
      unfold unit
      split
      · exact Int.le_of_lt Int.one_pos
      · exact Int.le_refl 0
  intro seq
  induction seq with
  | nil => exact fun P h => h
  | cons s seq ih =>
    intro P h
    rw [List.foldl_cons]
    apply ih
    intro i j
    simp only [extend, cache_eq]
    exact width_nonneg h (s i) j

/-- The CA is causal: at every tick each site reads only its causal past. -/
theorem tick_causal (p : Vec n → Bool) (seq : List (Rule n)) (s : Rule n) (x y : Vec n) (i : Fin n)
    (h : y ∈ reads (history p seq).1 x (s i)) : prior y x :=
  reads_prior (history_nonneg p seq) (s i) x y h

/-- Run further directives on the field at a cut. The columns are fixed
by the shared history, independently of interventions on face values. -/
def advance (p : Vec n → Bool) (past : List (Rule n)) :
    List (Rule n) → Field n → Field n
  | [], F => F
  | s :: rest, F => advance p (past ++ [s]) rest (step p s ((history p past).1, F)).2

theorem advance_history (p : Vec n → Bool) (past future : List (Rule n)) :
    advance p past future (history p past).2 = (history p (past ++ future)).2 := by
  induction future generalizing past with
  | nil => rw [advance, List.append_nil]
  | cons s rest ih =>
    have hs : history p (past ++ [s]) = step p s (history p past) := by
      rw [history, List.foldl_append]
      rfl
    rw [advance]
    change advance p (past ++ [s]) rest (step p s (history p past)).2 = _
    rw [← hs, ih, List.append_assoc, List.singleton_append]

theorem advance_local (p : Vec n → Bool) (past future : List (Rule n))
    (F G : Field n) (x : Vec n) (h : ∀ z, prior z x → F z = G z) :
    advance p past future F x = advance p past future G x := by
  induction future generalizing past F G with
  | nil => exact h x (fun _ => Int.le_refl _)
  | cons s rest ih =>
    rw [advance, advance]
    apply ih
    intro z hz
    funext i
    apply tick_local
    intro y hy j
    have yz := tick_causal p past s z y i hy
    exact congrFun (h y (fun a => Int.le_trans (yz a) (hz a))) j

open scoped Classical

/-- Commit the actual future face values only at x. All occurrence
indices are retained. -/
noncomputable def commitAt (p : Vec n → Bool) (past future : List (Rule n)) (x : Vec n)
    (F : Field n) : Field n := fun z => if z = x then advance p past future F x else F z

theorem advance_remote (p : Vec n → Bool) (past future : List (Rule n))
    (q : Vec n → Bool) (before after : List (Rule n)) {x y : Vec n}
    (h : ¬ prior y x) (F : Field n) :
    advance p past future (commitAt q before after y F) x = advance p past future F x := by
  apply advance_local
  intro z hz
  exact if_neg (fun e : z = y => h (e ▸ hz))

/-- Two independently chosen local refinements commute on every input
field whenever their addresses are incomparable. -/
theorem commitAt_commute (p : Vec n → Bool) (past future : List (Rule n))
    (q : Vec n → Bool) (before after : List (Rule n)) {x y : Vec n}
    (xy : ¬ prior x y) (yx : ¬ prior y x) (F : Field n) :
    commitAt p past future x (commitAt q before after y F) =
    commitAt q before after y (commitAt p past future x F) := by
  have ne : x ≠ y := fun e => xy (e ▸ fun _ => Int.le_refl _)
  funext z
  by_cases zx : z = x
  · subst z
    simp only [commitAt, if_neg ne]
    exact advance_remote p past future q before after yx F
  by_cases zy : z = y
  · subst z
    simp only [commitAt, if_neg zx]
    exact (advance_remote q before after p past future xy F).symm
  simp only [commitAt, if_neg zx, if_neg zy]

end Foundations.Substitutions.Evolution.FaceOracle
