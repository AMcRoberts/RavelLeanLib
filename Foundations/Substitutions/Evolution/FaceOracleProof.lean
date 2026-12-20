import Foundations.Substitutions.Evolution.FaceOracle

/-! A specification which expands every occurrence down to a unit step.
It does not use the columns or descent procedure from the executable. -/
namespace Foundations.Substitutions.Evolution.FaceOracle

variable {n : Nat}

@[simp] theorem cache_eq {α : Type} (f : Fin n → α) : (cache f).get = f := by
  funext i
  simp [cache,Vector.get]
  rfl

abbrev Leaf (n : Nat) := List Nat × Fin n
abbrev Words (n : Nat) := Fin n → List (Leaf n)

def prepend (k : Nat) (a : Leaf n) : Leaf n := (k :: a.1, a.2)

def expand (W : Words n) (k : Nat) : List (Fin n) → List (Leaf n)
  | [] => []
  | i::w => (W i).map (prepend k) ++ expand W (k+1) w

def unfolded (n : Nat) (seq : List (Rule n)) : Words n :=
  seq.foldl (fun W s i => expand W 0 (s i)) (fun i => [([],i)])

def endpoint (x : Vec n) : List (Leaf n) → Vec n
  | [] => x
  | a::w => endpoint (minus x (unit a.2)) w

def scan (p : Vec n → Bool) (x : Vec n) : List (Leaf n) → Option (Hit n)
  | [] => none
  | a::w =>
    let y := minus x (unit a.2)
    if p y then some ⟨x,a.2,a.1⟩ else scan p y w

def Lower (p : Vec n → Bool) : Prop :=
  ∀ x i, p x = true → p (minus x (unit i)) = true

theorem endpoint_append (x : Vec n) (u v : List (Leaf n)) :
    endpoint x (u ++ v) = endpoint (endpoint x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => simp only [List.cons_append,endpoint,ih]

theorem endpoint_prepend (x : Vec n) (k : Nat) (w : List (Leaf n)) :
    endpoint x (w.map (prepend k)) = endpoint x w := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => simp only [List.map_cons,endpoint,prepend,ih]

theorem stays {p : Vec n → Bool} (hp : Lower p) (x : Vec n)
    (w : List (Leaf n)) (h : p x = true) : p (endpoint x w) = true := by
  induction w generalizing x with
  | nil => exact h
  | cons a w ih => exact ih _ (hp x a.2 h)

theorem scan_some {p : Vec n → Bool} (hp : Lower p) (x : Vec n)
    (w : List (Leaf n)) (h : p x = false) :
    (scan p x w).isSome = p (endpoint x w) := by
  induction w generalizing x with
  | nil => exact h.symm
  | cons a w ih =>
    simp only [scan,endpoint]
    cases e : p (minus x (unit a.2)) with
    | false => simpa [e] using ih _ e
    | true => simp [stays hp _ w e]

theorem scan_prepend (p : Vec n → Bool) (x : Vec n) (k : Nat) (w : List (Leaf n)) :
    scan p x (w.map (prepend k)) = (scan p x w).map (Hit.enter k) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons,scan,prepend]
    split <;> simp [Hit.enter,ih]

theorem scan_append (p : Vec n → Bool) (x : Vec n) (u v : List (Leaf n)) :
    scan p x (u ++ v) = (scan p x u).or (scan p (endpoint x u) v) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
    simp only [List.cons_append,scan,endpoint]
    split
    · rfl
    · apply ih

structure Correct (P : Program n) (W : Words n) : Prop where
  end_eq : ∀ x i, endpoint x (W i) = minus x (P.col i)
  read_eq : ∀ p, Lower p → ∀ x i, p x = false → P.read p x i = scan p x (W i)

variable {P : Program n} {W : Words n}

theorem expanded_end (ok : Correct P W) (x : Vec n) (k : Nat) (w : List (Fin n)) :
    endpoint x (expand W k w) = minus x (width P.col w) := by
  induction w generalizing x k with
  | nil => funext a; simp [endpoint,expand,minus,width]
  | cons i w ih =>
    rw [expand,endpoint_append,endpoint_prepend,ok.end_eq,ih]
    funext a
    simp only [minus,width,List.map_cons,List.sum_cons]
    omega

theorem seek_correct (ok : Correct P W) {p : Vec n → Bool} (hp : Lower p)
    (x : Vec n) (k : Nat) (w : List (Fin n)) (hx : p x = false) :
    seek P p x k w = scan p x (expand W k w) := by
  induction w generalizing x k with
  | nil => rfl
  | cons i w ih =>
    rw [seek,expand,scan_append,endpoint_prepend,ok.end_eq,scan_prepend,cache_eq]
    have has := scan_some hp x (W i) hx
    rw [ok.end_eq] at has
    rw [ok.read_eq p hp x i hx]
    cases e : scan p x (W i) with
    | none =>
      rw [e] at has
      have no : p (minus x (P.col i)) = false := has.symm
      simpa [no,Option.or] using ih (minus x (P.col i)) (k+1) no
    | some a =>
      rw [e] at has
      have yes : p (minus x (P.col i)) = true := has.symm
      simp [yes,Option.or]

theorem extend_correct (ok : Correct P W) (s : Rule n) :
    Correct (extend P s) (fun i => expand W 0 (s i)) := by
  constructor
  · intro x i
    simpa [extend] using expanded_end ok x 0 (s i)
  · intro p hp x i hx
    exact seek_correct ok hp x 0 (s i) hx

theorem compile_correct (seq : List (Rule n)) :
    Correct (compile n seq) (unfolded n seq) := by
  have go (xs : List (Rule n)) (P : Program n) (W : Words n) (ok : Correct P W) :
      Correct (xs.foldl extend P) (xs.foldl (fun V s i => expand V 0 (s i)) W) := by
    induction xs generalizing P W with
    | nil => exact ok
    | cons a xs ih => exact ih _ _ (extend_correct ok a)
  apply go
  constructor
  · intro x i; rfl
  · intro p _ x i _; simp [base,scan]

/-- The seed boundary and the outside-of-box test are both retained. -/
theorem observe_correct (seq : List (Rule n)) (I : Seed n) (h : Lower I.below)
    (x : Vec n) (i : Fin n) :
    observe (compile n seq) I x i =
    (if I.below x then none else (scan I.below x (unfolded n seq i)).filter
      (fun a => I.face a.origin a.kind)) := by
  have ok := compile_correct seq
  unfold observe lookup
  cases hx : I.below x with
  | true => simp
  | false =>
    have has := scan_some h x (unfolded n seq i) hx
    rw [ok.end_eq] at has
    simp only [ok.read_eq _ h x i hx,← has]
    cases scan I.below x (unfolded n seq i) <;> simp

theorem closed_lower (I : Seed n) (h : I.closed = true) : Lower I.below := by
  intro x i hx
  rw [Seed.below,Bool.or_eq_true] at hx
  rcases hx with negative|mem
  · obtain ⟨a,ha,lt⟩ := List.any_eq_true.mp negative
    rw [Seed.below,Bool.or_eq_true]
    left
    refine List.any_eq_true.mpr ⟨a,ha,?_⟩
    have hxneg : x a < 0 := of_decide_eq_true lt
    apply decide_eq_true
    simp only [minus,unit]
    split <;> omega
  · have inside := List.contains_iff_mem.mp mem
    have step := List.all_eq_true.mp (List.all_eq_true.mp h _ inside) i (by simp)
    have e : vector n (coordList x) = x := by
      funext j
      simp [vector,coordList]
    rwa [e] at step

theorem checked_observe (seq : List (Rule n)) (I : Seed n) (h : I.closed = true)
    (x : Vec n) (i : Fin n) :
    observe (compile n seq) I x i =
    (if I.below x then none else (scan I.below x (unfolded n seq i)).filter
      (fun a => I.face a.origin a.kind)) :=
  observe_correct seq I (closed_lower I h) x i

/-- Sites inspected by an expanded word, including the starting vertex. -/
def visits (x : Vec n) : List (Leaf n) → List (Vec n)
  | [] => [x]
  | a::w => x :: visits (minus x (unit a.2)) w

def prior (x y : Vec n) := ∀ i, x i ≤ y i

theorem start_mem (x : Vec n) (w : List (Leaf n)) : x ∈ visits x w := by
  cases w <;> simp [visits]

theorem visits_prior {x y : Vec n} {w : List (Leaf n)} (h : y ∈ visits x w) : prior y x := by
  induction w generalizing x with
  | nil =>
    simp [visits] at h
    subst y
    exact fun _ => Int.le_refl _
  | cons a w ih =>
    rcases List.mem_cons.mp h with eq|tail
    · subst y; exact fun _ => Int.le_refl _
    intro i
    have le := ih tail i
    simp only [minus,unit] at le
    split at le <;> omega

theorem visits_chain {x y z : Vec n} {w : List (Leaf n)}
    (hy : y ∈ visits x w) (hz : z ∈ visits x w) : prior y z ∨ prior z y := by
  induction w generalizing x with
  | nil =>
    simp [visits] at hy
    subst y
    exact .inr (visits_prior hz)
  | cons a w ih =>
    rcases List.mem_cons.mp hy with eq|left
    · subst y; exact .inr (visits_prior hz)
    rcases List.mem_cons.mp hz with eq|right
    · subst z; exact .inl (visits_prior hy)
    exact ih left right

theorem scan_local {I J : Seed n} (box : I.box = J.box) (x : Vec n) (w : List (Leaf n))
    (agree : ∀ y ∈ visits x w, I.below y = J.below y) :
    (scan I.below x w).filter (fun a => I.face a.origin a.kind) =
    (scan J.below x w).filter (fun a => J.face a.origin a.kind) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    have tail : ∀ y ∈ visits (minus x (unit a.2)) w, I.below y = J.below y :=
      fun _ h => agree _ (List.mem_cons_of_mem _ h)
    have here := agree x (start_mem _ _)
    have next := tail _ (start_mem _ _)
    simp only [scan,next]
    split
    · simp [Option.filter,Seed.face,box,here,next]
    · exact ih _ tail

/-- A perturbation confined to one off-path seed cell has no effect
on the returned face, including its entire occurrence path. -/
theorem off_path (seq : List (Rule n)) (x : Vec n) (i : Fin n) (a : Vec n)
    (off : a ∉ visits x (unfolded n seq i)) {I J : Seed n}
    (hi : I.closed = true) (hj : J.closed = true) (box : I.box = J.box)
    (locality : ∀ y, y ≠ a → I.below y = J.below y) :
    observe (compile n seq) I x i = observe (compile n seq) J x i := by
  have agree : ∀ y ∈ visits x (unfolded n seq i), I.below y = J.below y :=
    fun y h => locality y (fun e => off (e ▸ h))
  rw [checked_observe seq I hi,checked_observe seq J hj,agree x (start_mem _ _),
    scan_local box x _ agree]

/-- Two incomparable source bits cannot both affect one passive observation.
A fixed directive is shared across all four interventions. -/
theorem local_separability (seq : List (Rule n)) (x : Vec n) (i : Fin n)
    (a b : Vec n) (ab : ¬ prior a b) (ba : ¬ prior b a)
    (family : Bool → Bool → Seed n)
    (valid : ∀ u v, (family u v).closed = true)
    (same : ∀ u v, (family u v).box = (family false false).box)
    (first : ∀ v y, y ≠ a → (family false v).below y = (family true v).below y)
    (second : ∀ u y, y ≠ b → (family u false).below y = (family u true).below y) :
    let result := fun u v => observe (compile n seq) (family u v) x i
    (∀ v, result false v = result true v) ∨ (∀ u, result u false = result u true) := by
  by_cases onPath : a ∈ visits x (unfolded n seq i)
  · have off : b ∉ visits x (unfolded n seq i) :=
      fun h => (visits_chain onPath h).elim ab ba
    exact .inr fun u => off_path seq x i b off (valid u false) (valid u true)
      ((same u false).trans (same u true).symm) (second u)
  exact .inl fun v => off_path seq x i a onPath (valid false v) (valid true v)
    ((same false v).trans (same true v).symm) (first v)

end Foundations.Substitutions.Evolution.FaceOracle
