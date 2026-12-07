import Foundations.Substitutions.Dynamics.Rotation
import Foundations.Substitutions.Dynamics.OverlapCoincidence

/-!
# Common-matrix S-adic semantics

Formalization of the directive-product and subset-automaton arguments in
Dan Rust's manuscript *Pure discrete spectrum for every directive sequence
of substitutions with a common Pisot matrix*, developed with Claude.

The overlap automaton takes a closed pool as its state type. Its no-trap
input concerns the whole pool, including integer-offset overlaps without
a realized return witness.
-/

namespace PisotSpec.SAdicCommonMatrix

variable {n : ℕ}

/-- The leftmost substitution is applied last to each letter. -/
def product : List (Subst n) → Subst n
  | [] => ⟨fun a => [a]⟩
  | s :: w => Rotation.comp s (product w)

theorem product_mat (M : Matrix (Fin n) (Fin n) ℤ) (w : List (Subst n))
    (common : ∀ s ∈ w, s.mat = M) : (product w).mat = M ^ w.length := by
  induction w with
  | nil =>
    classical
    ext i j
    by_cases e : i = j <;> simp [product, Subst.mat, e, eq_comm]
  | cons s w ih =>
    rw [product, Rotation.comp_mat, common s (by simp), ih (fun t ht => common t (by simp [ht])),
      List.length_cons, pow_succ']

def segment {S : Type*} (directive : ℕ → S) (start len : ℕ) : List S :=
  List.ofFn fun j : Fin len => directive (start + j.val)

theorem segment_product_mat (M : Matrix (Fin n) (Fin n) ℤ) (directive : ℕ → Subst n)
    (common : ∀ j, (directive j).mat = M) (start len : ℕ) :
    (product (segment directive start len)).mat = M ^ len := by
  have h : ∀ t ∈ segment directive start len, t.mat = M := by
    intro t ht
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    exact common (start + j.val)
  simpa [segment] using product_mat M (segment directive start len) h

theorem product_unimodular (M : Matrix (Fin n) (Fin n) ℤ) (w : List (Subst n))
    (common : ∀ s ∈ w, s.mat = M) (unit : IsUnit M.det) :
    IsUnit (product w).mat.det := by
  rw [product_mat M w common, Matrix.det_pow]
  exact unit.pow _

section Automaton

variable {S O : Type*} [Fintype O] [DecidableEq O]
variable (child : S → O → O → Prop)

/-- Descendants under a composition written outermost substitution first. -/
def Desc : List S → O → O → Prop
  | [], x, y => x = y
  | s :: w, x, y => ∃ z, Desc w x z ∧ child s z y

open Classical in
noncomputable def pre (s : S) (bad : Finset O) : Finset O :=
  Finset.univ.filter fun x => ∀ y, child s x y → y ∈ bad

@[simp] theorem mem_pre (s : S) (bad : Finset O) (x : O) :
    x ∈ pre child s bad ↔ ∀ y, child s x y → y ∈ bad := by
  classical
  simp [pre]

noncomputable def run (bad : Finset O) (w : List S) : Finset O :=
  w.foldl (fun b s => pre child s b) bad

theorem run_append (bad : Finset O) (w v : List S) :
    run child bad (w ++ v) = run child (run child bad w) v :=
  List.foldl_append ..

theorem mem_run (bad : Finset O) (w : List S) (x : O) :
    x ∈ run child bad w ↔ ∀ y, Desc child w x y → y ∈ bad := by
  induction w generalizing bad x with
  | nil => simp [run, Desc]
  | cons s w ih =>
    change x ∈ run child (pre child s bad) w ↔
      ∀ y, (∃ z, Desc child w x z ∧ child s z y) → y ∈ bad
    rw [ih]
    constructor
    · rintro h y ⟨z, hz, hy⟩
      exact (mem_pre child s bad z).mp (h z hz) y hy
    · intro h z hz
      exact (mem_pre child s bad z).mpr fun y hy => h y ⟨z, hz, hy⟩

/-- With serial children the empty failure state is absorbing. -/
theorem empty_absorbs (serial : ∀ s x, ∃ y, child s x y) (w : List S) :
    run child ∅ w = ∅ := by
  have reachable (x : O) : ∃ y, Desc child w x y := by
    induction w with
    | nil => exact ⟨x, rfl⟩
    | cons s w ih =>
      obtain ⟨z, hz⟩ := ih
      obtain ⟨y, hy⟩ := serial s z
      exact ⟨y, z, hz, hy⟩
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨y, hy⟩ := reachable x
  exact Finset.notMem_empty y ((mem_run child ∅ w x).mp hx y hy)

/-- Rust's subset argument. A repeated nonempty state would be closed
under the nonempty intervening product. -/
theorem uniform_empty (bad : Finset O) (serial : ∀ s x, ∃ y, child s x y)
    (stays : ∀ s, pre child s bad ⊆ bad)
    (noTrap : ∀ (v : List S), v ≠ [] → ∀ T : Finset O, T.Nonempty → T ⊆ bad →
      ¬ (∀ x ∈ T, ∀ y, Desc child v x y → y ∈ T))
    (w : List S) (long : 2 ^ Fintype.card O ≤ w.length) : run child bad w = ∅ := by
  classical
  have bound (v : List S) : run child bad v ⊆ bad := by
    have stronger (v : List S) (B : Finset O) (hB : B ⊆ bad) : run child B v ⊆ bad := by
      induction v generalizing B with
      | nil => exact hB
      | cons s v ih =>
        apply ih
        intro x hx
        apply stays s
        exact (mem_pre child s bad x).mpr fun y hy => hB ((mem_pre child s B x).mp hx y hy)
    exact stronger v bad (fun _ h => h)
  by_contra h
  let f (i : Fin (w.length + 1)) := run child bad (w.take i.val)
  have nonempty (i : Fin (w.length + 1)) : (f i).Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro empty
    apply h
    calc
      run child bad w = run child (f i) (w.drop i.val) := by
        unfold f
        rw [← run_append, List.take_append_drop]
      _ = ∅ := by rw [empty, empty_absorbs child serial]
  have distinct (i j : Fin (w.length + 1)) (lt : i < j) : f i ≠ f j := by
    intro eq
    let v := (w.take j.val).drop i.val
    have len : 0 < v.length := by
      simp [v, Nat.min_eq_left (show j.val ≤ w.length by omega)]
      omega
    have split : (w.take i.val) ++ v = w.take j.val := by
      unfold v
      convert List.take_append_drop i.val (w.take j.val) using 1
      rw [List.take_take, Nat.min_eq_left (show i.val ≤ j.val from lt.le)]
    have closed : run child (f i) v = f i := by
      calc
        run child (f i) v = f j := by
          change run child (run child bad (w.take i.val)) v = run child bad (w.take j.val)
          rw [← run_append, split]
        _ = f i := eq.symm
    apply noTrap v (by intro e; rw [e] at len; simp at len) (f i) (nonempty i) (bound _)
    intro x hx y hy
    have hmem : x ∈ run child (f i) v := by rwa [closed]
    exact (mem_run child (f i) v x).mp hmem y hy
  have injective : Function.Injective f := by
    intro i j eq
    rcases lt_trichotomy i j with lt | e | lt
    · exact False.elim (distinct i j lt eq)
    · exact e
    · exact False.elim (distinct j i lt eq.symm)
  have sizes := Fintype.card_le_of_injective f injective
  simp only [Fintype.card_fin, Fintype.card_finset] at sizes
  omega

/-- Empty failure set means every start has a coincident descendant. -/
theorem has_coincident_descendant_of_empty (good : O → Prop) (bad : Finset O)
    (spec : ∀ x, x ∈ bad ↔ ¬ good x)
    (w : List S) (empty : run child bad w = ∅) (x : O) :
    ∃ y, Desc child w x y ∧ good y := by
  classical
  by_contra! no
  have hx : x ∈ run child bad w :=
    (mem_run child bad w x).mpr fun y hy => (spec y).mpr (no y hy)
  rw [empty] at hx
  exact Finset.notMem_empty _ hx

/-- Executable failure-set transition when the child lists are given
explicitly. The semantic theorem above is independent of enumeration. -/
def runEnumerated (children : S → O → Finset O) (bad : Finset O) (w : List S) : Finset O :=
  w.foldl (fun b s => Finset.univ.filter fun x => ∀ y ∈ children s x, y ∈ b) bad

theorem runEnumerated_eq (children : S → O → Finset O)
    (spec : ∀ s x y, y ∈ children s x ↔ child s x y) (bad : Finset O) (w : List S) :
    runEnumerated children bad w = run child bad w := by
  induction w generalizing bad with
  | nil => rfl
  | cons s w ih =>
    change runEnumerated children (Finset.univ.filter fun x => ∀ y ∈ children s x, y ∈ bad) w =
      run child (pre child s bad) w
    rw [ih]
    congr 1
    ext x
    simp [spec]

end Automaton

section Geometry

open Subst

variable {S : Type*} (letter : S → Subst n) {β : ℝ} {ell : Fin n → ℝ}

theorem product_length (lengths : ∀ s, (letter s).LengthVec β ell)
    (w : List S) (a : Fin n) :
    Rotation.len ell ((product (w.map letter)).img a) = β ^ w.length * ell a := by
  induction w with
  | nil => simp [product, Rotation.len]
  | cons s w ih =>
    simp only [List.map_cons, product, Rotation.comp, Rotation.len_flatMap]
    have eq : (fun t => Rotation.len ell ((letter s).img t)) = (fun t => β * ell t) :=
      funext ((letter s).img_length (lengths s))
    rw [eq, Rotation.len, List.sum_map_mul_left]
    change β * Rotation.len ell ((product (w.map letter)).img a) = _
    rw [ih, List.length_cons, pow_succ']
    ring

/-- Descending through the directive in the dual order is exactly
subdivision by its literal product substitution. -/
theorem product_child_iff (hb : 0 < β) (positive : ∀ a, 0 < ell a)
    (lengths : ∀ s, (letter s).LengthVec β ell)
    (w : List S) (hn : w ≠ []) (x y : Overlap n) :
    (product (w.map letter)).IsChild (β ^ w.length) ell x y ↔
      Desc (fun s => (letter s).IsChild β ell) w x y := by
  induction w generalizing x y with
  | nil => contradiction
  | cons s w ih =>
    cases w with
    | nil =>
      have p : product (([s] : List S).map letter) = letter s := by
        cases e : letter s
        simp [product, Rotation.comp, e]
      rw [p]
      simp [Desc]
    | cons t v =>
      let w := t :: v
      have hnw : w ≠ [] := by simp [w]
      change (Rotation.comp (letter s) (product (w.map letter))).IsChild
        (β ^ (w.length + 1)) ell x y ↔
          ∃ z, Desc (fun s => (letter s).IsChild β ell) w x z ∧ (letter s).IsChild β ell z y
      rw [pow_succ', Rotation.isChild_iff]
      change Rotation.Piece (fun z => ((product (w.map letter)).img z).flatMap (letter s).img)
        (β * β ^ w.length) ell x y ↔ _
      rw [Rotation.piece_comp _ _ _ _ ell ell
        ((letter s).img_length (lengths s)) hb (fun a => (positive a).le)]
      exact exists_congr fun z =>
        and_congr ((Rotation.isChild_iff _ _ _ _ _).symm.trans (ih hnw x z))
          (Rotation.isChild_iff _ _ _ _ _).symm

variable (pool : Finset (Overlap n))

/-- On a closed finite geometric pool, Rust's automaton certifies
coincidence under the literal product for every directive segment.
The all-offset no-trap assertion is the geometric input. -/
theorem uniform_geometric_coincidence (hb : 0 < β) (positive : ∀ a, 0 < ell a)
    (lengths : ∀ s, (letter s).LengthVec β ell)
    (overlaps : ∀ o ∈ pool, IsOverlap ell o)
    (closed : ∀ s o c, o ∈ pool → (letter s).IsChild β ell o c → c ∈ pool)
    (noTrap : ∀ w : List S, w ≠ [] → ∀ T : Finset (Overlap n),
      T.Nonempty → T ⊆ pool → (∀ x ∈ T, ¬ coincident x) →
      ¬ (∀ x ∈ T, ∀ y, (product (w.map letter)).IsChild (β ^ w.length) ell x y → y ∈ T))
    (w : List S) (long : 2 ^ pool.card ≤ w.length) (o : Overlap n) (ho : o ∈ pool) :
    ∃ c, (product (w.map letter)).IsChild (β ^ w.length) ell o c ∧ coincident c := by
  classical
  let O := {x // x ∈ pool}
  let step (s : S) (x y : O) := (letter s).IsChild β ell x.val y.val
  let bad : Finset O := Finset.univ.filter fun x => ¬ coincident x.val
  have spec (x : O) : x ∈ bad ↔ ¬ coincident x.val := by simp [bad]
  have serial (s : S) (x : O) : ∃ y, step s x y := by
    obtain ⟨y, hy⟩ := Rotation.piece_nonempty (letter s).img β
      (fun a => (positive a).le) ((letter s).img_length (lengths s)) hb
      (positive x.val.1) (positive x.val.2.1) (overlaps x.val x.property)
    have h := (Rotation.isChild_iff _ _ _ _ _).mpr hy
    exact ⟨⟨y, closed s x.val y x.property h⟩, h⟩
  have persists (s : S) : pre step s bad ⊆ bad := by
    intro x hx
    apply (spec x).mpr
    intro same
    obtain ⟨y, hy⟩ := serial s x
    exact (spec y).mp ((mem_pre step s bad x).mp hx y hy)
      (OverlapCoincidence.child_coincident (lengths s) same hy)
  have liftDesc (v : List S) (x : O) (y : Overlap n) :
      Desc (fun s => (letter s).IsChild β ell) v x.val y →
        ∃ z : O, z.val = y ∧ Desc step v x z := by
    induction v generalizing y with
    | nil =>
      intro h
      exact ⟨x, h, rfl⟩
    | cons s v ih =>
      rintro ⟨z, hz, hy⟩
      obtain ⟨z', e, hz'⟩ := ih z hz
      have hy' : (letter s).IsChild β ell z'.val y := by rwa [e]
      exact ⟨⟨y, closed s z'.val y z'.property hy'⟩, rfl, z', hz', hy'⟩
  have forgetDesc (v : List S) (x y : O) : Desc step v x y →
      Desc (fun s => (letter s).IsChild β ell) v x.val y.val := by
    induction v generalizing y with
    | nil => exact fun e => congrArg Subtype.val e
    | cons s v ih =>
      rintro ⟨z, hz, hy⟩
      exact ⟨z.val, ih z hz, hy⟩
  have no (v : List S) (hv : v ≠ []) (T : Finset O) (hT : T.Nonempty) (sub : T ⊆ bad) :
      ¬ (∀ x ∈ T, ∀ y, Desc step v x y → y ∈ T) := by
    intro trap
    let image := T.image Subtype.val
    apply noTrap v hv image (hT.image Subtype.val)
    · intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact y.property
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact (spec y).mp (sub hy)
    · intro x hx y hy
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y', rfl, hd⟩ := liftDesc v x' y ((product_child_iff letter hb positive lengths v hv _ _).mp hy)
      exact Finset.mem_image.mpr ⟨y', trap x' hx' y' hd, rfl⟩
  have card : Fintype.card O = pool.card := Fintype.card_coe pool
  have empty := uniform_empty step bad serial persists no w (by rwa [card])
  obtain ⟨c, hc, good⟩ := has_coincident_descendant_of_empty step
    (fun x => coincident x.val) bad spec w empty (⟨o, ho⟩ : O)
  have hw : w ≠ [] := by intro e; rw [e] at long; simp at long
  exact ⟨c.val, (product_child_iff letter hb positive lengths w hw _ _).mpr
    (forgetDesc w _ _ hc), good⟩

end Geometry

/-- The pointwise collision count in the monotonicity lemma. The parent
map sends each parent covering the scaled point to its unique child
covering the original point. Surjectivity accounts for every child. -/
theorem parent_card_eq_child_card_add_excess {P C : Type*} [DecidableEq C]
    (parents : Finset P) (children : Finset C) (coveringChild : P → C)
    (maps : ∀ x ∈ parents, coveringChild x ∈ children)
    (onto : ∀ y ∈ children, ∃ x ∈ parents, coveringChild x = y) :
    parents.card = children.card +
      ∑ y ∈ children, ((parents.filter fun x => coveringChild x = y).card - 1) := by
  rw [Finset.card_eq_sum_card_fiberwise maps]
  have point (y : C) (hy : y ∈ children) :
      (parents.filter fun x => coveringChild x = y).card =
        1 + ((parents.filter fun x => coveringChild x = y).card - 1) := by
    obtain ⟨x, hx, e⟩ := onto y hy
    have hx' : x ∈ parents.filter (fun z => coveringChild z = y) :=
      Finset.mem_filter.mpr ⟨hx, e⟩
    have hpos := Finset.card_pos.mpr ⟨x, hx'⟩
    omega
  calc
    _ = ∑ y ∈ children, (1 + ((parents.filter fun x => coveringChild x = y).card - 1)) :=
      Finset.sum_congr rfl point
    _ = _ := by simp [Finset.sum_add_distrib]

/-- Bounded monotone volume and a uniform gain above one imply unit
volume at every height of the directive sequence. -/
theorem volume_eq_one (A : ℕ → ℝ) (ceiling : ℝ)
    (lower : ∀ j, 1 ≤ A j) (upper : ∀ j, A j ≤ ceiling)
    (mono : Monotone A) (L : ℕ)
    (gain : ∀ η > 0, ∃ c > 0, ∀ j, 1 + η ≤ A j → A j + c ≤ A (j + L))
    (j : ℕ) : A j = 1 := by
  by_contra h
  have ηpos : 0 < A j - 1 := sub_pos.mpr ((lower j).lt_of_ne (Ne.symm h))
  obtain ⟨c, hc, grows⟩ := gain (A j - 1) ηpos
  have iter (m : ℕ) : A j + m * c ≤ A (j + m * L) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := grows (j + m * L) (by linarith only [mono (show j ≤ j + m * L by omega)])
      rw [Nat.succ_mul, ← Nat.add_assoc, Nat.cast_succ]
      linarith only [hstep, ih]
  obtain ⟨m, hm⟩ := exists_nat_gt ((ceiling - A j) / c)
  have big := (div_lt_iff₀ hc).mp hm
  linarith only [big, iter m, upper (j + m * L)]

end PisotSpec.SAdicCommonMatrix
