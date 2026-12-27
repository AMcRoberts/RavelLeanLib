import Foundations.Substitutions.Dynamics.TrapSegmentBalance
import Foundations.Substitutions.Dynamics.TrapSwapRank
import Foundations.Substitutions.Dynamics.NativeWordRealization
import Foundations.Substitutions.Dynamics.NonunitConjugateProducts
import Mathlib

/-! Return blocks for a marked overlap sweep. The blocks are defined at
repeated occurrences of one overlap, allowing a nonzero stagger of the
two physical cuts. The ordered substitutions act on all blocks at once. -/

namespace PisotSpec.StaggeredReturnFamily

variable {A : Type*}

def MarkedBlock (mark : A) (w : List A) : Prop :=
  ∃ tail, w = mark :: tail ∧ mark ∉ tail

/-- Parse the entire word at each occurrence of the mark. The only
piece preceding such a block is the initial marker-free prefix. -/
theorem parse_marked_blocks (mark : A) (word : List A) :
    ∃ pre : List A, ∃ blocks : List (List A),
      word = pre ++ blocks.flatten ∧ mark ∉ pre ∧
        ∀ b ∈ blocks, MarkedBlock mark b := by
  classical
  induction word with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons a rest ih =>
    obtain ⟨pre,blocks,heq,free,well⟩ := ih
    by_cases same : a = mark
    · subst a
      refine ⟨[],(mark::pre)::blocks,?_,by simp,?_⟩
      · simp [heq]
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | previous
        · exact ⟨pre,rfl,free⟩
        · exact well b previous
    · refine ⟨a::pre,blocks,?_,by simp [Ne.symm same,free],well⟩
      simp [heq]

theorem parse_from_mark (mark : A) (w : List A) (begins : w.head? = some mark) :
    ∃ blocks : List (List A), w = blocks.flatten ∧
      ∀ b ∈ blocks, MarkedBlock mark b := by
  obtain ⟨pre,blocks,heq,free,well⟩ := parse_marked_blocks mark w
  cases pre with
  | nil => exact ⟨blocks,by simpa using heq,well⟩
  | cons a tail =>
    have h := congrArg List.head? heq
    simp only [begins,List.cons_append,List.head?_cons,Option.some.injEq] at h
    subst a
    simp at free

/-- Every marker-free interval in a concatenation of marked pieces
fits into the tail of one piece and the beginning of the next. -/
theorem marker_free_window_length (mark : A) (B : ℕ) (pieces : List (List A))
    (small : ∀ w ∈ pieces, w.length ≤ B)
    (contains : ∀ w ∈ pieces, mark ∈ w)
    (i h : ℕ) (inside : i+h ≤ pieces.flatten.length)
    (free : mark ∉ (pieces.flatten.drop i).take h) : h ≤ 2*B := by
  induction pieces generalizing i h with
  | nil =>
    simp at inside
    omega
  | cons w rest ih =>
    have headSmall := small w (List.mem_cons_self ..)
    simp only [List.flatten_cons,List.length_append] at inside
    simp only [List.flatten_cons,List.drop_append] at free
    by_cases after : w.length ≤ i
    · have bound : i-w.length+h ≤ rest.flatten.length := by omega
      have gone : w.drop i = [] := List.drop_eq_nil_of_le after
      rw [gone,List.nil_append] at free
      exact ih (fun t ht => small t (List.mem_cons_of_mem _ ht))
        (fun t ht => contains t (List.mem_cons_of_mem _ ht)) (i-w.length) h bound free
    · cases rest with
      | nil =>
        simp at inside
        omega
      | cons next tail =>
        have nextSmall := small next (by simp)
        have nextMark := contains next (by simp)
        have off : i-w.length=0 := by omega
        rw [off,List.drop_zero,List.flatten_cons,← List.append_assoc] at free
        by_contra! big
        have len : (w.drop i ++ next).length ≤ h := by
          simp only [List.length_append,List.length_drop]
          omega
        rw [List.take_append] at free
        have takeFull : List.take h (w.drop i ++ next) = w.drop i ++ next :=
          List.take_of_length_le len
        rw [takeFull] at free
        exact free (List.mem_append_left _ (List.mem_append_right _ nextMark))

/-- A block between successive marks in an image of complete pieces
has bounded length even when the full overlap word is unbounded. -/
theorem marked_factor_length (mark : A) (B : ℕ) (pieces : List (List A))
    (small : ∀ w ∈ pieces, w.length ≤ B) (contains : ∀ w ∈ pieces, mark ∈ w)
    {block : List A} (factor : block <:+: pieces.flatten) (marked : MarkedBlock mark block) :
    block.length ≤ 2*B+1 := by
  obtain ⟨pre,post,eq⟩ := factor
  obtain ⟨tail,rfl,free⟩ := marked
  have source : pieces.flatten = (pre ++ [mark]) ++ tail ++ post := by
    simpa [List.append_assoc] using eq.symm
  have len : (pre ++ [mark]).length + tail.length ≤ pieces.flatten.length := by simp [source]; omega
  have window : (pieces.flatten.drop (pre ++ [mark]).length).take tail.length = tail := by
    rw [source,List.drop_append]
    simp
  have free' : mark ∉ (pieces.flatten.drop (pre ++ [mark]).length).take tail.length := by
    rwa [window]
  have b := marker_free_window_length mark B pieces small contains
    (pre ++ [mark]).length tail.length len free' 
  simpa using Nat.succ_le_succ b

/-- A marked power acts on the complete collection of bounded return
blocks. Actual legality is inherited by each emitted block. -/
theorem marked_return_family_closed (mark : A) (F : A → List A) (B : ℕ)
    (start : (F mark).head? = some mark)
    (size : ∀ a, (F a).length ≤ B)
    (Legal : List A → Prop) (inflates : ∀ w, Legal w → Legal (w.flatMap F))
    (factors : ∀ {u w}, u <:+: w → Legal w → Legal u)
    {w : List A} (cover : ∀ a ∈ w, mark ∈ F a) (legal : Legal w) (marked : MarkedBlock mark w) :
    ∃ pieces : List (List A), w.flatMap F = pieces.flatten ∧
      ∀ b ∈ pieces, MarkedBlock mark b ∧ Legal b ∧ b.length ≤ 2*B+1 := by
  have head : (w.flatMap F).head? = some mark := by
    obtain ⟨t,rfl,_⟩ := marked
    simp only [List.flatMap_cons]
    cases h : F mark with
    | nil => simp [h] at start
    | cons a tail => simpa [h] using start
  obtain ⟨pieces,piecesEq,good⟩ := parse_from_mark mark (w.flatMap F) head
  refine ⟨pieces,piecesEq,?_⟩
  intro b hb
  have inPieces : b <:+: pieces.flatten := by
    obtain ⟨l,r,rfl⟩ := List.append_of_mem hb
    exact ⟨l.flatten,r.flatten,by simp [List.flatten_append,List.append_assoc]⟩
  refine ⟨good b hb,factors (piecesEq ▸ inPieces) (inflates w legal),?_⟩
  exact marked_factor_length mark B (w.map F)
    (by intro a ha; obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha; exact size x)
    (by intro a ha; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha; exact cover x hx)
    (by rw [← List.flatMap_def,piecesEq]; exact inPieces) (good b hb)

/-- A genuine return supplies the terminal mark too. Thus every
subblock emitted by refinement is again a genuine complete return. -/
theorem complete_return_family_closed (mark : A) (F : A → List A) (B : ℕ)
    (start : (F mark).head? = some mark)
    (size : ∀ a, (F a).length ≤ B)
    (Legal : List A → Prop) (inflates : ∀ w, Legal w → Legal (w.flatMap F))
    (factors : ∀ {u w}, u <:+: w → Legal w → Legal u)
    {w : List A} (cover : ∀ a ∈ w, mark ∈ F a) (legal : Legal (w++[mark])) (marked : MarkedBlock mark w) :
    ∃ pieces : List (List A), w.flatMap F = pieces.flatten ∧
      ∀ b ∈ pieces, MarkedBlock mark b ∧ Legal (b++[mark]) ∧ b.length ≤ 2*B+1 := by
  have pre : w <:+: w++[mark] := ⟨[],[mark],by simp⟩
  obtain ⟨pieces,images,part⟩ :=
    marked_return_family_closed mark F B start size Legal inflates
      factors cover (factors pre legal) marked
  have power : Legal ((w.flatMap F) ++ F mark) := by
    simpa using inflates (w++[mark]) legal
  have endWord : ∃ tail, F mark = mark::tail := by
    cases equation : F mark with
    | nil => simp [equation] at start
    | cons a tail =>
      have h : a = mark := by simpa [equation] using start
      exact ⟨tail,by simp [h]⟩
  obtain ⟨endTail,endEq⟩ := endWord
  refine ⟨pieces,images,?_⟩
  intro b seen
  obtain ⟨hasMark,_,short⟩ := part b seen
  refine ⟨hasMark,?_ ,short⟩
  have factor : b++[mark] <:+: pieces.flatten ++ F mark := by
    obtain ⟨pre,post,eq⟩ := List.append_of_mem seen
    rw [eq]
    cases post with
    | nil =>
      refine ⟨pre.flatten,endTail,?_⟩
      simp [endEq,List.flatten_append,List.append_assoc]
    | cons next tail =>
      have nextMem : next ∈ pieces := by rw [eq]; simp
      obtain ⟨rest,nextEq,_⟩ := (part next nextMem).1
      refine ⟨pre.flatten,rest ++ tail.flatten ++ F mark,?_⟩
      simp [nextEq,List.flatten_append,List.append_assoc]
  exact factors (images ▸ factor) power

/-- Bounded complete returns are a finite alphabet, without
requiring that any source image be supplied as an explicit list. -/
theorem finite_complete_returns [Finite A] (mark : A) (B : ℕ)
    (Legal : List A → Prop) :
    {w : List A | MarkedBlock mark w ∧ Legal (w++[mark]) ∧ w.length ≤ B}.Finite := by
  classical
  let read (w : List A) := fun i : Fin B => w[(i : ℕ)]?
  apply Set.Finite.of_finite_image (f := read) (Set.toFinite _)
  intro u hu v hv equal
  have ub : u.length ≤ B := hu.2.2
  have vb : v.length ≤ B := hv.2.2
  apply List.ext_getElem?
  intro i
  by_cases inside : i < B
  · exact congrFun equal ⟨i,inside⟩
  · rw [List.getElem?_eq_none_iff.mpr (by omega),List.getElem?_eq_none_iff.mpr (by omega)]

/-- Iterate the literal word system without changing the alphabet. -/
def wordIter (F : A → List A) : ℕ → A → List A
  | 0,a => [a]
  | k+1,a => (wordIter F k a).flatMap F

theorem wordIter_add (F : A → List A) (s t : ℕ) (a : A) :
    wordIter F (s+t) a = (wordIter F s a).flatMap (wordIter F t) := by
  induction t with
  | zero => simp [wordIter]
  | succ t ih =>
    rw [Nat.add_succ,wordIter,ih,List.flatMap_assoc]
    rfl

private theorem wordIter_mem_add (F : A → List A) {s t : ℕ} {a b c : A}
    (ab : b ∈ wordIter F s a) (bc : c ∈ wordIter F t b) :
    c ∈ wordIter F (s+t) a := by
  rw [wordIter_add]
  exact List.mem_flatMap.mpr ⟨b,ab,bc⟩

theorem wordIter_times (F : A → List A) (p k : ℕ) (a : A) :
    wordIter (wordIter F p) k a = wordIter F (k*p) a := by
  induction k with
  | zero => simp [wordIter]
  | succ k ih =>
    rw [wordIter,ih,Nat.add_mul,one_mul,wordIter_add]

private theorem repeats_mark (F : A → List A) {a : A} {p : ℕ}
    (loop : a ∈ wordIter F p a) (k : ℕ) : a ∈ wordIter F (k*p) a := by
  induction k with
  | zero => simp [wordIter]
  | succ k ih =>
    rw [Nat.add_mul,one_mul]
    exact wordIter_mem_add F ih loop

private theorem fixed_first_power (F : A → List A) (a : A)
    (fixed : (F a).head? = some a) (k : ℕ) : (wordIter F k a).head? = some a := by
  induction k with
  | zero => simp [wordIter]
  | succ k ih =>
    have nonempty : wordIter F k a ≠ [] := by
      intro empty
      simp [empty] at ih
    obtain ⟨u,eq⟩ : ∃ u, wordIter F k a = a :: u := by
      cases h : wordIter F k a with
      | nil => exact (nonempty h).elim
      | cons x tail =>
        have equal : x = a := by simpa [h] using ih
        exact ⟨tail,by simp [equal]⟩
    rw [wordIter,eq,List.flatMap_cons]
    cases h : F a with
    | nil => simp [h] at fixed
    | cons c tail => simpa [h] using fixed

/-- From a periodically marked letter in a strongly connected system,
one power covers the mark in every letter of its reachable class.
All images stay in the class. This handles cyclic overlap graphs
without assuming their original incidence is primitive. -/
theorem exists_uniform_marked_power [Finite A] (F : A → List A)
    (connected : ∀ a b, ∃ t, b ∈ wordIter F t a)
    (mark : A) (period : ℕ) (positive : 0 < period)
    (fixed : (wordIter F period mark).head? = some mark) :
    let reached := fun a : A => ∃ k, a ∈ wordIter F (k*period) mark
    ∃ r : ℕ, 0 < r ∧
      (wordIter F (r*period) mark).head? = some mark ∧
      ∀ a, reached a → mark ∈ wordIter F (r*period) a ∧
        ∀ b ∈ wordIter F (r*period) a, reached b := by
  classical
  dsimp only
  let reached := fun a : A => ∃ k, a ∈ wordIter F (k*period) mark
  let S := {a : A // reached a}
  have route (a : S) : ∃ (r : ℕ), mark ∈ wordIter F (r*period) a.val := by
    obtain ⟨k,ka⟩ := a.property
    obtain ⟨t,ta⟩ := connected a.val mark
    have orbit : a.val ∈ wordIter F (t+k*period) a.val := wordIter_mem_add F ta ka
    have repeats := repeats_mark F orbit (period-1)
    have path := wordIter_mem_add F repeats ta
    have power : (period-1)*(t+k*period)+t = (t+(period-1)*k)*period := by
      have h : period-1+1 = period := by omega
      calc
        _ = (period-1+1)*t+((period-1)*k)*period := by ring
        _ = _ := by rw [h]; ring
    rw [power] at path
    exact ⟨_,path⟩
  let _ : Fintype S := Fintype.ofFinite S
  let count (a : S) := Classical.choose (route a)
  let r := 1 + ∑ a : S, count a
  have rpos : 0 < r := by dsimp [r]; omega
  have markLoop : mark ∈ wordIter F period mark := List.mem_of_mem_head? (by simp [fixed])
  refine ⟨r,rpos,?_,?_⟩
  · rw [← wordIter_times]
    exact fixed_first_power (wordIter F period) mark fixed r
  · intro a has
    let v : S := ⟨a,has⟩
    have size : count v ≤ r := by
      have h : count v ≤ ∑ w : S, count w :=
        Finset.single_le_sum (fun w _ => Nat.zero_le (count w)) (Finset.mem_univ v)
      dsimp [r]
      omega
    have routeTo : mark ∈ wordIter F (count v * period) a := Classical.choose_spec (route v)
    have arrives := wordIter_mem_add F routeTo (repeats_mark F markLoop (r-count v))
    rw [← Nat.add_mul,Nat.add_sub_cancel' size] at arrives
    refine ⟨arrives,?_⟩
    intro b hb
    obtain ⟨u,hu⟩ := has
    refine ⟨u+r,?_⟩
    rw [Nat.add_mul]
    exact wordIter_mem_add F hu hb

/-- When a marked power expands its marked letter, the entire
reachable class has a finite nonempty substitution of complete
return blocks. The output records the literal concatenation. -/
theorem finite_marked_return_system [Finite A] (F : A → List A)
    (mark : A) (first : (F mark).head? = some mark)
    (longer : 1 < (F mark).length)
    (cover : ∀ a, (∃ m, a ∈ wordIter F m mark) → mark ∈ F a) :
    ∃ T : Finset (List A), T.Nonempty ∧
      (∀ w ∈ T, MarkedBlock mark w ∧ ∃ m, w++[mark] <:+: wordIter F m mark) ∧
      ∀ w ∈ T, ∃ pieces : List (List A),
        w.flatMap F = pieces.flatten ∧ ∀ b ∈ pieces, b ∈ T := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let B := ∑ a : A, (F a).length
  have size (a : A) : (F a).length ≤ B :=
    Finset.single_le_sum (fun b _ => Nat.zero_le (F b).length) (Finset.mem_univ a)
  let Legal (w : List A) := ∃ m, w <:+: wordIter F m mark
  have inflate (w : List A) (leg : Legal w) : Legal (w.flatMap F) := by
    obtain ⟨m,l,r,eq⟩ := leg
    refine ⟨m+1,l.flatMap F,r.flatMap F,?_⟩
    rw [wordIter,← eq]
    simp [List.flatMap_append]
  have factors {u w : List A} (part : u <:+: w) (leg : Legal w) : Legal u :=
    let ⟨m,actual⟩ := leg
    ⟨m,part.trans actual⟩
  have all (w : List A) (leg : Legal w) (a : A) (ha : a ∈ w) : mark ∈ F a := by
    obtain ⟨m,l,r,eq⟩ := leg
    exact cover a ⟨m,by rw [← eq]; simp [ha]⟩
  let collection : Set (List A) :=
    {w | MarkedBlock mark w ∧ Legal (w++[mark]) ∧ w.length ≤ 2*B+1}
  have finite : collection.Finite := finite_complete_returns mark (2*B+1) Legal
  have atLeastTwo : 1 < (wordIter F 2 mark).count mark := by
    have image : ∃ a tail, F mark = mark::a::tail := by
      cases eq : F mark with
      | nil => simp [eq] at longer
      | cons x rest =>
        have hx : x = mark := by simpa [eq] using first
        cases rest with
        | nil => simp [eq] at longer
        | cons a tail => exact ⟨a,tail,by simp [hx]⟩
    obtain ⟨a,tail,image⟩ := image
    have hMark : mark ∈ F mark := List.mem_of_mem_head? (by simp [first])
    have ha : a ∈ wordIter F 1 mark := by simp [wordIter,image]
    have hA := cover a ⟨1,ha⟩
    have c0 := List.count_pos_iff.mpr hMark
    have c1 := List.count_pos_iff.mpr hA
    have iter1 : wordIter F 1 mark = F mark := by simp [wordIter]
    rw [wordIter,iter1]
    conv in (F mark).flatMap F => rw [image]
    simp only [List.flatMap_cons,List.count_append]
    omega
  obtain ⟨pieces,parts,each⟩ := parse_from_mark mark (wordIter F 2 mark)
    (fixed_first_power F mark first 2)
  have wordCount (w : List A) (h : MarkedBlock mark w) : w.count mark = 1 := by
    obtain ⟨tail,rfl,free⟩ := h
    simp [List.count_eq_zero_of_not_mem free]
  have witness : ∃ w : List A, MarkedBlock mark w ∧ Legal (w++[mark]) := by
    cases pieces with
    | nil => simp [parts] at atLeastTwo
    | cons w remainder =>
      have hw := each w (by simp)
      cases remainder with
      | nil => simp [parts,wordCount w hw] at atLeastTwo
      | cons b tail =>
        have hb := each b (by simp)
        obtain ⟨q,eq,_⟩ := hb
        refine ⟨w,hw,2,[],q++tail.flatten,?_⟩
        simp [parts,eq,List.append_assoc]
  have update (w : List A) (hw : MarkedBlock mark w) (leg : Legal (w++[mark])) :
      ∃ pieces : List (List A), w.flatMap F = pieces.flatten ∧ ∀ b ∈ pieces, b ∈ collection := by
    have base : Legal w := factors (show w <:+: w++[mark] from ⟨[],[mark],by simp⟩) leg
    exact complete_return_family_closed mark F B first size Legal inflate factors
      (all w base) leg hw
  obtain ⟨w,hw,wleg⟩ := witness
  obtain ⟨partsW,partsEq,eachW⟩ := update w hw wleg
  have alive : partsW ≠ [] := by
    intro empty
    obtain ⟨tail,rfl,_⟩ := hw
    rw [empty,List.flatten_nil,List.flatMap_cons,List.append_eq_nil_iff] at partsEq
    simp [partsEq.1] at first
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil partsW alive
  refine ⟨finite.toFinset,⟨b,finite.mem_toFinset.mpr (eachW b hb)⟩,?_ ,?_⟩
  · intro w hw
    have mem := finite.mem_toFinset.mp hw
    exact ⟨mem.1,mem.2.1⟩
  · intro w hw
    have mem := finite.mem_toFinset.mp hw
    obtain ⟨parts,eq,good⟩ := update w mem.1 mem.2.1
    exact ⟨parts,eq,fun b hb => finite.mem_toFinset.mpr (good b hb)⟩

/-- A finite connected expanding overlap word system has an actual
finite family of complete returns to one persistent marked state. -/
theorem finite_returns_of_connected_expansion [Finite A] [Nonempty A] (F : A → List A)
    (nonerasing : ∀ a, F a ≠ [])
    (connected : ∀ a b, ∃ t, b ∈ wordIter F t a)
    (weight : A → ℝ) (positive : ∀ a, 0 < weight a) (beta : ℝ)
    (expanding : 1 < beta) (mass : ∀ a, ((F a).map weight).sum = beta * weight a) :
    ∃ mark : A, ∃ power : ℕ, 0 < power ∧
      (wordIter F power mark).head? = some mark ∧
      ∃ T : Finset (List A), T.Nonempty ∧
        (∀ w ∈ T, MarkedBlock mark w ∧ ∃ m,
          w++[mark] <:+: wordIter F (m*power) mark) ∧
        ∀ w ∈ T, ∃ pieces : List (List A),
          w.flatMap (wordIter F power) = pieces.flatten ∧ ∀ b ∈ pieces, b ∈ T := by
  classical
  let first (a : A) := (F a).head (nonerasing a)
  have headAt (k : ℕ) (a : A) : (wordIter F k a).head? = some ((first^[k]) a) := by
    induction k with
    | zero => simp [wordIter]
    | succ k ih =>
      let b := (first^[k]) a
      have starting : ∃ tail, wordIter F k a = b::tail := by
        have eq := ih
        cases wEq : wordIter F k a with
        | nil => simp [wEq] at eq
        | cons x tail =>
          have h : x = b := by simpa [wEq,b] using eq
          exact ⟨tail,by simp [h]⟩
      obtain ⟨tail,start⟩ := starting
      rw [wordIter,start,List.flatMap_cons,Function.iterate_succ_apply']
      change (F b ++ tail.flatMap F).head? = some (first b)
      have href := List.head?_eq_some_head (nonerasing b)
      cases imageEq : F b with
      | nil => exact False.elim (nonerasing b imageEq)
      | cons x rest =>
        simp only [imageEq,List.head?_cons] at href
        simp [imageEq,first,href]
  have marker : ∃ a p, 0 < p ∧ (wordIter F p a).head? = some a := by
    let seed : A := Classical.choice inferInstance
    obtain ⟨u,v,ne,equal⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun k : ℕ => (first^[k]) seed)
    have order : ∃ i j, i < j ∧ (first^[i]) seed = (first^[j]) seed := by
      rcases lt_or_gt_of_ne ne with lt | lt
      · exact ⟨u,v,lt,equal⟩
      · exact ⟨v,u,lt,equal.symm⟩
    obtain ⟨i,j,lt,eq⟩ := order
    refine ⟨(first^[i]) seed,j-i,by omega,?_⟩
    rw [headAt,← Function.iterate_add_apply,Nat.sub_add_cancel lt.le,← eq]
  obtain ⟨mark,p,hp,fixed⟩ := marker
  obtain ⟨r,hr,hfirst,cover⟩ := exists_uniform_marked_power F connected mark p hp fixed
  let power := r*p
  let H := wordIter F power
  have powPos : 0 < power := Nat.mul_pos hr hp
  have massIter (k : ℕ) (a : A) :
      ((wordIter F k a).map weight).sum = beta^k * weight a := by
    have expand (xs : List A) :
        (((xs.flatMap F).map weight).sum) = beta * (xs.map weight).sum := by
      induction xs with
      | nil => simp
      | cons x rest ih =>
        simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
        rw [mass,ih,mul_add]
    induction k with
    | zero => simp [wordIter]
    | succ k ih =>
      rw [wordIter,expand,ih,pow_succ']
      ring
  have long : 1 < (H mark).length := by
    have total := massIter power mark
    have greater : 1 < beta ^ power := one_lt_pow₀ expanding powPos.ne'
    change ((H mark).map weight).sum = beta^power * weight mark at total
    have h := hfirst
    change (H mark).head? = some mark at h
    cases edges : H mark with
    | nil => simp [edges] at h
    | cons a rest =>
      have same : a = mark := by simpa [edges] using h
      cases rest with
      | nil =>
        simp [edges,same] at total
        exact (lt_irrefl (0:ℝ) (by linear_combination mul_lt_mul_of_pos_right greater (positive mark) - total)).elim
      | cons b tail => simp
  have full : ∀ a, (∃ m, a ∈ wordIter H m mark) → mark ∈ H a := by
    intro a ha
    obtain ⟨m,path⟩ := ha
    rw [show H = wordIter F (r*p) from rfl,wordIter_times,← Nat.mul_assoc] at path
    exact (cover a ⟨m*r,path⟩).1
  obtain ⟨T,nonempty,words,closed⟩ := finite_marked_return_system H mark hfirst long full
  refine ⟨mark,power,powPos,hfirst,T,nonempty,?_,closed⟩
  intro w hw
  obtain ⟨block,m,actual⟩ := words w hw
  exact ⟨block,m,by simpa only [H,wordIter_times] using actual⟩

private theorem isChain_wordIter (F : A → List A) (adj : A → A → Prop)
    (nonempty : ∀ a, F a ≠ [])
    (interior : ∀ a, (F a).IsChain adj)
    (join : ∀ a b, adj a b → ∀ x ∈ (F a).getLast?, ∀ y ∈ (F b).head?, adj x y)
    (m : ℕ) (a : A) : (wordIter F m a).IsChain adj := by
  induction m with
  | zero => simp [wordIter]
  | succ k ih =>
    rw [wordIter,List.flatMap_def,List.isChain_flatten]
    · refine ⟨?_,?_⟩
      · intro xs hx
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
        exact interior a
      · rw [List.isChain_map]
        exact ih.imp fun a b edge => join a b edge
    · intro impossible
      obtain ⟨a,_,eq⟩ := List.mem_map.mp impossible
      exact nonempty a eq

section SweepCoverage

open Classical
variable {n : ℕ}

open Subst

/-- Retain original occurrence indices before reading state labels. -/
noncomputable def indexedSweep (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ)
    (o : Overlap n) : ℕ → (ℕ × ℕ) → List (ℕ × ℕ)
  | 0,_ => []
  | f+1,p =>
    if sigma.InRange o p then
      p :: indexedSweep sigma beta ell o f (sigma.nxt beta ell o p.1 p.2)
    else []

private theorem indexedSweep_read (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ)
    (o : Overlap n) (fuel : ℕ) (p : ℕ × ℕ) :
    (indexedSweep sigma beta ell o fuel p).map (fun q => sigma.pairChild beta ell o q.1 q.2) =
      sigma.sweep beta ell o fuel p.1 p.2 := by
  induction fuel generalizing p with
  | zero => cases p; rfl
  | succ f ih =>
    cases p with
    | mk i j =>
      by_cases valid : sigma.InRange o (i,j)
      · rw [indexedSweep,if_pos valid,sweep_cons valid,List.map_cons,ih]
      · rw [indexedSweep,if_neg valid,sweep_out valid]
        rfl

private theorem indexedSweep_out (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ)
    (o : Overlap n) (f : ℕ) (p : ℕ × ℕ)
    (invalid : ¬ sigma.InRange o p) : indexedSweep sigma beta ell o f p = [] := by
  cases f with
  | zero => rfl
  | succ f => simp only [indexedSweep,if_neg invalid]

theorem indexedSweep_strict (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ)
    (o : Overlap n) (fuel : ℕ) (p : ℕ × ℕ) :
    (indexedSweep sigma beta ell o fuel p).Pairwise (fun a b => a.1+a.2 < b.1+b.2) ∧
      ∀ q ∈ indexedSweep sigma beta ell o fuel p, p.1+p.2 ≤ q.1+q.2 := by
  induction fuel generalizing p with
  | zero => simp [indexedSweep]
  | succ f ih =>
    by_cases valid : sigma.InRange o p
    · rw [indexedSweep,if_pos valid]
      let next := sigma.nxt beta ell o p.1 p.2
      have rises : p.1+p.2 < next.1+next.2 := by
        dsimp only [next,nxt]
        split_ifs <;> dsimp <;> omega
      have tail := ih next
      refine ⟨List.pairwise_cons.mpr ⟨?_,tail.1⟩,?_⟩
      · intro q seen
        exact rises.trans_le (tail.2 q seen)
      · intro q seen
        rcases List.mem_cons.mp seen with eq | inTail
        · subst q
          exact le_rfl
        · exact rises.le.trans (tail.2 q inTail)
    · simp [indexedSweep,valid]

private theorem indexedSweep_sound (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ)
    (positive : ∀ a, 0 < ell a) (o : Overlap n) (f : ℕ) (p q : ℕ × ℕ)
    (active : sigma.SInv beta ell o p.1 p.2)
    (seen : q ∈ indexedSweep sigma beta ell o f p) : sigma.SInv beta ell o q.1 q.2 := by
  induction f generalizing p with
  | zero => simp [indexedSweep] at seen
  | succ f ih =>
    rw [indexedSweep,if_pos active.1] at seen
    rcases List.mem_cons.mp seen with eq | inTail
    · subst q
      exact active
    · have valid : sigma.InRange o (sigma.nxt beta ell o p.1 p.2) := by
        by_contra invalid
        rw [indexedSweep_out _ _ _ _ _ _ invalid] at inTail
        simp at inTail
      exact ih _ (sInv_nxt positive active valid) inTail

/-- Every positive indexed pair appears in the ordered sweep. The
sweep cannot advance a cut index past a still-overlapping target. -/
private theorem sweep_reaches_pair (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ)
    (positive : ∀ a, 0 < ell a) (o : Overlap n) (j k fuel : ℕ)
    (target : sigma.SInv beta ell o j k) (i l : ℕ)
    (active : sigma.SInv beta ell o i l) (leX : i ≤ j) (leY : l ≤ k)
    (enough : j+k < fuel+i+l) :
    (j,k) ∈ indexedSweep sigma beta ell o fuel (i,l) := by
  induction fuel generalizing i l with
  | zero => omega
  | succ f ih =>
    rw [indexedSweep,if_pos active.1]
    by_cases equal : i = j ∧ l = k
    · simp [equal.1,equal.2]
    · have notPastX (short : sigma.endX ell o i ≤ sigma.endY beta ell o l) : i < j := by
        by_contra! bound
        have idx : i=j := leX.antisymm bound
        have later : l < k := by omega
        have mono := pos_mono ell positive (sigma.img o.2.1) (Nat.succ_le_of_lt later)
        have cross := target.2.2
        simp only [endX,endY] at short cross
        rw [← idx] at cross
        linarith
      have notPastY (short : sigma.endY beta ell o l ≤ sigma.endX ell o i) : l < k := by
        by_contra! bound
        have idx : l=k := leY.antisymm bound
        have later : i < j := by omega
        have mono := pos_mono ell positive (sigma.img o.1) (Nat.succ_le_of_lt later)
        have cross := target.2.1
        simp only [endX,endY] at short cross
        rw [← idx] at cross
        linarith
      let q := sigma.nxt beta ell o i l
      have moves : q.1 ≤ j ∧ q.2 ≤ k ∧ i+l < q.1+q.2 := by
        dsimp only [q,nxt]
        split_ifs with first second
        · have step := notPastX first.le
          exact ⟨by omega,leY,by omega⟩
        · have step := notPastY second.le
          exact ⟨leX,by omega,by omega⟩
        · have stepX := notPastX (le_of_not_gt second)
          have stepY := notPastY (le_of_not_gt first)
          exact ⟨by omega,by omega,by omega⟩
      have valid : sigma.InRange o q :=
        ⟨moves.1.trans_lt target.1.1,moves.2.1.trans_lt target.1.2⟩
      have tail := ih q.1 q.2 (sInv_nxt positive active valid)
        moves.1 moves.2.1 (by omega)
      exact List.mem_cons_of_mem _ tail

/-- Each positive indexed pair appears exactly once. Reading states
afterward recovers the original sweep word with its multiplicities. -/
theorem complete_indexed_sweep (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {o : Overlap n}
    (parent : IsOverlap ell o) :
    let pairs := indexedSweep sigma beta ell o
      ((sigma.img o.1).length+(sigma.img o.2.1).length)
      (sigma.startJ beta ell o,sigma.startK beta ell o)
    pairs.Nodup ∧ (∀ j k, (j,k) ∈ pairs ↔ sigma.SInv beta ell o j k) ∧
      pairs.map (fun p => sigma.pairChild beta ell o p.1 p.2) = sigma.trapSub beta ell o := by
  dsimp only
  have strict := (indexedSweep_strict sigma beta ell o
    ((sigma.img o.1).length+(sigma.img o.2.1).length)
    (sigma.startJ beta ell o,sigma.startK beta ell o)).1
  refine ⟨strict.imp (fun h he => by subst_eqs; omega),?_ ,?_⟩
  · intro j k
    refine ⟨fun h => indexedSweep_sound sigma beta ell lengths.1 o _ _ _
      (sigma.start_inv lengths hb parent) h, ?_⟩
    intro target
    have hj := target.1.1
    have hk := target.1.2
    have initial := sigma.start_inv lengths hb parent
    have min : sigma.startJ beta ell o ≤ j ∧ sigma.startK beta ell o ≤ k := by
      unfold startJ startK
      by_cases first : 0 ≤ beta*o.2.2
      · simp only [if_pos first,Nat.zero_le,and_true]
        have height : beta*o.2.2 < len ell (sigma.img o.1) := by
          rw [sigma.len_img lengths]
          exact mul_lt_mul_of_pos_left parent.1 hb
        obtain ⟨p,_,_⟩ := idx_spec lengths.1 (sigma.img o.1) first height
        by_contra! h
        have endTile := pos_mono ell lengths.1 (sigma.img o.1) (Nat.succ_le_of_lt h)
        have lower := pos_nonneg ell lengths.1 (sigma.img o.2.1) k
        have crossed := target.2.2
        unfold endX at crossed
        linarith
      · simp only [if_neg first,Nat.zero_le,true_and]
        have height : -(beta*o.2.2) < len ell (sigma.img o.2.1) := by
          rw [sigma.len_img lengths]
          have h := mul_lt_mul_of_pos_left parent.2 hb
          linarith
        obtain ⟨p,_,_⟩ := idx_spec lengths.1 (sigma.img o.2.1) (by linarith) height
        by_contra! h
        have endTile := pos_mono ell lengths.1 (sigma.img o.2.1) (Nat.succ_le_of_lt h)
        have lower := pos_nonneg ell lengths.1 (sigma.img o.1) j
        have crossed := target.2.1
        unfold endY at crossed
        linarith
    exact sweep_reaches_pair sigma beta ell lengths.1 o j k _ target _ _ initial
      min.1 min.2 (by omega)
  · exact indexedSweep_read sigma beta ell o _ _

theorem complete_sweep_of_legal_child (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {o t : Overlap n}
    (parent : IsOverlap ell o) (child : sigma.IsChild beta ell o t) :
    t ∈ sigma.trapSub beta ell o := by
  obtain ⟨j,k,hj,hk,eq,overlap⟩ := child
  have native : t = sigma.pairChild beta ell o j k := by
    simpa [pairChild,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hk] using eq
  have left := overlap.1
  have right := overlap.2
  rw [native,pairChild_off,pairChild_fst hj] at left
  rw [native,pairChild_off,pairChild_snd hk] at right
  have target : sigma.SInv beta ell o j k := by
    refine ⟨⟨hj,hk⟩,?_ ,?_⟩
    · rw [endY_eq hk]
      linarith
    · rw [endX_eq hj]
      linarith
  obtain ⟨_,complete,reads⟩ := complete_indexed_sweep sigma lengths hb parent
  rw [← reads]
  exact List.mem_map.mpr ⟨(j,k),(complete j k).mpr target,native.symm⟩

end SweepCoverage

section TrapReturnSystem

open Subst Foundations.Substitutions.Dynamics.WordSystemBoundary

variable {n : ℕ}

/-- A full descendant class without a shared cut admits a finite,
nonempty return substitution using a nonzero stagger as its marker.
The input uses all legal children, and the ordered sweep is exact. -/
theorem seam_free_trap_has_finite_return_family (sigma : Subst n)
    {beta : ℝ} {ell : Fin n → ℝ}
    (expanding : 1 < beta) (lengths : sigma.LengthVec beta ell)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T)
    (nonempty : T.Nonempty)
    (connected : ∀ a ∈ T, ∀ b ∈ T, Relation.ReflTransGen (sigma.IsChild beta ell) a b)
    (noSeam : ∀ a ∈ T, a.2.2 ≠ 0) :
    let W := sigma.trapWord lengths (zero_lt_one.trans expanding) T
      (fun o ho => ⟨trap.overlap o ho,trap.noncoin o ho⟩) trap.closed
    ∃ mark : T, mark.val.2.2 ≠ 0 ∧ ∃ power : ℕ, 0 < power ∧
      (wordIter W.img power mark).head? = some mark ∧
      ∃ B : Finset (List T), B.Nonempty ∧
        (∀ w ∈ B, MarkedBlock mark w ∧ ∃ m,
          w++[mark] <:+: wordIter W.img (m*power) mark) ∧
        ∀ w ∈ B, ∃ blocks : List (List T),
          w.flatMap (wordIter W.img power) = blocks.flatten ∧ ∀ b ∈ blocks, b ∈ B := by
  classical
  dsimp only
  have hb := zero_lt_one.trans expanding
  let observations := fun o ho => And.intro (trap.overlap o ho) (trap.noncoin o ho)
  let W := sigma.trapWord lengths hb T observations trap.closed
  let _ : Nonempty T := ⟨⟨nonempty.choose,nonempty.choose_spec⟩⟩
  have covers {a b : T} (edge : sigma.IsChild beta ell a.val b.val) : b ∈ W.img a := by
    have walked := complete_sweep_of_legal_child sigma lengths hb (trap.overlap a.val a.property) edge
    have mapEq := sigma.trapImg_val lengths hb T observations trap.closed a
    change (W.img a).map Subtype.val = _ at mapEq
    rw [← mapEq] at walked
    obtain ⟨value,member,eq⟩ := List.mem_map.mp walked
    exact Subtype.ext eq ▸ member
  have strong (a b : T) : ∃ t, b ∈ wordIter W.img t a := by
    have reach {c : Overlap n} (path : Relation.ReflTransGen (sigma.IsChild beta ell) a.val c) :
        ∃ t, ∃ d : T, d.val = c ∧ d ∈ wordIter W.img t a := by
      induction path with
      | refl => exact ⟨0,a,rfl,by simp [wordIter]⟩
      | @tail c e path step ih =>
        obtain ⟨m,d,rfl,occurs⟩ := ih
        let r : T := ⟨e,trap.closed _ d.property _ step⟩
        have emits : r ∈ W.img d := covers step
        exact ⟨m+1,r,rfl,List.mem_flatMap.mpr ⟨d,occurs,emits⟩⟩
    obtain ⟨t,d,eq,seen⟩ := reach (connected a.val a.property b.val b.property)
    exact ⟨t,Subtype.ext eq ▸ seen⟩
  let weight (a : T) := ovLen ell a.val
  have positive (a : T) : 0 < weight a := ovLen_pos lengths.1 (trap.overlap a.val a.property)
  have mass (a : T) : ((W.img a).map weight).sum = beta * weight a := by
    have each := sigma.trapImg_val lengths hb T observations trap.closed a
    change (W.img a).map Subtype.val = _ at each
    calc
      _ = (((W.img a).map Subtype.val).map (ovLen ell)).sum := by
        rw [List.map_map]
        rfl
      _ = _ := by rw [each,trapSub_len lengths hb (trap.overlap a.val a.property)]
  obtain ⟨mark,p,ph,first,B,existsB,source,substitution⟩ :=
    finite_returns_of_connected_expansion W.img W.ne strong weight positive beta expanding mass
  exact ⟨mark,noSeam _ mark.property,p,ph,first,B,existsB,source,substitution⟩

end TrapReturnSystem

section Sheets

variable {n : ℕ}

/-- The original letter that exits at a boundary, on each sheet.
The simultaneous case retains both emissions. -/
noncomputable def exitWords (ell : Fin n → ℝ) (o : Subst.Overlap n) :
    List (Fin n) × List (Fin n) :=
  if ell o.1 < o.2.2 + ell o.2.1 then ([o.1],[])
  else if o.2.2 + ell o.2.1 < ell o.1 then ([],[o.2.1])
  else ([o.1],[o.2.1])

/-- A spatial segment follows all adjacent cells. The words retain
the literal order in which the two tracks exit tiles. -/
inductive SpatialSegment (ell : Fin n → ℝ) :
    Subst.Overlap n → Subst.Overlap n → List (Fin n) → List (Fin n) → Prop where
  | nil (o) : SpatialSegment ell o o [] []
  | cons {o u v x y} : Subst.Adj ell o u → SpatialSegment ell u v x y →
      SpatialSegment ell o v ((exitWords ell o).1 ++ x) ((exitWords ell o).2 ++ y)

private theorem exitWords_displacement {ell : Fin n → ℝ} {o u : Subst.Overlap n}
    (actual : Subst.Adj ell o u) :
    u.2.2 - o.2.2 =
      Subst.len ell (exitWords ell o).2 - Subst.len ell (exitWords ell o).1 := by
  obtain ⟨_,edge | edge | edge⟩ := actual
  · obtain ⟨_,offset,order⟩ := edge
    simp [exitWords,order,offset,Subst.len]
  · obtain ⟨_,offset,order⟩ := edge
    have opposite : ¬ell o.1 < o.2.2+ell o.2.1 := not_lt_of_ge order.le
    simp [exitWords,opposite,order,offset,Subst.len]
  · obtain ⟨order,offset⟩ := edge
    simp [exitWords,order,offset,Subst.len]

theorem segment_displacement {ell : Fin n → ℝ} {o v : Subst.Overlap n}
    {x y : List (Fin n)} (path : SpatialSegment ell o v x y) :
    v.2.2 - o.2.2 = Subst.len ell y - Subst.len ell x := by
  induction path with
  | nil => simp [Subst.len]
  | cons actual tail ih =>
    have edge := exitWords_displacement actual
    simp only [Subst.len,List.map_append,List.sum_append] at edge ih ⊢
    linarith

/-- The return words of a spatial marked block have equal original
counts. The two endpoints can have the same nonzero stagger. -/
theorem staggered_return_balanced {ell : Fin n → ℝ}
    (faithful : ∀ D : Fin n → ℤ, (∑ a, ell a * (D a : ℝ)) = 0 → D = 0)
    {s : Subst.Overlap n} {x y : List (Fin n)}
    (path : SpatialSegment ell s s x y) : Subst.ab x = Subst.ab y := by
  have length := segment_displacement path
  apply sub_eq_zero.mp
  apply faithful
  simp only [Pi.sub_apply,Int.cast_sub,mul_sub,Finset.sum_sub_distrib,
    ← Subst.sum_map_eq_ab]
  change Subst.len ell x - Subst.len ell y = 0
  linarith

/-- The literal projection of a complete block, with the final
marked cell excluded. Its position in each exit word is retained. -/
noncomputable def projectWord (ell : Fin n → ℝ) (plus : Bool)
    (cells : List (Subst.Overlap n)) : List (Fin n) :=
  cells.flatMap fun o => if plus then (exitWords ell o).1 else (exitWords ell o).2

private theorem spatialSegment_of_chain {ell : Fin n → ℝ}
    (middle : List (Subst.Overlap n)) {s t : Subst.Overlap n}
    (chain : (s :: middle ++ [t]).IsChain (Subst.Adj ell)) :
    SpatialSegment ell s t (projectWord ell true (s::middle))
      (projectWord ell false (s::middle)) := by
  induction middle generalizing s with
  | nil =>
    have adj : Subst.Adj ell s t := by simpa using chain
    exact SpatialSegment.cons adj (.nil t)
  | cons u tail ih =>
    have both : Subst.Adj ell s u ∧ (u :: tail ++ [t]).IsChain (Subst.Adj ell) :=
      List.isChain_cons_cons.mp chain
    exact SpatialSegment.cons both.1 (ih both.2)

end Sheets

section ActualSheets

open Subst Foundations.Substitutions.Dynamics.WordSystemBoundary

variable {n : ℕ}

/-- Every return block in the overlap sweep gives two balanced
adjacency projections, sharing the marked stagger at both ends. -/
theorem actual_marked_return_segments (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (hb : 0 < beta) (lengths : sigma.LengthVec beta ell)
    (faithful : ∀ D : Fin n → ℤ, (∑ a, ell a * (D a : ℝ)) = 0 → D = 0)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T)
    (mark : T) (w : List T) (m : ℕ)
    (marked : MarkedBlock mark w)
    (occurs : w++[mark] <:+: wordIter
      (sigma.trapWord lengths hb T
        (fun o ho => ⟨trap.overlap o ho,trap.noncoin o ho⟩) trap.closed).img m mark) :
    let x := projectWord ell true (w.map Subtype.val)
    let y := projectWord ell false (w.map Subtype.val)
    SpatialSegment ell mark.val mark.val x y ∧ ab x = ab y := by
  let obs := fun o ho => And.intro (trap.overlap o ho) (trap.noncoin o ho)
  let W := sigma.trapWord lengths hb T obs trap.closed
  let adj (a b : T) := Adj ell a.val b.val
  have raw {z : List (Overlap n)} (h : WordSystem.ChainAdj (Adj ell) z) :
      z.IsChain (Adj ell) := by
    induction z with
    | nil => simp
    | cons a tail ih =>
      cases tail with
      | nil => simp
      | cons b rest =>
        exact List.IsChain.cons_cons h.1 (ih h.2)
  have images (a : T) : (W.img a).IsChain adj := by
    have eq := sigma.trapImg_val lengths hb T obs trap.closed a
    change (W.img a).map Subtype.val = _ at eq
    apply (List.isChain_map Subtype.val).mp
    rw [eq]
    exact raw (trapSub_chain lengths hb (trap.overlap a.val a.property))
  have bridges (a b : T) (touch : adj a b)
      (x : T) (hx : x ∈ (W.img a).getLast?) (y : T) (hy : y ∈ (W.img b).head?) :
      adj x y := by
    obtain ⟨right,left,atRight,atLeft,link⟩ := sigma.adj_step lengths hb touch
    have ea := sigma.trapImg_val lengths hb T obs trap.closed a
    have eb := sigma.trapImg_val lengths hb T obs trap.closed b
    change (W.img a).map Subtype.val = _ at ea
    change (W.img b).map Subtype.val = _ at eb
    have rx : x.val = right := by
      have h : (sigma.trapSub beta ell a.val).getLast? = some x.val := by
        rw [← ea,List.getLast?_map]
        simp [(Option.mem_def.mp hx).symm]
      exact Option.some.inj (h.symm.trans atRight)
    have ly : y.val = left := by
      have h : (sigma.trapSub beta ell b.val).head? = some y.val := by
        rw [← eb,List.head?_map]
        simp [(Option.mem_def.mp hy).symm]
      exact Option.some.inj (h.symm.trans atLeft)
    change Adj ell x.val y.val
    rwa [rx,ly]
  have iter := isChain_wordIter W.img adj W.ne images bridges m mark
  obtain ⟨pre,post,eq⟩ := occurs
  change pre ++ (w++[mark]) ++ post = wordIter W.img m mark at eq
  rw [← eq] at iter
  have segment := iter.left_of_append.right_of_append
  have base := (List.isChain_map Subtype.val).mpr segment
  obtain ⟨tail,rfl,_⟩ := marked
  simp only [List.cons_append,List.map_cons,List.map_append,List.map_nil] at base
  have actual := spatialSegment_of_chain (tail.map Subtype.val) base
  exact ⟨actual,staggered_return_balanced faithful actual⟩

/-- Uniform extraction from an actual seam-free recurrent trap.
All children are retained, the marked overlap has a source witness,
and every return block carries both balanced adjacency projections. -/
theorem seam_free_actual_balanced_return_system (sigma : Subst n)
    {beta : ℝ} {ell : Fin n → ℝ}
    (expanding : 1 < beta) (lengths : sigma.LengthVec beta ell)
    (faithful : ∀ D : Fin n → ℤ, (∑ a, ell a * (D a : ℝ)) = 0 → D = 0)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T)
    (source : ∃ s ∈ T, sigma.RealOverlap beta ell s)
    (connected : ∀ a ∈ T, ∀ b ∈ T, Relation.ReflTransGen (sigma.IsChild beta ell) a b)
    (noSeam : ∀ a ∈ T, a.2.2 ≠ 0) :
    let W := sigma.trapWord lengths (zero_lt_one.trans expanding) T
      (fun o ho => ⟨trap.overlap o ho,trap.noncoin o ho⟩) trap.closed
    ∃ mark : T, sigma.RealOverlap beta ell mark.val ∧ mark.val.2.2 ≠ 0 ∧
      ∃ power : ℕ, 0 < power ∧ (wordIter W.img power mark).head? = some mark ∧
        ∃ B : Finset (List T), B.Nonempty ∧
          (∀ w ∈ B, MarkedBlock mark w ∧
            (∃ m, w++[mark] <:+: wordIter W.img (m*power) mark) ∧
            let x := projectWord ell true (w.map Subtype.val)
            let y := projectWord ell false (w.map Subtype.val)
            SpatialSegment ell mark.val mark.val x y ∧ ab x = ab y) ∧
          ∀ w ∈ B, ∃ blocks : List (List T),
            w.flatMap (wordIter W.img power) = blocks.flatten ∧ ∀ b ∈ blocks, b ∈ B := by
  dsimp only
  obtain ⟨s,hs,realized⟩ := source
  obtain ⟨mark,stagger,power,ppos,first,B,nonempty,words,closed⟩ :=
    seam_free_trap_has_finite_return_family sigma expanding lengths trap ⟨s,hs⟩ connected noSeam
  have hb := zero_lt_one.trans expanding
  have transport {u : Overlap n} (path : Relation.ReflTransGen (sigma.IsChild beta ell) s u) :
      sigma.RealOverlap beta ell u := by
    induction path with
    | refl => exact realized
    | tail _ edge ih => exact realOverlap_child_realized sigma beta hb ell lengths ih edge
  have actual := transport (connected s hs mark.val mark.property)
  refine ⟨mark,actual,stagger,power,ppos,first,B,nonempty,?_ ,closed⟩
  intro w hw
  obtain ⟨marked,m,place⟩ := words w hw
  exact ⟨marked,⟨m,place⟩,
    actual_marked_return_segments sigma hb lengths faithful trap mark w (m*power) marked place⟩

end ActualSheets

/-- A common occurrence inside the two copies of the marked tile
cuts off the same literal prefix at both ends of a refined return.
The entire recut word and the literal successor of its second mark
are produced by the equation. -/
theorem recut_at_repeated_mark (F : A → List A) (mark next : A)
    (x c tail : List A)
    (begins : ∃ rest, x = mark::rest)
    (markedOccurrence : F mark = c ++ next::tail) :
    ∃ x' : List A,
      c++x' = (x.flatMap F)++c ∧
      (x++[mark]).flatMap F = c++x'++next::tail ∧
      x'.head? = some next := by
  obtain ⟨rest,rfl⟩ := begins
  let x' := next::tail ++ rest.flatMap F ++ c
  refine ⟨x',?_,?_ ,rfl⟩
  · simp [x',markedOccurrence,List.append_assoc]
  · simp [x',markedOccurrence,List.append_assoc]

section MarkedHolonomy

variable {G : Type*} [Group G]

/-- The two sheets are compared in the same marked frame. -/
def difference (x y frame : G) : G := x * frame * y⁻¹ * frame⁻¹

/-- Recover the two cut frames using the same original return
element. This records word order at both cuts. -/
theorem same_source_frame_step (P Q anchor x y : G) :
    (P*x)⁻¹*anchor*(Q*y) = x⁻¹*(P⁻¹*anchor*Q)*y := by
  group

/-- Identifying the two literal frames of a return would already
assert vanishing of its ordered difference. Equality of the observed
stagger gives no such identification at the word level. -/
theorem same_source_frames_equal_iff (P Q anchor x y : G) :
    (P*x)⁻¹*anchor*(Q*y) = P⁻¹*anchor*Q ↔
      difference x y (P⁻¹*anchor*Q) = 1 := by
  rw [same_source_frame_step]
  generalize (P⁻¹*anchor*Q) = h
  constructor
  · intro equal
    have moved : h*y = x*h := by
      have eq := congrArg (fun z => x*z) equal
      simpa only [← mul_assoc,mul_inv_cancel,one_mul] using eq
    unfold difference
    rw [← moved]
    group
  · intro zero
    unfold difference at zero
    have relation : x*h = h*y := by
      calc
        x*h = (x*h*y⁻¹*h⁻¹)*h*y := by group
        _ = h*y := by rw [zero,one_mul]
    calc
      _ = x⁻¹*(h*y) := by group
      _ = _ := by rw [← relation]; group

/-- The formula applies to actual prefixes at four specified indices
of a single original word. The substrings record what left each tile
track between the two cuts. -/
theorem literal_source_frames_equal_iff (letter : A → G) (w : List A)
    (i j i' j' : ℕ) (hi : i ≤ i') (hj : j ≤ j') (anchor : G) :
    let read := fun u : List A => (u.map letter).prod
    (read (w.take i'))⁻¹*anchor*read (w.take j') =
      (read (w.take i))⁻¹*anchor*read (w.take j) ↔
      difference (read ((w.drop i).take (i'-i))) (read ((w.drop j).take (j'-j)))
        ((read (w.take i))⁻¹*anchor*read (w.take j)) = 1 := by
  dsimp only
  have appendRead (a b : List A) :
      ((a++b).map letter).prod = (a.map letter).prod*(b.map letter).prod := by
    simp
  have plus : w.take i' = w.take i ++ (w.drop i).take (i'-i) := by
    conv_lhs => rw [← Nat.add_sub_of_le hi]
    exact List.take_add
  have minus : w.take j' = w.take j ++ (w.drop j).take (j'-j) := by
    conv_lhs => rw [← Nat.add_sub_of_le hj]
    exact List.take_add
  rw [plus,minus,appendRead,appendRead]
  exact same_source_frames_equal_iff _ _ _ _ _

/-- Transport the difference of two recorded frames without
replacing either one by a fixed frame. A common recut contributes only
an outer conjugation, so the first surviving central layer follows
homogeneous inflation. -/
theorem distinct_frames_common_recut (S : G →* G) (c e start finish : G) :
    (c⁻¹*S finish*e)*(c⁻¹*S start*e)⁻¹ =
      c⁻¹*S (finish*start⁻¹)*c := by
  simp only [map_mul,map_inv]
  group

/-- When a literal return is split, the differences of the two
recorded frames multiply in spatial order, with the intermediate
frame cancelling exactly. -/
theorem recorded_frame_gap_concat (start mid finish : G) :
    (finish*mid⁻¹)*(mid*start⁻¹) = finish*start⁻¹ := by
  group

/-- In a common central quotient, an entry-frame change that is
already central does not change the block's endpoint gap. This lets
the grade be read locally without asserting literal frame equality. -/
theorem frame_gap_of_central_change (x y start changeBy : G)
    (commutes : Commute changeBy (start*y*start⁻¹)) :
    x⁻¹*(changeBy*start)*y*(changeBy*start)⁻¹ =
      x⁻¹*start*y*start⁻¹ := by
  calc
    _ = x⁻¹*(changeBy*(start*y*start⁻¹))*changeBy⁻¹ := by group
    _ = _ := by rw [commutes.eq]; group

/-- In the quotient at the first surviving layer, if adjacent
recorded gaps are central then all later changes of entry frame are
central too. A repeated block can therefore use the same graded
readout while still retaining both literal word-valued frames. -/
theorem central_gaps_give_same_block_readout (start : ℕ → G)
    (count : ℕ) (central : ∀ i < count, ∀ u : G, Commute (start (i+1)*(start i)⁻¹) u)
    (x y : G) (i : ℕ) (inside : i ≤ count) :
    x⁻¹*start i*y*(start i)⁻¹ = x⁻¹*start 0*y*(start 0)⁻¹ := by
  have transported (j : ℕ) (hj : j ≤ count) (z : G) :
      Commute (start j*(start 0)⁻¹) z := by
    induction j with
    | zero => simp
    | succ j ih =>
      have incoming := ih (by omega)
      have edge := central j (by omega) z
      have both := edge.mul_left incoming
      rw [recorded_frame_gap_concat] at both
      exact both
  have startEq : (start i*(start 0)⁻¹)*start 0 = start i := by group
  have reading := frame_gap_of_central_change x y (start 0) (start i*(start 0)⁻¹)
    (transported i inside _)
  rwa [startEq] at reading

/-- The ordered difference of a whole family of blocks is composed
using the actual preceding plus words as conjugations. -/
theorem difference_append (x y u v frame : G) :
    difference (x*u) (y*v) frame = x * difference u v frame * x⁻¹ * difference x y frame := by
  unfold difference
  group

/-- When the same marker is used at every end, recutting one whole
refined return group changes only the frame and outer conjugation. -/
theorem difference_marked_recut (S : G →* G) (x y x' y' c e frame : G)
    (plus : c*x' = S x*c) (minus : e*y' = S y*e) :
    difference x' y' (c⁻¹*S frame*e) = c⁻¹*S (difference x y frame)*c := by
  have plusShift : x' = c⁻¹*S x*c := by
    calc
      x' = c⁻¹*(c*x') := by group
      _ = c⁻¹*(S x*c) := by rw [plus]
      _ = _ := by group
  have minusShift : y' = e⁻¹*S y*e := by
    calc
      y' = e⁻¹*(e*y') := by group
      _ = e⁻¹*(S y*e) := by rw [minus]
      _ = _ := by group
  simp only [plusShift,minusShift,difference,map_mul,map_inv]
  group

/-- On a central layer, an affine marked update is corrected exactly
by solving z / S(z) = q for the current frame defect q. -/
theorem correct_marked_frame (S : G →* G) (c e frame z q : G)
    (remainder : c⁻¹*S frame*e = frame*q)
    (central : Commute (S z) e) (correction : z*(S z)⁻¹ = q) :
    c⁻¹*S (frame*z)*e = frame*z := by
  rw [map_mul]
  calc
    _ = (c⁻¹*S frame)*(S z*e) := by group
    _ = (c⁻¹*S frame*e)*S z := by rw [central.eq]; group
    _ = _ := by rw [remainder,← correction]; group

/-- At a central readout, the entire sequence of child blocks
contributes once, in order. The common frame is used for every block. -/
theorem difference_readout_blocks {H : Type*} [Group H] (read : G →* H)
    (x y : A → G) (frame : G) (blocks : List A)
    (central : ∀ a b, Commute (read (x a)) (read (difference (x b) (y b) frame))) :
    read (difference (blocks.map x).prod (blocks.map y).prod frame) =
      ((blocks.map (fun a => read (difference (x a) (y a) frame))).reverse).prod := by
  induction blocks with
  | nil => simp [difference]
  | cons a rest ih =>
    simp only [List.map_cons,List.prod_cons]
    rw [difference_append,map_mul,map_mul,map_mul,map_inv,ih]
    have commutes : Commute (read (x a))
        ((rest.map (fun b => read (difference (x b) (y b) frame))).reverse.prod) := by
      apply Commute.list_prod_right
      intro v hv
      rw [List.mem_reverse] at hv
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hv
      exact central a b
    rw [commutes.eq,List.reverse_cons,List.prod_append,List.prod_singleton]
    group

/-- The common marked recut makes the first surviving central
readout an exact substitution law on the whole return family. -/
theorem marked_family_readout_transport {H : Type*} [Group H]
    (read : G →* H) (S : G →* G) (x y : A → G) (children : A → List A)
    (c e frame : G)
    (plus : ∀ a, c*((children a).map x).prod = S (x a)*c)
    (minus : ∀ a, e*((children a).map y).prod = S (y a)*e)
    (fixed : c⁻¹*S frame*e = frame)
    (central : ∀ a b, Commute (read (x a)) (read (difference (x b) (y b) frame)))
    (recutCentral : ∀ a, Commute (read c) (read (S (difference (x a) (y a) frame))))
    (a : A) :
    (((children a).map (fun b => read (difference (x b) (y b) frame))).reverse).prod =
      read (S (difference (x a) (y a) frame)) := by
  rw [← difference_readout_blocks read x y frame (children a) central]
  have update := difference_marked_recut S (x a) (y a)
    ((children a).map x).prod ((children a).map y).prod c e frame (plus a) (minus a)
  rw [fixed] at update
  rw [update,map_mul,map_mul,map_inv,mul_assoc,← (recutCentral a).eq]
  group

end MarkedHolonomy

/-- Every nonempty homogeneous product of nonunit conjugate modes
avoids eigenvalue one under every positive recut period. -/
theorem nonunit_graded_power_ne_one {L : Type*} [Field L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] [Normal ℚ L] (beta : L)
    (nonunit : 1 < |Algebra.norm ℚ beta|) (xs : List L) (nonempty : xs ≠ [])
    (conjugates : ∀ x ∈ xs, IsConjRoot ℚ beta x)
    (p : ℕ) (positive : 0 < p) : xs.prod ^ p ≠ 1 := by
  intro impossible
  let power := (List.replicate p xs).flatten
  have count : power.length = p*xs.length := by
    simp [power,List.map_replicate,List.sum_replicate]
  have productAt (q : ℕ) : (List.replicate q xs).flatten.prod = xs.prod^q := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [List.replicate_succ,List.flatten_cons,List.prod_append,ih,pow_succ']
  have product : power.prod = xs.prod^p := productAt p
  have positiveCount : 0 < xs.length := List.length_pos_iff.mpr nonempty
  apply Foundations.Substitutions.Dynamics.NonunitConjugateProducts.nonunit_higher_conjugate_product_ne
    beta nonunit (power++[beta])
  · rw [List.length_append,count,List.length_singleton]
    have := Nat.mul_pos positive positiveCount
    omega
  · intro z hz
    rcases List.mem_append.mp hz with first | second
    · obtain ⟨w,hw,hz⟩ := List.mem_flatten.mp first
      have eq : w = xs := (List.mem_replicate.mp hw).2
      rw [eq] at hz
      exact conjugates z hz
    · have eq := List.mem_singleton.mp second
      subst z
      exact IsConjRoot.refl
  · rw [List.prod_append,product,impossible,List.prod_singleton,one_mul]

/-- On a finite-dimensional layer with no fixed vector the affine
frame correction is uniquely solvable. -/
theorem unique_graded_frame_correction {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (S : Module.End K V)
    (noFixed : ∀ x, S x = x → x = 0) (q : V) :
    ∃! z, z-S z = q := by
  let defect : Module.End K V := LinearMap.id-S
  have injective : Function.Injective defect := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    change x-S x = 0 at hx
    exact noFixed x (sub_eq_zero.mp hx).symm
  have onto : Function.Surjective defect :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp injective
  obtain ⟨z,hz⟩ := onto q
  refine ⟨z,hz,?_⟩
  intro u hu
  exact injective (hu.trans hz.symm)

end PisotSpec.StaggeredReturnFamily
