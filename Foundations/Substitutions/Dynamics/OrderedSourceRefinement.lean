import Foundations.Substitutions.Dynamics.StaggeredReturnFamily

/-! A depth refinement of an overlap sweep, with the original word
indices carried through every row. Each refinement step can also be
read as an ordered sweep of the whole expanded words. -/

namespace PisotSpec.OrderedSourceRefinement

open Subst StaggeredReturnFamily

variable {n : ℕ}

abbrev Pair (x y : List (Fin n)) := Fin x.length × Fin y.length

def read {x y : List (Fin n)} (ell : Fin n → ℝ) (shift : ℝ) (p : Pair x y) :
    Overlap n :=
  (x.get p.1,y.get p.2,shift + pos ell y p.2.val - pos ell x p.1.val)

def rank {x y : List (Fin n)} (p : Pair x y) : ℕ := p.1.val+p.2.val

abbrev Legal (x y : List (Fin n)) (ell : Fin n → ℝ) (shift : ℝ) :=
  {p : Pair x y // IsOverlap ell (read ell shift p)}

private theorem literal_prefix_split (sigma : Subst n) (w : List (Fin n)) (i : Fin w.length)
    (j : Fin (sigma.img (w.get i)).length) :
    ∃ k : Fin (w.flatMap sigma.img).length,
      k.val = ((w.take i.val).flatMap sigma.img).length + j.val ∧
      (w.flatMap sigma.img).take k.val =
        (w.take i.val).flatMap sigma.img ++ (sigma.img (w.get i)).take j.val ∧
      (w.flatMap sigma.img).get k = (sigma.img (w.get i)).get j := by
  have hj : j.val < (sigma.img w[i.val]).length := j.isLt
  obtain ⟨k,bound,split,label⟩ :=
    Foundations.Substitutions.Dynamics.ContactTheory.subst_take_conv sigma.img w i.val j.val i.isLt hj
  change k < (w.flatMap sigma.img).length at bound
  change (w.flatMap sigma.img).take k =
    (w.take i.val).flatMap sigma.img ++ (sigma.img (w.get i)).take j.val at split
  have index := congrArg List.length split
  simp only [List.length_take,min_eq_left bound.le,List.length_append,
    min_eq_left j.isLt.le] at index
  exact ⟨⟨k,bound⟩,index,split,label⟩

/-- The child index is the length of the preceding inflated prefix
plus the occurrence index inside the original parent's image. -/
def embed (sigma : Subst n) (w : List (Fin n)) (i : Fin w.length)
    (j : Fin (sigma.img (w.get i)).length) : Fin (w.flatMap sigma.img).length :=
  ⟨((w.take i.val).flatMap sigma.img).length+j.val, by
    obtain ⟨k,eq,_,_⟩ := literal_prefix_split sigma w i j
    exact eq ▸ k.isLt⟩

theorem embed_prefix (sigma : Subst n) (w : List (Fin n)) (i : Fin w.length)
    (j : Fin (sigma.img (w.get i)).length) :
    (w.flatMap sigma.img).take (embed sigma w i j).val =
      (w.take i.val).flatMap sigma.img ++ (sigma.img (w.get i)).take j.val := by
  obtain ⟨k,eq,pre,_⟩ := literal_prefix_split sigma w i j
  change (w.flatMap sigma.img).take (((w.take i.val).flatMap sigma.img).length+j.val) = _
  rwa [← eq]

theorem embed_label (sigma : Subst n) (w : List (Fin n)) (i : Fin w.length)
    (j : Fin (sigma.img (w.get i)).length) :
    (w.flatMap sigma.img).get (embed sigma w i j) = (sigma.img (w.get i)).get j := by
  obtain ⟨k,eq,_,label⟩ := literal_prefix_split sigma w i j
  have id : embed sigma w i j = k := Fin.ext eq.symm
  rwa [id]

theorem embed_pos (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell)
    (w : List (Fin n)) (i : Fin w.length) (j : Fin (sigma.img (w.get i)).length) :
    pos ell (w.flatMap sigma.img) (embed sigma w i j).val =
      beta * pos ell w i.val + pos ell (sigma.img (w.get i)) j.val := by
  unfold pos
  rw [embed_prefix,List.map_append,List.sum_append]
  exact congrArg (fun z => z + _) (len_flatMap ell sigma.img beta (sigma.len_img lengths) (w.take i.val))

theorem embed_order (sigma : Subst n) (w : List (Fin n)) (i i' : Fin w.length)
    (order : i < i') (j : Fin (sigma.img (w.get i)).length)
    (j' : Fin (sigma.img (w.get i')).length) :
    embed sigma w i j < embed sigma w i' j' := by
  have inside : i.val+1 ≤ i'.val := Nat.succ_le_of_lt order
  obtain ⟨rest,eq⟩ := List.take_prefix_take_left (l := w) inside
  have longer : ((w.take (i.val+1)).flatMap sigma.img).length ≤
      ((w.take i'.val).flatMap sigma.img).length := by
    rw [← eq,List.flatMap_append,List.length_append]
    exact Nat.le_add_right _ _
  rw [List.take_succ_eq_append_getElem i.isLt,List.flatMap_append,List.length_append,
    List.flatMap_singleton] at longer
  change ((w.take i.val).flatMap sigma.img).length+j.val <
    ((w.take i'.val).flatMap sigma.img).length+j'.val
  have localInside : j.val < (sigma.img w[i.val]).length := j.isLt
  omega

private theorem embed_covers (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (w : List (Fin n))
    (i : Fin (w.flatMap sigma.img).length) :
    ∃ q : Fin w.length, ∃ j : Fin (sigma.img (w.get q)).length, embed sigma w q j = i := by
  obtain ⟨q,j,hq,hj,_,atPos⟩ :=
    flatMap_tile ell sigma.img beta (sigma.len_img lengths) w i.val i.isLt
  let q' : Fin w.length := ⟨q,hq⟩
  let j' : Fin (sigma.img (w.get q')).length := ⟨j,hj⟩
  refine ⟨q',j',?_⟩
  have posEq : pos ell (w.flatMap sigma.img) (embed sigma w q' j').val =
    pos ell (w.flatMap sigma.img) i.val :=
    (embed_pos sigma lengths w q' j').trans atPos.symm
  apply Fin.ext
  by_contra different
  rcases lt_or_gt_of_ne different with order | order
  · exact (pos_strictMono ell lengths.1 _ order i.isLt.le).ne posEq
  · exact (pos_strictMono ell lengths.1 _ order (embed sigma w q' j').isLt.le).ne posEq.symm

/-- Two positively overlapping pairs cannot reverse the order on
their two original sheets. -/
private theorem no_inversion {x y : List (Fin n)} {ell : Fin n → ℝ}
    (positive : ∀ a, 0 < ell a) {shift : ℝ} (p q : Legal x y ell shift)
    (first : p.val.1 < q.val.1) (second : q.val.2 < p.val.2) : False := by
  have xp := pos_mono ell positive x (Nat.succ_le_of_lt first)
  have yp := pos_mono ell positive y (Nat.succ_le_of_lt second)
  rw [pos_succ ell x _ p.val.1.isLt] at xp
  rw [pos_succ ell y _ q.val.2.isLt] at yp
  have hp := p.property.1
  have hq := q.property.2
  change shift + pos ell y p.val.2.val - pos ell x p.val.1.val < ell (x.get p.val.1) at hp
  change -ell (y.get q.val.2) < shift + pos ell y q.val.2.val - pos ell x q.val.1.val at hq
  simp only [List.get_eq_getElem] at hp hq
  linarith

private theorem rank_orders_tracks {x y : List (Fin n)} {ell : Fin n → ℝ}
    (positive : ∀ a, 0 < ell a) {shift : ℝ} (p q : Legal x y ell shift)
    (order : rank p.val < rank q.val) :
    p.val.1 ≤ q.val.1 ∧ p.val.2 ≤ q.val.2 := by
  constructor
  · by_contra! earlier
    have later : p.val.2 < q.val.2 := by
      have h : q.val.1.val < p.val.1.val := earlier
      change p.val.2.val < q.val.2.val
      unfold rank at order
      omega
    exact no_inversion positive q p earlier later
  · by_contra! earlier
    have later : p.val.1 < q.val.1 := by
      have h : q.val.2.val < p.val.2.val := earlier
      change p.val.1.val < q.val.1.val
      unfold rank at order
      omega
    exact no_inversion positive p q later earlier

/-- The exit words read from two consecutive legal index pairs
are exactly the increments of the two literal prefix words. -/
theorem consecutive_slots_emit_literal_prefixes {x y : List (Fin n)} {ell : Fin n → ℝ}
    (positive : ∀ a, 0 < ell a) {shift : ℝ} (p q : Legal x y ell shift)
    (before : rank p.val < rank q.val)
    (noBetween : ∀ r : Legal x y ell shift, rank p.val < rank r.val →
      rank r.val < rank q.val → False) :
    x.take p.val.1.val ++ (exitWords ell (read ell shift p.val)).1 = x.take q.val.1.val ∧
    y.take p.val.2.val ++ (exitWords ell (read ell shift p.val)).2 = y.take q.val.2.val := by
  have mono := rank_orders_tracks positive p q before
  let i := p.val.1.val
  let j := p.val.2.val
  let I := q.val.1.val
  let J := q.val.2.val
  have hi : i < x.length := p.val.1.isLt
  have hj : j < y.length := p.val.2.isLt
  have hi' : I < x.length := q.val.1.isLt
  have hj' : J < y.length := q.val.2.isLt
  have ip : i ≤ I := mono.1
  have jp : j ≤ J := mono.2
  have advances : i+j < I+J := before
  let X := pos ell x (i+1)
  let Y := shift + pos ell y (j+1)
  have Xpos : X = pos ell x i + ell x[i] := pos_succ ell x i hi
  have Ypos : Y = shift + pos ell y j + ell y[j] := by
    dsimp only [Y]
    rw [pos_succ ell y j hj]
    ring
  have leftP : shift + pos ell y j < X := by
    have h := p.property.1
    change shift+pos ell y j-pos ell x i < ell (x.get p.val.1) at h
    simp only [List.get_eq_getElem] at h
    linarith only [Xpos,h]
  have rightP : pos ell x i < Y := by
    have h := p.property.2
    change -ell (y.get p.val.2) < shift+pos ell y j-pos ell x i at h
    simp only [List.get_eq_getElem] at h
    linarith only [Ypos,h]
  have leftQ : shift + pos ell y J < pos ell x (I+1) := by
    have h := q.property.1
    change shift+pos ell y J-pos ell x I < ell x[I] at h
    rw [pos_succ ell x I hi']
    linarith
  have rightQ : pos ell x I < shift + pos ell y (J+1) := by
    have h := q.property.2
    change -ell y[J] < shift+pos ell y J-pos ell x I at h
    rw [pos_succ ell y J hj']
    linarith
  have mustX (h : X ≤ Y) : i<I := by
    by_contra! no
    have same := ip.antisymm no
    have move : j+1 ≤ J := by omega
    have later := pos_mono ell positive y move
    rw [← same] at leftQ
    change shift+pos ell y J < X at leftQ
    change X ≤ shift+pos ell y (j+1) at h
    linarith only [later,leftQ,h]
  have mustY (h : Y ≤ X) : j<J := by
    by_contra! no
    have same := jp.antisymm no
    have move : i+1 ≤ I := by omega
    have later := pos_mono ell positive x move
    rw [← same] at rightQ
    change pos ell x I < Y at rightQ
    change Y ≤ pos ell x (i+1) at h
    linarith only [later,rightQ,h]
  have signs (h : X < Y) : ell (read ell shift p.val).1 <
      (read ell shift p.val).2.2 + ell (read ell shift p.val).2.1 := by
    simp only [read,List.get_eq_getElem]
    linarith only [Xpos,Ypos,h]
  have signs' (h : Y < X) : (read ell shift p.val).2.2 + ell (read ell shift p.val).2.1 <
      ell (read ell shift p.val).1 := by
    simp only [read,List.get_eq_getElem]
    linarith only [Xpos,Ypos,h]
  have equality (h : X = Y) : ell (read ell shift p.val).1 =
      (read ell shift p.val).2.2 + ell (read ell shift p.val).2.1 := by
    simp only [read,List.get_eq_getElem]
    linarith only [Xpos,Ypos,h]
  have skip (r : Legal x y ell shift) (hir : r.val.1.val ≤ I) (hjr : r.val.2.val ≤ J)
      (advance : i+j < rank r.val) : r.val.1.val = I ∧ r.val.2.val = J := by
    have h : I+J ≤ rank r.val := le_of_not_gt (fun order => noBetween r advance order)
    unfold rank at h
    omega
  rcases lt_trichotomy X Y with less | tie | more
  · have ix := mustX less.le
    have inX : i+1 < x.length := by omega
    let r : Legal x y ell shift := ⟨(⟨i+1,inX⟩,p.val.2),by
      change shift+pos ell y j-X < ell x[i+1] ∧ -ell y[j] < shift+pos ell y j-X
      constructor
      · linarith [positive x[i+1]]
      · linarith only [Ypos,less]⟩
    obtain ⟨eqX,eqY⟩ := skip r (by change i+1 ≤ I; omega) jp
      (by change i+j < (i+1)+j; omega)
    change i+1=I at eqX
    change j=J at eqY
    simp only [exitWords,if_pos (signs less)]
    change x.take i ++ [(x.get p.val.1)] = x.take I ∧ y.take j ++ [] = y.take J
    rw [← eqX,← eqY,List.take_succ_eq_append_getElem hi,List.append_nil]
    exact ⟨rfl,rfl⟩
  · have ix := mustX tie.le
    have jy := mustY tie.ge
    have inX : i+1 < x.length := by omega
    have inY : j+1 < y.length := by omega
    let r : Legal x y ell shift := ⟨(⟨i+1,inX⟩,⟨j+1,inY⟩),by
      change Y-X < ell x[i+1] ∧ -ell y[j+1] < Y-X
      rw [tie,sub_self]
      exact ⟨positive _,neg_neg_of_pos (positive _)⟩⟩
    obtain ⟨eqX,eqY⟩ := skip r (by change i+1 ≤ I; omega) (by change j+1 ≤ J; omega)
      (by change i+j < (i+1)+(j+1); omega)
    change i+1=I at eqX
    change j+1=J at eqY
    simp only [exitWords,equality tie,lt_irrefl,if_false]
    change x.take i ++ [(x.get p.val.1)] = x.take I ∧
      y.take j ++ [(y.get p.val.2)] = y.take J
    rw [← eqX,← eqY,List.take_succ_eq_append_getElem hi,List.take_succ_eq_append_getElem hj]
    exact ⟨rfl,rfl⟩
  · have jy := mustY more.le
    have inY : j+1 < y.length := by omega
    let r : Legal x y ell shift := ⟨(p.val.1,⟨j+1,inY⟩),by
      change Y-pos ell x i < ell x[i] ∧ -ell y[j+1] < Y-pos ell x i
      constructor
      · linarith only [Xpos,more]
      · linarith [positive y[j+1]]⟩
    obtain ⟨eqX,eqY⟩ := skip r ip (by change j+1 ≤ J; omega)
      (by change i+j < i+(j+1); omega)
    change i=I at eqX
    change j+1=J at eqY
    simp only [exitWords,if_neg (not_lt_of_ge (signs' more).le),if_pos (signs' more)]
    change x.take i ++ [] = x.take I ∧ y.take j ++ [(y.get p.val.2)] = y.take J
    rw [← eqX,← eqY,List.take_succ_eq_append_getElem hj,List.append_nil]
    exact ⟨rfl,rfl⟩

/-- At a unilateral cut two consecutive overlap cells share one
literal tile. At a common cut both ordinal positions change. -/
theorem consecutive_cells_share_tile_iff_unilateral {x y : List (Fin n)}
    {ell : Fin n → ℝ} (positive : ∀ a, 0 < ell a) {shift : ℝ}
    (p q : Legal x y ell shift) (before : rank p.val < rank q.val)
    (noBetween : ∀ r : Legal x y ell shift, rank p.val < rank r.val →
      rank r.val < rank q.val → False) :
    (p.val.1=q.val.1 ∨ p.val.2=q.val.2) ↔
      ell (read ell shift p.val).1 ≠ (read ell shift p.val).2.2 + ell (read ell shift p.val).2.1 := by
  have ⟨left,right⟩ := consecutive_slots_emit_literal_prefixes positive p q before noBetween
  have L := congrArg List.length left
  have R := congrArg List.length right
  simp only [List.length_append,List.length_take,min_eq_left p.val.1.isLt.le,
    min_eq_left p.val.2.isLt.le,min_eq_left q.val.1.isLt.le,min_eq_left q.val.2.isLt.le] at L R
  let X := ell (read ell shift p.val).1
  let Y := (read ell shift p.val).2.2 + ell (read ell shift p.val).2.1
  change (p.val.1=q.val.1 ∨ p.val.2=q.val.2) ↔ X≠Y
  rcases lt_trichotomy X Y with onlyX | both | onlyY
  · have step : (exitWords ell (read ell shift p.val)).2 = [] := by
      simp [exitWords,show ell (read ell shift p.val).1 <
        (read ell shift p.val).2.2+ell (read ell shift p.val).2.1 from onlyX]
    rw [step,List.length_nil,add_zero] at R
    exact iff_of_true (Or.inr (Fin.ext R)) onlyX.ne
  · have step : exitWords ell (read ell shift p.val) =
      ([(read ell shift p.val).1],[(read ell shift p.val).2.1]) := by
      simp [exitWords,show ell (read ell shift p.val).1 =
        (read ell shift p.val).2.2+ell (read ell shift p.val).2.1 from both]
    rw [step] at L R
    simp only [List.length_singleton] at L R
    refine iff_of_false ?_ (fun h => h both)
    rintro (one | two)
    · have contradiction := congrArg Fin.val one
      omega
    · have contradiction := congrArg Fin.val two
      omega
  · have step : (exitWords ell (read ell shift p.val)).1 = [] := by
      have order : (read ell shift p.val).2.2+ell (read ell shift p.val).2.1 <
          ell (read ell shift p.val).1 := onlyY
      simp [exitWords,order,not_lt_of_ge order.le]
    rw [step,List.length_nil,add_zero] at L
    exact iff_of_true (Or.inl (Fin.ext L)) onlyY.ne'

/-- A common cut between consecutive cells separates the literal
overlap graph across the whole sweep. No cell to its left can share
an original occurrence with a cell to its right. -/
theorem common_cut_separates_sweep {x y : List (Fin n)} {ell : Fin n → ℝ}
    (positive : ∀ a, 0 < ell a) {shift : ℝ} (p q : Legal x y ell shift)
    (before : rank p.val < rank q.val)
    (noBetween : ∀ r : Legal x y ell shift, rank p.val < rank r.val →
      rank r.val < rank q.val → False)
    (common : ell (read ell shift p.val).1 =
      (read ell shift p.val).2.2 + ell (read ell shift p.val).2.1)
    (a b : Legal x y ell shift) (atLeft : rank a.val ≤ rank p.val)
    (atRight : rank q.val ≤ rank b.val) :
    a.val.1 ≠ b.val.1 ∧ a.val.2 ≠ b.val.2 := by
  have components (u v : Legal x y ell shift) (order : rank u.val ≤ rank v.val) :
      u.val.1 ≤ v.val.1 ∧ u.val.2 ≤ v.val.2 := by
    rcases lt_or_eq_of_le order with strict | equal
    · exact rank_orders_tracks positive u v strict
    · have xs : u.val.1=v.val.1 := by
        rcases lt_trichotomy u.val.1 v.val.1 with lt | eq | gt
        · have before : v.val.2 < u.val.2 := by
            have xx : u.val.1.val < v.val.1.val := lt
            change v.val.2.val < u.val.2.val
            unfold rank at equal
            omega
          exact False.elim (no_inversion positive u v lt before)
        · exact eq
        · have before : u.val.2 < v.val.2 := by
            have xx : v.val.1.val < u.val.1.val := gt
            change u.val.2.val < v.val.2.val
            unfold rank at equal
            omega
          exact False.elim (no_inversion positive v u gt before)
      have ys : u.val.2=v.val.2 := by
        unfold rank at equal
        rw [xs] at equal
        exact Fin.ext (Nat.add_left_cancel equal)
      exact ⟨xs.le,ys.le⟩
  have left := components a p atLeft
  have right := components q b atRight
  have step := rank_orders_tracks positive p q before
  have different : ¬(p.val.1=q.val.1 ∨ p.val.2=q.val.2) := by
    intro shares
    exact ((consecutive_cells_share_tile_iff_unilateral positive p q before noBetween).mp shares) common
  have h1 := lt_of_le_of_ne step.1 (fun eq => different (Or.inl eq))
  have h2 := lt_of_le_of_ne step.2 (fun eq => different (Or.inr eq))
  exact ⟨(left.1.trans_lt (h1.trans_le right.1)).ne,(left.2.trans_lt (h2.trans_le right.2)).ne⟩

private theorem no_middle_in_strict_slice {P : Type*} (size : P → ℕ) (pre post : List P)
    (a b u : P) (ordered : (pre++a::b::post).Pairwise (fun p q => size p < size q))
    (inList : u ∈ pre++a::b::post) (afterA : size a < size u) (beforeB : size u < size b) :
    False := by
  rcases List.mem_append.mp inList with before | rest
  · have h := (List.pairwise_append.mp ordered).2.2 u before a (by simp)
    omega
  · rcases List.mem_cons.mp rest with rfl | rest
    · omega
    rcases List.mem_cons.mp rest with rfl | after
    · omega
    have tail := (List.pairwise_append.mp ordered).2.1
    have h := (List.pairwise_cons.mp (List.pairwise_cons.mp tail).2).1 u after
    omega

/-- A consecutive slice carries the exact two intervening words.
Its output words are assembled from the cut events of the indexed list. -/
theorem ordered_slice_reads_literal_words {x y : List (Fin n)} {ell : Fin n → ℝ}
    (positive : ∀ a, 0 < ell a) (shift : ℝ) (i0 i1 j0 j1 : ℕ)
    (sweep : List (Pair x y))
    (ordered : sweep.Pairwise (fun p q => rank p < rank q))
    (coverage : ∀ p : Pair x y, p ∈ sweep ↔
      i0 ≤ p.1.val ∧ p.1.val < i1 ∧ j0 ≤ p.2.val ∧ p.2.val < j1 ∧
      IsOverlap ell (read ell shift p))
    (first last : Pair x y) (middle : List (Pair x y))
    (within : (first :: middle ++ [last]) <:+: sweep) :
    let cells := (first::middle).map (read ell shift)
    x.take first.1.val ++ projectWord ell true cells = x.take last.1.val ∧
    y.take first.2.val ++ projectWord ell false cells = y.take last.2.val := by
  dsimp only
  let exits (p q : Pair x y) :=
    x.take p.1.val ++ (exitWords ell (read ell shift p)).1 = x.take q.1.val ∧
    y.take p.2.val ++ (exitWords ell (read ell shift p)).2 = y.take q.2.val
  have chain : (first :: middle ++ [last]).IsChain exits := by
    apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    intro a b pre post eq
    obtain ⟨u,v,mapEq⟩ := within
    have all : sweep = (u++pre) ++ a::b::(post++v) := by
      rw [← mapEq,eq]
      simp [List.append_assoc]
    have before : rank a < rank b := by
      rw [all] at ordered
      have tail := (List.pairwise_append.mp ordered).2.1
      exact (List.pairwise_cons.mp tail).1 _ (by simp)
    have left := (coverage a).mp (by rw [all]; simp)
    have right := (coverage b).mp (by rw [all]; simp)
    let p : Legal x y ell shift := ⟨a,left.2.2.2.2⟩
    let q : Legal x y ell shift := ⟨b,right.2.2.2.2⟩
    apply consecutive_slots_emit_literal_prefixes positive p q before
    intro r afterA beforeB
    have min := rank_orders_tracks positive p r afterA
    have max := rank_orders_tracks positive r q beforeB
    have inList : r.val ∈ sweep :=
      (coverage _).mpr ⟨left.1.trans min.1,lt_of_le_of_lt max.1 right.2.1,
        left.2.2.1.trans min.2,lt_of_le_of_lt max.2 right.2.2.2.1,r.property⟩
    rw [all] at ordered inList
    exact no_middle_in_strict_slice rank (u++pre) (post++v) a b r.val ordered inList afterA beforeB
  clear within
  induction middle generalizing first with
  | nil =>
    have step : exits first last := by simpa using chain
    simpa [projectWord] using step
  | cons next tail ih =>
    have step : exits first next ∧ (next::tail++[last]).IsChain exits :=
      List.isChain_cons_cons.mp chain
    have finish := ih next step.2
    constructor
    · simp only [List.map_cons,projectWord,List.flatMap_cons,if_true] at finish ⊢
      rw [← List.append_assoc,step.1.1]
      exact finish.1
    · simp only [List.map_cons,projectWord,List.flatMap_cons,Bool.false_eq_true,if_false] at finish ⊢
      rw [← List.append_assoc,step.1.2]
      exact finish.2

private theorem embed_read {x y : List (Fin n)} (sigma : Subst n)
    {beta : ℝ} {ell : Fin n → ℝ} (lengths : sigma.LengthVec beta ell) (shift : ℝ)
    (p : Pair x y) (a : Fin (sigma.img (x.get p.1)).length)
    (b : Fin (sigma.img (y.get p.2)).length) :
    read ell (beta*shift) (embed sigma x p.1 a,embed sigma y p.2 b) =
      sigma.pairChild beta ell (read ell shift p) a.val b.val := by
  apply Prod.ext
  · simp only [read,embed_label]
    rw [pairChild_fst a.isLt]
    rfl
  · apply Prod.ext
    · simp only [read,embed_label]
      rw [pairChild_snd b.isLt]
      rfl
    · simp only [read,pairChild_off,embed_pos sigma lengths]
      ring

private theorem overlap_to_inv (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ)
    (p : Overlap n) (a b : ℕ)
    (inside : sigma.InRange p (a,b)) (h : IsOverlap ell (sigma.pairChild beta ell p a b)) :
    sigma.SInv beta ell p a b := by
  have plus := h.1
  have minus := h.2
  rw [pairChild_off,pairChild_fst inside.1] at plus
  rw [pairChild_off,pairChild_snd inside.2] at minus
  refine ⟨inside,?_,?_⟩
  · rw [endY_eq inside.2]
    linarith
  · rw [endX_eq inside.1]
    linarith

private theorem child_overlap_gives_parent {x y : List (Fin n)} (sigma : Subst n)
    {beta : ℝ} (hb : 0 < beta) {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (shift : ℝ)
    (p : Pair x y) (a : Fin (sigma.img (x.get p.1)).length)
    (b : Fin (sigma.img (y.get p.2)).length)
    (child : IsOverlap ell
      (read ell (beta*shift) (embed sigma x p.1 a,embed sigma y p.2 b))) :
    IsOverlap ell (read ell shift p) := by
  rw [embed_read sigma lengths] at child
  have hp := child.1
  have hm := child.2
  rw [pairChild_off,pairChild_fst a.isLt] at hp
  rw [pairChild_off,pairChild_snd b.isLt] at hm
  obtain ⟨x0,x1⟩ := sigma.img_tile_bounds lengths (x.get p.1) a.val a.isLt
  obtain ⟨y0,y1⟩ := sigma.img_tile_bounds lengths (y.get p.2) b.val b.isLt
  simp only [read,IsOverlap] at hp hm ⊢
  constructor
  · exact lt_of_mul_lt_mul_left (by linarith) hb.le
  · exact lt_of_mul_lt_mul_left (by linarith) hb.le

private noncomputable def localPairs (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ)
    (s : Overlap n) : List (ℕ×ℕ) :=
  indexedSweep sigma beta ell s ((sigma.img s.1).length+(sigma.img s.2.1).length)
    (sigma.startJ beta ell s,sigma.startK beta ell s)

private noncomputable def placeChild {x y : List (Fin n)} (sigma : Subst n) {beta : ℝ}
    {ell : Fin n → ℝ} (lengths : sigma.LengthVec beta ell) {shift : ℝ}
    (p : Legal x y ell shift) (a b : ℕ) (q : sigma.SInv beta ell (read ell shift p.val) a b) :
    Legal (x.flatMap sigma.img) (y.flatMap sigma.img) ell (beta*shift) :=
  ⟨(embed sigma x p.val.1 ⟨a,q.1.1⟩,embed sigma y p.val.2 ⟨b,q.1.2⟩),
    by rw [embed_read sigma lengths]; exact pairChild_isOverlap q⟩

private noncomputable def row {x y : List (Fin n)} (sigma : Subst n) {beta : ℝ}
    {ell : Fin n → ℝ} (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {shift : ℝ}
    (p : Legal x y ell shift) :
    List (Legal (x.flatMap sigma.img) (y.flatMap sigma.img) ell (beta*shift)) :=
  let s := read ell shift p.val
  (localPairs sigma beta ell s).pmap
    (fun t ok => placeChild sigma lengths p t.1 t.2 ok)
    (fun t seen => (complete_indexed_sweep sigma lengths hb p.property).2.1 t.1 t.2 |>.mp seen)

private theorem row_reads {x y : List (Fin n)} (sigma : Subst n) {beta : ℝ}
    {ell : Fin n → ℝ} (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {shift : ℝ}
    (p : Legal x y ell shift) :
    (row sigma lengths hb p).map (fun q => read ell (beta*shift) q.val) =
      sigma.trapSub beta ell (read ell shift p.val) := by
  unfold row
  rw [List.map_pmap]
  have h := (complete_indexed_sweep sigma lengths hb p.property).2.2
  rw [← h]
  rw [← List.pmap_eq_map (fun t seen => (complete_indexed_sweep sigma lengths hb p.property).2.1 t.1 t.2 |>.mp seen)]
  apply List.pmap_congr_left
  intro t _ q _
  exact embed_read sigma lengths shift p.val ⟨t.1,q.1.1⟩ ⟨t.2,q.1.2⟩

private theorem row_strict {x y : List (Fin n)} (sigma : Subst n) {beta : ℝ}
    {ell : Fin n → ℝ} (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {shift : ℝ}
    (p : Legal x y ell shift) :
    (row sigma lengths hb p).Pairwise (fun q r => rank q.val < rank r.val) := by
  unfold row
  rw [List.pairwise_pmap]
  apply (indexedSweep_strict _ _ _ _ _ _).1.imp
  intro a b order h1 h2
  change (((x.take p.val.1.val).flatMap sigma.img).length+a.1) +
      (((y.take p.val.2.val).flatMap sigma.img).length+a.2) <
    (((x.take p.val.1.val).flatMap sigma.img).length+b.1) +
      (((y.take p.val.2.val).flatMap sigma.img).length+b.2)
  omega

private theorem rows_in_order {x y : List (Fin n)} (sigma : Subst n) {beta : ℝ}
    {ell : Fin n → ℝ} (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {shift : ℝ}
    (p q : Legal x y ell shift) (before : rank p.val < rank q.val) :
    ∀ a ∈ row sigma lengths hb p, ∀ b ∈ row sigma lengths hb q, rank a.val < rank b.val := by
  intro a ah b bh
  have same := rank_orders_tracks lengths.1 p q before
  unfold row at ah bh
  obtain ⟨⟨i,j⟩,seenA,rfl⟩ := List.mem_pmap.mp ah
  obtain ⟨⟨k,l⟩,seenB,rfl⟩ := List.mem_pmap.mp bh
  have invA := (complete_indexed_sweep sigma lengths hb p.property).2.1 i j |>.mp seenA
  have invB := (complete_indexed_sweep sigma lengths hb q.property).2.1 k l |>.mp seenB
  let a := placeChild sigma lengths p i j invA
  let b := placeChild sigma lengths q k l invB
  change rank a.val < rank b.val
  by_cases first : p.val.1 < q.val.1
  · have earlier : a.val.1 < b.val.1 := embed_order sigma x _ _ first _ _
    have later : a.val.2 ≤ b.val.2 := by
      by_contra! h
      exact no_inversion lengths.1 a b earlier h
    have first : a.val.1.val < b.val.1.val := earlier
    have second : a.val.2.val ≤ b.val.2.val := later
    unfold rank
    omega
  · have other : p.val.2 < q.val.2 := by
      have e : p.val.1 = q.val.1 := same.1.antisymm (le_of_not_gt first)
      unfold rank at before
      rw [e] at before
      exact Nat.lt_of_add_lt_add_left before
    have earlier : a.val.2 < b.val.2 := embed_order sigma y _ _ other _ _
    have later : a.val.1 ≤ b.val.1 := by
      by_contra! h
      exact no_inversion lengths.1 b a h earlier
    have first : a.val.1.val ≤ b.val.1.val := later
    have second : a.val.2.val < b.val.2.val := earlier
    unfold rank
    omega

/-- The complete refined rows concatenate in their original order.
The list enumerates all positive overlaps of the expanded literal
words, with each original occurrence pair retained. -/
theorem refine_whole_literal_sweep {x y : List (Fin n)} (sigma : Subst n) {beta : ℝ}
    {ell : Fin n → ℝ} (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {shift : ℝ}
    (parents : List (Legal x y ell shift))
    (complete : ∀ p : Legal x y ell shift, p ∈ parents)
    (ordered : parents.Pairwise (fun p q => rank p.val < rank q.val)) :
    ∃ fine : List (Legal (x.flatMap sigma.img) (y.flatMap sigma.img) ell (beta*shift)),
      (∀ q, q ∈ fine) ∧ fine.Pairwise (fun q r => rank q.val < rank r.val) ∧
      fine.map (fun q => read ell (beta*shift) q.val) =
        (parents.map (fun p => read ell shift p.val)).flatMap (sigma.trapSub beta ell) := by
  refine ⟨parents.flatMap (row sigma lengths hb),?_,?_,?_⟩
  · intro q
    obtain ⟨i,a,ai⟩ := embed_covers sigma lengths x q.val.1
    obtain ⟨j,b,bj⟩ := embed_covers sigma lengths y q.val.2
    have legal : IsOverlap ell (read ell (beta*shift)
        (embed sigma x i a,embed sigma y j b)) := by
      rw [ai,bj]
      exact q.property
    let p : Legal x y ell shift :=
      ⟨(i,j),child_overlap_gives_parent sigma hb lengths shift (i,j) a b legal⟩
    apply List.mem_flatMap.mpr
    refine ⟨p,complete p,?_⟩
    have localOverlap : IsOverlap ell (sigma.pairChild beta ell (read ell shift p.val) a.val b.val) :=
      (embed_read sigma lengths shift p.val a b) ▸ legal
    have inv := overlap_to_inv sigma beta ell (read ell shift p.val) a.val b.val ⟨a.isLt,b.isLt⟩ localOverlap
    have seen := (complete_indexed_sweep sigma lengths hb p.property).2.1 _ _ |>.mpr inv
    unfold row
    refine List.mem_pmap.mpr ⟨(a.val,b.val),seen,?_⟩
    apply Subtype.ext
    exact Prod.ext ai bj
  · rw [List.pairwise_flatMap]
    exact ⟨fun p _ => row_strict sigma lengths hb p,ordered.imp (rows_in_order sigma lengths hb _ _)⟩
  · rw [List.map_flatMap,List.flatMap_map]
    simp only [row_reads sigma lengths hb]

/-- Iterating the native sweep gives the same ordered indexed
population as sweeping the fully expanded parent words directly.
This is an occurrence statement, so equal state values cannot cause
two distinct pieces to be merged. -/
theorem indexed_literal_sweep_every_depth (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) (o : Overlap n)
    (initial : IsOverlap ell o) (m : ℕ) :
    let x := sigma.iter m o.1
    let y := sigma.iter m o.2.1
    let shift := beta^m * o.2.2
    ∃ pairs : List (Legal x y ell shift), (∀ q, q ∈ pairs) ∧
      pairs.Pairwise (fun q r => rank q.val < rank r.val) ∧
      pairs.map (fun q => read ell shift q.val) = wordIter (sigma.trapSub beta ell) m o := by
  induction m with
  | zero =>
    simp only [Subst.iter,pow_zero,one_mul,wordIter]
    let p : Legal [o.1] [o.2.1] ell (beta^0*o.2.2) :=
      ⟨(⟨0,by simp⟩,⟨0,by simp⟩), by simpa [read,pos_zero] using initial⟩
    refine ⟨[p],?_,by simp,?_⟩
    · intro q
      apply List.mem_singleton.mpr
      apply Subtype.ext
      apply Prod.ext <;> apply Fin.ext
      · have h : q.val.1.val < 1 := q.val.1.isLt
        show q.val.1.val = 0
        omega
      · have h : q.val.2.val < 1 := q.val.2.isLt
        show q.val.2.val = 0
        omega
    · simp [read,pos_zero]
  | succ m ih =>
    obtain ⟨parents,complete,ordered,reads⟩ := ih
    obtain ⟨fine,covers,follows,identify⟩ :=
      refine_whole_literal_sweep sigma lengths hb parents complete ordered
    rw [reads] at identify
    dsimp only [Subst.iter,wordIter]
    rw [show beta^(m+1)*o.2.2 = beta*(beta^m*o.2.2) by rw [pow_succ',mul_assoc]]
    exact ⟨fine,covers,follows,identify⟩

/-- The recursive sweep is placed in one literal original word at
every depth. Its positions are ordered by their actual source indices
and are read against the same shifted return anchor. -/
theorem native_sweep_in_one_source (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) (o : Overlap n)
    (initial : IsOverlap ell o) (actual : sigma.RealOverlap beta ell o) :
    ∃ d : ℕ, ∃ root : Fin n,
      let w := sigma.iter d root
      ∃ left right anchor₁ anchor₂ : Fin w.length,
      ∀ m : ℕ,
      let W := sigma.iter (d+m) root
      ∃ r s : Fin W.length, W.get r = W.get s ∧
        r.val = ((w.take anchor₁).flatMap (sigma.iter m)).length ∧
        s.val = ((w.take anchor₂).flatMap (sigma.iter m)).length ∧
        ∃ pairs : List (Pair W W),
          pairs.Pairwise (fun p q => rank p < rank q) ∧
          pairs.map (read ell (pos ell W s.val-pos ell W r.val)) =
            wordIter (sigma.trapSub beta ell) m o ∧
          ∀ p : Pair W W, p ∈ pairs ↔
            ((w.take left).flatMap (sigma.iter m)).length ≤ p.1.val ∧
            p.1.val < ((w.take left).flatMap (sigma.iter m)).length + (sigma.iter m o.1).length ∧
            ((w.take right).flatMap (sigma.iter m)).length ≤ p.2.val ∧
            p.2.val < ((w.take right).flatMap (sigma.iter m)).length + (sigma.iter m o.2.1).length ∧
            IsOverlap ell (read ell (pos ell W s.val-pos ell W r.val) p) := by
  classical
  obtain ⟨d,root,left,right,anchor₁,anchor₂,population⟩ :=
    native_return_whole_population sigma beta hb ell lengths actual
  refine ⟨d,root,left,right,anchor₁,anchor₂,?_⟩
  intro m
  obtain ⟨r,s,atR,atS,_,_,same,placed⟩ := population m
  obtain ⟨localPairs,covers,ordered,states⟩ := indexed_literal_sweep_every_depth sigma lengths hb o initial m
  let w := sigma.iter d root
  let W := sigma.iter (d+m) root
  let shift := pos ell W s.val-pos ell W r.val
  let x := sigma.iter m o.1
  let y := sigma.iter m o.2.1
  let leftBase := ((w.take left.val).flatMap (sigma.iter m)).length
  let rightBase := ((w.take right.val).flatMap (sigma.iter m)).length
  have place (p : Pair x y) : ∃ q : Pair W W,
      q.1.val = leftBase+p.1.val ∧ q.2.val = rightBase+p.2.val ∧
        read ell shift q = read ell (beta^m*o.2.2) p := by
    obtain ⟨i,j,hi,hj,_,_,one,two,position⟩ := placed p.1 p.2
    have changeShift : shift + pos ell W j.val - pos ell W i.val =
        beta^m*o.2.2 + pos ell y p.2.val - pos ell x p.1.val := by
      dsimp only [shift]
      linarith only [position]
    exact ⟨(i,j),hi,hj,Prod.ext one (Prod.ext two changeShift)⟩
  let lift (p : Pair x y) : Pair W W := Classical.choose (place p)
  have specs (p : Pair x y) : (lift p).1.val = leftBase+p.1.val ∧
      (lift p).2.val = rightBase+p.2.val ∧ read ell shift (lift p) = read ell (beta^m*o.2.2) p :=
    Classical.choose_spec (place p)
  refine ⟨r,s,same,atR,atS,localPairs.map (fun p => lift p.val),?_,?_,?_⟩
  · rw [List.pairwise_map]
    apply ordered.imp
    intro a b before
    unfold rank at before ⊢
    rw [(specs a.val).1,(specs a.val).2.1,(specs b.val).1,(specs b.val).2.1]
    omega
  · change ((localPairs.map (fun p => lift p.val)).map (read ell shift)) = _
    rw [List.map_map,← states]
    exact List.map_congr_left (fun a _ => (specs a.val).2.2)
  · intro p
    change p ∈ localPairs.map (fun q => lift q.val) ↔
      leftBase ≤ p.1.val ∧ p.1.val < leftBase+x.length ∧
      rightBase ≤ p.2.val ∧ p.2.val < rightBase+y.length ∧ IsOverlap ell (read ell shift p)
    constructor
    · intro hp
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
      rw [(specs q.val).1,(specs q.val).2.1,(specs q.val).2.2]
      exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left q.val.1.isLt _,
        Nat.le_add_right _ _,Nat.add_lt_add_left q.val.2.isLt _,q.property⟩
    · rintro ⟨p0,p1,q0,q1,valid⟩
      let q : Pair x y := (⟨p.1.val-leftBase,by omega⟩,⟨p.2.val-rightBase,by omega⟩)
      have reads : lift q = p := by
        apply Prod.ext <;> apply Fin.ext
        · rw [(specs q).1]
          change leftBase+(p.1.val-leftBase) = p.1.val
          omega
        · rw [(specs q).2.1]
          change rightBase+(p.2.val-rightBase) = p.2.val
          omega
      have positive : IsOverlap ell (read ell (beta^m*o.2.2) q) := by
        rw [← (specs q).2.2,reads]
        exact valid
      exact List.mem_map.mpr ⟨⟨q,positive⟩,covers _,reads⟩

private theorem wordIter_map_read {A B : Type*} (F : A → List A) (G : B → List B)
    (read : A → B) (compatible : ∀ a, (F a).map read = G (read a)) (m : ℕ) (a : A) :
    (wordIter F m a).map read = wordIter G m (read a) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [wordIter,wordIter,List.map_flatMap,← ih,List.flatMap_map]
    simp only [compatible]

/-- Every marked return factor is a consecutive slice of one actual
indexed population. Both marks and every intervening comparison use
the same original word and return translation. -/
theorem marked_factors_have_native_occurrence_traces (sigma : Subst n)
    {beta : ℝ} {ell : Fin n → ℝ} (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T) (mark : T)
    (actual : sigma.RealOverlap beta ell mark.val) :
    let W := sigma.trapWord lengths hb T
      (fun o ho => ⟨trap.overlap o ho,trap.noncoin o ho⟩) trap.closed
    ∃ d : ℕ, ∃ root : Fin n, ∀ m : ℕ,
      let original := sigma.iter (d+m) root
      ∃ r s : Fin original.length, original.get r=original.get s ∧
        ∃ i0 i1 j0 j1 : ℕ, ∃ sweep : List (Pair original original),
        sweep.Pairwise (fun p q => rank p < rank q) ∧
        (∀ p : Pair original original, p ∈ sweep ↔
          i0 ≤ p.1.val ∧ p.1.val < i1 ∧ j0 ≤ p.2.val ∧ p.2.val < j1 ∧
          IsOverlap ell (read ell (pos ell original s.val-pos ell original r.val) p)) ∧
        ∀ w : List T, w++[mark] <:+: wordIter W.img m mark →
          ∃ occurrenceTrace : List (Pair original original), occurrenceTrace <:+: sweep ∧
            occurrenceTrace.map (read ell (pos ell original s.val-pos ell original r.val)) =
              (w++[mark]).map Subtype.val := by
  dsimp only
  have real := native_sweep_in_one_source sigma lengths hb mark.val
    (trap.overlap mark.val mark.property) actual
  obtain ⟨d,root,left,right,_,_,placed⟩ := real
  refine ⟨d,root,?_⟩
  intro m
  obtain ⟨r,s,same,_,_,sweep,order,reads,coverage⟩ := placed m
  let W0 := sigma.iter d root
  let i0 := ((W0.take left).flatMap (sigma.iter m)).length
  let j0 := ((W0.take right).flatMap (sigma.iter m)).length
  refine ⟨r,s,same,i0,i0+(sigma.iter m mark.val.1).length,
    j0,j0+(sigma.iter m mark.val.2.1).length,sweep,order,coverage,?_⟩
  intro w hw
  let W := sigma.trapWord lengths hb T
    (fun o ho => ⟨trap.overlap o ho,trap.noncoin o ho⟩) trap.closed
  have step (a : T) : (W.img a).map Subtype.val = sigma.trapSub beta ell a.val :=
    sigma.trapImg_val lengths hb T (fun o ho => ⟨trap.overlap o ho,trap.noncoin o ho⟩) trap.closed a
  have words := wordIter_map_read W.img (sigma.trapSub beta ell) Subtype.val step m mark
  have source := hw.map Subtype.val
  rw [words,← reads] at source
  obtain ⟨trace,within,look⟩ := List.infix_map_iff.mp source
  exact ⟨trace,within,look.symm⟩

/-- The projected words attached to a complete marked block are
the literal substrings between its two repeated marks. All four
endpoints share the one refined source and the same return anchor. -/
theorem marked_factors_read_literal_source_words (sigma : Subst n)
    {beta : ℝ} {ell : Fin n → ℝ} (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T) (mark : T)
    (actual : sigma.RealOverlap beta ell mark.val) :
    let W := sigma.trapWord lengths hb T
      (fun o ho => ⟨trap.overlap o ho,trap.noncoin o ho⟩) trap.closed
    ∃ d : ℕ, ∃ root : Fin n, ∀ m : ℕ,
      let original := sigma.iter (d+m) root
      ∃ r s : Fin original.length, original.get r=original.get s ∧
        ∀ block : List T, MarkedBlock mark block →
          block++[mark] <:+: wordIter W.img m mark →
          ∃ a b : Pair original original,
            read ell (pos ell original s.val-pos ell original r.val) a = mark.val ∧
            read ell (pos ell original s.val-pos ell original r.val) b = mark.val ∧
            original.take a.1.val ++ projectWord ell true (block.map Subtype.val) =
              original.take b.1.val ∧
            original.take a.2.val ++ projectWord ell false (block.map Subtype.val) =
              original.take b.2.val := by
  dsimp only
  obtain ⟨d,root,full⟩ :=
    marked_factors_have_native_occurrence_traces sigma lengths hb trap mark actual
  refine ⟨d,root,?_⟩
  intro m
  obtain ⟨r,s,same,i0,i1,j0,j1,sweep,ordered,coverage,factors⟩ := full m
  refine ⟨r,s,same,?_⟩
  intro block marked place
  obtain ⟨trace,within,looks⟩ := factors block place
  let w := sigma.iter (d+m) root
  let shift := pos ell w s.val-pos ell w r.val
  change trace.map (read ell shift) = (block++[mark]).map Subtype.val at looks
  obtain ⟨tail,eq,_⟩ := marked
  have count : trace.length = block.length+1 := by
    have h := congrArg List.length looks
    simpa using h
  cases trace with
  | nil => simp [eq] at count
  | cons a rest =>
    have nonempty : rest ≠ [] := by
      intro empty
      simp [empty,eq] at count
    let b := rest.getLast nonempty
    let mid := rest.dropLast
    have layout : rest = mid++[b] := (List.dropLast_append_getLast nonempty).symm
    rw [layout] at looks within
    have starts : read ell shift a = mark.val := by
      have h := congrArg List.head? looks
      simpa [eq,List.map_append] using h
    have all : (a::mid).map (read ell shift) ++ [read ell shift b] =
        block.map Subtype.val ++ [mark.val] := by
      simpa only [← List.cons_append,List.map_append,List.map_cons,List.map_nil] using looks
    have ends : read ell shift b = mark.val := by
      have h := congrArg List.getLast? all
      rw [List.getLast?_append_of_ne_nil _ (by simp),List.getLast?_append_of_ne_nil _ (by simp)] at h
      exact Option.some.inj h
    have body : (a::mid).map (read ell shift) = block.map Subtype.val := by
      rw [ends] at all
      exact List.append_cancel_right all
    have projection := ordered_slice_reads_literal_words lengths.1 shift
      i0 i1 j0 j1 sweep ordered coverage a b mid within
    rw [body] at projection
    exact ⟨a,b,starts,ends,projection⟩

/-- A refined occurrence has a unique original parent and local
occurrence index. The ancestry is recoverable from the ordinal slot. -/
theorem same_embedded_occurrence (sigma : Subst n) (w : List (Fin n))
    (i j : Fin w.length) (a : Fin (sigma.img (w.get i)).length)
    (b : Fin (sigma.img (w.get j)).length)
    (same : embed sigma w i a = embed sigma w j b) :
    i=j ∧ a.val=b.val := by
  have parent : i=j := by
    rcases lt_trichotomy i j with before | equal | after
    · exact False.elim ((embed_order sigma w i j before a b).ne same)
    · exact equal
    · exact False.elim ((embed_order sigma w j i after b a).ne same.symm)
  refine ⟨parent,?_⟩
  subst j
  have value := congrArg Fin.val same
  change ((w.take i.val).flatMap sigma.img).length+a.val =
    ((w.take i.val).flatMap sigma.img).length+b.val at value
  omega

/-- Every literal cut in the refined word is either inherited from
one parent start or belongs strictly inside the image of its parent. -/
theorem inherited_cut_iff_local_zero (sigma : Subst n) (w : List (Fin n))
    (i : Fin w.length) (a : Fin (sigma.img (w.get i)).length) :
    (∃ j : Fin w.length, (embed sigma w i a).val =
      ((w.take j.val).flatMap sigma.img).length) ↔ a.val=0 := by
  constructor
  · rintro ⟨j,equal⟩
    rcases lt_trichotomy i j with earlier | same | after
    · obtain ⟨rest,span⟩ := List.take_prefix_take_left (l := w) (Nat.succ_le_of_lt earlier)
      rw [← span,List.flatMap_append,List.length_append,
        List.take_succ_eq_append_getElem i.isLt,List.flatMap_append,List.length_append,
        List.flatMap_singleton] at equal
      change ((w.take i.val).flatMap sigma.img).length+a.val = _ at equal
      have h : a.val < (sigma.img w[i.val]).length := a.isLt
      omega
    · subst j
      change ((w.take i.val).flatMap sigma.img).length+a.val =
        ((w.take i.val).flatMap sigma.img).length at equal
      omega
    · obtain ⟨rest,span⟩ := List.take_prefix_take_left (l := w)
        (show j.val ≤ i.val from after.le)
      change ((w.take i.val).flatMap sigma.img).length+a.val =
        ((w.take j.val).flatMap sigma.img).length at equal
      rw [← span,List.flatMap_append,List.length_append] at equal
      omega
  · intro zero
    exact ⟨i,by change ((w.take i.val).flatMap sigma.img).length+a.val = _; rw [zero,add_zero]⟩

/-- The literal local indices classify a common cut. If only one
cut is inherited, its parent endpoint was strictly inside the
opposite parent tile. If both are inherited, the seam was already
present at the parent level. -/
theorem common_cut_birth_cases {x y : List (Fin n)} (sigma : Subst n)
    {beta : ℝ} (hb : 0 < beta) {ell : Fin n → ℝ} (lengths : sigma.LengthVec beta ell)
    (shift : ℝ) (p : Pair x y)
    (a : Fin (sigma.img (x.get p.1)).length) (b : Fin (sigma.img (y.get p.2)).length)
    (seam : (read ell (beta*shift) (embed sigma x p.1 a,embed sigma y p.2 b)).2.2=0) :
    (a.val=0 ∧ b.val=0 ∧ (read ell shift p).2.2=0) ∨
    (a.val=0 ∧ 0<b.val ∧ (read ell shift p).2.2<0) ∨
    (0<a.val ∧ b.val=0 ∧ 0<(read ell shift p).2.2) ∨
    (0<a.val ∧ 0<b.val) := by
  rw [embed_read sigma lengths,pairChild_off] at seam
  change beta*(read ell shift p).2.2 +
    pos ell (sigma.img (y.get p.2)) b.val -
    pos ell (sigma.img (x.get p.1)) a.val = 0 at seam
  by_cases za : a.val=0 <;> by_cases zb : b.val=0
  · left
    simp only [za,zb,pos_zero,add_zero,sub_zero] at seam
    exact ⟨za,zb,(mul_eq_zero.mp seam).resolve_left hb.ne'⟩
  · right; left
    have nb : 0<b.val := Nat.pos_of_ne_zero zb
    have gap := pos_strictMono ell lengths.1 (sigma.img (y.get p.2)) nb b.isLt.le
    rw [pos_zero] at gap
    simp only [za,pos_zero,sub_zero] at seam
    refine ⟨za,nb,lt_of_mul_lt_mul_left ?_ hb.le⟩
    change beta*(read ell shift p).2.2 < beta*0
    linarith
  · right; right; left
    have na : 0<a.val := Nat.pos_of_ne_zero za
    have gap := pos_strictMono ell lengths.1 (sigma.img (x.get p.1)) na a.isLt.le
    rw [pos_zero] at gap
    simp only [zb,pos_zero,add_zero] at seam
    refine ⟨na,zb,lt_of_mul_lt_mul_left ?_ hb.le⟩
    change beta*0 < beta*(read ell shift p).2.2
    linarith
  · exact Or.inr (Or.inr (Or.inr ⟨Nat.pos_of_ne_zero za,Nat.pos_of_ne_zero zb⟩))

/-- In a full first-seam search at positive depth the four-way
classification contains exactly the three new-cut mechanisms. -/
theorem common_cut_from_unseamed_parent {x y : List (Fin n)} (sigma : Subst n)
    {beta : ℝ} (hb : 0 < beta) {ell : Fin n → ℝ} (lengths : sigma.LengthVec beta ell)
    (shift : ℝ) (p : Pair x y)
    (a : Fin (sigma.img (x.get p.1)).length) (b : Fin (sigma.img (y.get p.2)).length)
    (unseamed : (read ell shift p).2.2 ≠ 0)
    (seam : (read ell (beta*shift) (embed sigma x p.1 a,embed sigma y p.2 b)).2.2=0) :
    (a.val=0 ∧ 0<b.val ∧ (read ell shift p).2.2<0) ∨
    (0<a.val ∧ b.val=0 ∧ 0<(read ell shift p).2.2) ∨
    (0<a.val ∧ 0<b.val) :=
  (common_cut_birth_cases sigma hb lengths shift p a b seam).resolve_left
    (fun h => unseamed h.2.2)

/-- If a common cut uses either inherited start, it is the
first child of its literal parent overlap. The other index is found
by a one-sided search for the tile straddling that start. -/
theorem inherited_seam_uses_first_child {x y : List (Fin n)} (sigma : Subst n)
    {beta : ℝ} (hb : 0 < beta) {ell : Fin n → ℝ} (lengths : sigma.LengthVec beta ell)
    (shift : ℝ) (p : Legal x y ell shift)
    (a : Fin (sigma.img (x.get p.val.1)).length)
    (b : Fin (sigma.img (y.get p.val.2)).length)
    (inherited : a.val=0 ∨ b.val=0)
    (seam : (read ell (beta*shift) (embed sigma x p.val.1 a,embed sigma y p.val.2 b)).2.2=0) :
    a.val = sigma.startJ beta ell (read ell shift p.val) ∧
      b.val = sigma.startK beta ell (read ell shift p.val) := by
  let o := read ell shift p.val
  have motion := seam
  rw [embed_read sigma lengths,pairChild_off] at motion
  change beta*o.2.2 + pos ell (sigma.img o.2.1) b.val -
    pos ell (sigma.img o.1) a.val = 0 at motion
  have minusOwn (zb : b.val=0) (u : 0 ≤ o.2.2) :
      a.val = sigma.startJ beta ell o ∧ b.val = sigma.startK beta ell o := by
    have h₀ := mul_nonneg hb.le u
    have upper : beta*o.2.2 < len ell (sigma.img o.1) := by
      rw [sigma.len_img lengths]
      exact mul_lt_mul_of_pos_left p.property.1 hb
    have hits : pos ell (sigma.img o.1) a.val = beta*o.2.2 := by
      simp only [zb,pos_zero,add_zero] at motion
      linarith
    have next : beta*o.2.2 < pos ell (sigma.img o.1) (a.val+1) := by
      rw [← hits]
      exact pos_strictMono ell lengths.1 _ (Nat.lt_succ_self _) (Nat.succ_le_of_lt a.isLt)
    have found := idx_unique lengths.1 (sigma.img o.1) h₀ upper hits.le next
    exact ⟨by simpa only [startJ,if_pos h₀] using found.symm,by simp [startK,h₀,zb]⟩
  have plusOwn (za : a.val=0) (u : o.2.2<0) :
      a.val = sigma.startJ beta ell o ∧ b.val = sigma.startK beta ell o := by
    have strict := mul_neg_of_pos_of_neg hb u
    have negative : ¬0 ≤ beta*o.2.2 := not_le.mpr strict
    have h₀ : 0 ≤ -(beta*o.2.2) := by linarith
    have upper : -(beta*o.2.2) < len ell (sigma.img o.2.1) := by
      rw [sigma.len_img lengths]
      have h := mul_lt_mul_of_pos_left p.property.2 hb
      linarith
    have hits : pos ell (sigma.img o.2.1) b.val = -(beta*o.2.2) := by
      simp only [za,pos_zero,sub_zero] at motion
      linarith
    have next : -(beta*o.2.2) < pos ell (sigma.img o.2.1) (b.val+1) := by
      rw [← hits]
      exact pos_strictMono ell lengths.1 _ (Nat.lt_succ_self _) (Nat.succ_le_of_lt b.isLt)
    have found := idx_unique lengths.1 (sigma.img o.2.1) h₀ upper hits.le next
    exact ⟨by simp [startJ,negative,za],by simpa only [startK,if_neg negative] using found.symm⟩
  rcases common_cut_birth_cases sigma hb lengths shift p.val a b seam with h | h | h | h
  · exact minusOwn h.2.1 h.2.2.ge
  · exact plusOwn h.1 h.2.2
  · exact minusOwn h.2.1 h.2.2.le
  · exact (inherited.elim h.1.ne' h.2.ne').elim

/-- A common cut first created on both sheets lies strictly
inside the parent overlap. This is an exact characterization, in
the expanded physical coordinates. -/
theorem both_new_seam_iff_strict_interior {x y : List (Fin n)} (sigma : Subst n)
    {beta : ℝ} {ell : Fin n → ℝ} (lengths : sigma.LengthVec beta ell)
    (shift : ℝ) (p : Pair x y)
    (a : Fin (sigma.img (x.get p.1)).length) (b : Fin (sigma.img (y.get p.2)).length)
    (seam : (read ell (beta*shift) (embed sigma x p.1 a,embed sigma y p.2 b)).2.2=0) :
    let cut := pos ell (x.flatMap sigma.img) (embed sigma x p.1 a).val
    (0<a.val ∧ 0<b.val) ↔
      cut ∈ Set.Ioo (max (beta*pos ell x p.1.val) (beta*(shift+pos ell y p.2.val)))
        (min (beta*pos ell x (p.1.val+1)) (beta*(shift+pos ell y (p.2.val+1)))) := by
  dsimp only
  let C := pos ell (x.flatMap sigma.img) (embed sigma x p.1 a).val
  have onLeft := embed_pos sigma lengths x p.1 a
  have onRight : C = beta*(shift+pos ell y p.2.val) +
      pos ell (sigma.img (y.get p.2)) b.val := by
    have equation := embed_pos sigma lengths y p.2 b
    change beta*shift + pos ell (y.flatMap sigma.img) (embed sigma y p.2 b).val-C=0 at seam
    linarith only [seam,equation]
  have upperX : C < beta*pos ell x (p.1.val+1) := by
    have last := pos_strictMono ell lengths.1 (sigma.img (x.get p.1)) a.isLt le_rfl
    rw [pos_length] at last
    change pos ell (sigma.img (x.get p.1)) a.val < len ell (sigma.img (x.get p.1)) at last
    rw [sigma.len_img lengths] at last
    rw [pos_succ ell x p.1.val p.1.isLt]
    change C = beta*pos ell x p.1.val + pos ell (sigma.img (x.get p.1)) a.val at onLeft
    simp only [List.get_eq_getElem] at onLeft last
    linarith only [onLeft,last]
  have upperY : C < beta*(shift+pos ell y (p.2.val+1)) := by
    have last := pos_strictMono ell lengths.1 (sigma.img (y.get p.2)) b.isLt le_rfl
    rw [pos_length] at last
    change pos ell (sigma.img (y.get p.2)) b.val < len ell (sigma.img (y.get p.2)) at last
    rw [sigma.len_img lengths] at last
    rw [pos_succ ell y p.2.val p.2.isLt]
    simp only [List.get_eq_getElem] at onRight last
    linarith only [onRight,last]
  have before (w : List (Fin n)) (k : Fin w.length) :
      0 < pos ell w k.val ↔ 0 < k.val := by
    constructor
    · intro h
      by_contra! hz
      have eq : k.val=0 := by omega
      simp [eq,pos_zero] at h
    · intro h
      have strict := pos_strictMono ell lengths.1 w h k.isLt.le
      simpa only [pos_zero] using strict
  change (0<a.val ∧ 0<b.val) ↔ C ∈ Set.Ioo _ _
  simp only [Set.mem_Ioo,max_lt_iff,lt_min_iff,upperX,upperY,and_true]
  have lowerX : beta*pos ell x p.1.val < C ↔ 0<a.val := by
    rw [show C = _ from onLeft,lt_add_iff_pos_right]
    exact before _ a
  have lowerY : beta*(shift+pos ell y p.2.val) < C ↔ 0<b.val := by
    rw [onRight,lt_add_iff_pos_right]
    exact before _ b
  rw [lowerX,lowerY]

/-- An entire substituted tile between two strict interior cuts
creates a two-new seam when the same parent image is compared at
the stagger of that tile. The occurrence pair is prescribed by the
two ends of the literal subword. -/
theorem literal_image_subblock_creates_interior_seam (sigma : Subst n)
    {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (a c : Fin n)
    (before after : List (Fin n)) (nonemptyBefore : before ≠ []) (nonemptyAfter : after ≠ [])
    (image : sigma.img a = before++sigma.img c++after) :
    ∃ j k : ℕ, ∃ hj : j < (sigma.img a).length, ∃ hk : k < (sigma.img a).length,
      j = before.length+(sigma.img c).length ∧ k=before.length ∧ 0<j ∧ 0<k ∧
      sigma.IsChild beta ell (a,a,ell c) ((sigma.img a)[j],(sigma.img a)[k],0) := by
  let j := before.length+(sigma.img c).length
  let k := before.length
  have afterPos := List.length_pos_iff_ne_nil.mpr nonemptyAfter
  have beforePos := List.length_pos_iff_ne_nil.mpr nonemptyBefore
  have hj : j < (sigma.img a).length := by
    rw [image]; simp only [List.length_append,j]; omega
  have hk : k < (sigma.img a).length := by
    rw [image]; simp only [List.length_append,k]; omega
  have toLeft : pos ell (sigma.img a) k = len ell before := by
    rw [image,List.append_assoc]
    unfold k
    rw [pos_append_le ell _ _ _ le_rfl,pos_length]
    rfl
  have toRight : pos ell (sigma.img a) j = len ell before + beta*ell c := by
    rw [image,show j=(before++sigma.img c).length by simp [j]]
    rw [pos_append_le ell _ _ _ le_rfl,pos_length]
    have masses := sigma.len_img lengths c
    simp only [len,List.map_append,List.sum_append] at masses ⊢
    rw [masses]
  have zero : beta * ell c + pos ell (sigma.img a) k - pos ell (sigma.img a) j = 0 := by
    rw [toLeft,toRight]
    ring
  refine ⟨j,k,hj,hk,rfl,rfl,by dsimp [j]; omega,beforePos,j,k,hj,hk,?_,?_⟩
  · simp only [zero]
  · exact ⟨lengths.1 _,neg_neg_of_pos (lengths.1 _)⟩

/-- The same literal source can witness the stagger of one tile:
aa licenses the return, and aca supplies two overlapping copies
of a under that return translation. -/
theorem source_aa_aca_places_stagger (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ)
    (positive : ∀ a, 0 < ell a) (a c : Fin n) (shorter : ell c < ell a)
    (depth : ℕ) (root : Fin n) (i r : ℕ)
    (h₁ : i+2 < (sigma.iter depth root).length)
    (h₂ : r+1 < (sigma.iter depth root).length)
    (left : (sigma.iter depth root)[i]'(by omega) = a)
    (middle : (sigma.iter depth root)[i+1]'(by omega) = c)
    (right : (sigma.iter depth root)[i+2]=a)
    (retLeft : (sigma.iter depth root)[r]'(by omega)=a)
    (retRight : (sigma.iter depth root)[r+1]=a) :
    sigma.RealOverlap beta ell (a,a,ell c) := by
  let w := sigma.iter depth root
  have next₁ := pos_succ ell w i (by dsimp [w]; omega)
  have next₂ := pos_succ ell w (i+1) (by dsimp [w]; omega)
  have advance := pos_succ ell w r (by dsimp [w]; omega)
  change pos ell w (i+1) = pos ell w i + ell ((sigma.iter depth root)[i]'(by omega)) at next₁
  change pos ell w (i+2) = pos ell w (i+1) + ell ((sigma.iter depth root)[i+1]'(by omega)) at next₂
  change pos ell w (r+1) = pos ell w r + ell ((sigma.iter depth root)[r]'(by omega)) at advance
  rw [left] at next₁
  rw [middle] at next₂
  rw [retLeft] at advance
  refine ⟨depth,root,i,i+2,r+1,r,by omega,h₁,h₂,by omega,
    retRight.trans retLeft.symm,left.symm,right.symm,?_,?_⟩
  · change ell c = pos ell w (i+2) - (pos ell w (r+1)-pos ell w r)-pos ell w i
    linarith only [next₁,next₂,advance]
  · exact ⟨shorter,(neg_neg_of_pos (positive a)).trans (positive c)⟩

/-- A sheet subdivided at a chosen depth, read in the original
physical units. One sheet can be inspected independently of the
other. Every point is backed by a literal occurrence. -/
def physicalCutsAt (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ)
    (w : List (Fin n)) (shift : ℝ) (depth : ℕ) : Set ℝ :=
  let atDepth := w.flatMap (sigma.iter depth)
  {t | ∃ a : Fin atDepth.length, t = shift + pos ell atDepth a.val / beta^depth}

/-- Old cuts persist as the first occurrence of the same original
image. Normalizing lengths allows either sheet to refine first. -/
theorem physicalCutsAt_step (sigma : Subst n) {beta : ℝ} (hb : 0 < beta)
    {ell : Fin n → ℝ} (lengths : sigma.LengthVec beta ell)
    (w : List (Fin n)) (shift : ℝ) (depth : ℕ) :
    physicalCutsAt sigma beta ell w shift depth ⊆ physicalCutsAt sigma beta ell w shift (depth+1) := by
  let v := w.flatMap (sigma.iter depth)
  have expand : w.flatMap (sigma.iter (depth+1)) = v.flatMap sigma.img := by
    rw [List.flatMap_assoc]
    rfl
  intro t ht
  change ∃ a : Fin v.length, t=shift+pos ell v a.val/beta^depth at ht
  obtain ⟨a,eq⟩ := ht
  change ∃ a : Fin (w.flatMap (sigma.iter (depth+1))).length,
    t=shift+pos ell (w.flatMap (sigma.iter (depth+1))) a.val/beta^(depth+1)
  rw [expand]
  let first : Fin (sigma.img (v.get a)).length :=
    ⟨0,sigma.len_img_pos lengths hb (v.get a)⟩
  refine ⟨embed sigma v a first,?_⟩
  rw [embed_pos sigma lengths,eq]
  simp only [first,pos_zero,add_zero]
  rw [pow_succ']
  field_simp

/-- For an actual physical point, the least depth at which a sheet
cuts there determines membership at every later depth. -/
theorem physicalCutsAt_birth_depth (sigma : Subst n) {beta : ℝ} (hb : 0 < beta)
    {ell : Fin n → ℝ} (lengths : sigma.LengthVec beta ell)
    (w : List (Fin n)) (shift t : ℝ) (existsCut : ∃ d, t ∈ physicalCutsAt sigma beta ell w shift d) :
    ∃ d : ℕ, ∀ k, t ∈ physicalCutsAt sigma beta ell w shift k ↔ d ≤ k := by
  classical
  let stage := fun k => physicalCutsAt sigma beta ell w shift k
  let d := Nat.find existsCut
  have monotone : Monotone stage :=
    monotone_nat_of_le_succ (physicalCutsAt_step sigma hb lengths w shift)
  refine ⟨d,fun k => ⟨?_ ,?_⟩⟩
  · exact fun h => Nat.find_min' existsCut h
  · intro h
    exact monotone h (Nat.find_spec existsCut)

/-- The first synchronized birth at a particular point is the later
of the two literal births. This records the timing without changing
either sheet's source word or physical translation. -/
theorem common_point_has_two_birth_depths (sigma : Subst n) {beta : ℝ} (hb : 0 < beta)
    {ell : Fin n → ℝ} (lengths : sigma.LengthVec beta ell)
    (x y : List (Fin n)) (shift t : ℝ)
    (event : ∃ k, t ∈ physicalCutsAt sigma beta ell x 0 k ∩
      physicalCutsAt sigma beta ell y shift k) :
    ∃ left right : ℕ,
      (∀ k, t ∈ physicalCutsAt sigma beta ell x 0 k ↔ left ≤ k) ∧
      (∀ k, t ∈ physicalCutsAt sigma beta ell y shift k ↔ right ≤ k) ∧
      ∀ k, t ∈ physicalCutsAt sigma beta ell x 0 k ∩
        physicalCutsAt sigma beta ell y shift k ↔ max left right ≤ k := by
  obtain ⟨k,hx,hy⟩ := event
  obtain ⟨left,lawL⟩ := physicalCutsAt_birth_depth sigma hb lengths x 0 t ⟨k,hx⟩
  obtain ⟨right,lawR⟩ := physicalCutsAt_birth_depth sigma hb lengths y shift t ⟨k,hy⟩
  refine ⟨left,right,lawL,lawR,fun j => ?_⟩
  rw [Set.mem_inter_iff,lawL,lawR,max_le_iff]

end PisotSpec.OrderedSourceRefinement
