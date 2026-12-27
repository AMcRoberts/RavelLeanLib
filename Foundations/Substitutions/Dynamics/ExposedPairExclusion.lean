import Foundations.Substitutions.Dynamics.OrderedShiftTurns

/-! Joint use of exposed source records on two return-placed sheets.

Coverage of deep rows is proved from the sweep membership rule. Directional heights
obey the exact digit rule, and a finite set of nonzero values has a direction
orthogonal to none of them. Units and nonunits are included. -/

namespace PisotSpec.ExposedPairExclusion

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns

variable {n : ℕ}

/-- The physical offset read by a pair. -/
noncomputable def off (ell : Fin n → ℝ) (W : List (Fin n)) (z : ℝ) (p : Pair W W) : ℝ :=
  z + pos ell W p.2.val - pos ell W p.1.val

/-- One literal source row, with its inflated anchor and exact index box. -/
theorem native_row (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) (o : Overlap n)
    (initial : IsOverlap ell o) (real : sigma.RealOverlap beta ell o) :
    ∃ (d : ℕ) (root : Fin n) (N : Fin n → ℤ), ∀ m,
      let W := sigma.iter (d+m) root
      ∃ r s : Fin W.length, W.get r = W.get s ∧
        cut W s.val - cut W r.val = (sigma.mat^m) *ᵥ N ∧
        ∃ (pairs : List (Pair W W)) (i₀ i₁ j₀ j₁ : ℕ),
          pairs.Pairwise (fun p q => rank p < rank q) ∧
          pairs.map (OrderedSourceRefinement.read ell (pos ell W s.val - pos ell W r.val)) =
            wordIter (sigma.trapSub beta ell) m o ∧
          ∀ p : Pair W W, p ∈ pairs ↔ i₀ ≤ p.1.val ∧ p.1.val < i₁ ∧ j₀ ≤ p.2.val ∧
            p.2.val < j₁ ∧ IsOverlap ell (OrderedSourceRefinement.read ell
              (pos ell W s.val - pos ell W r.val) p) := by
  obtain ⟨d,root,_,_,a₁,a₂,rows⟩ := native_sweep_in_one_source sigma lengths hb o initial real
  refine ⟨d,root,ab ((sigma.iter d root).take a₂) - ab ((sigma.iter d root).take a₁),fun m => ?_⟩
  obtain ⟨r,s,same,hr,hs,pairs,ordered,labels,mem⟩ := rows m
  refine ⟨r,s,same,?_,pairs,_,_,_,_,ordered,labels,mem⟩
  have anchorCut (a : ℕ) : cut (sigma.iter (d+m) root)
      (((sigma.iter d root).take a).flatMap (sigma.iter m)).length =
      (sigma.mat^m) *ᵥ ab ((sigma.iter d root).take a) := by
    have split : sigma.iter (d+m) root = ((sigma.iter d root).take a).flatMap (sigma.iter m) ++
        ((sigma.iter d root).drop a).flatMap (sigma.iter m) := by
      rw [← List.flatMap_append, List.take_append_drop, ← sigma.iter_add]
    unfold cut
    rw [split, List.take_left, ab_flatMap_iter]
  rw [hr, hs, anchorCut, anchorCut, Matrix.mulVec_sub]

theorem length_sub (ell : Fin n → ℝ) (D E : Fin n → ℤ) :
    observedLength ell (D-E) = observedLength ell D - observedLength ell E := by
  simp only [observedLength, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]

theorem length_add (ell : Fin n → ℝ) (D E : Fin n → ℤ) :
    observedLength ell (D+E) = observedLength ell D + observedLength ell E := by
  simp only [observedLength, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]

theorem pos_cut (ell : Fin n → ℝ) (W : List (Fin n)) (i : ℕ) :
    pos ell W i = observedLength ell (cut W i) := pos_eq_ab ell W i

/-- Displacement with the actual anchor retained. -/
def disp (W : List (Fin n)) (r s : Fin W.length) (p : Pair W W) : Fin n → ℤ :=
  cut W p.2.val - cut W p.1.val + (cut W s.val - cut W r.val)

theorem disp_length (ell : Fin n → ℝ) (W : List (Fin n)) (r s : Fin W.length) (p : Pair W W) :
    observedLength ell (disp W r s p) =
      (OrderedSourceRefinement.read ell (pos ell W s.val - pos ell W r.val) p).2.2 := by
  simp only [disp, OrderedSourceRefinement.read, length_add, length_sub, pos_cut]
  ring

/-- Interior coverage: sheet 1 indices read by a row have no holes. -/
theorem row_has_no_holes {ell : Fin n → ℝ} (positive : ∀ a, 0 < ell a)
    {W : List (Fin n)} (z : ℝ) (pairs : List (Pair W W)) (i₀ i₁ j₀ j₁ : ℕ)
    (mem : ∀ p : Pair W W, p ∈ pairs ↔ i₀ ≤ p.1.val ∧ p.1.val < i₁ ∧ j₀ ≤ p.2.val ∧
      p.2.val < j₁ ∧ IsOverlap ell (OrderedSourceRefinement.read ell z p))
    (a b : Pair W W) (ha : a ∈ pairs) (hb : b ∈ pairs) (j : ℕ)
    (lo : a.1.val ≤ j) (hi : j ≤ b.1.val) : ∃ p ∈ pairs, p.1.val = j := by
  classical
  rcases eq_or_lt_of_le lo with rfl | lo
  · exact ⟨a,ha,rfl⟩
  obtain ⟨a0,a1,a2,a3,ao⟩ := (mem a).mp ha
  obtain ⟨b0,b1,b2,b3,bo⟩ := (mem b).mp hb
  have jW : j < W.length := hi.trans_lt b.1.isLt
  simp only [IsOverlap, OrderedSourceRefinement.read, List.get_eq_getElem] at ao bo
  have xa : pos ell W (a.1.val+1) ≤ pos ell W j := pos_mono ell positive W lo
  have xb : pos ell W j ≤ pos ell W b.1.val := pos_mono ell positive W hi
  have sa := pos_succ ell W a.1.val a.1.isLt
  have sb := pos_succ ell W b.2.val b.2.isLt
  let P : ℕ → Prop := fun k => k < j₁ ∧ k < W.length ∧ z + pos ell W k ≤ pos ell W j
  have start : P a.2.val := ⟨a3,a.2.isLt,by linarith [ao.1]⟩
  let k := Nat.findGreatest P W.length
  have hk : P k := Nat.findGreatest_spec (m := a.2.val) a.2.isLt.le start
  have ak : a.2.val ≤ k := Nat.le_findGreatest a.2.isLt.le start
  have after : pos ell W j < z + pos ell W (k+1) := by
    by_contra! late
    by_cases inside : k+1 < j₁ ∧ k+1 < W.length
    · have := Nat.le_findGreatest (P := P) (n := W.length) inside.2.le ⟨inside.1,inside.2,late⟩
      change k+1 ≤ k at this
      omega
    · have bk : b.2.val+1 ≤ k+1 := by have := b.2.isLt; omega
      have := pos_mono ell positive W bk
      linarith [bo.2]
  refine ⟨(⟨j,jW⟩,⟨k,hk.2.1⟩),(mem _).mpr ⟨by simp; omega,by simp; omega,by simp; omega,hk.1,?_⟩,rfl⟩
  have sk := pos_succ ell W k hk.2.1
  have pj := positive W[j]
  have h := hk.2.2
  simp only [IsOverlap, OrderedSourceRefinement.read, List.get_eq_getElem]
  constructor <;> linarith

/-- Every deep row of a fixed cell covers a window of any prescribed length. -/
theorem deep_row_covers (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (expands : 1 < beta) (o : Overlap n)
    (initial : IsOverlap ell o) (L : ℕ) :
    ∃ M, ∀ m, M ≤ m → ∀ (W : List (Fin n)) (z : ℝ) (pairs : List (Pair W W)),
      pairs.Pairwise (fun p q => rank p < rank q) →
      pairs.map (OrderedSourceRefinement.read ell z) = wordIter (sigma.trapSub beta ell) m o →
      ∀ i₀ i₁ j₀ j₁ : ℕ,
      (∀ p : Pair W W, p ∈ pairs ↔ i₀ ≤ p.1.val ∧ p.1.val < i₁ ∧ j₀ ≤ p.2.val ∧
        p.2.val < j₁ ∧ IsOverlap ell (OrderedSourceRefinement.read ell z p)) →
      ∃ i, i+L ≤ W.length ∧ ∀ j, i ≤ j → j ≤ i+L → ∃ p ∈ pairs, p.1.val = j := by
  classical
  have hb := zero_lt_one.trans expands
  let roof := ∑ a : Fin n, ell a
  have cap (a : Fin n) : ell a ≤ roof :=
    Finset.single_le_sum (fun b _ => (lengths.1 b).le) (Finset.mem_univ a)
  have roofPos : 0 < roof := (lengths.1 o.1).trans_le (cap _)
  obtain ⟨a₀,_,least⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n)) ell ⟨o.1,Finset.mem_univ _⟩
  let μ := ell a₀
  have μpos : 0 < μ := lengths.1 _
  have floor (a : Fin n) : μ ≤ ell a := least a (Finset.mem_univ a)
  have width := ovLen_pos lengths.1 initial
  let Q : ℝ := (L+1)*roof/μ
  obtain ⟨M,hM⟩ := pow_unbounded_of_one_lt ((L+Q+3)*roof/ovLen ell o) expands
  refine ⟨M,fun m hm W z pairs ordered labels i₀ i₁ j₀ j₁ mem => ?_⟩
  have legal (l : ℕ) : ∀ c ∈ wordIter (sigma.trapSub beta ell) l o, IsOverlap ell c := by
    induction l with
    | zero => intro c hc; simp only [wordIter, List.mem_singleton] at hc; exact hc ▸ initial
    | succ l ih =>
      intro c hc
      obtain ⟨b,hb',hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨_,_,_,_,_,ov⟩ := sigma.trapSub_mem lengths hb (ih b hb') hc
      exact ov
  have mass (l : ℕ) : ((wordIter (sigma.trapSub beta ell) l o).map (ovLen ell)).sum =
      beta^l * ovLen ell o := by
    induction l with
    | zero => simp [wordIter]
    | succ l ih =>
      have all := legal l
      rw [wordIter, pow_succ', mul_assoc, ← ih]
      generalize wordIter (sigma.trapSub beta ell) l o = u at all
      induction u with
      | nil => simp
      | cons x u h =>
        rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
          mul_add, trapSub_len lengths hb (all x List.mem_cons_self),
          h (fun c hc => all c (List.mem_cons_of_mem _ hc))]
  have small (c : Overlap n) : ovLen ell c ≤ roof := by
    unfold ovLen
    exact (sub_le_self _ (le_max_left _ _)).trans ((min_le_left _ _).trans (cap _))
  have many : L+Q+3 < (pairs.length : ℝ) := by
    have count : beta^m*ovLen ell o ≤ pairs.length*roof := by
      rw [← mass m, ← labels, List.map_map]
      calc
        _ ≤ (pairs.map fun _ => roof).sum := List.sum_le_sum fun p _ => small _
        _ = _ := by simp
    have grow : (L+Q+3)*roof/ovLen ell o < beta^m :=
      hM.trans_le (pow_le_pow_right₀ expands.le hm)
    rw [div_lt_iff₀ width] at grow
    exact lt_of_mul_lt_mul_right (grow.trans_le count) roofPos.le
  have Q0 : 0 ≤ Q := by positivity
  have ne : pairs ≠ [] := by rintro rfl; simp at many; linarith [show (0:ℝ) ≤ L from Nat.cast_nonneg L]
  let a := pairs.head ne
  let b := pairs.getLast ne
  have ha : a ∈ pairs := List.head_mem ne
  have hbm : b ∈ pairs := List.getLast_mem ne
  have ranks : pairs.length ≤ rank b - rank a + 1 := by
    have inj : pairs.Nodup := ordered.imp fun h e => (lt_irrefl _ (e ▸ h)).elim
    have inside : (pairs.map rank).toFinset ⊆ Finset.Icc (rank a) (rank b) := by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      rw [Finset.mem_Icc]
      constructor
      · have split : pairs = a :: pairs.tail := (List.cons_head_tail ne).symm
        rw [split] at hp ordered
        rcases List.mem_cons.mp hp with rfl | h
        · exact le_rfl
        · exact ((List.pairwise_cons.mp ordered).1 p h).le
      · have split : pairs = pairs.dropLast ++ [b] := (List.dropLast_append_getLast ne).symm
        rw [split] at hp ordered
        rcases List.mem_append.mp hp with h | h
        · exact ((List.pairwise_append.mp ordered).2.2 p h b (by simp)).le
        · rw [List.mem_singleton.mp h]
    have nd : (pairs.map rank).Nodup := by
      rw [List.Nodup, List.pairwise_map]
      exact ordered.imp fun h => h.ne
    have c := Finset.card_le_card inside
    rw [List.toFinset_card_of_nodup nd, List.length_map, Nat.card_Icc] at c
    omega
  have reach : a.1.val + L ≤ b.1.val := by
    by_contra! short
    obtain ⟨_,_,_,_,ao⟩ := (mem a).mp ha
    obtain ⟨_,_,_,_,bo⟩ := (mem b).mp hbm
    simp only [IsOverlap, OrderedSourceRefinement.read, List.get_eq_getElem] at ao bo
    have sa := pos_succ ell W a.2.val a.2.isLt
    have sb := pos_succ ell W b.1.val b.1.isLt
    have gain (i k : ℕ) (h : i+k ≤ W.length) :
        pos ell W i + k*μ ≤ pos ell W (i+k) ∧ pos ell W (i+k) ≤ pos ell W i + k*roof := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hk : i+k < W.length := by omega
        have := ih hk.le
        have step := pos_succ ell W (i+k) hk
        have f := floor W[i+k]
        have c := cap W[i+k]
        rw [← add_assoc, step]
        push_cast
        exact ⟨by linear_combination this.1 + f, by linear_combination this.2 + c⟩
    have xbound : pos ell W (b.1.val+1) ≤ pos ell W a.1.val + (L+1)*roof := by
      rcases le_total a.1.val (b.1.val+1) with h | h
      · have g := (gain a.1.val (b.1.val+1-a.1.val) (by have := b.1.isLt; omega)).2
        rw [Nat.add_sub_cancel' h] at g
        have k : ((b.1.val+1-a.1.val : ℕ):ℝ) ≤ L+1 := by
          have : b.1.val+1-a.1.val ≤ L+1 := by omega
          exact_mod_cast this
        linear_combination g + mul_le_mul_of_nonneg_right k (by positivity : (0:ℝ) ≤ roof)
      · have := pos_mono ell lengths.1 W h
        have : 0 ≤ ((L:ℝ)+1)*roof := by positivity
        linarith
    have ybound : ((b.2.val:ℝ) - (a.2.val+1)) ≤ Q := by
      rcases le_total (a.2.val+1) b.2.val with h | h
      · have g := (gain (a.2.val+1) (b.2.val-(a.2.val+1)) (by have := b.2.isLt; omega)).1
        rw [Nat.add_sub_cancel' h, Nat.cast_sub h] at g
        push_cast at g
        apply (le_div_iff₀ μpos).mpr
        linarith [ao.2,bo.1]
      · have : (b.2.val:ℝ) ≤ a.2.val+1 := by exact_mod_cast h
        linarith
    have rr : (pairs.length : ℝ) ≤ (b.1.val+b.2.val) - (a.1.val+a.2.val) + 1 := by
      have order : rank a ≤ rank b := by
        by_contra! h
        have : pairs.length ≤ 1 := by omega
        have : (pairs.length : ℝ) ≤ 1 := by exact_mod_cast this
        linarith [show (0:ℝ) ≤ L from Nat.cast_nonneg L]
      have : ((pairs.length : ℕ) : ℝ) ≤ ((rank b - rank a + 1 : ℕ) : ℝ) := by exact_mod_cast ranks
      rw [Nat.cast_add, Nat.cast_sub order] at this
      simpa [OrderedSourceRefinement.rank] using this
    have s : (b.1.val:ℝ) ≤ a.1.val+L := by exact_mod_cast short.le
    linarith
  exact ⟨a.1.val,reach.trans b.1.isLt.le,fun j lo hi =>
    row_has_no_holes lengths.1 z pairs i₀ i₁ j₀ j₁ mem a b ha hbm j lo (hi.trans reach)⟩

/-- Directional digit rule on one source: the parent is read in direction
`w*lam`, the digit in direction `w`. Maxima therefore turn with `lam`. -/
theorem height_digit (sigma : Subst n) (H : (Fin n → ℤ) →+ ℂ) (lam w : ℂ)
    (eig : ∀ D, H (sigma.mat *ᵥ D) = lam * H D) (D E : Fin n → ℤ) :
    height H w (sigma.mat *ᵥ D + E) = height H (w*lam) D + height H w E := by
  rw [height_add]
  simp only [height, eig, mul_assoc]

/-- A direction not orthogonal to any nonzero value of a finite set. -/
theorem generic_direction (Z : Finset ℂ) (nonzero : ∀ z ∈ Z, z ≠ 0) :
    ∃ w : ℂ, ∀ z ∈ Z, (w*z).re ≠ 0 := by
  classical
  obtain ⟨u,hu⟩ := Infinite.exists_notMem_finset ({0} ∪ (Z.image fun z => z.re/z.im) : Finset ℝ)
  refine ⟨⟨1,u⟩,fun z hz zero => ?_⟩
  simp only [Complex.mul_re, one_mul] at zero
  by_cases im : z.im = 0
  · rw [im, mul_zero, sub_zero] at zero
    exact nonzero z hz (Complex.ext zero im)
  · apply hu
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨z,hz,by rw [div_eq_iff im]; linarith⟩

end PisotSpec.ExposedPairExclusion
