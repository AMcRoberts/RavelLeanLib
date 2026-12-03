import Foundations.Substitutions.Dynamics.OrderedShiftTurns

/-! Joint use of exposed source records on two return-placed sheets.

Coverage of deep rows is proved from the sweep membership rule. One window
length and stage work for the whole finite class. Nearly maximal cuts of the
two sheets repel: within any fixed number of tiles they would be one common
cut, hence a seam cell of the same row. Units and nonunits are included. -/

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
        constructor <;> nlinarith [this.1,this.2]
    have xbound : pos ell W (b.1.val+1) ≤ pos ell W a.1.val + (L+1)*roof := by
      rcases le_total a.1.val (b.1.val+1) with h | h
      · have g := (gain a.1.val (b.1.val+1-a.1.val) (by have := b.1.isLt; omega)).2
        rw [Nat.add_sub_cancel' h] at g
        have k : ((b.1.val+1-a.1.val : ℕ):ℝ) ≤ L+1 := by
          have : b.1.val+1-a.1.val ≤ L+1 := by omega
          exact_mod_cast this
        nlinarith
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

/-- An exposed cut constrains the actual letters on its two sides. -/
theorem exposed_steps (H : (Fin n → ℤ) →+ ℂ) (w : ℂ) (W : List (Fin n)) (v ε : ℝ)
    (cap : ∀ j, height H w (cut W j) ≤ v) (j : ℕ) (top : v-ε ≤ height H w (cut W j)) :
    (∀ h : j < W.length, height H w (Pi.single W[j] 1) ≤ ε) ∧
      ∀ i, i+1 = j → ∀ h : i < W.length, -ε ≤ height H w (Pi.single W[i] 1) := by
  have step (i : ℕ) (h : i < W.length) :
      height H w (cut W (i+1)) = height H w (cut W i) + height H w (Pi.single W[i] 1) := by
    have e : cut W (i+1) = cut W i + Pi.single W[i] 1 := by
      unfold cut
      rw [List.take_succ_eq_append_getElem h, ab_append, ab_cons, ab_nil, add_zero]
    rw [e, height_add]
  constructor
  · intro h
    linarith [step j h, cap (j+1)]
  · rintro i rfl h
    linarith [step i h, cap i]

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

/-- Joint exclusion on a realized seam-free class, for units and nonunits.
For every `N` there are one direction, one margin and one stage such that no
row has a nearly maximal sheet 1 cut within `N` tiles of a nearly maximal
sheet 2 cut. Both heights are measured against one bound on the same word. -/
theorem exposed_cuts_repel (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (faithful : ∀ D, observedLength ell D = 0 → D = 0)
    (H : (Fin n → ℤ) →+ ℂ) (lam : ℂ) (eig : ∀ D, H (sigma.mat *ᵥ D) = lam * H D)
    (small : ‖lam‖ < 1) (hfaith : ∀ D, H D = 0 → D = 0)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T)
    (noSeam : ∀ a ∈ T, a.2.2 ≠ 0) (N : ℕ) :
    ∃ (w : ℂ) (ε : ℝ), 0 < ε ∧ ∀ o ∈ T, sigma.RealOverlap beta ell o →
      ∃ (d : ℕ) (root : Fin n) (M : ℕ), ∀ m, M ≤ m →
        let W := sigma.iter (d+m) root
        ∃ r s : Fin W.length, W.get r = W.get s ∧
          ∃ (pairs : List (Pair W W)) (i₀ i₁ j₀ j₁ : ℕ),
          pairs.Pairwise (fun p q => rank p < rank q) ∧
          pairs.map (OrderedSourceRefinement.read ell (pos ell W s.val - pos ell W r.val)) =
            wordIter (sigma.trapSub beta ell) m o ∧
          (∀ p : Pair W W, p ∈ pairs ↔ i₀ ≤ p.1.val ∧ p.1.val < i₁ ∧ j₀ ≤ p.2.val ∧
            p.2.val < j₁ ∧ IsOverlap ell (OrderedSourceRefinement.read ell
              (pos ell W s.val - pos ell W r.val) p)) ∧
          ∀ v, (∀ j, height H w (cut W j) ≤ v) → ∀ p ∈ pairs, ∀ q ∈ pairs,
            p.1.val ≤ q.1.val + N → q.1.val ≤ p.1.val + N →
            v-ε ≤ height H w (cut W p.1.val) → v-ε ≤ height H w (cut W q.2.val) → False := by
  classical
  have inj : Function.Injective (observedLength ell) := by
    intro D E h
    exact sub_eq_zero.mp (faithful _ (by rw [length_sub, h, sub_self]))
  let offsets : Finset ℝ := T.image fun a => a.2.2
  let S : Finset (Fin n → ℤ) :=
    (offsets.finite_toSet.preimage inj.injOn : Set.Finite
      (observedLength ell ⁻¹' (offsets : Set ℝ))).toFinset
  have memS (D : Fin n → ℤ) : D ∈ S ↔ observedLength ell D ∈ offsets := by simp [S]
  let Env : Finset (Fin n → ℤ) :=
    (S ×ˢ Finset.Icc (fun _ => -(N : ℤ)) (fun _ => (N : ℤ))).image fun x => x.1+x.2
  let Z : Finset ℂ := (Env.erase 0).image H
  obtain ⟨w,generic⟩ := generic_direction Z (by
    intro z hz
    obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hz
    exact fun h => (Finset.mem_erase.mp hE).1 (hfaith E h))
  obtain ⟨η,ηpos,gap⟩ : ∃ η : ℝ, 0 < η ∧ ∀ E ∈ Env.erase 0, η ≤ |height H w E| := by
    by_cases ne : (Env.erase 0).Nonempty
    · obtain ⟨E,hE,least⟩ := Finset.exists_min_image (Env.erase 0) (fun E => |height H w E|) ne
      exact ⟨_,abs_pos.mpr (generic _ (Finset.mem_image_of_mem H hE)),least⟩
    · exact ⟨1,one_pos,fun E hE => (ne ⟨E,hE⟩).elim⟩
  refine ⟨w,η/4,by positivity,fun o ho real => ?_⟩
  obtain ⟨d,root,A₀,rows⟩ := native_row sigma lengths hb o (trap.overlap o ho) real
  obtain ⟨M,hM⟩ := exists_pow_lt_of_lt_one (show 0 < η/(4*(‖w‖*‖H A₀‖+1)) by positivity) small
  refine ⟨d,root,M,fun m hm => ?_⟩
  obtain ⟨r,s,same,anchor,pairs,i₀,i₁,j₀,j₁,ordered,labels,mem⟩ := rows m
  refine ⟨r,s,same,pairs,i₀,i₁,j₀,j₁,ordered,labels,mem,?_⟩
  intro v cap p hp q hq near near' topP topQ
  let W := sigma.iter (d+m) root
  have inside (l : ℕ) : ∀ c ∈ wordIter (sigma.trapSub beta ell) l o, c ∈ T := by
    induction l with
    | zero => intro c hc; simp only [wordIter, List.mem_singleton] at hc; exact hc ▸ ho
    | succ l ih =>
      intro c hc
      obtain ⟨b,hb',hc⟩ := List.mem_flatMap.mp hc
      exact trap.closed b (ih b hb') c (sigma.trapSub_mem lengths hb (trap.overlap b (ih b hb')) hc)
  have state (x : Pair W W) (hx : x ∈ pairs) :
      OrderedSourceRefinement.read ell (pos ell W s.val - pos ell W r.val) x ∈ T := by
    apply inside m
    rw [← labels]
    exact List.mem_map.mpr ⟨x,hx,rfl⟩
  let E : Fin n → ℤ := cut W q.2.val - cut W p.1.val + (cut W s.val - cut W r.val)
  have form : E = disp W r s q + (cut W q.1.val - cut W p.1.val) := by
    simp only [E, disp]; abel
  have box : cut W q.1.val - cut W p.1.val ∈
      Finset.Icc (fun _ : Fin n => -(N : ℤ)) (fun _ => (N : ℤ)) := by
    have step (i j : ℕ) (a : Fin n) (h : i ≤ j) (b : j ≤ i+N) :
        0 ≤ cut W j a - cut W i a ∧ cut W j a - cut W i a ≤ N := by
      have e : W.take j = W.take i ++ (W.drop i).take (j-i) := by
        conv_lhs => rw [show j = i+(j-i) by omega]
        exact List.take_add
      have c : ((W.drop i).take (j-i)).count a ≤ j-i :=
        List.count_le_length.trans (List.length_take_le _ _)
      simp only [cut, ab, e, List.count_append, Nat.cast_add]
      omega
    rw [Finset.mem_Icc]
    rcases le_total p.1.val q.1.val with h | h
    · refine ⟨fun a => ?_, fun a => ?_⟩ <;>
        have := step _ _ a h near' <;> simp only [Pi.sub_apply] <;> omega
    · refine ⟨fun a => ?_, fun a => ?_⟩ <;>
        have := step _ _ a h near <;> simp only [Pi.sub_apply] <;> omega
  have env : E ∈ Env := by
    rw [form]
    refine Finset.mem_image.mpr ⟨(_,_),Finset.mem_product.mpr ⟨?_,box⟩,rfl⟩
    change disp W r s q ∈ S
    rw [memS, disp_length]
    exact Finset.mem_image.mpr ⟨_,state q hq,rfl⟩
  have tiny : |height H w (cut W s.val - cut W r.val)| ≤ η/4 := by
    have h := height_le H w (cut W s.val - cut W r.val)
    have e : cut W s.val - cut W r.val = (sigma.mat^m) *ᵥ A₀ := anchor
    rw [e, inflate_pow sigma H lam eig, norm_mul, norm_pow] at h
    rw [e]
    have pw : ‖lam‖^m ≤ η/(4*(‖w‖*‖H A₀‖+1)) :=
      (pow_le_pow_of_le_one (norm_nonneg _) small.le hm).trans hM.le
    have wb : 0 ≤ ‖w‖*‖H A₀‖ := by positivity
    refine h.trans ?_
    calc
      _ = ‖lam‖^m*(‖w‖*‖H A₀‖) := by ring
      _ ≤ η/(4*(‖w‖*‖H A₀‖+1))*(‖w‖*‖H A₀‖) := mul_le_mul_of_nonneg_right pw wb
      _ ≤ η/4 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  have close : |height H w E| < η := by
    have value : height H w E = height H w (cut W q.2.val) - height H w (cut W p.1.val) +
        height H w (cut W s.val - cut W r.val) := by
      simp [E, height, mul_add, mul_sub]
    have c₁ := cap p.1.val
    have c₂ := cap q.2.val
    have t := abs_le.mp tiny
    rw [value, abs_lt]
    constructor <;> linarith [t.1,t.2]
  have zero : E = 0 := by
    by_contra ne
    exact absurd (gap E (Finset.mem_erase.mpr ⟨ne,env⟩)) (not_le_of_gt close)
  let c : Pair W W := (p.1,q.2)
  have flat : (OrderedSourceRefinement.read ell (pos ell W s.val - pos ell W r.val) c).2.2 = 0 := by
    rw [← disp_length ell W r s c]
    change observedLength ell E = 0
    rw [zero]
    simp [observedLength]
  obtain ⟨p0,p1,_,_,_⟩ := (mem p).mp hp
  obtain ⟨_,_,q2,q3,_⟩ := (mem q).mp hq
  have inRow : c ∈ pairs := (mem c).mpr ⟨p0,p1,q2,q3,by
    constructor
    · rw [flat]; exact lengths.1 _
    · rw [flat]; exact neg_neg_of_pos (lengths.1 _)⟩
  exact noSeam _ (state c inRow) flat

/-- Uniform, unconditional half-plane test. One `L` serves the whole finite
class, and every deep row of every realized cell really contains a covered
window. In that window the shifts of the cells do not all lie strictly on one
side of any line through zero. -/
theorem shifts_meet_both_sides (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (faithful : ∀ D, observedLength ell D = 0 → D = 0)
    (H : (Fin n → ℤ) →+ ℂ) (lam : ℂ) (eig : ∀ D, H (sigma.mat *ᵥ D) = lam * H D)
    (small : ‖lam‖ < 1) (ρ : ℕ) (prim : ∀ a b, b ∈ sigma.iter ρ a)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T) (start : Fin n) :
    ∃ L : ℕ, ∀ o ∈ T, sigma.RealOverlap beta ell o →
      ∃ (d : ℕ) (root : Fin n) (M : ℕ), ∀ m, M ≤ m →
        let W := sigma.iter (d+m) root
        ∃ r s : Fin W.length, W.get r = W.get s ∧ ∃ pairs : List (Pair W W),
          pairs.map (OrderedSourceRefinement.read ell (pos ell W s.val - pos ell W r.val)) =
            wordIter (sigma.trapSub beta ell) m o ∧
          (∃ i, i+L ≤ W.length ∧ ∀ j, i ≤ j → j ≤ i+L → ∃ p ∈ pairs, p.1.val = j) ∧
          ∀ i, i+L ≤ W.length → (∀ j, i ≤ j → j ≤ i+L → ∃ p ∈ pairs, p.1.val = j) →
            ¬ ∃ w : ℂ, ∀ p ∈ pairs, i ≤ p.1.val → p.1.val ≤ i+L →
              0 < height H w (disp W r s p) := by
  classical
  have hb := zero_lt_one.trans expands
  have inj : Function.Injective (observedLength ell) := by
    intro D E h
    exact sub_eq_zero.mp (faithful _ (by rw [length_sub, h, sub_self]))
  let offsets : Finset ℝ := T.image fun a => a.2.2
  let S : Finset (Fin n → ℤ) :=
    (offsets.finite_toSet.preimage inj.injOn : Set.Finite
      (observedLength ell ⁻¹' (offsets : Set ℝ))).toFinset
  have memS (D : Fin n → ℤ) : D ∈ S ↔ observedLength ell D ∈ offsets := by simp [S]
  -- one direction and one margin for each subset lying in an open half-plane
  have choice (V : Finset (Fin n → ℤ)) : ∃ (w : ℂ) (ε : ℝ), 0 < ε ∧
      ((∃ u : ℂ, ∀ D ∈ V, 0 < height H u D) → ∀ D ∈ V, ε < height H w D) := by
    by_cases h : ∃ u : ℂ, ∀ D ∈ V, 0 < height H u D
    · obtain ⟨u,hu⟩ := h
      by_cases ne : V.Nonempty
      · obtain ⟨D,hD,least⟩ := Finset.exists_min_image V (fun D => height H u D) ne
        exact ⟨u,height H u D/2,half_pos (hu D hD),fun _ E hE =>
          (half_lt_self (hu D hD)).trans_le (least E hE)⟩
      · exact ⟨u,1,one_pos,fun _ D hD => (ne ⟨D,hD⟩).elim⟩
    · exact ⟨0,1,one_pos,fun h' => (h h').elim⟩
  choose w ε εpos forward using choice
  have tops (V : Finset (Fin n → ℤ)) := window_near_top sigma H lam eig small ρ prim start
    (w V) (ε V/2) (half_pos (εpos V))
  choose ℓ M₁ near using tops
  let L := S.powerset.sup ℓ
  let M₂ := S.powerset.sup M₁
  refine ⟨L,fun o ho real => ?_⟩
  obtain ⟨d,root,A₀,rows⟩ := native_row sigma lengths hb o (trap.overlap o ho) real
  obtain ⟨M₃,cover⟩ := deep_row_covers sigma lengths expands o (trap.overlap o ho) L
  have decay (V : Finset (Fin n → ℤ)) : ∃ K, ‖lam‖^K < ε V/(2*(‖w V‖*‖H A₀‖+1)) :=
    exists_pow_lt_of_lt_one (by have := εpos V; positivity) small
  choose K hK using decay
  refine ⟨d,root,max (max M₂ M₃) (S.powerset.sup K),fun m hm => ?_⟩
  obtain ⟨r,s,same,anchor,pairs,i₀,i₁,j₀,j₁,ordered,labels,mem⟩ := rows m
  refine ⟨r,s,same,pairs,labels,cover m (by omega) _ _ pairs ordered labels i₀ i₁ j₀ j₁ mem,?_⟩
  intro i fits covered half
  let W := sigma.iter (d+m) root
  have inside (l : ℕ) : ∀ c ∈ wordIter (sigma.trapSub beta ell) l o, c ∈ T := by
    induction l with
    | zero => intro c hc; simp only [wordIter, List.mem_singleton] at hc; exact hc ▸ ho
    | succ l ih =>
      intro c hc
      obtain ⟨b,hb',hc⟩ := List.mem_flatMap.mp hc
      exact trap.closed b (ih b hb') c (sigma.trapSub_mem lengths hb (trap.overlap b (ih b hb')) hc)
  let V : Finset (Fin n → ℤ) :=
    ((pairs.filter fun p => i ≤ p.1.val ∧ p.1.val ≤ i+L).map (disp W r s)).toFinset
  have VS : V ∈ S.powerset := by
    rw [Finset.mem_powerset]
    intro D hD
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hD)
    have hp := (List.mem_filter.mp hp).1
    rw [memS, disp_length]
    refine Finset.mem_image.mpr ⟨_,inside m _ ?_,rfl⟩
    rw [← labels]
    exact List.mem_map.mpr ⟨p,hp,rfl⟩
  have up : ∀ D ∈ V, ε V < height H (w V) D := by
    apply forward V
    obtain ⟨u,hu⟩ := half
    refine ⟨u,fun D hD => ?_⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hD)
    obtain ⟨hp,range⟩ := List.mem_filter.mp hp
    simp only [decide_eq_true_eq] at range
    exact hu p hp range.1 range.2
  have lL : ℓ V ≤ L := Finset.le_sup (f := ℓ) VS
  have mM : M₁ V ≤ M₂ := Finset.le_sup (f := M₁) VS
  have kK : K V ≤ S.powerset.sup K := Finset.le_sup (f := K) VS
  obtain ⟨j,lo,hi,best⟩ := near V (d+m) (by omega) root i (by omega)
  obtain ⟨p,hp,rfl⟩ := covered j lo (by omega)
  have value := up (disp W r s p) (List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨p,List.mem_filter.mpr ⟨hp,by simp; omega⟩,rfl⟩))
  have other := best (d+m) (by omega) root p.2.val
  have hA : height H (w V) (cut W s.val - cut W r.val) ≤ ε V/2 := by
    have e : cut W s.val - cut W r.val = (sigma.mat^m) *ᵥ A₀ := anchor
    have h := height_le H (w V) (cut W s.val - cut W r.val)
    rw [e, inflate_pow sigma H lam eig, norm_mul, norm_pow] at h
    rw [e]
    have pw : ‖lam‖^m ≤ ε V/(2*(‖w V‖*‖H A₀‖+1)) :=
      (pow_le_pow_of_le_one (norm_nonneg _) small.le (by omega)).trans (hK V).le
    have wb : 0 ≤ ‖w V‖*‖H A₀‖ := by positivity
    have εp := εpos V
    refine (le_abs_self _).trans (h.trans ?_)
    calc
      _ = ‖lam‖^m*(‖w V‖*‖H A₀‖) := by ring
      _ ≤ ε V/(2*(‖w V‖*‖H A₀‖+1))*(‖w V‖*‖H A₀‖) := mul_le_mul_of_nonneg_right pw wb
      _ ≤ ε V/2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  have split : height H (w V) (disp W r s p) = height H (w V) (cut W p.2.val) -
      height H (w V) (cut W p.1.val) + height H (w V) (cut W s.val - cut W r.val) := by
    simp [disp, height, mul_add, mul_sub]
  rw [split] at value
  change height H (w V) (cut W p.2.val) ≤ height H (w V) (cut W p.1.val) + ε V/2 at other
  linarith

end PisotSpec.ExposedPairExclusion
