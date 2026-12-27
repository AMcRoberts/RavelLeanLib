import Foundations.Substitutions.Dynamics.OverlapCoincidence
import Foundations.Substitutions.Dynamics.RealPatches

/-! Quantitative overlap coincidence for whole legal patches, with the occurrence
indices and the common return anchor retained. -/
namespace PisotSpec.LegalPatchCoincidence

open Subst OrderedSourceRefinement StaggeredReturnFamily OverlapCoincidence

variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}

private theorem rank_injective {x y : List (Fin n)} {u : ℝ} (positive : ∀ a, 0 < ℓ a) :
    Function.Injective (fun p : Legal x y ℓ u => rank p.val) := by
  have no_inversion (p q : Legal x y ℓ u) (left : p.val.1 < q.val.1)
      (right : q.val.2 < p.val.2) : False := by
    have xp := pos_mono ℓ positive x (Nat.succ_le_of_lt left)
    have yp := pos_mono ℓ positive y (Nat.succ_le_of_lt right)
    rw [pos_succ ℓ x _ p.val.1.isLt] at xp
    rw [pos_succ ℓ y _ q.val.2.isLt] at yp
    have hp := p.property.1
    have hq := q.property.2
    change u + pos ℓ y p.val.2.val - pos ℓ x p.val.1.val < ℓ (x.get p.val.1) at hp
    change -ℓ (y.get q.val.2) < u + pos ℓ y q.val.2.val - pos ℓ x q.val.1.val at hq
    simp only [List.get_eq_getElem] at hp hq
    linarith
  intro p q h
  have hsum : p.val.1.val + p.val.2.val = q.val.1.val + q.val.2.val := h
  have first : p.val.1.val = q.val.1.val := by
    rcases lt_trichotomy p.val.1.val q.val.1.val with less | eq | more
    · exact (no_inversion p q less (show q.val.2.val < p.val.2.val by omega)).elim
    · exact eq
    · exact (no_inversion q p more (show p.val.2.val < q.val.2.val by omega)).elim
  exact Subtype.ext (Prod.ext (Fin.ext first) (Fin.ext (by omega)))

/-- All positively overlapping occurrence pairs, sorted in spatial order. -/
theorem exists_indexed_row (positive : ∀ a, 0 < ℓ a) (x y : List (Fin n)) (u : ℝ) :
    ∃ row : List (Legal x y ℓ u), (∀ p, p ∈ row) ∧
      row.Pairwise (fun p q => rank p.val < rank q.val) := by
  classical
  let key (p : Legal x y ℓ u) := rank p.val
  let r (p q : Legal x y ℓ u) := key p ≤ key q
  letI : IsTrans (Legal x y ℓ u) r := ⟨fun _ _ _ => le_trans⟩
  letI : Std.Antisymm r := ⟨fun _ _ h h' => rank_injective positive (le_antisymm h h')⟩
  letI : Std.Total r := ⟨fun p q => le_total (key p) (key q)⟩
  let row := (Finset.univ : Finset (Legal x y ℓ u)).sort r
  have nodup : row.Nodup := Finset.sort_nodup _ _
  have sorted : row.Pairwise r := Finset.pairwise_sort _ _
  refine ⟨row,fun p => by simp [row],?_⟩
  rw [List.nodup_iff_pairwise_ne] at nodup
  exact (sorted.and nodup).imp (fun {p q} h =>
    lt_of_le_of_ne h.1 (fun eq => h.2 (rank_injective positive eq)))

/-- Placing the two legal patches at a shared same-label anchor puts every
positively overlapping pair inside the real overlap population. -/
theorem shared_anchor_real (primitive : σ.mat.IsPrimitive) (lengths : σ.LengthVec β ℓ)
    {x y : List (Fin n)} (hx : σ.LegalWord x) (hy : σ.LegalWord y)
    (a : Fin x.length) (b : Fin y.length) (same : x.get a = y.get b)
    (p : Legal x y ℓ (pos ℓ x a - pos ℓ y b)) :
    σ.RealOverlap β ℓ (read ℓ (pos ℓ x a - pos ℓ y b) p.val) := by
  have hb : 0 < β := by
    obtain ⟨_, c, _⟩ := hx
    exact zero_lt_one.trans_le (lengths.one_le_of_isPrimitive primitive c)
  obtain ⟨_, primitive⟩ := σ.iter_mem_of_isPrimitive primitive
  apply (σ.realOverlap_iff_patches (native_image_nonempty σ β hb ℓ lengths)
    primitive β ℓ _).mpr
  refine ⟨x,y,p.val.1.val,a.val,p.val.2.val,b.val,p.val.1.isLt,a.isLt,p.val.2.isLt,b.isLt,
    hx,hy,?_,?_,?_,?_,p.property⟩
  · simpa only [List.get_eq_getElem] using same
  · rfl
  · rfl
  · simp only [OrderedSourceRefinement.read]
    ring

/-- The words read at every inflation depth. -/
def inflatePatch (σ : Subst n) : ℕ → List (Fin n) → List (Fin n)
  | 0, w => w
  | k + 1, w => (inflatePatch σ k w).flatMap σ.img

theorem inflatePatch_eq (σ : Subst n) (m : ℕ) (w : List (Fin n)) :
    inflatePatch σ m w = w.flatMap (σ.iter m) := by
  induction m with
  | zero => simp [inflatePatch, Subst.iter]
  | succ m ih => simp [inflatePatch, Subst.iter, ih, List.flatMap_assoc]

/-- Inflating whole patches gives the same rows as inflating every original
overlap in the complete indexed sweep. -/
theorem inflate_indexed_row (lengths : σ.LengthVec β ℓ) (hb : 0 < β)
    {x y : List (Fin n)} {u : ℝ} (row : List (Legal x y ℓ u))
    (complete : ∀ p, p ∈ row)
    (ordered : row.Pairwise (fun p q => rank p.val < rank q.val)) (m : ℕ) :
    let X := inflatePatch σ m x
    let Y := inflatePatch σ m y
    let v := β^m * u
    ∃ fine : List (Legal X Y ℓ v), (∀ p, p ∈ fine) ∧
      fine.Pairwise (fun p q => rank p.val < rank q.val) ∧
      fine.map (fun p => read ℓ v p.val) = row.flatMap
        (fun p => wordIter (σ.trapSub β ℓ) m (read ℓ u p.val)) := by
  induction m with
  | zero =>
    dsimp only [inflatePatch]
    rw [show β^0*u = u by simp]
    refine ⟨row,complete,ordered,?_⟩
    simp only [wordIter]
    exact List.map_eq_flatMap
  | succ m ih =>
    obtain ⟨parents, full, sorted, reads⟩ := ih
    obtain ⟨fine, existsFine, orderedFine, newReads⟩ :=
      refine_whole_literal_sweep σ lengths hb parents full sorted
    rw [reads, List.flatMap_assoc] at newReads
    dsimp only
    rw [show β^(m+1)*u = β*(β^m*u) by rw [pow_succ']; ring]
    exact ⟨fine,existsFine,orderedFine,newReads⟩

/-- Geometric decay on the full indexed comparison of two legal patches,
uniformly in the patch sizes and the choice of return anchor. -/
theorem inflated_patch_decay (primitive : σ.mat.IsPrimitive) (lengths : σ.LengthVec β ℓ)
    (finite : {o : Overlap n | σ.RealOverlap β ℓ o}.Finite) (noTrap : SplitSlow.TrapFree σ β ℓ) :
    ∃ (K : ℕ) (θ : ℝ), 0 < K ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ (x y : List (Fin n)), σ.LegalWord x → σ.LegalWord y →
      ∀ (a : Fin x.length) (b : Fin y.length), x.get a = y.get b → ∀ j : ℕ,
        let u := pos ℓ x a - pos ℓ y b
        let X := inflatePatch σ (j*K) x
        let Y := inflatePatch σ (j*K) y
        let v := β^(j*K) * u
        ∃ (row : List (Legal x y ℓ u)) (fine : List (Legal X Y ℓ v)),
          (∀ p, p ∈ row) ∧ (∀ q, q ∈ fine) ∧
          row.Pairwise (fun p q => rank p.val < rank q.val) ∧
          fine.Pairwise (fun p q => rank p.val < rank q.val) ∧
          (fine.map (fun p => unmatchedWeight ℓ (read ℓ v p.val))).sum ≤
            θ^j * β^(j*K) * (row.map (fun p => ovLen ℓ (read ℓ u p.val))).sum := by
  rcases isEmpty_or_nonempty (Fin n) with none | ⟨⟨a₀⟩⟩
  · exact ⟨1, 0, one_pos, le_rfl, zero_lt_one, fun x y hx => by obtain ⟨_, c, _⟩ := hx; exact isEmptyElim c⟩
  have hb := zero_lt_one.trans_le (lengths.one_le_of_isPrimitive primitive a₀)
  obtain ⟨K,θ,hK,θ0,θ1,decay⟩ := unmatched_decay hb lengths finite noTrap
  refine ⟨K,θ,hK,θ0,θ1,fun x y hx hy a b same j => ?_⟩
  let u := pos ℓ x a - pos ℓ y b
  obtain ⟨row,complete,ordered⟩ := exists_indexed_row lengths.1 x y u
  obtain ⟨fine,completeFine,orderedFine,reads⟩ :=
    inflate_indexed_row lengths hb row complete ordered (j*K)
  refine ⟨row,fine,complete,completeFine,ordered,orderedFine,?_⟩
  change (fine.map (fun p => unmatchedWeight ℓ (read ℓ (β^(j*K)*u) p.val))).sum ≤ _
  have marked :
      (fine.map (fun p => unmatchedWeight ℓ (read ℓ (β^(j*K)*u) p.val))).sum =
      ((fine.map (fun p => read ℓ (β^(j*K)*u) p.val)).map (unmatchedWeight ℓ)).sum := by
    rw [List.map_map]
    rfl
  change (fine.map (fun p => unmatchedWeight ℓ (read ℓ (β^(j*K)*u) p.val))).sum ≤ _
  rw [marked, reads]
  have add (w : List (Legal x y ℓ u)) :
      ((w.flatMap (fun p => wordIter (σ.trapSub β ℓ) (j*K) (read ℓ u p.val))).map
        (unmatchedWeight ℓ)).sum ≤
        θ^j * β^(j*K) * (w.map (fun p => ovLen ℓ (read ℓ u p.val))).sum := by
    induction w with
    | nil => simp
    | cons p w ih =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
        mul_add]
      apply add_le_add _ ih
      have h := decay _ (shared_anchor_real primitive lengths hx hy a b same p) j
      unfold unmatchedWidth at h
      rw [mul_assoc]
      exact h
  exact add row

section PhysicalWidth

open MeasureTheory Set

variable {x y : List (Fin n)} {u : ℝ}

/-- The half-open intersection of the two literal tile occurrences. -/
def cell (ℓ : Fin n → ℝ) (u : ℝ) (p : Pair x y) : Set ℝ :=
  Ico (pos ℓ x p.1) (pos ℓ x (p.1.val+1)) ∩
    Ico (u+pos ℓ y p.2) (u+pos ℓ y (p.2.val+1))

theorem cell_volume (positive : ∀ a, 0 < ℓ a) (p : Legal x y ℓ u) :
    volume.real (cell ℓ u p.val) = ovLen ℓ (read ℓ u p.val) := by
  have h := (ovLen_pos positive p.property).le
  have first := pos_succ ℓ x p.val.1.val p.val.1.isLt
  have second := pos_succ ℓ y p.val.2.val p.val.2.isLt
  unfold cell
  rw [Ico_inter_Ico, first, second, Real.volume_real_Ico]
  change max (min (pos ℓ x p.val.1 + ℓ (x.get p.val.1))
      (u + (pos ℓ y p.val.2 + ℓ (y.get p.val.2))) -
      max (pos ℓ x p.val.1) (u + pos ℓ y p.val.2)) 0 = _
  have ends : min (pos ℓ x p.val.1 + ℓ (x.get p.val.1))
      (u + (pos ℓ y p.val.2 + ℓ (y.get p.val.2))) -
      max (pos ℓ x p.val.1) (u + pos ℓ y p.val.2) = ovLen ℓ (read ℓ u p.val) := by
    let a := pos ℓ x p.val.1
    let b := u + pos ℓ y p.val.2
    let c := ℓ (x.get p.val.1)
    let d := ℓ (y.get p.val.2)
    have e : min (a+c) (b+d) - max a b = min c (b-a+d) - max 0 (b-a) := by
      calc
        _ = (min (a+c) (b+d)-a) - (max a b-a) := by ring
        _ = _ := by
          rw [← min_sub_sub_right, ← max_sub_sub_right]
          congr 2 <;> ring
    simp only [ovLen, OrderedSourceRefinement.read]
    rw [show u + (pos ℓ y p.val.2 + ℓ (y.get p.val.2)) = b+d by dsimp [b,d]; ring]
    exact e
  rw [ends,max_eq_left h]

theorem cell_disjoint (positive : ∀ a, 0 < ℓ a) {p q : Legal x y ℓ u} (ne : p ≠ q) :
    Disjoint (cell ℓ u p.val) (cell ℓ u q.val) := by
  apply Set.disjoint_left.mpr
  intro t hp hq
  have atTile {w : List (Fin n)} {v : ℝ} {i j : Fin w.length}
      (hi : t ∈ Ico (v+pos ℓ w i) (v+pos ℓ w (i.val+1)))
      (hj : t ∈ Ico (v+pos ℓ w j) (v+pos ℓ w (j.val+1))) : i = j := by
    rcases lt_trichotomy i.val j.val with lt | eq | gt
    · have order := pos_mono ℓ positive w (Nat.succ_le_of_lt lt)
      exact (not_lt_of_ge (hj.1) (hi.2.trans_le (add_le_add le_rfl order))).elim
    · exact Fin.ext eq
    · have order := pos_mono ℓ positive w (Nat.succ_le_of_lt gt)
      exact (not_lt_of_ge (hi.1) (hj.2.trans_le (add_le_add le_rfl order))).elim
  apply ne
  apply Subtype.ext
  exact Prod.ext (atTile (v := 0) (by simpa using hp.1) (by simpa using hq.1))
    (atTile (v := u) hp.2 hq.2)

private theorem cell_inside_left (positive : ∀ a, 0 < ℓ a) (p : Legal x y ℓ u) :
    cell ℓ u p.val ⊆ Ico 0 (len ℓ x) := by
  intro t ht
  refine ⟨?_,?_⟩
  · exact (pos_nonneg ℓ positive x _).trans ht.1.1
  · exact ht.1.2.trans_le ((pos_mono ℓ positive x p.val.1.isLt).trans_eq (Subst.pos_length ℓ x))

/-- Union of indexed cells passing a specified predicate. -/
def selectedCells (row : List (Legal x y ℓ u))
    (selected : Legal x y ℓ u → Prop) [DecidablePred selected] : Set ℝ :=
  ⋃ p ∈ row, if selected p then cell ℓ u p.val else ∅

theorem selectedCells_volume (positive : ∀ a, 0 < ℓ a) (row : List (Legal x y ℓ u))
    (distinct : row.Nodup) (selected : Legal x y ℓ u → Prop) [DecidablePred selected] :
    volume.real (selectedCells row selected) =
      (row.map fun p => if selected p then ovLen ℓ (read ℓ u p.val) else 0).sum := by
  classical
  have inside (w : List (Legal x y ℓ u)) :
      selectedCells w selected ⊆ Ico 0 (len ℓ x) := by
    intro t ht
    simp only [selectedCells, Set.mem_iUnion] at ht
    obtain ⟨p,_,hp⟩ := ht
    by_cases h : selected p
    · exact cell_inside_left positive p (by simpa [h] using hp)
    · simp [h] at hp
  have finite (w : List (Legal x y ℓ u)) : volume (selectedCells w selected) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
      (measure_mono (inside w))
  have cons (p : Legal x y ℓ u) (w : List (Legal x y ℓ u)) :
      selectedCells (p::w) selected =
        (if selected p then cell ℓ u p.val else ∅) ∪ selectedCells w selected := by
    ext t
    simp only [selectedCells, Set.mem_iUnion, List.mem_cons, Set.mem_union]
    constructor
    · rintro ⟨q,rfl | h,hq⟩
      · exact Or.inl hq
      · exact Or.inr ⟨q,h,hq⟩
    · rintro (hp | ⟨q,h,hq⟩)
      · exact ⟨p,Or.inl rfl,hp⟩
      · exact ⟨q,Or.inr h,hq⟩
  induction row with
  | nil => simp [selectedCells]
  | cons p w ih =>
    have rest := (List.nodup_cons.mp distinct).2
    rw [cons, List.map_cons, List.sum_cons, ← ih rest]
    by_cases use : selected p
    · simp only [use, if_true]
      rw [measureReal_union' ?_ ?_ ?_ (finite w), cell_volume positive]
      · apply Set.disjoint_left.mpr
        intro t hp ht
        simp only [selectedCells, Set.mem_iUnion] at ht
        obtain ⟨q,mq,hq⟩ := ht
        have ne : p ≠ q := fun eq => (List.nodup_cons.mp distinct).1 (eq ▸ mq)
        by_cases h : selected q
        · exact Set.disjoint_left.mp (cell_disjoint positive ne) hp (by simpa [h] using hq)
        · simp [h] at hq
      · exact measurableSet_Ico.inter measurableSet_Ico
      · rw [cell, Ico_inter_Ico, Real.volume_Ico]
        exact ENNReal.ofReal_ne_top
    · simp [use]

/-- A complete indexed sweep partitions the full common support of the patches. -/
theorem complete_cells (positive : ∀ a, 0 < ℓ a)
    (row : List (Legal x y ℓ u)) (complete : ∀ p, p ∈ row) :
    selectedCells row (fun _ => True) = Ico 0 (len ℓ x) ∩ Ico u (u + len ℓ y) := by
  ext t
  simp only [selectedCells, if_true, Set.mem_iUnion]
  constructor
  · rintro ⟨p,_,h⟩
    refine ⟨cell_inside_left positive p h,?_⟩
    have upper : pos ℓ y (p.val.2.val+1) ≤ len ℓ y :=
      (pos_mono ℓ positive y p.val.2.isLt).trans_eq (Subst.pos_length ℓ y)
    have lower := pos_nonneg ℓ positive y p.val.2.val
    exact ⟨by linarith [h.2.1], by linarith [h.2.2]⟩
  · intro h
    have hxEnd : t < pos ℓ x x.length := by simpa only [Subst.pos_length] using h.1.2
    have hyEnd : t-u < pos ℓ y y.length := by
      rw [Subst.pos_length]
      linarith [h.2.2]
    obtain ⟨i,_,hi,xi,xend⟩ := exists_tile_of_mem ℓ positive x (k₁ := 0)
      (by simpa only [pos_zero] using h.1.1) hxEnd
    obtain ⟨j,_,hj,yj,yend⟩ := exists_tile_of_mem ℓ positive y (k₁ := 0)
      (by rw [pos_zero]; linarith [h.2.1]) hyEnd
    let ij : Pair x y := (⟨i,hi⟩,⟨j,hj⟩)
    have legal : IsOverlap ℓ (read ℓ u ij) := by
      rw [pos_succ ℓ x i hi] at xend
      rw [pos_succ ℓ y j hj] at yend
      change u+pos ℓ y j-pos ℓ x i < ℓ x[i] ∧
        -ℓ y[j] < u+pos ℓ y j-pos ℓ x i
      constructor <;> linarith
    let p : Legal x y ℓ u := ⟨ij,legal⟩
    refine ⟨p,complete p,⟨⟨xi,xend⟩,?_⟩⟩
    change u + pos ℓ y j ≤ t ∧ t < u + pos ℓ y (j+1)
    constructor <;> linarith

/-- Actual Lebesgue measure of the mismatched part of two inflated legal patches.
The bound uses the common physical support, and counts repeated labels by their
literal positions. -/
theorem patch_mismatch_volume (primitive : σ.mat.IsPrimitive) (lengths : σ.LengthVec β ℓ)
    (finite : {o : Overlap n | σ.RealOverlap β ℓ o}.Finite) (noTrap : SplitSlow.TrapFree σ β ℓ) :
    ∃ (K : ℕ) (θ : ℝ), 0 < K ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ (x y : List (Fin n)), σ.LegalWord x → σ.LegalWord y →
      ∀ (a : Fin x.length) (b : Fin y.length), x.get a = y.get b → ∀ j : ℕ,
        let u := pos ℓ x a - pos ℓ y b
        let X := inflatePatch σ (j*K) x
        let Y := inflatePatch σ (j*K) y
        let v := β^(j*K) * u
        volume.real (⋃ p : Legal X Y ℓ v,
          {t ∈ cell ℓ v p.val | ¬ coincident (read ℓ v p.val)}) ≤
          θ^j * β^(j*K) * volume.real (Ico 0 (len ℓ x) ∩ Ico u (u + len ℓ y)) := by
  classical
  obtain ⟨K,θ,hK,θ0,θ1,applyDecay⟩ := inflated_patch_decay primitive lengths finite noTrap
  refine ⟨K,θ,hK,θ0,θ1,fun x y hx hy a b same j => ?_⟩
  obtain ⟨row,fine,complete,completeFine,ordered,orderedFine,bound⟩ := applyDecay x y hx hy a b same j
  let u := pos ℓ x a - pos ℓ y b
  let v := β^(j*K) * u
  let bad (p : Legal (inflatePatch σ (j*K) x) (inflatePatch σ (j*K) y) ℓ v) :=
    ¬ coincident (read ℓ v p.val)
  have volumeBad := selectedCells_volume lengths.1 fine
    (List.nodup_iff_pairwise_ne.mpr (orderedFine.imp (fun {p q} h (eq : p = q) =>
      (ne_of_lt h) (congrArg (fun x => rank x.val) eq)))) bad
  have volumeTotal := selectedCells_volume lengths.1 row
    (List.nodup_iff_pairwise_ne.mpr (ordered.imp (fun {p q} h (eq : p = q) =>
      (ne_of_lt h) (congrArg (fun x => rank x.val) eq)))) (fun _ => True)
  simp only [if_true] at volumeTotal
  rw [complete_cells lengths.1 row complete] at volumeTotal
  have setBad : (⋃ p : Legal (inflatePatch σ (j*K) x) (inflatePatch σ (j*K) y) ℓ v,
      {t ∈ cell ℓ v p.val | ¬ coincident (read ℓ v p.val)}) = selectedCells fine bad := by
    ext t
    simp only [selectedCells, Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · rintro ⟨p,h,none⟩
      exact ⟨p,completeFine p,by simpa [bad,none] using h⟩
    · rintro ⟨p,_,h⟩
      by_cases here : bad p
      · exact ⟨p,by simpa [here] using h,here⟩
      · simp [here] at h
  dsimp only
  rw [setBad, volumeBad, volumeTotal]
  have mark (p : Legal (inflatePatch σ (j*K) x) (inflatePatch σ (j*K) y) ℓ v) :
      (if bad p then ovLen ℓ (read ℓ v p.val) else 0) = unmatchedWeight ℓ (read ℓ v p.val) := by
    by_cases h : coincident (read ℓ v p.val) <;> simp [bad, unmatchedWeight, h]
  have mapEq : (fine.map fun p => if bad p then ovLen ℓ (read ℓ v p.val) else 0) =
      fine.map (fun p => unmatchedWeight ℓ (read ℓ v p.val)) :=
    List.map_congr_left (fun p _ => mark p)
  calc
    _ = (fine.map (fun p => unmatchedWeight ℓ (read ℓ v p.val))).sum :=
      congrArg List.sum mapEq
    _ ≤ _ := bound

end PhysicalWidth

end PisotSpec.LegalPatchCoincidence
