import Foundations.Substitutions.Dynamics.PhysicalReturnCycle
import Foundations.Substitutions.Dynamics.NativePhaseCoupling
import Foundations.Substitutions.Dynamics.BalancedPairArea

/-! Balanced return strips derived from absence of an original persistent
phase fork. Exact cyclic re-emission retains both recutting words. -/

namespace PisotSpec.Subst

open Matrix Foundations.FiniteAdelicCarrier.Fourier

variable {n : ℕ} (σ : Subst n)

private theorem return_phase_after_common_extension
    (U V R : List (Overlap n × (ℕ × ℕ)))
    (u v x y : List (Fin n))
    (firstPlus : u = σ.indexedPrefixWord true (U ++ R))
    (firstMinus : v = σ.indexedPrefixWord false (U ++ R))
    (nextPlus : u ++ x = σ.indexedPrefixWord true (V ++ R))
    (nextMinus : v ++ y = σ.indexedPrefixWord false (V ++ R)) :
    ab y - ab x = (σ.mat ^ R.length) *ᵥ
      (ab (σ.indexedPrefixWord false V) - ab (σ.indexedPrefixWord true V) -
        (ab (σ.indexedPrefixWord false U) - ab (σ.indexedPrefixWord true U))) := by
  have minus := congrArg ab nextMinus
  have plus := congrArg ab nextPlus
  rw [ab_append, firstMinus] at minus
  rw [ab_append, firstPlus] at plus
  simp only [indexedPrefixWord_append, ab_append, iterWord_counts] at minus plus
  rw [mulVec_sub, mulVec_sub, mulVec_sub]
  funext a
  have mn := congrFun minus a
  have pl := congrFun plus a
  simp only [Pi.add_apply, Pi.sub_apply] at mn pl ⊢
  linear_combination mn - pl

/-- Absence of persistent count-phase forks forces exact balanced
strips of unbounded physical width even for singular incidence.
The source seed, the legal descendant and both literal strips remain
part of the conclusion. -/
theorem realized_trap_no_fork_has_balanced_strips {β : ℝ} (hβ : 1 < β)
    {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) {T : Finset (Overlap n)}
    (trap : σ.IsTrapSet β ℓ T) {seed : Overlap n} (hs : seed ∈ T)
    {D : Fin n → ℤ} (start : HistoryPhase σ (β := β) (ℓ := ℓ) seed D)
    (noFork : ∀ o ∈ T, ∀ D E : Fin n → ℤ,
      HistoryPhase σ (β := β) (ℓ := ℓ) o D → HistoryPhase σ (β := β) (ℓ := ℓ) o E →
      (σ.mat ^ n) *ᵥ (E - D) = 0)
    (threshold : ℝ) :
    ∃ o ∈ T, Relation.ReflTransGen (σ.IsChild β ℓ) seed o ∧
      ∃ m : ℕ, ∃ (u v x y xu yv : List (Fin n)) (p : ℝ),
        σ.iter m o.1 = u ++ x ++ xu ∧ σ.iter m o.2.1 = v ++ y ++ yv ∧
        o.2.2 = β ^ m * o.2.2 + len ℓ v - len ℓ u ∧
        max (|o.2.2|) (max 0 threshold) < p ∧
        len ℓ x = p ∧ len ℓ y = p ∧ ab x = ab y ∧
        physicalCycleSupport p ℓ 0 x ≠ physicalCycleSupport p ℓ o.2.2 y ∧
        ∃ U V : List (Overlap n × (ℕ × ℕ)),
          σ.IndexedOverlapWalk β ℓ o U o ∧ σ.IndexedOverlapWalk β ℓ o V o ∧
          0 < U.length ∧ U.length = V.length ∧
          σ.indexedPrefixWord true U = u ∧ σ.indexedPrefixWord false U = v ∧
          σ.indexedPrefixWord true V = u ++ x ∧ σ.indexedPrefixWord false V = v ++ y := by
  obtain ⟨o, ho, reach, m, u, v, x, y, xu, yv, p, plus, minus, hd, width, hx, hy, _, distinct,
    U, V, R, wU, wV, wR, nonempty, depth, long, firstPlus, firstMinus, nextPlus, nextMinus⟩ :=
    σ.exists_trap_physical_return_strips hβ hℓ trap hs threshold n
  obtain ⟨P, path⟩ := indexed_of_reachable σ reach
  have arrival := historyPhase_append σ start path
  have hU := historyPhase_append σ arrival wU
  have hV := historyPhase_append σ arrival wV
  have erased := noFork o ho _ _ hU hV
  let gap := ab (σ.indexedPrefixWord false V) - ab (σ.indexedPrefixWord true V) -
        (ab (σ.indexedPrefixWord false U) - ab (σ.indexedPrefixWord true U))
  have kill : (σ.mat ^ n) *ᵥ gap = 0 := by
    convert erased using 2
    rw [← depth]
    dsimp [gap]
    abel
  have grow := σ.return_phase_after_common_extension U V R u v x y
    firstPlus firstMinus nextPlus nextMinus
  change ab y - ab x = (σ.mat ^ R.length) *ᵥ gap at grow
  have zero : ab y - ab x = 0 := by
    rw [grow, show R.length = (R.length - n) + n by omega, pow_add, ← mulVec_mulVec,
      kill, mulVec_zero]
  exact ⟨o, ho, reach, m, u, v, x, y, xu, yv, p, plus, minus, hd, width, hx, hy,
    (sub_eq_zero.mp zero).symm, distinct, U ++ R, V ++ R, wU.append σ wR, wV.append σ wR,
    by rw [List.length_append]; omega, by simp [depth], firstPlus.symm, firstMinus.symm, nextPlus.symm, nextMinus.symm⟩

/-- The phase correction removes the dependence of the exterior current
on where each circular strip is cut. -/
def closedStripArea (d : Fin n → ℤ) (x y : List (Fin n)) :
    Matrix (Fin n) (Fin n) ℤ :=
  area x - area y + (2 : ℤ) • wedge (ab x) d

private theorem cyclic_area_change (c x x' : List (Fin n)) (recut : c ++ x' = x ++ c) :
    ab x' = ab x ∧ area x' = area x + (2 : ℤ) • wedge (ab x) (ab c) := by
  have count := congrArg ab recut
  rw [ab_append, ab_append, add_comm (ab x) (ab c)] at count
  have same := add_left_cancel count
  refine ⟨same, ?_⟩
  have signed := congrArg area recut
  rw [area_append, area_append, same] at signed
  ext i j
  have coord := congrArg (fun f : Matrix (Fin n) (Fin n) ℤ => f i j) signed
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, wedge,
    vecMulVec_apply, smul_eq_mul] at coord ⊢
  linear_combination coord

theorem closedStripArea_recut (d : Fin n → ℤ) (c e x y x' y' : List (Fin n))
    (balanced : ab x = ab y) (plus : c ++ x' = x ++ c) (minus : e ++ y' = y ++ e) :
    closedStripArea (d + ab e - ab c) x' y' = closedStripArea d x y := by
  obtain ⟨countX, areaX⟩ := cyclic_area_change c x x' plus
  obtain ⟨_, areaY⟩ := cyclic_area_change e y y' minus
  unfold closedStripArea
  rw [countX, areaX, areaY, ← balanced]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, wedge,
    vecMulVec_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  ring

theorem closedStripArea_image (d : Fin n → ℤ) (x y : List (Fin n)) (balanced : ab x = ab y) :
    closedStripArea (σ.mat *ᵥ d) (σ.image x) (σ.image y) =
      σ.mat * closedStripArea d x y * σ.matᵀ := by
  unfold closedStripArea
  rw [σ.area_image_balanced balanced, σ.ab_image, ← conj_wedge]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem closedStripArea_iterate (d : Fin n → ℤ) (x y : List (Fin n)) (balanced : ab x = ab y)
    (r : ℕ) :
    closedStripArea ((σ.mat ^ r) *ᵥ d) (x.flatMap (σ.iter r)) (y.flatMap (σ.iter r)) =
      σ.mat ^ r * closedStripArea d x y * (σ.mat ^ r)ᵀ := by
  induction r with
  | zero => simp [Subst.iter, one_mulVec]
  | succ r ih =>
    have flatten (w : List (Fin n)) : w.flatMap (σ.iter (r + 1)) = σ.image (w.flatMap (σ.iter r)) := by
      unfold image
      rw [List.flatMap_assoc]
      rfl
    rw [flatten, flatten, pow_succ' σ.mat, ← mulVec_mulVec, closedStripArea_image,
      ih, Matrix.transpose_mul]
    · simp only [Matrix.mul_assoc]
    · rw [iterWord_counts, iterWord_counts, balanced]

/-- Extending both return histories by the same indexed path inflates
the intervening word and then recuts the resulting circle. -/
theorem indexed_return_common_recut (side : Bool)
    (U V R : List (Overlap n × (ℕ × ℕ))) (x x' : List (Fin n))
    (base : σ.indexedPrefixWord side V = σ.indexedPrefixWord side U ++ x)
    (grown : σ.indexedPrefixWord side (V ++ R) = σ.indexedPrefixWord side (U ++ R) ++ x') :
    σ.indexedPrefixWord side R ++ x' = x.flatMap (σ.iter R.length) ++ σ.indexedPrefixWord side R := by
  simp only [indexedPrefixWord_append, base, List.flatMap_append, List.append_assoc] at grown
  exact (List.append_cancel_left grown).symm

/-- The corrected area of actual balanced return strips evolves
homogeneously under the original incidence, with all recutting terms
accounted for by the transported relative phase. -/
theorem indexed_balanced_strips_area_transport
    (U V R : List (Overlap n × (ℕ × ℕ))) (d : Fin n → ℤ)
    (x y x' y' : List (Fin n)) (balanced : ab x = ab y)
    (plus : σ.indexedPrefixWord true V = σ.indexedPrefixWord true U ++ x)
    (minus : σ.indexedPrefixWord false V = σ.indexedPrefixWord false U ++ y)
    (plus' : σ.indexedPrefixWord true (V ++ R) = σ.indexedPrefixWord true (U ++ R) ++ x')
    (minus' : σ.indexedPrefixWord false (V ++ R) = σ.indexedPrefixWord false (U ++ R) ++ y') :
    closedStripArea ((σ.mat ^ R.length) *ᵥ d + ab (σ.indexedPrefixWord false R) -
        ab (σ.indexedPrefixWord true R)) x' y' =
      σ.mat ^ R.length * closedStripArea d x y * (σ.mat ^ R.length)ᵀ := by
  rw [closedStripArea_recut]
  · exact σ.closedStripArea_iterate d x y balanced _
  · rw [iterWord_counts, iterWord_counts, balanced]
  · exact σ.indexed_return_common_recut true U V R x x' plus plus'
  · exact σ.indexed_return_common_recut false U V R y y' minus minus'

/-- Appending any common return to a balanced strip pair gives another
balanced pair in the same actual overlap. Its width scales exactly
and its circular support still distinguishes the two sheets. -/
theorem extend_balanced_trap_strips {β : ℝ} (hβ : 1 < β)
    {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) {T : Finset (Overlap n)}
    (trap : σ.IsTrapSet β ℓ T) {o : Overlap n} (ho : o ∈ T)
    {U V R : List (Overlap n × (ℕ × ℕ))}
    (wU : σ.IndexedOverlapWalk β ℓ o U o) (wV : σ.IndexedOverlapWalk β ℓ o V o)
    (wR : σ.IndexedOverlapWalk β ℓ o R o) (depth : U.length = V.length)
    {x y : List (Fin n)} (balanced : ab x = ab y)
    (plus : σ.indexedPrefixWord true V = σ.indexedPrefixWord true U ++ x)
    (minus : σ.indexedPrefixWord false V = σ.indexedPrefixWord false U ++ y)
    (wide : |o.2.2| < len ℓ x) (d : Fin n → ℤ) :
    ∃ x' y' : List (Fin n),
      σ.indexedPrefixWord true (V ++ R) = σ.indexedPrefixWord true (U ++ R) ++ x' ∧
      σ.indexedPrefixWord false (V ++ R) = σ.indexedPrefixWord false (U ++ R) ++ y' ∧
      ab x' = ab y' ∧ len ℓ x' = β ^ R.length * len ℓ x ∧
      physicalCycleSupport (len ℓ x') ℓ 0 x' ≠ physicalCycleSupport (len ℓ x') ℓ o.2.2 y' ∧
      closedStripArea ((σ.mat ^ R.length) *ᵥ d + ab (σ.indexedPrefixWord false R) -
          ab (σ.indexedPrefixWord true R)) x' y' =
        σ.mat ^ R.length * closedStripArea d x y * (σ.mat ^ R.length)ᵀ ∧
      (∀ (i : Fin x'.length) (j : Fin y'.length), x'[i] = y'[j] →
        pos ℓ x' i ≠ o.2.2 + pos ℓ y' j) := by
  have equalLength : len ℓ y = len ℓ x := by
    unfold len
    rw [sum_map_eq_ab, sum_map_eq_ab, balanced]
  let p := β ^ R.length * len ℓ x
  have posX : 0 < len ℓ x := (abs_nonneg _).trans_lt wide
  have growth : len ℓ x ≤ p := by
    exact le_mul_of_one_le_left posX.le (one_le_pow₀ hβ.le)
  have large : |o.2.2| < p := wide.trans_le growth
  have positive : 0 < p := posX.trans_le growth
  have hlen : (U ++ R).length = (V ++ R).length := by simp [depth]
  have grow (side : Bool) (z : List (Fin n))
      (base : σ.indexedPrefixWord side V = σ.indexedPrefixWord side U ++ z)
      (zlen : len ℓ z = len ℓ x) :
      len ℓ (σ.indexedPrefixWord side (V ++ R)) =
        len ℓ (σ.indexedPrefixWord side (U ++ R)) + p := by
    rw [indexedPrefixWord_append, indexedPrefixWord_append, base, List.flatMap_append]
    simp only [physicalLen_append,
      len_flatMap ℓ (σ.iter R.length) (β ^ R.length) (σ.len_iter hℓ R.length), zlen]
    dsimp [p]
    ring
  have gplus := grow true x plus rfl
  have gminus := grow false y minus equalLength
  have ur := wU.append σ wR
  have vr := wV.append σ wR
  obtain ⟨x', hx⟩ := prefix_of_len_lt hℓ.1 (σ.indexedPrefix_isPrefix ur true)
    (hlen ▸ σ.indexedPrefix_isPrefix vr true) (by rw [gplus]; linarith)
  obtain ⟨y', hy⟩ := prefix_of_len_lt hℓ.1 (σ.indexedPrefix_isPrefix ur false)
    (hlen ▸ σ.indexedPrefix_isPrefix vr false) (by rw [gminus]; linarith)
  have xlen : len ℓ x' = p := by rw [hx, physicalLen_append] at gplus; linarith
  have ylen : len ℓ y' = p := by rw [hy, physicalLen_append] at gminus; linarith
  obtain ⟨xp, xpTail⟩ := σ.indexedPrefix_isPrefix vr true
  obtain ⟨yp, ypTail⟩ := σ.indexedPrefix_isPrefix vr false
  have xx : σ.iter (U ++ R).length o.1 = σ.indexedPrefixWord true (U ++ R) ++ x' ++ xp := by
    change _ = σ.iter (V ++ R).length o.1 at xpTail
    rw [hlen, ← xpTail, hx]
  have yy : σ.iter (U ++ R).length o.2.1 = σ.indexedPrefixWord false (U ++ R) ++ y' ++ yp := by
    change _ = σ.iter (V ++ R).length o.2.1 at ypTail
    rw [hlen, ← ypTail, hy]
  have displacement : o.2.2 = β ^ (U ++ R).length * o.2.2 +
      len ℓ (σ.indexedPrefixWord false (U ++ R)) - len ℓ (σ.indexedPrefixWord true (U ++ R)) := by
    rw [len_indexedPrefixWord σ hℓ, len_indexedPrefixWord σ hℓ]
    exact ur.offset_eq_prefixTranslations σ
  have separated := σ.trap_strips_separate hℓ (zero_lt_one.trans hβ) trap ho _ xx yy displacement
    positive (abs_lt.mp large) xlen ylen
  have cx := (cyclic_area_change _ _ _ (σ.indexed_return_common_recut true U V R x x' plus hx)).1
  have cy := (cyclic_area_change _ _ _ (σ.indexed_return_common_recut false U V R y y' minus hy)).1
  refine ⟨x', y', hx, hy, ?_, xlen, xlen.symm ▸ separated,
    σ.indexed_balanced_strips_area_transport U V R d x y x' y' balanced plus minus hx hy,
    σ.trap_strips_no_literal_match hℓ (zero_lt_one.trans hβ) trap ho _ xx yy displacement⟩
  rw [cx, cy, iterWord_counts, iterWord_counts, balanced]

end PisotSpec.Subst
