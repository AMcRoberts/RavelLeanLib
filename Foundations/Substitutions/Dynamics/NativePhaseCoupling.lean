import Foundations.FiniteAdelicCarrier.FourierCocycle
import Foundations.Substitutions.Dynamics.NativeWordRealization
import Foundations.Substitutions.Dynamics.IndexedReturnWords
import Foundations.Substitutions.Dynamics.NilpotentAlias

/-! A four-output comparison detects coupling between an original
relative phase and the chosen minus occurrence. All outputs are read in
the same grown frame, so changing the plus occurrence is allowed. -/

namespace Foundations.FiniteAdelicCarrier.Fourier

open PisotSpec PisotSpec.Subst Matrix

variable {n : ℕ}

private theorem phase_nonzero (κ : Fin n → ℝ) (a : Fin n → ℤ) :
    ex (pair κ a) ≠ 0 := by simp [ex]

/-- Undoing the plus recut expresses the emitted difference in its
common grown frame. This formula applies to arbitrary incoming signals. -/
noncomputable def emittedInGrownFrame (κ : Fin n → ℝ) (d : Fin n → ℤ)
    (u v : List (Fin n)) (C : Fin n → ℂ) : Fin n → ℂ :=
  C - ftr κ u + ex (pair κ d) • ftr κ v

theorem anchored_mixed_difference (κ : Fin n → ℝ) (d h : Fin n → ℤ)
    (u v u' v' : List (Fin n)) (C C' : Fin n → ℂ) :
    (emittedInGrownFrame κ (d + h) u' v' C' - emittedInGrownFrame κ d u' v' C) -
    (emittedInGrownFrame κ (d + h) u v C' - emittedInGrownFrame κ d u v C) =
      (ex (pair κ d) * (ex (pair κ h) - 1)) • (ftr κ v' - ftr κ v) := by
  funext a
  simp only [emittedInGrownFrame, pair_add, ex_add, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- The anchored readout is the actual pair of remaining words when
the two prefixes are cut. -/
theorem emittedInGrownFrame_actual (κ : Fin n → ℝ) (d : Fin n → ℤ)
    (u v x y : List (Fin n)) :
    emittedInGrownFrame κ d u v (translatedChainFourier κ d (u ++ x) (v ++ y)) =
      ex (pair κ (ab u)) • translatedChainFourier κ (d + ab v - ab u) x y := by
  have phase : ex (pair κ (ab u)) * ex (pair κ (d + ab v - ab u)) =
      ex (pair κ d) * ex (pair κ (ab v)) := by
    rw [← ex_add, ← ex_add, ← pair_add, ← pair_add]
    congr 2
    abel
  funext a
  simp only [emittedInGrownFrame, translatedChainFourier, ftr_append, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination phase * ftr κ y a

private theorem dot_self_positive (u : Fin n → ℤ) (nonzero : u ≠ 0) :
    0 < u ⬝ᵥ u := by
  have hex : ∃ i, u i ≠ 0 := by
    by_contra! all
    exact nonzero (funext all)
  obtain ⟨i, hi⟩ := hex
  unfold dotProduct
  exact Finset.sum_pos' (fun a _ => mul_self_nonneg (u a)) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- One integer functional can see both vectors. When they are
orthogonal, their sum supplies the functional. -/
private theorem separates_two_vectors (u v : Fin n → ℤ) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ z : Fin n → ℤ, z ⬝ᵥ u ≠ 0 ∧ z ⬝ᵥ v ≠ 0 := by
  by_cases cross : u ⬝ᵥ v = 0
  · have reversed : v ⬝ᵥ u = 0 := (dotProduct_comm _ _).trans cross
    refine ⟨u + v, ?_, ?_⟩
    · rw [add_dotProduct, reversed, add_zero]
      exact (dot_self_positive u hu).ne'
    · rw [add_dotProduct, cross, zero_add]
      exact (dot_self_positive v hv).ne'
  · exact ⟨u, (dot_self_positive u hu).ne', cross⟩

private theorem phase_distinct_from_one (t : ℝ) (nonzero : t ≠ 0) (small : |t| < 1) :
    ex t ≠ 1 := by
  intro equal
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp equal
  have ht : t = (m : ℝ) := by
    have cancel : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have ht' : (t : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      convert hm using 1
      ring
    have equal := mul_right_cancel₀ cancel ht'
    exact_mod_cast equal
  rw [ht, abs_lt] at small
  have bounds : (-1 : ℤ) < m ∧ m < 1 := by exact_mod_cast small
  have zero : m = 0 := by omega
  exact nonzero (by simp [ht, zero])

/-- A rational frequency of a common finite modulus detects two
specified nonzero original count vectors simultaneously. -/
theorem exists_finite_character_detects_two (u v : Fin n → ℤ) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ (z : Fin n → ℤ) (N : ℕ), 0 < N ∧
      let κ : Fin n → ℝ := fun a => (z a : ℝ) / N
      ex (pair κ u) ≠ 1 ∧ ex (pair κ v) ≠ 1 := by
  obtain ⟨z, zu, zv⟩ := separates_two_vectors u v hu hv
  let N : ℕ := (z ⬝ᵥ u).natAbs + (z ⬝ᵥ v).natAbs + 1
  have hp : 0 < N := by dsimp [N]; omega
  let κ : Fin n → ℝ := fun a => (z a : ℝ) / N
  have pair_eq (w : Fin n → ℤ) : pair κ w = ((z ⬝ᵥ w : ℤ) : ℝ) / N := by
    unfold pair dotProduct
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    simp only [κ]
    ring
  have detection (w : Fin n → ℤ) (hz : z ⬝ᵥ w ≠ 0) (bound : (z ⬝ᵥ w).natAbs < N) :
      ex (pair κ w) ≠ 1 := by
    rw [pair_eq]
    have hp' : 0 < (N : ℝ) := by exact_mod_cast hp
    apply phase_distinct_from_one _ (div_ne_zero (by exact_mod_cast hz) hp'.ne')
    rw [abs_div, abs_of_pos hp', div_lt_one hp']
    have boundInt : ((z ⬝ᵥ w).natAbs : ℤ) < (N : ℤ) := by exact_mod_cast bound
    rw [Int.natCast_natAbs] at boundInt
    exact_mod_cast boundInt
  exact ⟨z, N, hp, detection u zu (by dsimp [N]; omega), detection v zv (by dsimp [N]; omega)⟩

/-- The minus prefix difference need only have different count totals.
The endpoint boundary identity certifies a character where its edge
readout and the hidden phase are both nonzero. -/
theorem exists_detected_rectangle (d h : Fin n → ℤ)
    (u v u' v' : List (Fin n))
    (hidden : h ≠ 0) (cuts : ab v' ≠ ab v) :
    ∃ (z : Fin n → ℤ) (N : ℕ), 0 < N ∧
      let κ : Fin n → ℝ := fun a => (z a : ℝ) / N
      ∀ C C' : Fin n → ℂ,
        (emittedInGrownFrame κ (d + h) u' v' C' - emittedInGrownFrame κ d u' v' C) ≠
        (emittedInGrownFrame κ (d + h) u v C' - emittedInGrownFrame κ d u v C) := by
  obtain ⟨z, N, hp, hh, hv⟩ :=
    exists_finite_character_detects_two h (ab v' - ab v) hidden (sub_ne_zero.mpr cuts)
  let κ : Fin n → ℝ := fun a => (z a : ℝ) / N
  have wordSignal : ftr κ v' ≠ ftr κ v := by
    intro equal
    have samePhase : ex (pair κ (ab v')) = ex (pair κ (ab v)) := by
      have b := ftr_edge_boundary κ v'
      rw [equal, ftr_edge_boundary] at b
      linear_combination -b
    apply hv
    have eq : ab v' = (ab v' - ab v) + ab v := by abel
    rw [eq, pair_add, ex_add] at samePhase
    exact mul_right_cancel₀ (phase_nonzero κ (ab v)) (samePhase.trans (one_mul _).symm)
  refine ⟨z, N, hp, fun C C' => ?_⟩
  apply sub_ne_zero.mp
  rw [anchored_mixed_difference]
  exact smul_ne_zero (mul_ne_zero (phase_nonzero κ d) (sub_ne_zero.mpr hh))
    (sub_ne_zero.mpr wordSignal)

variable (σ : Subst n)

/-- Both candidate branches are from one native overlap. The emitted
suffixes are the actual words after taking that indexed branch. -/
theorem indexed_path_emitted_suffixes {β : ℝ} {ℓ : Fin n → ℝ}
    {o t : Overlap n} {W : List (Overlap n × (ℕ × ℕ))}
    (walk : σ.IndexedOverlapWalk β ℓ o W t) (κ : Fin n → ℝ) (d : Fin n → ℤ) :
    let u := σ.indexedPrefixWord true W
    let v := σ.indexedPrefixWord false W
    ∃ x y : List (Fin n),
      σ.iter W.length o.1 = u ++ x ∧ σ.iter W.length o.2.1 = v ++ y ∧
      emittedInGrownFrame κ d u v
          (translatedChainFourier κ d (σ.iter W.length o.1) (σ.iter W.length o.2.1)) =
        ex (pair κ (ab u)) • translatedChainFourier κ (d + ab v - ab u) x y := by
  obtain ⟨xs, hx⟩ := walk.iter_eq_indexedPrefixWord_append σ true
  obtain ⟨ys, hy⟩ := walk.iter_eq_indexedPrefixWord_append σ false
  dsimp only
  change σ.iter W.length o.1 = _ at hx
  change σ.iter W.length o.2.1 = _ at hy
  refine ⟨t.1 :: xs, t.2.1 :: ys, hx, hy, ?_⟩
  rw [hx, hy]
  exact emittedInGrownFrame_actual _ _ _ _ _ _

/-- A persistent count-phase fork at a finite trap yields an actual
four-output comparison after moving to a return class. The proof of
activation itself needs only the grown fork and the two return cuts. -/
theorem equal_depth_returns_detect_phase {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ)
    {o : Overlap n} {U V : List (Overlap n × (ℕ × ℕ))}
    (wu : σ.IndexedOverlapWalk β ℓ o U o) (wv : σ.IndexedOverlapWalk β ℓ o V o)
    (depth : U.length = V.length)
    (different : len ℓ (σ.indexedPrefixWord true U) ≠ len ℓ (σ.indexedPrefixWord true V))
    (d h : Fin n → ℤ) (hidden : h ≠ 0) :
    ∃ (z : Fin n → ℤ) (N : ℕ), 0 < N ∧
      let κ : Fin n → ℝ := fun a => (z a : ℝ) / N
      let C := translatedChainFourier κ d (σ.iter U.length o.1) (σ.iter U.length o.2.1)
      let C' := translatedChainFourier κ (d + h) (σ.iter U.length o.1) (σ.iter U.length o.2.1)
      let EU := fun d C => emittedInGrownFrame κ d
        (σ.indexedPrefixWord true U) (σ.indexedPrefixWord false U) C
      let EV := fun d C => emittedInGrownFrame κ d
        (σ.indexedPrefixWord true V) (σ.indexedPrefixWord false V) C
      EV (d + h) C' - EV d C ≠ EU (d + h) C' - EU d C := by
  have signed (W : List (Overlap n × (ℕ × ℕ))) (walk : σ.IndexedOverlapWalk β ℓ o W o) :
      o.2.2 = β ^ W.length * o.2.2 + len ℓ (σ.indexedPrefixWord false W) -
        len ℓ (σ.indexedPrefixWord true W) := by
    rw [len_indexedPrefixWord σ hℓ, len_indexedPrefixWord σ hℓ]
    exact walk.offset_eq_prefixTranslations σ
  have cut : ab (σ.indexedPrefixWord false V) ≠ ab (σ.indexedPrefixWord false U) := by
    intro equal
    have lengths : len ℓ (σ.indexedPrefixWord false V) =
        len ℓ (σ.indexedPrefixWord false U) := by
      unfold len
      rw [sum_map_eq_ab, sum_map_eq_ab, equal]
    have a := signed U wu
    have b := signed V wv
    rw [← depth, lengths] at b
    exact different (by linarith)
  obtain ⟨z, N, hp, test⟩ := exists_detected_rectangle d h
    (σ.indexedPrefixWord true U) (σ.indexedPrefixWord false U)
    (σ.indexedPrefixWord true V) (σ.indexedPrefixWord false V) hidden cut
  exact ⟨z, N, hp, test _ _⟩

/-- The exact integer origin of a relative phase from the four native
source marks. The two return marks retain their same-label requirement. -/
def SourcePhase {ℓ : Fin n → ℝ} (o : Overlap n) (D : Fin n → ℤ) : Prop :=
  ∃ (m : ℕ) (a : Fin n) (i j r s : ℕ),
    let w := σ.iter m a
    ∃ (hi : i < w.length) (hj : j < w.length) (hr : r < w.length) (hs : s < w.length),
      w[r] = w[s] ∧ o.1 = w[i] ∧ o.2.1 = w[j] ∧
      o.2.2 = pos ℓ w j - (pos ℓ w r - pos ℓ w s) - pos ℓ w i ∧
      IsOverlap ℓ o ∧
      D = ab (w.take j) - (ab (w.take r) - ab (w.take s)) - ab (w.take i)

theorem sourcePhase_has_length {ℓ : Fin n → ℝ}
    {o : Overlap n} {D : Fin n → ℤ} (proof : SourcePhase σ (ℓ := ℓ) o D) :
    ∑ a, ℓ a * (D a : ℝ) = o.2.2 := by
  obtain ⟨m, a, i, j, r, s, _, _, _, _, _, _, _, ho, _, lift⟩ := proof
  rw [lift, ho]
  simp only [Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib, pos_eq_ab]

/-- Complete legal continuations retain the original seed and its
actual four marks. The phase at the current vertex is computed by the
native incidence and literal accumulated prefixes. -/
def HistoryPhase {β : ℝ} {ℓ : Fin n → ℝ} (o : Overlap n) (D : Fin n → ℤ) : Prop :=
  ∃ (seed : Overlap n) (D₀ : Fin n → ℤ) (W : List (Overlap n × (ℕ × ℕ))),
    SourcePhase σ (ℓ := ℓ) seed D₀ ∧ σ.IndexedOverlapWalk β ℓ seed W o ∧
    D = (σ.mat ^ W.length) *ᵥ D₀ + ab (σ.indexedPrefixWord false W) -
      ab (σ.indexedPrefixWord true W)

theorem iterWord_counts (m : ℕ) (w : List (Fin n)) :
    ab (w.flatMap (σ.iter m)) = (σ.mat ^ m) *ᵥ ab w := by
  induction m with
  | zero =>
    simp [Subst.iter, one_mulVec]
  | succ m ih =>
    have flatten : w.flatMap (σ.iter (m + 1)) = (w.flatMap (σ.iter m)).flatMap σ.img := by
      rw [List.flatMap_assoc]
      rfl
    rw [flatten, ab_flatMap, ih, mulVec_mulVec, ← pow_succ']

theorem historyPhase_append {β : ℝ} {ℓ : Fin n → ℝ} {o t : Overlap n}
    {D : Fin n → ℤ} (past : HistoryPhase σ (β := β) (ℓ := ℓ) o D)
    {W : List (Overlap n × (ℕ × ℕ))} (walk : σ.IndexedOverlapWalk β ℓ o W t) :
    HistoryPhase σ (β := β) (ℓ := ℓ) t
      ((σ.mat ^ W.length) *ᵥ D + ab (σ.indexedPrefixWord false W) -
        ab (σ.indexedPrefixWord true W)) := by
  obtain ⟨seed, D₀, P, admissible, earlier, phase⟩ := past
  refine ⟨seed, D₀, P ++ W, admissible, earlier.append σ walk, ?_⟩
  rw [phase, List.length_append, Nat.add_comm P.length W.length, pow_add, ← mulVec_mulVec]
  simp only [indexedPrefixWord_append, ab_append', iterWord_counts, mulVec_add, mulVec_sub]
  abel

theorem historyPhase_child {β : ℝ} {ℓ : Fin n → ℝ} {o : Overlap n}
    {D : Fin n → ℤ} (past : HistoryPhase σ (β := β) (ℓ := ℓ) o D)
    (j k : ℕ) (hj : j < (σ.img o.1).length) (hk : k < (σ.img o.2.1).length)
    (legal : IsOverlap ℓ (σ.childAt β ℓ o j k)) :
    HistoryPhase σ (β := β) (ℓ := ℓ) (σ.childAt β ℓ o j k)
      (σ.mat *ᵥ D + σ.stepDefect o j k) := by
  have walk := IndexedOverlapWalk.cons hj hk legal (IndexedOverlapWalk.nil (σ := σ) _)
  have outcome := historyPhase_append σ past walk
  simp only [List.length_cons, List.length_nil, zero_add, pow_one, indexedPrefixWord,
    sheetPrefix, if_true, Bool.false_eq_true, if_false, List.append_nil] at outcome
  have singleton (w : List (Fin n)) : w.flatMap (σ.iter 0) = w := by
    simp [Subst.iter]
  simp only [singleton] at outcome
  unfold stepDefect
  convert outcome using 1
  abel

private theorem length_iterated_phase {β : ℝ} {ℓ : Fin n → ℝ}
    (hℓ : σ.LengthVec β ℓ) (m : ℕ) (D : Fin n → ℤ) :
    (∑ a, ℓ a * (((σ.mat ^ m) *ᵥ D) a : ℝ)) =
      β ^ m * ∑ a, ℓ a * (D a : ℝ) := by
  induction m with
  | zero => simp [one_mulVec]
  | succ m ih =>
    rw [pow_succ' σ.mat, ← mulVec_mulVec, length_mulVec hℓ, ih, pow_succ' β, mul_assoc]

/-- All actual count histories recover the stored physical displacement. -/
theorem historyPhase_has_length {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ)
    {o : Overlap n} {D : Fin n → ℤ} (past : HistoryPhase σ (β := β) (ℓ := ℓ) o D) :
    (∑ a, ℓ a * (D a : ℝ)) = o.2.2 := by
  obtain ⟨seed, original, W, mark, walk, phase⟩ := past
  rw [phase]
  simp only [Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add, mul_sub, mul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [length_iterated_phase σ hℓ, sourcePhase_has_length σ mark, ← sum_map_eq_ab, ← sum_map_eq_ab]
  have h := walk.offset_eq_prefixTranslations σ
  rw [show ((σ.indexedPrefixWord false W).map ℓ).sum =
      prefixTranslation β (fun e => pos ℓ (σ.img e.1.2.1) e.2.2) W from
        len_indexedPrefixWord σ hℓ false W,
      show ((σ.indexedPrefixWord true W).map ℓ).sum =
      prefixTranslation β (fun e => pos ℓ (σ.img e.1.1) e.2.1) W from
        len_indexedPrefixWord σ hℓ true W]
  exact h.symm

theorem indexed_of_reachable {β : ℝ} {ℓ : Fin n → ℝ} {s t : Overlap n}
    (reach : Relation.ReflTransGen (σ.IsChild β ℓ) s t) :
    ∃ W, σ.IndexedOverlapWalk β ℓ s W t := by
  induction reach with
  | refl => exact ⟨[], .nil s⟩
  | @tail parent childVertex earlier step ih =>
    obtain ⟨W, walk⟩ := ih
    obtain ⟨j,k,hj,hk,rfl,hov⟩ := step
    have child : IsOverlap ℓ (σ.childAt β ℓ parent j k) := by
      simpa [childAt, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hk] using hov
    have one := IndexedOverlapWalk.cons hj hk child (IndexedOverlapWalk.nil (σ := σ) _)
    refine ⟨W ++ [(parent, j, k)], walk.append σ (ys := [(parent, j, k)]) ?_⟩
    simpa [childAt, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hk] using one

/-- Read the actual emitted words after the indexed route in the original
grown frame. The initials keep the full original integer phase. -/
noncomputable def returnResponse {o : Overlap n} (κ : Fin n → ℝ)
    (W : List (Overlap n × (ℕ × ℕ))) (D : Fin n → ℤ) : Fin n → ℂ :=
  let d := (σ.mat ^ W.length) *ᵥ D
  emittedInGrownFrame κ d (σ.indexedPrefixWord true W) (σ.indexedPrefixWord false W)
    (translatedChainFourier κ d (σ.iter W.length o.1) (σ.iter W.length o.2.1))

/-- The two current tiles already read an exact difference in the
relative count phase. This reading precedes any further inflation. -/
theorem current_tiles_detect_exact_phase {o : Overlap n} {D E : Fin n → ℤ} (ne : D ≠ E) :
    ∃ (z : Fin n → ℤ) (N : ℕ), 0 < N ∧
      let κ : Fin n → ℝ := fun a => (z a : ℝ) / N
      translatedChainFourier κ D [o.1] [o.2.1] ≠
        translatedChainFourier κ E [o.1] [o.2.1] := by
  have delta : E - D ≠ 0 := sub_ne_zero.mpr ne.symm
  obtain ⟨z, N, hp, detected, _⟩ :=
    exists_finite_character_detects_two (E - D) (E - D) delta delta
  let κ : Fin n → ℝ := fun a => (z a : ℝ) / N
  have distinctPhase : ex (pair κ D) ≠ ex (pair κ E) := by
    intro equal
    have shift : E = (E - D) + D := by abel
    rw [shift, pair_add, ex_add] at equal
    exact detected (mul_right_cancel₀ (phase_nonzero κ D) (equal.symm.trans (one_mul _).symm))
  refine ⟨z, N, hp, fun same => distinctPhase ?_⟩
  have component := congrFun same o.2.1
  simp only [translatedChainFourier, ftr_single, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_eq_same, mul_one] at component
  linear_combination -component

/-- For a Pisot characteristic polynomial (including a power of
the zero root), the persistent test necessarily kills every native
same-overlap difference. The current-tile readout above can still
test the full difference before it is killed. -/
theorem pisot_history_phases_killed_at_dimension {β : ℝ} {ℓ : Fin n → ℝ}
    (pisot : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ)
    {o : Overlap n} {D E : Fin n → ℤ}
    (source : HistoryPhase σ (β := β) (ℓ := ℓ) o D)
    (target : HistoryPhase σ (β := β) (ℓ := ℓ) o E) :
    (σ.mat ^ n) *ᵥ (E - D) = 0 := by
  let cast := Int.castRingHom ℚ
  let delta : Fin n → ℚ := fun a => cast ((E - D) a)
  have equal : Lam ℓ delta = 0 := by
    unfold Lam
    simp only [delta, cast, Int.coe_castRingHom, Pi.sub_apply]
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [historyPhase_has_length σ hℓ source, historyPhase_has_length σ hℓ target, sub_self]
  have dead := lam_zero_imp_nilpotent σ.mat pisot ℓ hℓ.1 hℓ.2 delta equal
  funext a
  have entry : cast (((σ.mat ^ n) *ᵥ (E - D)) a) =
      (((σ.mat.map cast) ^ n) *ᵥ delta) a := by
    rw [← Matrix.map_pow]
    exact cast.map_mulVec (σ.mat ^ n) (E - D) a
  rw [dead] at entry
  change (((σ.mat ^ n) *ᵥ (E - D)) a : ℚ) = 0 at entry
  change ((σ.mat ^ n) *ᵥ (E - D)) a = 0
  exact_mod_cast entry

/-- A disagreement between an actual indexed child and a recorded
history at its target acts on the current tile readout even if a
subsequent power of the incidence erases the disagreement. -/
theorem edge_mismatch_detects_current_phase {β : ℝ} {ℓ : Fin n → ℝ} {o : Overlap n}
    {D E : Fin n → ℤ} (source : HistoryPhase σ (β := β) (ℓ := ℓ) o D)
    (j k : ℕ) (hj : j < (σ.img o.1).length) (hk : k < (σ.img o.2.1).length)
    (legal : IsOverlap ℓ (σ.childAt β ℓ o j k))
    (target : HistoryPhase σ (β := β) (ℓ := ℓ) (σ.childAt β ℓ o j k) E)
    (mismatch : σ.mat *ᵥ D + σ.stepDefect o j k ≠ E) :
    let c := σ.childAt β ℓ o j k
    let fresh := σ.mat *ᵥ D + σ.stepDefect o j k
    HistoryPhase σ (β := β) (ℓ := ℓ) c fresh ∧ HistoryPhase σ (β := β) (ℓ := ℓ) c E ∧
    ∃ (z : Fin n → ℤ) (N : ℕ), 0 < N ∧
      let κ : Fin n → ℝ := fun a => (z a : ℝ) / N
      translatedChainFourier κ fresh [c.1] [c.2.1] ≠
        translatedChainFourier κ E [c.1] [c.2.1] := by
  exact ⟨historyPhase_child σ source j k hj hk legal, target, current_tiles_detect_exact_phase mismatch⟩

/-- Two equal-depth indexed returns from one actual input phase act
differently at the emitted tiles exactly when their relative prefix
counts differ. The common grown input cancels before the readout. -/
theorem equal_depth_return_prefix_fork {β : ℝ} {ℓ : Fin n → ℝ} {o : Overlap n}
    {D : Fin n → ℤ} (past : HistoryPhase σ (β := β) (ℓ := ℓ) o D)
    {U V : List (Overlap n × (ℕ × ℕ))}
    (u : σ.IndexedOverlapWalk β ℓ o U o) (v : σ.IndexedOverlapWalk β ℓ o V o)
    (depth : U.length = V.length)
    (different : ab (σ.indexedPrefixWord false U) - ab (σ.indexedPrefixWord true U) ≠
      ab (σ.indexedPrefixWord false V) - ab (σ.indexedPrefixWord true V)) :
    let result (W : List (Overlap n × (ℕ × ℕ))) :=
      (σ.mat ^ W.length) *ᵥ D + ab (σ.indexedPrefixWord false W) -
        ab (σ.indexedPrefixWord true W)
    HistoryPhase σ (β := β) (ℓ := ℓ) o (result U) ∧
    HistoryPhase σ (β := β) (ℓ := ℓ) o (result V) ∧
    ∃ (z : Fin n → ℤ) (N : ℕ), 0 < N ∧
      let κ : Fin n → ℝ := fun a => (z a : ℝ) / N
      translatedChainFourier κ (result U) [o.1] [o.2.1] ≠
        translatedChainFourier κ (result V) [o.1] [o.2.1] := by
  refine ⟨historyPhase_append σ past u, historyPhase_append σ past v,
    current_tiles_detect_exact_phase ?_⟩
  intro equal
  dsimp only at equal
  rw [← depth, add_sub_assoc, add_sub_assoc] at equal
  exact different (add_left_cancel equal)

/-- Relative integer phase after an indexed word of occurrences. -/
def indexedPhaseOutcome (W : List (Overlap n × (ℕ × ℕ))) (D : Fin n → ℤ) :
    Fin n → ℤ :=
  (σ.mat ^ W.length) *ᵥ D + ab (σ.indexedPrefixWord false W) -
    ab (σ.indexedPrefixWord true W)

theorem indexedPhaseOutcome_append (U V : List (Overlap n × (ℕ × ℕ))) (D : Fin n → ℤ) :
    indexedPhaseOutcome σ (U ++ V) D =
      indexedPhaseOutcome σ V (indexedPhaseOutcome σ U D) := by
  unfold indexedPhaseOutcome
  rw [List.length_append, Nat.add_comm U.length V.length, pow_add, ← mulVec_mulVec]
  simp only [indexedPrefixWord_append, ab_append', iterWord_counts, mulVec_add, mulVec_sub]
  abel

theorem indexedPhaseOutcome_iterate_sub (W : List (Overlap n × (ℕ × ℕ)))
    (r : ℕ) (D E : Fin n → ℤ) :
    (indexedPhaseOutcome σ W)^[r] E - (indexedPhaseOutcome σ W)^[r] D =
      (σ.mat ^ (r * W.length)) *ᵥ (E - D) := by
  induction r generalizing D E with
  | zero => simp [one_mulVec]
  | succ r ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, Nat.succ_mul, pow_add,
      ← mulVec_mulVec]
    congr 1
    unfold indexedPhaseOutcome
    rw [mulVec_sub]
    abel

theorem return_phase_iterate_realized {β : ℝ} {ℓ : Fin n → ℝ}
    {o : Overlap n} {D : Fin n → ℤ} (past : HistoryPhase σ (β := β) (ℓ := ℓ) o D)
    {U : List (Overlap n × (ℕ × ℕ))} (walk : σ.IndexedOverlapWalk β ℓ o U o) (r : ℕ) :
    HistoryPhase σ (β := β) (ℓ := ℓ) o ((indexedPhaseOutcome σ U)^[r] D) := by
  induction r with
  | zero => exact past
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact historyPhase_append σ ih walk

theorem positive_return_resets_phases {β : ℝ} {ℓ : Fin n → ℝ}
    (pisot : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ) {o : Overlap n}
    {D E : Fin n → ℤ} (pastD : HistoryPhase σ (β := β) (ℓ := ℓ) o D)
    (pastE : HistoryPhase σ (β := β) (ℓ := ℓ) o E)
    (U : List (Overlap n × (ℕ × ℕ))) (positive : 0 < U.length) :
    (indexedPhaseOutcome σ U)^[n] E = (indexedPhaseOutcome σ U)^[n] D := by
  have dims : n ≤ n * U.length := by
    simpa using Nat.mul_le_mul_left n (show 1 ≤ U.length by omega)
  apply sub_eq_zero.mp
  rw [indexedPhaseOutcome_iterate_sub,
    show n * U.length = (n * U.length - n) + n by omega, pow_add, ← mulVec_mulVec,
    pisot_history_phases_killed_at_dimension σ pisot hℓ pastD pastE, mulVec_zero]

private theorem iterate_fixes {X : Type*} {f : X → X} {x : X} (fixed : f x = x) (r : ℕ) :
    f^[r] x = x := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply, fixed, ih]

theorem fixed_return_phase_unique {β : ℝ} {ℓ : Fin n → ℝ}
    (pisot : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ) {o : Overlap n}
    {D E : Fin n → ℤ} (pastD : HistoryPhase σ (β := β) (ℓ := ℓ) o D)
    (pastE : HistoryPhase σ (β := β) (ℓ := ℓ) o E)
    (U : List (Overlap n × (ℕ × ℕ))) (positive : 0 < U.length)
    (fD : indexedPhaseOutcome σ U D = D) (fE : indexedPhaseOutcome σ U E = E) :
    D = E := by
  have equal := positive_return_resets_phases σ pisot hℓ pastD pastE U positive
  rw [iterate_fixes fE n, iterate_fixes fD n] at equal
  exact equal.symm

theorem reset_is_fixed_return_phase {β : ℝ} {ℓ : Fin n → ℝ}
    (pisot : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ) {o : Overlap n}
    {D : Fin n → ℤ} (past : HistoryPhase σ (β := β) (ℓ := ℓ) o D)
    {U : List (Overlap n × (ℕ × ℕ))} (walk : σ.IndexedOverlapWalk β ℓ o U o)
    (positive : 0 < U.length) :
    let f := indexedPhaseOutcome σ U
    f (f^[n] D) = f^[n] D := by
  let f := indexedPhaseOutcome σ U
  change f (f^[n] D) = f^[n] D
  calc
    _ = f^[n + 1] D := (Function.iterate_succ_apply' f n D).symm
    _ = f^[n] (f D) := Function.iterate_succ_apply f n D
    _ = _ := positive_return_resets_phases σ pisot hℓ past
      (historyPhase_append σ past walk) U positive

/-- For a Pisot characteristic polynomial, a positive closed return
can reset to an actual integer phase fixed by that return. If every
pair of equal-depth closed returns has equal relative prefix counts,
the same phase is fixed by all closed returns at that vertex. -/
theorem actual_common_fixed_return_phase {β : ℝ} {ℓ : Fin n → ℝ}
    (pisot : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ) {o : Overlap n}
    {D : Fin n → ℤ} (past : HistoryPhase σ (β := β) (ℓ := ℓ) o D)
    {U : List (Overlap n × (ℕ × ℕ))} (walk : σ.IndexedOverlapWalk β ℓ o U o)
    (positive : 0 < U.length)
    (coherent : ∀ (V W : List (Overlap n × (ℕ × ℕ))),
      σ.IndexedOverlapWalk β ℓ o V o → σ.IndexedOverlapWalk β ℓ o W o →
      V.length = W.length →
      ab (σ.indexedPrefixWord false V) - ab (σ.indexedPrefixWord true V) =
      ab (σ.indexedPrefixWord false W) - ab (σ.indexedPrefixWord true W)) :
    ∃ E, HistoryPhase σ (β := β) (ℓ := ℓ) o E ∧
      ∀ W, σ.IndexedOverlapWalk β ℓ o W o → indexedPhaseOutcome σ W E = E := by
  let f := indexedPhaseOutcome σ U
  let E := f^[n] D
  have actual := return_phase_iterate_realized σ past walk n
  have fixed : f E = E := reset_is_fixed_return_phase σ pisot hℓ past walk positive
  refine ⟨E, actual, fun W wW => ?_⟩
  let g := indexedPhaseOutcome σ W
  have commonGrowth : (U ++ W).length = (W ++ U).length := by simp [Nat.add_comm]
  have orders := coherent (U ++ W) (W ++ U) (walk.append σ wW) (wW.append σ walk) commonGrowth
  have exchange : g (f E) = f (g E) := by
    change indexedPhaseOutcome σ W (indexedPhaseOutcome σ U E) =
      indexedPhaseOutcome σ U (indexedPhaseOutcome σ W E)
    rw [← indexedPhaseOutcome_append, ← indexedPhaseOutcome_append]
    unfold indexedPhaseOutcome
    rw [commonGrowth, add_sub_assoc, add_sub_assoc, orders]
  have fixedOther : f (g E) = g E := by simpa only [fixed] using exchange.symm
  have legalOther : HistoryPhase σ (β := β) (ℓ := ℓ) o (g E) :=
    historyPhase_append σ actual wW
  exact fixed_return_phase_unique σ pisot hℓ legalOther actual U positive fixedOther fixed

/-- If all the original indexed edge equations hold for the chosen
phase at each vertex, every legal path from that seed has exactly the
assigned endpoint phase. This keeps freshly injected coordinates. -/
theorem all_indexed_paths_follow_phase_assignment {β : ℝ} {ℓ : Fin n → ℝ}
    {T : Finset (Overlap n)} (trap : σ.IsTrapSet β ℓ T)
    (assign : Overlap n → Fin n → ℤ)
    (check : ∀ o ∈ T, ∀ j k : ℕ,
      j < (σ.img o.1).length → k < (σ.img o.2.1).length →
      IsOverlap ℓ (σ.childAt β ℓ o j k) →
      assign (σ.childAt β ℓ o j k) = σ.mat *ᵥ assign o + σ.stepDefect o j k)
    {s t : Overlap n} {W : List (Overlap n × (ℕ × ℕ))}
    (walk : σ.IndexedOverlapWalk β ℓ s W t) (source : s ∈ T) :
    assign t = (σ.mat ^ W.length) *ᵥ assign s + ab (σ.indexedPrefixWord false W) -
      ab (σ.indexedPrefixWord true W) := by
  induction walk with
  | nil => simp [one_mulVec, indexedPrefixWord]
  | @cons o dest j k rest hj hk legal walk ih =>
    have next := trap.closed o source _ (σ.isChild_childAt β ℓ o j k hj hk legal)
    rw [ih next, check o source j k hj hk legal]
    simp only [List.length_cons, pow_succ, indexedPrefixWord, sheetPrefix,
      Bool.false_eq_true, if_false, if_true, ab_append', iterWord_counts]
    unfold stepDefect
    simp only [← mulVec_mulVec, mulVec_add, mulVec_sub]
    abel

/-- A single power of the original incidence, at the alphabet dimension,
detects whether an integer phase difference can ever be erased. -/
theorem phase_persistent_iff (k : Fin n → ℤ) :
    (∀ r : ℕ, (σ.mat ^ r) *ᵥ k ≠ 0) ↔ (σ.mat ^ n) *ᵥ k ≠ 0 := by
  refine ⟨fun h => h n, fun detects r erased => detects ?_⟩
  let cast := Int.castRingHom ℚ
  let f := Matrix.toLin' (σ.mat.map cast)
  let x : Fin n → ℚ := fun a => cast (k a)
  have power (m : ℕ) : (f ^ m) x = fun a => cast (((σ.mat ^ m) *ᵥ k) a) := by
    rw [show f ^ m = Matrix.toLin' ((σ.mat.map cast) ^ m) from
      (Matrix.toLin'_pow _ _).symm, ← Matrix.map_pow]
    funext a
    exact (cast.map_mulVec (σ.mat ^ m) k a).symm
  have inKer : x ∈ LinearMap.ker (f ^ r) := by
    rw [LinearMap.mem_ker, power, erased]
    funext a
    exact cast.map_zero
  have stable := Module.End.ker_pow_le_ker_pow_finrank f r inKer
  have hdim : Module.finrank ℚ (Fin n → ℚ) = n := by simp
  rw [hdim, LinearMap.mem_ker, power] at stable
  funext a
  have coordinate := congrFun stable a
  change (((σ.mat ^ n) *ᵥ k) a : ℚ) = 0 at coordinate
  change ((σ.mat ^ n) *ᵥ k) a = 0
  exact_mod_cast coordinate

/-- Once one actual history has been recorded per physical vertex,
a failed edge check gives a second history at the target and certifies
that their phase difference survives every original incidence power. -/
theorem edge_mismatch_certifies_phase_fork {β : ℝ} {ℓ : Fin n → ℝ} {o : Overlap n}
    {D E : Fin n → ℤ} (source : HistoryPhase σ (β := β) (ℓ := ℓ) o D)
    (j k : ℕ) (hj : j < (σ.img o.1).length) (hk : k < (σ.img o.2.1).length)
    (legal : IsOverlap ℓ (σ.childAt β ℓ o j k))
    (target : HistoryPhase σ (β := β) (ℓ := ℓ) (σ.childAt β ℓ o j k) E)
    (mismatch : (σ.mat ^ n) *ᵥ (σ.mat *ᵥ D + σ.stepDefect o j k) ≠ (σ.mat ^ n) *ᵥ E) :
    ∃ E', HistoryPhase σ (β := β) (ℓ := ℓ) (σ.childAt β ℓ o j k) E' ∧
      HistoryPhase σ (β := β) (ℓ := ℓ) (σ.childAt β ℓ o j k) E ∧
      ∀ r : ℕ, (σ.mat ^ r) *ᵥ (E' - E) ≠ 0 := by
  refine ⟨_, historyPhase_child σ source j k hj hk legal, target, (phase_persistent_iff σ _).mpr ?_⟩
  rwa [mulVec_sub, sub_ne_zero]

/-- Every actual same-overlap fork that survives all original incidence
powers can be activated in the complete trap. The four combinations
use only the same two genuine indexed returns and the two supplied
histories. No agreement of incoming ordered chains is required. -/
theorem persistent_history_fork_detected {β : ℝ} (hβ : 1 < β)
    {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) {T : Finset (Overlap n)}
    (trap : σ.IsTrapSet β ℓ T) {s : Overlap n} (hs : s ∈ T)
    {D E : Fin n → ℤ} (pastD : HistoryPhase σ (β := β) (ℓ := ℓ) s D)
    (pastE : HistoryPhase σ (β := β) (ℓ := ℓ) s E)
    (persistent : ∀ r : ℕ, (σ.mat ^ r) *ᵥ (E - D) ≠ 0) :
    ∃ o ∈ T, ∃ (D' E' : Fin n → ℤ) (U V : List (Overlap n × (ℕ × ℕ))),
      HistoryPhase σ (β := β) (ℓ := ℓ) o D' ∧ HistoryPhase σ (β := β) (ℓ := ℓ) o E' ∧
      σ.IndexedOverlapWalk β ℓ o U o ∧ σ.IndexedOverlapWalk β ℓ o V o ∧
      U.length = V.length ∧
      ∃ (z : Fin n → ℤ) (N : ℕ), 0 < N ∧
        let κ : Fin n → ℝ := fun a => (z a : ℝ) / N
        returnResponse σ (o := o) κ V E' - returnResponse σ (o := o) κ V D' ≠
          returnResponse σ (o := o) κ U E' - returnResponse σ (o := o) κ U D' := by
  obtain ⟨o, ho, reach, _, U, V, wu, wv, _, length, different, _, _⟩ :=
    σ.exists_trap_returnPrefixComparison hβ hℓ trap hs
  obtain ⟨P, path⟩ := indexed_of_reachable σ reach
  let D' := (σ.mat ^ P.length) *ᵥ D + ab (σ.indexedPrefixWord false P) -
    ab (σ.indexedPrefixWord true P)
  let E' := (σ.mat ^ P.length) *ᵥ E + ab (σ.indexedPrefixWord false P) -
    ab (σ.indexedPrefixWord true P)
  have fold : E' - D' = (σ.mat ^ P.length) *ᵥ (E - D) := by
    dsimp [D', E']
    rw [mulVec_sub]
    abel
  have grown : (σ.mat ^ U.length) *ᵥ (E' - D') ≠ 0 := by
    rw [fold, mulVec_mulVec, ← pow_add]
    exact persistent _
  have cut : len ℓ (σ.indexedPrefixWord true U) ≠ len ℓ (σ.indexedPrefixWord true V) := by
    rw [len_indexedPrefixWord σ hℓ, len_indexedPrefixWord σ hℓ]
    exact different
  obtain ⟨z, N, hp, response⟩ :=
    equal_depth_returns_detect_phase σ hℓ wu wv length cut
      ((σ.mat ^ U.length) *ᵥ D') ((σ.mat ^ U.length) *ᵥ (E' - D')) grown
  refine ⟨o, ho, D', E', U, V, historyPhase_append σ pastD path,
    historyPhase_append σ pastE path, wu, wv, length, z, N, hp, ?_⟩
  have reemitted : (σ.mat ^ U.length) *ᵥ D' + (σ.mat ^ U.length) *ᵥ (E' - D') =
      (σ.mat ^ U.length) *ᵥ E' := by
    have linearity := mulVec_sub (σ.mat ^ U.length) E' D'
    calc
      _ = (σ.mat ^ U.length) *ᵥ D' +
          ((σ.mat ^ U.length) *ᵥ E' - (σ.mat ^ U.length) *ᵥ D') :=
        congrArg ((σ.mat ^ U.length) *ᵥ D' + ·) linearity
      _ = _ := by abel
  rw [reemitted] at response
  simpa only [returnResponse, ← length] using response

/-- Absence of the four-output response at every actual return
comparison forces uniqueness of the native phase up to differences
killed at the alphabet dimension by the original incidence. -/
theorem no_mixed_response_forces_eventual_phase_equality {β : ℝ} (hβ : 1 < β)
    {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) {T : Finset (Overlap n)}
    (trap : σ.IsTrapSet β ℓ T)
    (silent : ∀ (o : Overlap n), o ∈ T → ∀ (D E : Fin n → ℤ),
      HistoryPhase σ (β := β) (ℓ := ℓ) o D → HistoryPhase σ (β := β) (ℓ := ℓ) o E →
      ∀ (U V : List (Overlap n × (ℕ × ℕ))),
      σ.IndexedOverlapWalk β ℓ o U o → σ.IndexedOverlapWalk β ℓ o V o →
      U.length = V.length → ∀ (z : Fin n → ℤ) (N : ℕ), 0 < N →
      let κ : Fin n → ℝ := fun a => (z a : ℝ) / N
      returnResponse σ (o := o) κ V E - returnResponse σ (o := o) κ V D =
        returnResponse σ (o := o) κ U E - returnResponse σ (o := o) κ U D)
    {s : Overlap n} (hs : s ∈ T) {D E : Fin n → ℤ}
    (pastD : HistoryPhase σ (β := β) (ℓ := ℓ) s D)
    (pastE : HistoryPhase σ (β := β) (ℓ := ℓ) s E) :
    (σ.mat ^ n) *ᵥ (E - D) = 0 := by
  by_contra detects
  have persists := (phase_persistent_iff σ (E - D)).mpr detects
  obtain ⟨o, ho, D', E', U, V, earlier, later, wu, wv, depth, z, N, hp, detected⟩ :=
    persistent_history_fork_detected σ hβ hℓ trap hs pastD pastE persists
  exact detected (silent o ho D' E' earlier later U V wu wv depth z N hp)

end Foundations.FiniteAdelicCarrier.Fourier
