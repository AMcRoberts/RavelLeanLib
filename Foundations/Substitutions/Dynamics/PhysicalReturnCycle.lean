import Foundations.Substitutions.Dynamics.IndexedReturnWords
import Mathlib.Topology.Instances.AddCircle.Defs
import Foundations.Substitutions.Dynamics.NativeWordRealization
import Foundations.Substitutions.Dynamics.TrapSegmentBalance

/-! Exact period comparison using only physical lengths and literal labels. -/

namespace PisotSpec.Subst

variable {n : ℕ} (σ : Subst n)

noncomputable def physicalCycleSupport (p : ℝ) (ℓ : Fin n → ℝ)
    (start : ℝ) (w : List (Fin n)) : Finset (AddCircle p × Fin n) := by
  classical
  exact Finset.univ.image fun i : Fin w.length =>
    (((start + pos ℓ w i : ℝ) : AddCircle p), w[i])

theorem position_in_period {ℓ : Fin n → ℝ} (positive : ∀ a, 0 < ℓ a)
    {p : ℝ} {w : List (Fin n)} (period : len ℓ w = p) (i : Fin w.length) :
    pos ℓ w i ∈ Set.Ico 0 p := by
  refine ⟨pos_nonneg ℓ positive w i, ?_⟩
  rw [← period, ← pos_length]
  exact pos_strictMono ℓ positive w i.isLt le_rfl

private theorem cycle_match_later_start {p d : ℝ} (hp : 0 < p) (hd : 0 ≤ d)
    (hsmall : d < p) {ℓ : Fin n → ℝ} (positive : ∀ a, 0 < ℓ a)
    {x y : List (Fin n)} (hx : len ℓ x = p) (hy : len ℓ y = p)
    (same : physicalCycleSupport p ℓ 0 x = physicalCycleSupport p ℓ d y) :
    ∃ (i : Fin x.length) (j : Fin y.length), x[i] = y[j] ∧ pos ℓ x i = d + pos ℓ y j := by
  classical
  have hyne : y ≠ [] := by
    intro hnil
    subst y
    simp [len] at hy
    linarith
  let j : Fin y.length := ⟨0, List.length_pos_iff_ne_nil.mpr hyne⟩
  have hdj : d + pos ℓ y j = d := by simp [j, pos_zero]
  have hm : ((d : AddCircle p), y[j]) ∈ physicalCycleSupport p ℓ d y := by
    unfold physicalCycleSupport
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by rw [hdj]⟩
  rw [← same, physicalCycleSupport] at hm
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
  have hi' : (pos ℓ x i : AddCircle p) = d := by simpa using congrArg Prod.fst hi
  let _ : Fact (0 < p) := ⟨hp⟩
  have hiwin : pos ℓ x i ∈ Set.Ico (0 : ℝ) (0 + p) := by
    simpa using position_in_period positive hx i
  have hdwin : d ∈ Set.Ico (0 : ℝ) (0 + p) := by simpa using And.intro hd hsmall
  exact ⟨i, j, congrArg Prod.snd hi,
    ((AddCircle.coe_eq_coe_iff_of_mem_Ico hiwin hdwin).mp hi').trans hdj.symm⟩

/-- Equality of labelled positions modulo one common physical period
forces a literal coincidence in the two original strips, provided the
strips start within one period of each other. -/
theorem physical_cycle_match {p d : ℝ} (hp : 0 < p) (hd : -p < d ∧ d < p)
    {ℓ : Fin n → ℝ} (positive : ∀ a, 0 < ℓ a)
    {x y : List (Fin n)} (hx : len ℓ x = p) (hy : len ℓ y = p)
    (same : physicalCycleSupport p ℓ 0 x = physicalCycleSupport p ℓ d y) :
    ∃ (i : Fin x.length) (j : Fin y.length), x[i] = y[j] ∧ pos ℓ x i = d + pos ℓ y j := by
  classical
  by_cases hn : 0 ≤ d
  · exact cycle_match_later_start hp hn hd.2 positive hx hy same
  · have shift (w : List (Fin n)) (s : ℝ) :
        (physicalCycleSupport p ℓ s w).image
          (fun z => (z.1 + ((-d : ℝ) : AddCircle p), z.2)) =
          physicalCycleSupport p ℓ (s - d) w := by
      unfold physicalCycleSupport
      rw [Finset.image_image]
      congr 1
      funext i
      apply Prod.ext
      · simp only [Function.comp_apply]
        rw [← AddCircle.coe_add]
        congr 1
        ring
      · rfl
    have rev := congrArg (fun (S : Finset (AddCircle p × Fin n)) =>
      S.image (fun z => (z.1 + ((-d : ℝ) : AddCircle p), z.2))) same.symm
    rw [shift, shift, sub_self, zero_sub] at rev
    obtain ⟨j, i, ha, hpos⟩ :=
      cycle_match_later_start hp (by linarith) (by linarith [hd.1]) positive hy hx rev
    exact ⟨i, j, ha.symm, by linarith⟩

private theorem strip_occurrence {ℓ : Fin n → ℝ} {w u x tail : List (Fin n)}
    (hw : w = u ++ x ++ tail) (i : Fin x.length) :
    ∃ j : Fin w.length, w[j] = x[i] ∧ pos ℓ w j = len ℓ u + pos ℓ x i := by
  subst w
  let j : Fin (u ++ x ++ tail).length :=
    ⟨u.length + i, by simp only [List.length_append]; omega⟩
  refine ⟨j, ?_, ?_⟩
  · change (u ++ x ++ tail)[u.length + (i : ℕ)]'j.isLt = x[i]
    rw [List.getElem_append_left (by simp only [List.length_append]; omega)]
    rw [List.getElem_append_right (by omega)]
    simp
  · change pos ℓ (u ++ x ++ tail) (u.length + (i : ℕ)) = _
    rw [pos_append_le ℓ (u ++ x) tail _ (by simp only [List.length_append]; omega),
      pos_append_ge ℓ u x _ (by omega)]
    simp

/-- Every literal edge in both strips is tested by full descendant closure. -/
theorem trap_strips_no_literal_match {β : ℝ} {ℓ : Fin n → ℝ}
    (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β) {T : Finset (Overlap n)}
    (trap : σ.IsTrapSet β ℓ T) {o : Overlap n} (ho : o ∈ T) (m : ℕ)
    {u v x y xu yv : List (Fin n)} {d : ℝ}
    (plus : σ.iter m o.1 = u ++ x ++ xu)
    (minus : σ.iter m o.2.1 = v ++ y ++ yv)
    (hd : d = β ^ m * o.2.2 + len ℓ v - len ℓ u)
    (i : Fin x.length) (j : Fin y.length) :
    x[i] = y[j] → pos ℓ x i ≠ d + pos ℓ y j := by
  intro labels starts
  obtain ⟨I, hlI, hpI⟩ := strip_occurrence (ℓ := ℓ) plus i
  obtain ⟨J, hlJ, hpJ⟩ := strip_occurrence (ℓ := ℓ) minus j
  have hl : (σ.iter m o.1)[I] = (σ.iter m o.2.1)[J] :=
    hlI.trans (labels.trans hlJ.symm)
  have ht : β ^ m * o.2.2 + pos ℓ (σ.iter m o.2.1) J - pos ℓ (σ.iter m o.1) I = 0 := by
    rw [hpI, hpJ]
    linarith
  let c : Overlap n := ((σ.iter m o.1)[I], (σ.iter m o.2.1)[J],
    β ^ m * o.2.2 + pos ℓ (σ.iter m o.2.1) J - pos ℓ (σ.iter m o.1) I)
  have hov : IsOverlap ℓ c := by
    change _ < _ ∧ _ < _
    simp only [c, ht]
    exact ⟨hℓ.1 _, neg_neg_of_pos (hℓ.1 _)⟩
  have hc : c ∈ T :=
    (σ.descendant hℓ hβ (↑T : Set (Overlap n)) trap.closed (fun _ => 0) 0
      (by simp) o ho m I J I.isLt J.isLt hov).1
  exact trap.noncoin c hc ⟨hl, ht⟩

/-- A descendant-closed coincidence-free set forces physical period
separation on its literal return strips. The witness uses positions
modulo their common width and the original tile labels. -/
theorem trap_strips_separate {β : ℝ} {ℓ : Fin n → ℝ}
    (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β) {T : Finset (Overlap n)}
    (trap : σ.IsTrapSet β ℓ T) {o : Overlap n} (ho : o ∈ T) (m : ℕ)
    {u v x y xu yv : List (Fin n)} {p d : ℝ}
    (plus : σ.iter m o.1 = u ++ x ++ xu)
    (minus : σ.iter m o.2.1 = v ++ y ++ yv)
    (hd : d = β ^ m * o.2.2 + len ℓ v - len ℓ u)
    (hp : 0 < p) (hw : -p < d ∧ d < p)
    (hx : len ℓ x = p) (hy : len ℓ y = p) :
    physicalCycleSupport p ℓ 0 x ≠ physicalCycleSupport p ℓ d y := by
  intro equal
  obtain ⟨i, j, labels, starts⟩ := physical_cycle_match hp hw hℓ.1 hx hy equal
  exact σ.trap_strips_no_literal_match hℓ hβ trap ho m plus minus hd i j labels starts

/-- With the left strip earlier, any matching circular edge is a wrap
at its starting margin. All the later parts of the left strip remain
separated on the circle even after phase information is projected out. -/
theorem physical_cycle_match_in_margin {ℓ : Fin n → ℝ}
    (positive : ∀ a, 0 < ℓ a) {p d : ℝ} (hp : 0 < p)
    (order : 0 ≤ d) (close : d < p) {x y : List (Fin n)}
    (hx : len ℓ x = p) (hy : len ℓ y = p)
    (i : Fin x.length) (j : Fin y.length)
    (apart : pos ℓ x i ≠ d + pos ℓ y j)
    (same : (pos ℓ x i : AddCircle p) = ((d + pos ℓ y j : ℝ) : AddCircle p)) :
    pos ℓ x i < d := by
  let _ : Fact (0 < p) := ⟨hp⟩
  have left : pos ℓ x i ∈ Set.Ico 0 p := position_in_period positive hx i
  have right : pos ℓ y j ∈ Set.Ico 0 p := position_in_period positive hy j
  have outside : p ≤ d + pos ℓ y j := by
    by_contra! h
    have yr : d + pos ℓ y j ∈ Set.Ico (0 : ℝ) (0 + p) :=
      by simpa using And.intro (add_nonneg order right.1) h
    exact apart ((AddCircle.coe_eq_coe_iff_of_mem_Ico (by simpa using left) yr).mp same)
  have yr : d + pos ℓ y j - p ∈ Set.Ico (0 : ℝ) (0 + p) := by
    rw [zero_add]
    exact ⟨sub_nonneg.mpr outside, by linarith [right.2]⟩
  have wrap : ((d + pos ℓ y j - p : ℝ) : AddCircle p) =
      ((d + pos ℓ y j : ℝ) : AddCircle p) := by
    symm
    convert AddCircle.coe_add_period (p := p) (d + pos ℓ y j - p) using 1
    congr 1
    ring
  have eq := (AddCircle.coe_eq_coe_iff_of_mem_Ico (by simpa using left) yr).mp
    (same.trans wrap.symm)
  linarith [right.2]

theorem physicalLen_append (ℓ : Fin n → ℝ) (u v : List (Fin n)) :
    len ℓ (u ++ v) = len ℓ u + len ℓ v := by simp [len]

theorem prefix_of_len_lt {ℓ : Fin n → ℝ} (positive : ∀ a, 0 < ℓ a)
    {u v w : List (Fin n)} (hu : u <+: w) (hv : v <+: w) (lt : len ℓ u < len ℓ v) :
    ∃ x, v = u ++ x := by
  rcases List.prefix_or_prefix_of_prefix hu hv with ⟨a, ha⟩ | ⟨a, ha⟩
  · exact ⟨a, ha.symm⟩
  · rw [← ha, physicalLen_append] at lt
    have nonnegative := pos_nonneg ℓ positive a a.length
    rw [pos_length] at nonnegative
    linarith

theorem indexedPrefix_isPrefix {β : ℝ} {ℓ : Fin n → ℝ}
    {o t : Overlap n} {w : List (Overlap n × (ℕ × ℕ))}
    (walk : σ.IndexedOverlapWalk β ℓ o w t) (plus : Bool) :
    σ.indexedPrefixWord plus w <+: σ.iter w.length (sheetLabel plus o) := by
  obtain ⟨tail, eq⟩ := walk.iter_eq_indexedPrefixWord_append σ plus
  exact ⟨_, eq.symm⟩

theorem long_indexed_return {β : ℝ} {ℓ : Fin n → ℝ}
    {o : Overlap n} {U : List (Overlap n × (ℕ × ℕ))}
    (walk : σ.IndexedOverlapWalk β ℓ o U o) (positive : 0 < U.length) (r : ℕ) :
    ∃ R, σ.IndexedOverlapWalk β ℓ o R o ∧ r ≤ R.length := by
  induction r with
  | zero => exact ⟨[], .nil o, Nat.zero_le _⟩
  | succ r ih =>
    obtain ⟨R, rw, hr⟩ := ih
    exact ⟨R ++ U, rw.append σ walk, by rw [List.length_append]; omega⟩

/-- Every nonempty finite trap supplies literal return strips with
different labelled positions modulo their common physical width.
The width can exceed any prescribed nonnegative lower threshold.
No invisible count phase is retained by the displayed witness. -/
theorem exists_trap_physical_return_strips {β : ℝ} (hβ : 1 < β)
    {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) {T : Finset (Overlap n)}
    (trap : σ.IsTrapSet β ℓ T) {seed : Overlap n} (hs : seed ∈ T) (threshold : ℝ) (depthFloor : ℕ) :
    ∃ o ∈ T, Relation.ReflTransGen (σ.IsChild β ℓ) seed o ∧ ∃ m : ℕ, ∃ (u v x y xu yv : List (Fin n)) (p : ℝ),
      σ.iter m o.1 = u ++ x ++ xu ∧ σ.iter m o.2.1 = v ++ y ++ yv ∧
      o.2.2 = β ^ m * o.2.2 + len ℓ v - len ℓ u ∧
      max (|o.2.2|) (max 0 threshold) < p ∧
      len ℓ x = p ∧ len ℓ y = p ∧
      (∑ a, ℓ a * ((ab y a - ab x a : ℤ) : ℝ)) = 0 ∧
      physicalCycleSupport p ℓ 0 x ≠ physicalCycleSupport p ℓ o.2.2 y ∧
      ∃ U V R : List (Overlap n × (ℕ × ℕ)),
        σ.IndexedOverlapWalk β ℓ o U o ∧ σ.IndexedOverlapWalk β ℓ o V o ∧
        σ.IndexedOverlapWalk β ℓ o R o ∧ 0 < U.length ∧ U.length = V.length ∧ depthFloor ≤ R.length ∧
        u = σ.indexedPrefixWord true (U ++ R) ∧
        v = σ.indexedPrefixWord false (U ++ R) ∧
        u ++ x = σ.indexedPrefixWord true (V ++ R) ∧
        v ++ y = σ.indexedPrefixWord false (V ++ R) := by
  obtain ⟨o, ho, reach, _, A, B, wa, wb, ha, hab, hneq, hdelta, _⟩ :=
    σ.exists_trap_returnPrefixComparison hβ hℓ trap hs
  have plusLengths (E : List (Overlap n × (ℕ × ℕ))) :
      len ℓ (σ.indexedPrefixWord true E) =
        prefixTranslation β (fun e => pos ℓ (σ.img e.1.1) e.2.1) E := by
    rw [len_indexedPrefixWord σ hℓ]
    rfl
  have minusLengths (E : List (Overlap n × (ℕ × ℕ))) :
      len ℓ (σ.indexedPrefixWord false E) =
        prefixTranslation β (fun e => pos ℓ (σ.img e.1.2.1) e.2.2) E := by
    rw [len_indexedPrefixWord σ hℓ]
    rfl
  have origPlus : len ℓ (σ.indexedPrefixWord true A) ≠ len ℓ (σ.indexedPrefixWord true B) := by
    simpa only [plusLengths] using hneq
  have origWidth :
      len ℓ (σ.indexedPrefixWord true B) - len ℓ (σ.indexedPrefixWord true A) =
      len ℓ (σ.indexedPrefixWord false B) - len ℓ (σ.indexedPrefixWord false A) := by
    rw [plusLengths, plusLengths, minusLengths, minusLengths]
    linarith
  obtain ⟨U, V, wu, wv, hu, huv, hwidth, hbalance⟩ :
      ∃ U V, σ.IndexedOverlapWalk β ℓ o U o ∧ σ.IndexedOverlapWalk β ℓ o V o ∧
        0 < U.length ∧ U.length = V.length ∧
        0 < len ℓ (σ.indexedPrefixWord true V) - len ℓ (σ.indexedPrefixWord true U) ∧
        len ℓ (σ.indexedPrefixWord true V) - len ℓ (σ.indexedPrefixWord true U) =
        len ℓ (σ.indexedPrefixWord false V) - len ℓ (σ.indexedPrefixWord false U) := by
    rcases lt_or_gt_of_ne origPlus with h | h
    · exact ⟨A, B, wa, wb, ha, hab, sub_pos.mpr h, origWidth⟩
    · exact ⟨B, A, wb, wa, by omega, hab.symm, sub_pos.mpr h, by linarith⟩
  let w := len ℓ (σ.indexedPrefixWord true V) - len ℓ (σ.indexedPrefixWord true U)
  let bound := max (|o.2.2|) (max 0 threshold)
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (bound / w) hβ
  obtain ⟨R, wr, hR⟩ := σ.long_indexed_return wu hu (max r depthFloor)
  have hlarge : bound < β ^ R.length * w := by
    have hwr : 0 < w := hwidth
    have hle : β ^ r ≤ β ^ R.length := pow_le_pow_right₀ hβ.le ((le_max_left _ _).trans hR)
    exact (div_lt_iff₀ hwr).mp (hr.trans_le hle)
  let u := σ.indexedPrefixWord true (U ++ R)
  let v := σ.indexedPrefixWord false (U ++ R)
  let u' := σ.indexedPrefixWord true (V ++ R)
  let v' := σ.indexedPrefixWord false (V ++ R)
  have grow (b : Bool) :
      len ℓ (σ.indexedPrefixWord b (V ++ R)) - len ℓ (σ.indexedPrefixWord b (U ++ R)) =
        β ^ R.length * (len ℓ (σ.indexedPrefixWord b V) - len ℓ (σ.indexedPrefixWord b U)) := by
    simp only [indexedPrefixWord_append, physicalLen_append,
      len_flatMap ℓ (σ.iter R.length) (β ^ R.length) (σ.len_iter hℓ R.length)]
    ring
  have hpu : len ℓ u' - len ℓ u = β ^ R.length * w := grow true
  have hpv : len ℓ v' - len ℓ v = β ^ R.length * w := by
    change len ℓ (σ.indexedPrefixWord false (V ++ R)) -
      len ℓ (σ.indexedPrefixWord false (U ++ R)) = _
    rw [grow, ← hbalance]
  have hlen : (U ++ R).length = (V ++ R).length := by simp [huv]
  have hbound : 0 ≤ bound := le_trans (le_max_left _ _) (le_max_right _ _)
  have hpos : 0 < β ^ R.length * w := hbound.trans_lt hlarge
  have wUR := wu.append σ wr
  have wVR := wv.append σ wr
  obtain ⟨x, hx⟩ := prefix_of_len_lt hℓ.1 (σ.indexedPrefix_isPrefix wUR true)
    (hlen ▸ σ.indexedPrefix_isPrefix wVR true) (sub_pos.mp (hpu ▸ hpos))
  obtain ⟨y, hy⟩ := prefix_of_len_lt hℓ.1 (σ.indexedPrefix_isPrefix wUR false)
    (hlen ▸ σ.indexedPrefix_isPrefix wVR false) (sub_pos.mp (hpv ▸ hpos))
  obtain ⟨xu, hxu⟩ := σ.indexedPrefix_isPrefix wVR true
  obtain ⟨yv, hyv⟩ := σ.indexedPrefix_isPrefix wVR false
  have plus : σ.iter (U ++ R).length o.1 = u ++ x ++ xu := by
    change u' ++ xu = σ.iter (V ++ R).length o.1 at hxu
    change u' = u ++ x at hx
    rw [hlen, ← hxu, hx]
  have minus : σ.iter (U ++ R).length o.2.1 = v ++ y ++ yv := by
    change v' ++ yv = σ.iter (V ++ R).length o.2.1 at hyv
    change v' = v ++ y at hy
    rw [hlen, ← hyv, hy]
  change u' = u ++ x at hx
  change v' = v ++ y at hy
  have hxlen : len ℓ x = β ^ R.length * w := by rw [hx, physicalLen_append] at hpu; linarith
  have hylen : len ℓ y = β ^ R.length * w := by rw [hy, physicalLen_append] at hpv; linarith
  have hd : o.2.2 = β ^ (U ++ R).length * o.2.2 + len ℓ v - len ℓ u := by
    simp only [u, v, plusLengths, minusLengths]
    exact wUR.offset_eq_prefixTranslations σ
  have small : |o.2.2| < β ^ R.length * w := (le_max_left _ _).trans_lt hlarge
  have countKernel : (∑ a, ℓ a * ((ab y a - ab x a : ℤ) : ℝ)) = 0 := by
    simp only [Int.cast_sub, mul_sub, Finset.sum_sub_distrib, ← sum_map_eq_ab]
    exact sub_eq_zero.mpr (hylen.trans hxlen.symm)
  exact ⟨o, ho, reach, _, u, v, x, y, xu, yv, _, plus, minus, hd, hlarge, hxlen, hylen,
    countKernel,
    σ.trap_strips_separate hℓ (zero_lt_one.trans hβ) trap ho _ plus minus hd hpos
      (abs_lt.mp small) hxlen hylen,
    U, V, R, wu, wv, wr, hu, huv, (le_max_right _ _).trans hR, rfl, rfl, hx.symm, hy.symm⟩

/-- Project the witnessed indexed strips to their physical data. -/
theorem exists_trap_physical_cycle_difference {β : ℝ} (hβ : 1 < β)
    {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) {T : Finset (Overlap n)}
    (trap : σ.IsTrapSet β ℓ T) {seed : Overlap n} (hs : seed ∈ T) (threshold : ℝ) :
    ∃ o ∈ T, Relation.ReflTransGen (σ.IsChild β ℓ) seed o ∧ ∃ m : ℕ, ∃ (u v x y xu yv : List (Fin n)) (p : ℝ),
      σ.iter m o.1 = u ++ x ++ xu ∧ σ.iter m o.2.1 = v ++ y ++ yv ∧
      o.2.2 = β ^ m * o.2.2 + len ℓ v - len ℓ u ∧
      max (|o.2.2|) (max 0 threshold) < p ∧
      len ℓ x = p ∧ len ℓ y = p ∧
      (∑ a, ℓ a * ((ab y a - ab x a : ℤ) : ℝ)) = 0 ∧
      physicalCycleSupport p ℓ 0 x ≠ physicalCycleSupport p ℓ o.2.2 y := by
  obtain ⟨o, ho, reach, m, u, v, x, y, xu, yv, p, plus, minus, hd, width, hx, hy,
    countKernel, distinct, _⟩ := σ.exists_trap_physical_return_strips hβ hℓ trap hs threshold 0
  exact ⟨o, ho, reach, m, u, v, x, y, xu, yv, p, plus, minus, hd, width, hx, hy,
    countKernel, distinct⟩

/-- With a native admissible seed the period comparison is produced at
another native admissible overlap. A count-faithful length readout
would give equal counts for both strips, with their circular supports
still separated. -/
theorem realized_trap_has_balanced_physical_cycle {β : ℝ} (hβ : 1 < β)
    {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) {T : Finset (Overlap n)}
    (trap : σ.IsTrapSet β ℓ T) {seed : Overlap n} (hs : seed ∈ T)
    (realized : σ.RealOverlap β ℓ seed)
    (faithful : ∀ z : Fin n → ℤ, (∑ a, ℓ a * (z a : ℝ)) = 0 → z = 0)
    (threshold : ℝ) :
    ∃ o ∈ T, σ.RealOverlap β ℓ o ∧ ∃ m : ℕ, ∃ (u v x y xu yv : List (Fin n)) (p : ℝ),
      σ.iter m o.1 = u ++ x ++ xu ∧ σ.iter m o.2.1 = v ++ y ++ yv ∧
      o.2.2 = β ^ m * o.2.2 + len ℓ v - len ℓ u ∧
      max (|o.2.2|) (max 0 threshold) < p ∧
      len ℓ x = p ∧ len ℓ y = p ∧ ab x = ab y ∧
      physicalCycleSupport p ℓ 0 x ≠ physicalCycleSupport p ℓ o.2.2 y := by
  have realizeReach {target : Overlap n}
      (path : Relation.ReflTransGen (σ.IsChild β ℓ) seed target) :
      σ.RealOverlap β ℓ target := by
    induction path with
    | refl => exact realized
    | tail _ step ih => exact realOverlap_child_realized σ β (zero_lt_one.trans hβ) ℓ hℓ ih step
  obtain ⟨o, ho, reach, m, u, v, x, y, xu, yv, p, plus, minus, hd,
    width, hx, hy, counts, distinct⟩ :=
    σ.exists_trap_physical_cycle_difference hβ hℓ trap hs threshold
  have equal : ab y - ab x = 0 := faithful _ counts
  exact ⟨o, ho, realizeReach reach, m, u, v, x, y, xu, yv, p, plus, minus, hd, width, hx, hy,
    (sub_eq_zero.mp equal).symm, distinct⟩

end PisotSpec.Subst
