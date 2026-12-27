import Foundations.Substitutions.Geometry.PairedOccurrenceEnumeration

/-!
# Successive translates: the covering inequality

Compare tile families F₀, …, F_m (for example the tiles of T, T − g₁, T − g₁ − g₂, …, T − y over one interval
J). Each family is interior-disjoint and covers J up to a null set. Wherever a tile of F₀ and a different tile
of F_m overlap, follow the tiles containing that point through the intermediate families: some adjacent pair
of them differs. Hence the non-coincident overlap length of (F₀, F_m) over J is at most the sum of the
non-coincident overlap lengths of the adjacent pairs.
-/

namespace TranslateCover

open MeasureTheory Set

/-- A placed tile: label and left endpoint. -/
structure PTile (Label : Type*) where
  label : Label
  left : ℝ

variable {Label : Type*} (len : Label → ℝ)

/-- The interior of a placed tile. -/
def PTile.ivl (t : PTile Label) : Set ℝ := Ioo t.left (t.left + len t.label)

theorem PTile.measurable (t : PTile Label) : MeasurableSet (t.ivl len) := measurableSet_Ioo

open Classical in
/-- Non-coincident overlap length of two tile families over `J`: where a tile of `F` meets a different tile
of `G`. A tile meeting an identical copy of itself (a coincidence) contributes nothing. -/
noncomputable def ncMass (F G : Finset (PTile Label)) (J : Set ℝ) : ENNReal :=
  ∑ u ∈ F, ∑ v ∈ G, if u = v then 0 else volume (u.ivl len ∩ v.ivl len ∩ J)

/-- Distinct tiles of the family have disjoint interiors. -/
def TileDisjoint (F : Finset (PTile Label)) : Prop :=
  ∀ u ∈ F, ∀ v ∈ F, u ≠ v → Disjoint (u.ivl len) (v.ivl len)

/-- The family covers `J` up to a null set. -/
def Covers (F : Finset (PTile Label)) (J : Set ℝ) : Prop :=
  volume (J \ ⋃ u ∈ F, u.ivl len) = 0

open Classical in
/-- The non-coincident overlap set. -/
def ncSet (F G : Finset (PTile Label)) (J : Set ℝ) : Set ℝ :=
  ⋃ u ∈ F, ⋃ v ∈ G, if u = v then ∅ else u.ivl len ∩ v.ivl len ∩ J

open Classical in
theorem ncSet_measure_le (F G : Finset (PTile Label)) (J : Set ℝ) :
    volume (ncSet len F G J) ≤ ncMass len F G J := by
  unfold ncSet ncMass
  refine (measure_biUnion_finset_le F _).trans (Finset.sum_le_sum fun u _ => ?_)
  refine (measure_biUnion_finset_le G _).trans (Finset.sum_le_sum fun v _ => ?_)
  split_ifs <;> simp

open Classical in
/-- For interior-disjoint families the non-coincident mass is the measure of the non-coincident set. -/
theorem ncMass_eq_measure (F G : Finset (PTile Label)) (J : Set ℝ) (hJ : MeasurableSet J)
    (dF : TileDisjoint len F) (dG : TileDisjoint len G) :
    ncMass len F G J = volume (ncSet len F G J) := by
  let P := (F ×ˢ G).filter (fun p => p.1 ≠ p.2)
  let S : PTile Label × PTile Label → Set ℝ := fun p => p.1.ivl len ∩ p.2.ivl len ∩ J
  have hset : ncSet len F G J = ⋃ p ∈ P, S p := by
    ext t
    simp only [ncSet, mem_iUnion, P, S, Finset.mem_filter, Finset.mem_product, exists_prop]
    constructor
    · rintro ⟨u, hu, v, hv, ht⟩
      by_cases h : u = v
      · simp [h] at ht
      · rw [if_neg h] at ht
        exact ⟨(u, v), ⟨⟨hu, hv⟩, h⟩, ht⟩
    · rintro ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, h⟩, ht⟩
      exact ⟨u, hu, v, hv, by rw [if_neg h]; exact ht⟩
  have hdisj : (P : Set (PTile Label × PTile Label)).PairwiseDisjoint S := by
    intro p hp q hq hpq
    simp only [Finset.coe_filter, Finset.mem_product, P] at hp hq
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
      exact Disjoint.mono (fun t ht => ht.1.2) (fun t ht => ht.1.2) (dG _ hp.1.2 _ hq.1.2 h2)
    · exact Disjoint.mono (fun t ht => ht.1.1) (fun t ht => ht.1.1) (dF _ hp.1.1 _ hq.1.1 h1)
  rw [hset, measure_biUnion_finset hdisj (fun p _ => ((p.1.measurable len).inter (p.2.measurable len)).inter hJ)]
  unfold ncMass
  rw [Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : u = v <;> simp [h, S]

/-- Wherever the first and the last family disagree, some adjacent pair disagrees. -/
theorem ncSet_chain_subset (F : ℕ → Finset (PTile Label)) (m : ℕ) (J : Set ℝ)
    (d0 : TileDisjoint len (F 0)) :
    ncSet len (F 0) (F m) J ⊆
      (⋃ i ∈ Finset.range m, ncSet len (F i) (F (i+1)) J) ∪
        ⋃ i ∈ Finset.range (m+1), (J \ ⋃ u ∈ F i, u.ivl len) := by
  classical
  intro t ht
  simp only [ncSet, mem_iUnion, exists_prop] at ht
  obtain ⟨u0, hu0, um, hum, ht⟩ := ht
  by_cases hne : u0 = um
  · simp [hne] at ht
  rw [if_neg hne] at ht
  obtain ⟨⟨t0, tm⟩, tJ⟩ := ht
  by_cases hcov : ∀ i ∈ Finset.range (m+1), ∃ u ∈ F i, t ∈ u.ivl len
  · left
    -- the chain of tiles containing t: u0 at 0, um at m, chosen tiles in between
    have pick : ∀ i, ∃ u : PTile Label, (i ≤ m → u ∈ F i ∧ t ∈ u.ivl len) ∧ (i = 0 → u = u0) ∧
        (i = m → 0 < m → u = um) := by
      intro i
      by_cases i0 : i = 0
      · exact ⟨u0, fun _ => by subst i0; exact ⟨hu0, t0⟩, fun _ => rfl, fun h hm => by omega⟩
      by_cases im : i = m
      · exact ⟨um, fun _ => by subst im; exact ⟨hum, tm⟩, fun h => absurd h i0, fun _ _ => rfl⟩
      by_cases hi : i ≤ m
      · obtain ⟨u, hu, htu⟩ := hcov i (Finset.mem_range.mpr (by omega))
        exact ⟨u, fun _ => ⟨hu, htu⟩, fun h => absurd h i0, fun h => absurd h im⟩
      · exact ⟨u0, fun h => absurd h hi, fun h => absurd h i0, fun h => absurd h im⟩
    choose c hc using pick
    by_cases m0 : m = 0
    · -- one family: two different tiles of it cannot share a point
      subst m0
      exact absurd (d0 _ hu0 _ hum hne) (Set.not_disjoint_iff.mpr ⟨t, t0, tm⟩)
    have mpos : 0 < m := Nat.pos_of_ne_zero m0
    have cm : c m = um := (hc m).2.2 rfl mpos
    have c0 : c 0 = u0 := (hc 0).2.1 rfl
    have step : ∃ i < m, c i ≠ c (i+1) := by
      by_contra hall
      push Not at hall
      have : ∀ i ≤ m, c i = c 0 := by
        intro i hi
        induction i with
        | zero => rfl
        | succ i ih => rw [← hall i (by omega), ih (by omega)]
      exact hne (c0 ▸ cm ▸ (this m le_rfl).symm)
    obtain ⟨i, hi, hci⟩ := step
    simp only [mem_iUnion, exists_prop, ncSet]
    refine ⟨i, Finset.mem_range.mpr hi, c i, ((hc i).1 (by omega)).1, c (i+1), ((hc (i+1)).1 (by omega)).1, ?_⟩
    rw [if_neg hci]
    exact ⟨⟨((hc i).1 (by omega)).2, ((hc (i+1)).1 (by omega)).2⟩, tJ⟩
  · right
    push Not at hcov
    obtain ⟨i, hi, hnot⟩ := hcov
    simp only [mem_iUnion, exists_prop]
    exact ⟨i, hi, tJ, by simpa using hnot⟩

/-- The covering inequality for successive translates. -/
theorem chain_ncMass_le (F : ℕ → Finset (PTile Label)) (m : ℕ) (J : Set ℝ) (hJ : MeasurableSet J)
    (d0 : TileDisjoint len (F 0)) (dm : TileDisjoint len (F m))
    (cover : ∀ i ∈ Finset.range (m+1), Covers len (F i) J) :
    ncMass len (F 0) (F m) J ≤ ∑ i ∈ Finset.range m, ncMass len (F i) (F (i+1)) J := by
  rw [ncMass_eq_measure len _ _ J hJ d0 dm]
  calc volume (ncSet len (F 0) (F m) J)
      ≤ volume ((⋃ i ∈ Finset.range m, ncSet len (F i) (F (i+1)) J) ∪
          ⋃ i ∈ Finset.range (m+1), (J \ ⋃ u ∈ F i, u.ivl len)) :=
        measure_mono (ncSet_chain_subset len F m J d0)
    _ ≤ volume (⋃ i ∈ Finset.range m, ncSet len (F i) (F (i+1)) J) +
          volume (⋃ i ∈ Finset.range (m+1), (J \ ⋃ u ∈ F i, u.ivl len)) := measure_union_le _ _
    _ ≤ (∑ i ∈ Finset.range m, volume (ncSet len (F i) (F (i+1)) J)) + 0 := by
        gcongr
        · exact measure_biUnion_finset_le _ _
        · exact (measure_biUnion_finset_le _ _).trans (by
            rw [Finset.sum_eq_zero fun i hi => cover i hi])
    _ ≤ ∑ i ∈ Finset.range m, ncMass len (F i) (F (i+1)) J := by
        rw [add_zero]
        exact Finset.sum_le_sum fun i _ => ncSet_measure_le len _ _ J

end TranslateCover

/-! ### Child geometry: prefix offsets, coincident and separated parents -/

namespace PairedOccurrenceEnumeration

variable {Label K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem prefixOffset_succ (ell : Label → K) :
    ∀ (w : List Label) (j : ℕ) (hj : j < w.length),
      prefixOffset ell w (j+1) = prefixOffset ell w j + ell w[j]
  | [], j, hj => by simp at hj
  | a::w, 0, _ => by simp [prefixOffset]
  | a::w, j+1, hj => by
    simp only [prefixOffset, List.getElem_cons_succ]
    rw [prefixOffset_succ ell w j (by simpa using hj)]
    ring

theorem prefixOffset_mono (ell : Label → K) (hell : ∀ a, 0 ≤ ell a) :
    ∀ (w : List Label) {j k : ℕ}, j ≤ k → prefixOffset ell w j ≤ prefixOffset ell w k
  | [], j, k, _ => by cases j <;> cases k <;> simp [prefixOffset]
  | a::w, 0, k, _ => by
    cases k with
    | zero => exact le_rfl
    | succ k =>
      simp only [prefixOffset]
      have := prefixOffset_mono ell hell w (Nat.zero_le k)
      have h0 : prefixOffset ell w 0 = 0 := by cases w <;> rfl
      linarith [hell a]
  | a::w, j+1, k, hjk => by
    cases k with
    | zero => omega
    | succ k =>
      simp only [prefixOffset]
      linarith [prefixOffset_mono ell hell w (Nat.le_of_succ_le_succ hjk)]

theorem prefixOffset_nonneg (ell : Label → K) (hell : ∀ a, 0 ≤ ell a) (w : List Label) (j : ℕ) :
    0 ≤ prefixOffset ell w j := by
  have := prefixOffset_mono ell hell w (Nat.zero_le j)
  have h0 : prefixOffset ell w 0 = 0 := by cases w <;> rfl
  linarith

theorem prefixOffset_le_wordLength (ell : Label → K) (hell : ∀ a, 0 ≤ ell a) :
    ∀ (w : List Label) (j : ℕ), prefixOffset ell w j ≤ wordLength ell w
  | [], j => by cases j <;> simp [prefixOffset, wordLength]
  | a::w, 0 => by
    simp only [prefixOffset, wordLength]
    linarith [hell a, wordLength_nonnegative ell hell w]
  | a::w, j+1 => by
    simp only [prefixOffset, wordLength]
    linarith [prefixOffset_le_wordLength ell hell w j]

/-- Coincident tiles inflate into identical copies of one word; distinct occurrence indices have disjoint
interiors, so every overlapping child uses one index on both sides and is coincident. -/
theorem coincident_children (sys : SubstitutionData Label K) (hell : ∀ a, 0 ≤ sys.length a)
    (s : PairState Label K) (hlabel : s.plusLabel = s.minusLabel) (hleft : s.plusLeft = s.minusLeft)
    (e : (ℕ × ℕ) × PairState Label K) (he : e ∈ overlappingChildren sys s) :
    e.2.plusLabel = e.2.minusLabel ∧ e.2.plusLeft = e.2.minusLeft := by
  obtain ⟨⟨hj, hk, hp, hm⟩, ⟨o1, o2⟩⟩ := every_enumerated_child_is_legal sys s e.2 e.1.1 e.1.2 he
  rw [← hlabel] at hk hm
  rw [← hleft] at hm
  have jlt : e.1.1 < (sys.word s.plusLabel).length := by
    by_contra h; push Not at h; rw [List.getElem?_eq_none h] at hj; simp at hj
  have klt : e.1.2 < (sys.word s.plusLabel).length := by
    by_contra h; push Not at h; rw [List.getElem?_eq_none h] at hk; simp at hk
  have lj : e.2.plusLabel = (sys.word s.plusLabel)[e.1.1] := by
    rw [List.getElem?_eq_getElem jlt] at hj; exact (Option.some.inj hj).symm
  have lk : e.2.minusLabel = (sys.word s.plusLabel)[e.1.2] := by
    rw [List.getElem?_eq_getElem klt] at hk; exact (Option.some.inj hk).symm
  rw [lj] at o2
  rw [lk] at o1
  rw [hp, hm] at o1 o2
  have sj := prefixOffset_succ sys.length (sys.word s.plusLabel) e.1.1 jlt
  have sk := prefixOffset_succ sys.length (sys.word s.plusLabel) e.1.2 klt
  have eq : e.1.1 = e.1.2 := by
    rcases lt_trichotomy e.1.1 e.1.2 with h | h | h
    · have := prefixOffset_mono sys.length hell (sys.word s.plusLabel) (show e.1.1 + 1 ≤ e.1.2 from h)
      linarith
    · exact h
    · have := prefixOffset_mono sys.length hell (sys.word s.plusLabel) (show e.1.2 + 1 ≤ e.1.1 from h)
      linarith
  refine ⟨?_, by rw [hp, hm, eq]⟩
  rw [eq] at hj
  rw [hj] at hk
  exact Option.some.inj hk

/-- Children lie inside their inflated parents, so separated parents have no overlapping child. -/
theorem separated_no_children (sys : SubstitutionData Label K) (hell : ∀ a, 0 ≤ sys.length a)
    (hb : 0 < sys.beta) (hlen : ∀ a, wordLength sys.length (sys.word a) = sys.beta * sys.length a)
    (s : PairState Label K) (hs : ¬ InteriorOverlap sys s) : overlappingChildren sys s = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  obtain ⟨⟨hj, hk, hp, hm⟩, ⟨o1, o2⟩⟩ := every_enumerated_child_is_legal sys s e.2 e.1.1 e.1.2 he
  apply hs
  -- each child sits inside β·(parent interval)
  have inside (a : Label) (x : K) (j : ℕ) (b : Label) (hb' : (sys.word a)[j]? = some b) :
      sys.beta * x ≤ sys.beta * x + prefixOffset sys.length (sys.word a) j ∧
      sys.beta * x + prefixOffset sys.length (sys.word a) j + sys.length b ≤ sys.beta * (x + sys.length a) := by
    refine ⟨by linarith [prefixOffset_nonneg sys.length hell (sys.word a) j], ?_⟩
    have jlt : j < (sys.word a).length := by
      by_contra h; push Not at h; rw [List.getElem?_eq_none h] at hb'; simp at hb'
    have lb : b = (sys.word a)[j] := by
      rw [List.getElem?_eq_getElem jlt] at hb'; exact (Option.some.inj hb').symm
    have h1 := prefixOffset_succ sys.length (sys.word a) j jlt
    have h2 := prefixOffset_le_wordLength sys.length hell (sys.word a) (j+1)
    have h3 := hlen a
    have h4 : sys.beta * (x + sys.length a) = sys.beta * x + sys.beta * sys.length a := by ring
    rw [lb]; linarith
  obtain ⟨p1, p2⟩ := inside s.plusLabel s.plusLeft e.1.1 e.2.plusLabel hj
  obtain ⟨m1, m2⟩ := inside s.minusLabel s.minusLeft e.1.2 e.2.minusLabel hk
  rw [← hp] at p1 p2
  rw [← hm] at m1 m2
  constructor
  · by_contra h; push Not at h
    have : sys.beta * (s.minusLeft + sys.length s.minusLabel) ≤ sys.beta * s.plusLeft :=
      mul_le_mul_of_nonneg_left h hb.le
    linarith
  · by_contra h; push Not at h
    have : sys.beta * (s.plusLeft + sys.length s.plusLabel) ≤ sys.beta * s.minusLeft :=
      mul_le_mul_of_nonneg_left h hb.le
    linarith

end PairedOccurrenceEnumeration

/-! ### Subdivision of placed tiles -/

namespace TranslateCover

open PairedOccurrenceEnumeration MeasureTheory Set

variable {Label : Type*} (sys : SubstitutionData Label ℝ)

/-- A word laid out from `x`. -/
def layout : List Label → ℝ → List (PTile Label)
  | [], _ => []
  | a :: w, x => ⟨a, x⟩ :: layout w (x + sys.length a)

/-- The children of a placed tile, in word order. -/
def kids (t : PTile Label) : List (PTile Label) := layout sys (sys.word t.label) (sys.beta * t.left)

/-- The level-`n` subtiles of a placed tile (positions in level-`n` coordinates). -/
def sub : ℕ → PTile Label → List (PTile Label)
  | 0, t => [t]
  | n+1, t => (kids sys t).flatMap (sub n)

theorem mem_layout : ∀ (w : List Label) (x : ℝ) (u : PTile Label),
    u ∈ layout sys w x ↔ ∃ (j : ℕ) (h : j < w.length), u = ⟨w[j], x + prefixOffset sys.length w j⟩
  | [], x, u => by simp [layout]
  | a :: w, x, u => by
    simp only [layout, List.mem_cons, mem_layout w]
    constructor
    · rintro (h | ⟨j, hj, rfl⟩)
      · exact ⟨0, by simp, by simpa [prefixOffset] using h⟩
      · refine ⟨j+1, by simpa using hj, ?_⟩
        simp only [List.getElem_cons_succ, prefixOffset, PTile.mk.injEq, true_and]
        ring
    · rintro ⟨j, hj, rfl⟩
      cases j with
      | zero => left; simp [prefixOffset]
      | succ j =>
        right
        refine ⟨j, by simpa using hj, ?_⟩
        simp only [List.getElem_cons_succ, prefixOffset, PTile.mk.injEq, true_and]
        ring

/-- `c` ends before `d` begins. -/
def Before (c d : PTile Label) : Prop := c.left + sys.length c.label ≤ d.left

/-- A contiguous chain of tiles from `a` to `b`. -/
def Chain : List (PTile Label) → ℝ → ℝ → Prop
  | [], a, b => a = b
  | u :: l, a, b => u.left = a ∧ Chain l (u.left + sys.length u.label) b

variable (hell : ∀ a, 0 < sys.length a) (hb : 0 < sys.beta)
    (hlen : ∀ a, wordLength sys.length (sys.word a) = sys.beta * sys.length a)

include hell hb hlen in
/-- Each child lies inside the inflated parent. -/
theorem kid_inside (t : PTile Label) (c : PTile Label) (hc : c ∈ kids sys t) :
    sys.beta * t.left ≤ c.left ∧ c.left + sys.length c.label ≤ sys.beta * (t.left + sys.length t.label) := by
  obtain ⟨j, hj, rfl⟩ := (mem_layout sys _ _ c).mp hc
  have h0 := prefixOffset_nonneg sys.length (fun a => (hell a).le) (sys.word t.label) j
  have h1 := prefixOffset_succ sys.length (sys.word t.label) j hj
  have h2 := prefixOffset_le_wordLength sys.length (fun a => (hell a).le) (sys.word t.label) (j+1)
  have h3 := hlen t.label
  have h4 : sys.beta * (t.left + sys.length t.label) = sys.beta * t.left + sys.beta * sys.length t.label := by
    ring
  refine ⟨by simp only; linarith, ?_⟩
  simp only
  linarith

include hell in
theorem layout_sorted : ∀ (w : List Label) (x : ℝ), (layout sys w x).Pairwise (Before sys)
  | [], x => by simp [layout]
  | a :: w, x => by
    simp only [layout, List.pairwise_cons]
    refine ⟨fun u hu => ?_, layout_sorted w _⟩
    obtain ⟨j, hj, rfl⟩ := (mem_layout sys _ _ u).mp hu
    have := prefixOffset_nonneg sys.length (fun a => (hell a).le) w j
    unfold Before; simp only; linarith

theorem layout_chain : ∀ (w : List Label) (x : ℝ), Chain sys (layout sys w x) x (x + wordLength sys.length w)
  | [], x => by simp [layout, Chain, wordLength]
  | a :: w, x => by
    refine ⟨rfl, ?_⟩
    have := layout_chain w (x + sys.length a)
    simp only [wordLength]
    convert this using 1
    ring

theorem chain_append : ∀ (l l' : List (PTile Label)) (a b c : ℝ),
    Chain sys l a b → Chain sys l' b c → Chain sys (l ++ l') a c
  | [], l', a, b, c, h, h' => by simp only [Chain] at h; subst h; simpa using h'
  | u :: l, l', a, b, c, ⟨h1, h2⟩, h' => ⟨h1, chain_append l l' _ b c h2 h'⟩

include hlen in
theorem sub_chain : ∀ (n : ℕ) (t : PTile Label),
    Chain sys (sub sys n t) (sys.beta ^ n * t.left) (sys.beta ^ n * (t.left + sys.length t.label))
  | 0, t => by simp [sub, Chain]
  | n+1, t => by
    simp only [sub]
    have flat : ∀ (l : List (PTile Label)) (a b : ℝ), Chain sys l a b →
        Chain sys (l.flatMap (sub sys n)) (sys.beta ^ n * a) (sys.beta ^ n * b) := by
      intro l
      induction l with
      | nil => intro a b h; simp only [Chain] at h; subst h; simp [Chain]
      | cons u l ih =>
        intro a b ⟨h1, h2⟩
        rw [List.flatMap_cons]
        apply chain_append sys _ _ _ (sys.beta ^ n * (u.left + sys.length u.label))
        · rw [← h1]; exact sub_chain n u
        · exact ih _ b h2
    have hk := layout_chain sys (sys.word t.label) (sys.beta * t.left)
    rw [hlen t.label] at hk
    have := flat _ _ _ hk
    have e1 : sys.beta ^ (n+1) * t.left = sys.beta ^ n * (sys.beta * t.left) := by ring
    have e2 : sys.beta ^ (n+1) * (t.left + sys.length t.label) =
        sys.beta ^ n * (sys.beta * t.left + sys.beta * sys.length t.label) := by ring
    rw [e1, e2]
    exact this

/-- A contiguous chain covers its span except at the left ends of its tiles. -/
theorem chain_cover : ∀ (l : List (PTile Label)) (a b : ℝ), Chain sys l a b →
    Ioo a b \ (⋃ u ∈ l, u.ivl sys.length) ⊆ {y | ∃ u ∈ l, u.left = y}
  | [], a, b, h => by simp only [Chain] at h; subst h; simp
  | u :: l, a, b, ⟨h1, h2⟩ => by
    rintro y ⟨⟨ya, yb⟩, hy⟩
    simp only [List.mem_cons, iUnion_iUnion_eq_or_left, mem_union, not_or] at hy
    rcases lt_trichotomy y (u.left + sys.length u.label) with h | h | h
    · exact absurd ⟨by rw [h1]; exact ya, h⟩ hy.1
    · cases l with
      | nil =>
        simp only [Chain] at h2
        rw [h, h2] at yb
        exact absurd yb (lt_irrefl _)
      | cons v l' =>
        obtain ⟨hv, _⟩ := h2
        exact ⟨v, by simp, by rw [hv, h]⟩
    · obtain ⟨v, hv, hvy⟩ := chain_cover l _ b h2 ⟨⟨h, yb⟩, by simpa using hy.2⟩
      exact ⟨v, List.mem_cons_of_mem u hv, hvy⟩

include hell hb hlen in
theorem sub_inside : ∀ (n : ℕ) (t u : PTile Label), u ∈ sub sys n t →
    sys.beta ^ n * t.left ≤ u.left ∧
      u.left + sys.length u.label ≤ sys.beta ^ n * (t.left + sys.length t.label)
  | 0, t, u, hu => by
    simp only [sub, List.mem_singleton] at hu
    subst hu; simp
  | n+1, t, u, hu => by
    simp only [sub, List.mem_flatMap] at hu
    obtain ⟨c, hc, huc⟩ := hu
    obtain ⟨i1, i2⟩ := sub_inside n c u huc
    obtain ⟨k1, k2⟩ := kid_inside sys hell hb hlen t c hc
    have bn : 0 ≤ sys.beta ^ n := pow_nonneg (by linarith) n
    have e1 : sys.beta ^ (n+1) * t.left = sys.beta ^ n * (sys.beta * t.left) := by ring
    have e2 : sys.beta ^ (n+1) * (t.left + sys.length t.label) =
        sys.beta ^ n * (sys.beta * (t.left + sys.length t.label)) := by ring
    constructor
    · rw [e1]; exact (mul_le_mul_of_nonneg_left k1 bn).trans i1
    · rw [e2]
      have : sys.beta ^ n * (c.left + sys.length c.label) ≤
          sys.beta ^ n * (sys.beta * (t.left + sys.length t.label)) := mul_le_mul_of_nonneg_left k2 bn
      linarith

include hell hb hlen in
theorem sub_sorted : ∀ (n : ℕ) (t : PTile Label), (sub sys n t).Pairwise (Before sys)
  | 0, t => by simp [sub]
  | n+1, t => by
    simp only [sub]
    rw [List.pairwise_flatMap]
    refine ⟨fun c _ => sub_sorted n c, (layout_sorted sys hell _ _).imp_of_mem ?_⟩
    intro c d hc hd hcd x hx y hy
    obtain ⟨_, x2⟩ := sub_inside sys hell hb hlen n c x hx
    obtain ⟨y1, _⟩ := sub_inside sys hell hb hlen n d y hy
    have bn : 0 ≤ sys.beta ^ n := pow_nonneg (by linarith) n
    have := mul_le_mul_of_nonneg_left hcd bn
    unfold Before at *
    linear_combination x2 + this + y1

end TranslateCover

/-! ### Level-`n` families of a tile family -/

namespace TranslateCover

open PairedOccurrenceEnumeration MeasureTheory Set

variable {Label : Type*} (sys : SubstitutionData Label ℝ)

theorem before_disjoint {c d : PTile Label} (h : Before sys c d) :
    Disjoint (c.ivl sys.length) (d.ivl sys.length) := by
  rw [Set.disjoint_iff]
  rintro x ⟨⟨_, h1⟩, ⟨h2, _⟩⟩
  unfold Before at h
  linarith

theorem pairwise_or {α : Type*} {R : α → α → Prop} : ∀ {l : List α}, l.Pairwise R →
    ∀ {x y : α}, x ∈ l → y ∈ l → x ≠ y → R x y ∨ R y x
  | [], _, _, _, hx, _, _ => absurd hx (List.not_mem_nil)
  | a :: l, h, x, y, hx, hy, hxy => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd rfl hxy
      · exact Or.inl (h.1 y hy')
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inr (h.1 x hx')
      · exact pairwise_or h.2 hx' hy' hxy

/-- Disjoint open intervals of positive length are ordered. -/
theorem disjoint_before (hell : ∀ a, 0 < sys.length a) {c d : PTile Label}
    (h : Disjoint (c.ivl sys.length) (d.ivl sys.length)) : Before sys c d ∨ Before sys d c := by
  by_contra hn
  push Not at hn
  obtain ⟨h1, h2⟩ := hn
  unfold Before at h1 h2
  rw [not_le] at h1 h2
  have hc := hell c.label
  have hd := hell d.label
  -- a common point: just above the larger left end
  let m := max c.left d.left
  let r := min (c.left + sys.length c.label) (d.left + sys.length d.label)
  have hmr : m < r := by
    simp only [m, r, lt_min_iff, max_lt_iff]
    exact ⟨⟨by linarith, h1⟩, ⟨h2, by linarith⟩⟩
  have hmem : (m + r) / 2 ∈ c.ivl sys.length ∩ d.ivl sys.length := by
    simp only [PTile.ivl, mem_inter_iff, mem_Ioo]
    have := le_max_left c.left d.left
    have := le_max_right c.left d.left
    have := min_le_left (c.left + sys.length c.label) (d.left + sys.length d.label)
    have := min_le_right (c.left + sys.length c.label) (d.left + sys.length d.label)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  exact Set.disjoint_iff.mp h hmem

variable (hell : ∀ a, 0 < sys.length a) (hb : 0 < sys.beta)
    (hlen : ∀ a, wordLength sys.length (sys.word a) = sys.beta * sys.length a)

open Classical in
/-- The level-`n` family of a finite tile family. -/
noncomputable def subFamily (n : ℕ) (F : Finset (PTile Label)) : Finset (PTile Label) :=
  F.biUnion fun u => (sub sys n u).toFinset

include hell hb hlen in
theorem subFamily_disjoint (n : ℕ) (F : Finset (PTile Label)) (hF : TileDisjoint sys.length F) :
    TileDisjoint sys.length (subFamily sys n F) := by
  classical
  intro x hx y hy hxy
  simp only [subFamily, Finset.mem_biUnion, List.mem_toFinset] at hx hy
  obtain ⟨u, hu, hxu⟩ := hx
  obtain ⟨v, hv, hyv⟩ := hy
  by_cases huv : u = v
  · subst huv
    rcases pairwise_or (sub_sorted sys hell hb hlen n u) hxu hyv hxy with h | h
    · exact before_disjoint sys h
    · exact (before_disjoint sys h).symm
  · have bn : 0 ≤ sys.beta ^ n := pow_nonneg (by linarith) n
    obtain ⟨x1, x2⟩ := sub_inside sys hell hb hlen n u x hxu
    obtain ⟨y1, y2⟩ := sub_inside sys hell hb hlen n v y hyv
    rcases disjoint_before sys hell (hF u hu v hv huv) with h | h
    · apply before_disjoint sys
      unfold Before at h ⊢
      have := mul_le_mul_of_nonneg_left h bn
      linear_combination x2 + this + y1
    · apply (before_disjoint sys _).symm
      unfold Before at h ⊢
      have := mul_le_mul_of_nonneg_left h bn
      linear_combination y2 + this + x1

/-- Finite-complement covering. -/
def CoversFin (F : Finset (PTile Label)) (J : Set ℝ) : Prop :=
  (J \ ⋃ u ∈ F, u.ivl sys.length).Finite

theorem CoversFin.covers {F : Finset (PTile Label)} {J : Set ℝ} (h : CoversFin sys F J) :
    Covers sys.length F J := h.measure_zero _

include hb hlen in
theorem subFamily_covers (n : ℕ) (F : Finset (PTile Label)) (p q : ℝ)
    (hF : CoversFin sys F (Ioo p q)) :
    CoversFin sys (subFamily sys n F) (Ioo (sys.beta ^ n * p) (sys.beta ^ n * q)) := by
  classical
  have bn : 0 < sys.beta ^ n := pow_pos (by linarith) n
  apply ((hF.image (fun z => sys.beta ^ n * z)).union
    (F.finite_toSet.biUnion fun u _ => (List.finite_toSet ((sub sys n u).map PTile.left)))).subset
  rintro y ⟨⟨yp, yq⟩, hy⟩
  set z := y / sys.beta ^ n with hz
  have hyz : y = sys.beta ^ n * z := by rw [hz]; field_simp
  by_cases hzF : z ∈ ⋃ u ∈ F, u.ivl sys.length
  · right
    simp only [mem_iUnion, exists_prop] at hzF
    obtain ⟨u, hu, hzu⟩ := hzF
    simp only [mem_iUnion, exists_prop]
    refine ⟨u, hu, ?_⟩
    have hchain := sub_chain sys hlen n u
    have hin : y ∈ Ioo (sys.beta ^ n * u.left) (sys.beta ^ n * (u.left + sys.length u.label)) := by
      obtain ⟨z1, z2⟩ := hzu
      rw [hyz]
      exact ⟨mul_lt_mul_of_pos_left z1 bn, mul_lt_mul_of_pos_left z2 bn⟩
    have hnot : y ∉ ⋃ u' ∈ sub sys n u, u'.ivl sys.length := by
      intro hm
      apply hy
      simp only [mem_iUnion, exists_prop] at hm ⊢
      obtain ⟨u', hu', hyu'⟩ := hm
      exact ⟨u', by simp only [subFamily, Finset.mem_biUnion, List.mem_toFinset]; exact ⟨u, hu, hu'⟩, hyu'⟩
    obtain ⟨u', hu', hleft⟩ := chain_cover sys _ _ _ hchain ⟨hin, hnot⟩
    simp only [List.mem_map]
    exact ⟨u', hu', hleft⟩
  · left
    refine ⟨z, ⟨⟨?_, ?_⟩, hzF⟩, hyz.symm⟩
    · rw [hyz] at yp; exact lt_of_mul_lt_mul_left yp bn.le
    · rw [hyz] at yq; exact lt_of_mul_lt_mul_left yq bn.le

end TranslateCover
