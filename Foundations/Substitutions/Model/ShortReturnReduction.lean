import Foundations.Substitutions.Model.WitnessBlock
import Foundations.Substitutions.Geometry.TranslateCover
import Foundations.Substitutions.Geometry.RealizedReturnCarrier

/-!
# Short-return reduction: kernel form

Split an arbitrary return y, inside a supertile witnessing it, into the gaps g₁, …, g_m between consecutive
occurrences of one label, and compare the successive translates T, T − g₁, …, T − y. Wherever the first and
the last disagree, some adjacent pair disagrees. At every level n this bounds the surviving NC mass of a seed
overlap ω of (T, T − y) by finitely many overlaps of adjacent translates, each an overlap of a short return:

  m(ω) · surv_n(ω) ≤ Σᵢ wᵢ · surv_n(ω'ᵢ).

This file proves the kernel half of the argument: if every state of the short-return carrier has a coincidence
witness, the block-loss theorem sends each surv_n(ω'ᵢ) to zero, while a closed trap reached from ω keeps
surv_n(ω) bounded below by a positive constant. Hence no trap is reachable from ω. The covering inequality
itself is the geometric input (`covering`).
-/

namespace PisotSpec.SourceMassBudget.Packet

open Foundations.Substitutions.Model
open Foundations.Substitutions.Dynamics.SurvivalMass

variable {Label V : Type*} [DecidableEq Label] [Fintype V] [DecidableEq V]
    (C : CompletePacket Label V ℝ)

/-- A closed NC class (full rows, positive edges stay inside) reached from `ω` along positive-weight edges. -/
def ReachesTrap (ω : C.NC) : Prop :=
  ∃ T : Finset C.NC, (∀ s ∈ T, (∑ j, C.neutralSurvival s j) = 1 ∧ ∀ j, 0 < C.neutralSurvival s j → j ∈ T) ∧
    ∃ t ∈ T, Relation.ReflTransGen (fun i j => 0 < C.neutralSurvival i j) ω t

theorem trap_survival_one (T : Finset C.NC)
    (closed : ∀ s ∈ T, (∑ j, C.neutralSurvival s j) = 1 ∧ ∀ j, 0 < C.neutralSurvival s j → j ∈ T) :
    ∀ n, ∀ s ∈ T, C.ncKernel.survival () n s = 1 := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro s hs
    change (∑ j, C.neutralSurvival s j * C.ncKernel.survival () n j) = 1
    rw [← (closed s hs).1]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : C.neutralSurvival s j = 0
    · simp [hj]
    · rw [ih j ((closed s hs).2 j (lt_of_le_of_ne (C.survival_nonnegative s j) (Ne.symm hj))), mul_one]

/-- One positive edge: survival one level later is at least the edge weight times the target's survival. -/
theorem survival_edge_ge (i j : C.NC) (n : ℕ) :
    C.neutralSurvival i j * C.ncKernel.survival () n j ≤ C.ncKernel.survival () (n+1) i := by
  change _ ≤ ∑ t, C.neutralSurvival i t * C.ncKernel.survival () n t
  exact Finset.single_le_sum (f := fun t => C.neutralSurvival i t * C.ncKernel.survival () n t)
    (fun t _ => mul_nonneg (C.survival_nonnegative i t) (C.ncKernel.survival_nonneg () n t)) (Finset.mem_univ j)

/-- Along a positive path, survival at the start is bounded below by a fixed positive multiple. -/
theorem survival_path_ge {i j : C.NC}
    (h : Relation.ReflTransGen (fun i j => 0 < C.neutralSurvival i j) i j) :
    ∃ d : ℕ, ∃ w : ℝ, 0 < w ∧ ∀ n, w * C.ncKernel.survival () n j ≤ C.ncKernel.survival () (n + d) i := by
  induction h with
  | refl => exact ⟨0, 1, one_pos, fun n => by simp⟩
  | @tail b c _ step ih =>
    obtain ⟨d, w, hw, hb⟩ := ih
    refine ⟨d + 1, w * C.neutralSurvival b c, mul_pos hw step, fun n => ?_⟩
    have e := survival_edge_ge C b c n
    have hb' := hb (n+1)
    rw [show n + 1 + d = n + (d + 1) by omega] at hb'
    calc w * C.neutralSurvival b c * C.ncKernel.survival () n c
        = w * (C.neutralSurvival b c * C.ncKernel.survival () n c) := by ring
      _ ≤ w * C.ncKernel.survival () (n+1) b := mul_le_mul_of_nonneg_left e hw.le
      _ ≤ _ := hb'

/-- Short-return reduction (kernel form). Every live state of the short-return carrier `seeds` has a
coincidence witness within `D` levels; at every level the surviving mass of `ω` is covered by finitely many
short-carrier states. Then no closed trap is reachable from `ω`. -/
theorem no_trap_of_covering (seeds : Finset V) (lmin M : ℝ) (hl0 : 0 < lmin)
    (hl : ∀ a, lmin ≤ C.system.length a) (hM : ∀ i : C.NC, C.mass i.val ≤ M)
    (D : ℕ) (hD : 0 < D) (hq : lmin / (C.system.beta ^ D * M) ≤ 1)
    (wit : ∀ s : live C seeds, ∃ d ≤ D, C.CoincidenceWitness d s.val)
    (ω : C.NC) {ι : Type*} (S : Finset ι) (cover : ι → live C seeds) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (covering : ∀ n, C.mass ω.val * C.ncKernel.survival () n ω ≤
      ∑ i ∈ S, w i * C.ncKernel.survival () n (cover i).val) :
    ¬ ReachesTrap C ω := by
  rintro ⟨T, closed, t, ht, path⟩
  obtain ⟨d, wt, hwt, lower⟩ := survival_path_ge C path
  have one := trap_survival_one C T closed
  set q := 1 - lmin / (C.system.beta ^ D * M) with hqdef
  have mω := C.mass_positive ω.val
  have Mpos : 0 < M := lt_of_lt_of_le mω (hM ω)
  have bp : 0 < C.system.beta := zero_lt_one.trans_le C.one_le_beta
  have q0 : 0 ≤ q := by linarith
  have q1 : q < 1 := by
    have : 0 < lmin / (C.system.beta ^ D * M) := div_pos hl0 (mul_pos (pow_pos bp D) Mpos)
    linarith
  -- block loss on the short carrier: survival at level D*k is at most q^k
  have block (s : live C seeds) (k : ℕ) : C.ncKernel.survival () (D*k) s.val ≤ q ^ k := by
    have h := surviving_le_of_witnesses C seeds lmin M hl0.le hl hM D hq wit k
    have := (le_peak ((kernel C seeds).survival () (D*k)) s).trans h
    rwa [kernel_survival_eq] at this
  set W := ∑ i ∈ S, w i with hW
  have W0 : 0 ≤ W := Finset.sum_nonneg fun i _ => hw i
  -- pick k with (W+1) q^k < m(ω) wt
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos (mul_pos mω hwt) (by linarith : (0:ℝ) < W + 1)) q1
  -- level n = D*k + D*d ≥ the witness block, and n = m + d with m = D*k + D*d - d
  have key := covering (D * (k + d))
  have bound : ∑ i ∈ S, w i * C.ncKernel.survival () (D * (k + d)) (cover i).val ≤ W * q ^ k := by
    rw [hW, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have b1 := block (cover i) (k + d)
    have b2 : q ^ (k + d) ≤ q ^ k := pow_le_pow_of_le_one q0 q1.le (by omega)
    exact mul_le_mul_of_nonneg_left (b1.trans b2) (hw i)
  have low := lower (D * (k + d) - d)
  rw [one _ t ht, mul_one, show D * (k + d) - d + d = D * (k + d) by
    have : d ≤ D * (k + d) := (Nat.le_add_left d k).trans (Nat.le_mul_of_pos_left _ hD)
    omega] at low
  have chain : C.mass ω.val * wt ≤ W * q ^ k := by
    calc C.mass ω.val * wt ≤ C.mass ω.val * C.ncKernel.survival () (D * (k + d)) ω :=
          mul_le_mul_of_nonneg_left low mω.le
      _ ≤ _ := key
      _ ≤ _ := bound
  have hk' : (W + 1) * q ^ k < C.mass ω.val * wt := by
    rw [lt_div_iff₀ (by linarith : (0:ℝ) < W + 1)] at hk
    linarith
  have qk0 : 0 ≤ q ^ k := pow_nonneg q0 k
  exact absurd (hk'.trans_le chain) (not_lt.mpr (by linear_combination qk0))

end PisotSpec.SourceMassBudget.Packet

/-! ### Level-n non-coincident length and the kernel -/

namespace Foundations.Substitutions.Model

open PairedOccurrenceEnumeration

variable {Label K : Type*} [DecidableEq Label] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Classical in
/-- Non-coincident length of the level-`n` descendants of a pair, by the overlapping-children rule. -/
noncomputable def ncLen (sys : SubstitutionData Label K) : ℕ → PairState Label K → K
  | 0, s => if s.plusLabel = s.minusLabel ∧ s.plusLeft = s.minusLeft then 0 else stateMass sys s
  | n+1, s => ((overlappingChildren sys s).map fun e => ncLen sys n e.2).sum

theorem ncLen_coincident (sys : SubstitutionData Label K) (hell : ∀ a, 0 ≤ sys.length a) :
    ∀ (n : ℕ) (s : PairState Label K), s.plusLabel = s.minusLabel → s.plusLeft = s.minusLeft →
      ncLen sys n s = 0
  | 0, s, h1, h2 => by simp [ncLen, h1, h2]
  | n+1, s, h1, h2 => by
    simp only [ncLen]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨c1, c2⟩ := coincident_children sys hell s h1 h2 e he
    exact ncLen_coincident sys hell n e.2 c1 c2

theorem overlaps_translate (sys : SubstitutionData Label K) (t : PairState Label K) (d : K) :
    overlaps sys (PairedOccurrenceEnumeration.translate d t) = overlaps sys t := by
  have h := translate_overlap_iff sys t d
  rw [← overlaps_iff, ← overlaps_iff] at h
  exact Bool.eq_iff_iff.mpr h

theorem childAt_translate (sys : SubstitutionData Label K) (s : PairState Label K) (c : K) (j k : ℕ) :
    childAt sys (PairedOccurrenceEnumeration.translate c s) j k = (childAt sys s j k).map (PairedOccurrenceEnumeration.translate (sys.beta*c)) := by
  unfold childAt
  have hp : (PairedOccurrenceEnumeration.translate c s).plusLabel = s.plusLabel := rfl
  have hm : (PairedOccurrenceEnumeration.translate c s).minusLabel = s.minusLabel := rfl
  rw [hp, hm]
  rcases (sys.word s.plusLabel)[j]? with _ | a <;> rcases (sys.word s.minusLabel)[k]? with _ | b
  · rfl
  · rfl
  · rfl
  · simp only [Option.map_some, PairedOccurrenceEnumeration.translate, Option.some.injEq, PairState.mk.injEq, true_and]
    constructor <;> ring

theorem overlappingChildren_translate (sys : SubstitutionData Label K) (s : PairState Label K) (c : K) :
    overlappingChildren sys (PairedOccurrenceEnumeration.translate c s) =
      (overlappingChildren sys s).map (fun e => (e.1, PairedOccurrenceEnumeration.translate (sys.beta*c) e.2)) := by
  unfold overlappingChildren
  rw [List.map_filterMap]
  have hpairs : allIndexPairs sys (PairedOccurrenceEnumeration.translate c s) = allIndexPairs sys s := rfl
  rw [hpairs]
  apply List.filterMap_congr
  intro jk _
  rw [childAt_translate]
  rcases childAt sys s jk.1 jk.2 with _ | t
  · rfl
  · simp only [Option.map_some]
    rw [overlaps_translate]
    split_ifs <;> rfl

theorem ncLen_translate (sys : SubstitutionData Label K) :
    ∀ (n : ℕ) (s : PairState Label K) (c : K),
      ncLen sys n (PairedOccurrenceEnumeration.translate c s) = ncLen sys n s
  | 0, s, c => by
    unfold ncLen
    have e3 : ((PairedOccurrenceEnumeration.translate c s).plusLeft =
        (PairedOccurrenceEnumeration.translate c s).minusLeft) ↔ (s.plusLeft = s.minusLeft) := by
      simp [PairedOccurrenceEnumeration.translate]
    have e1 : (PairedOccurrenceEnumeration.translate c s).plusLabel = s.plusLabel := rfl
    have e2 : (PairedOccurrenceEnumeration.translate c s).minusLabel = s.minusLabel := rfl
    by_cases h : s.plusLabel = s.minusLabel ∧ s.plusLeft = s.minusLeft
    · rw [if_pos h, if_pos ⟨by rw [e1, e2]; exact h.1, e3.mpr h.2⟩]
    · rw [if_neg h, if_neg (fun h' => h ⟨by rw [← e1, ← e2]; exact h'.1, e3.mp h'.2⟩), stateMass_translate]
  | n+1, s, c => by
    simp only [ncLen]
    rw [overlappingChildren_translate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro e _
    exact ncLen_translate sys n e.2 (sys.beta*c)

/-! ### `ncLen` as a sum over subtile pairs -/

section Subtiles

open TranslateCover

variable (sys : SubstitutionData Label ℝ)

/-- The pair state of two placed tiles. -/
def pairOf (u v : PTile Label) : PairState Label ℝ := ⟨u.label, v.label, u.left, v.left⟩

open Classical in
/-- Non-coincident overlap length of two placed tiles. -/
noncomputable def ncPair (u v : PTile Label) : ℝ :=
  if u = v then 0 else intervalOverlap u.left (u.left + sys.length u.label) v.left (v.left + sys.length v.label)

theorem sum_filterMap {α β : Type*} (F : α → Option β) (h : β → ℝ) : ∀ l : List α,
    ((l.filterMap F).map h).sum = (l.map fun x => (F x).elim 0 h).sum
  | [] => rfl
  | x :: l => by
    cases hx : F x <;> simp [List.filterMap_cons, hx, sum_filterMap F h l]

theorem sum_flatMap' {α : Type*} (f : α → List ℝ) : ∀ l : List α,
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum
  | [] => rfl
  | x :: l => by simp [List.flatMap_cons, List.sum_append, sum_flatMap' f l]

theorem layout_sum (g : PTile Label → ℝ) : ∀ (w : List Label) (x : ℝ),
    ((layout sys w x).map g).sum =
      ((List.range w.length).map fun j => (w[j]?).elim 0 fun b => g ⟨b, x + prefixOffset sys.length w j⟩).sum
  | [], x => rfl
  | a :: w, x => by
    simp only [layout, List.map_cons, List.sum_cons, List.length_cons, List.range_succ_eq_map,
      List.map_map]
    rw [layout_sum g w (x + sys.length a)]
    congr 1
    · simp [prefixOffset]
    · congr 1
      apply List.map_congr_left
      intro j _
      simp only [Function.comp, List.getElem?_cons_succ, prefixOffset]
      cases w[j]? <;> simp [add_assoc]

/-- The overlapping-children sum of a function vanishing on non-overlapping states is the sum over all
pairs of children. -/
theorem children_sum (u v : PTile Label) (G : PairState Label ℝ → ℝ)
    (hG : ∀ t, ¬ InteriorOverlap sys t → G t = 0) :
    ((overlappingChildren sys (pairOf u v)).map fun e => G e.2).sum =
      ((kids sys u).map fun c => ((kids sys v).map fun c' => G (pairOf c c')).sum).sum := by
  unfold overlappingChildren
  rw [sum_filterMap]
  unfold kids
  rw [layout_sum]
  unfold allIndexPairs
  rw [List.map_flatMap, sum_flatMap']
  congr 1
  apply List.map_congr_left
  intro j _
  rw [List.map_map]
  cases hj : (sys.word u.label)[j]? with
  | none =>
    simp only [Option.elim]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    simp [Function.comp, childAt, pairOf, hj]
  | some b =>
    simp only [Option.elim]
    rw [layout_sum]
    congr 1
    apply List.map_congr_left
    intro k _
    simp only [Function.comp, childAt, pairOf, hj]
    cases hk : (sys.word v.label)[k]? with
    | none => simp
    | some b' =>
      simp only [Option.elim]
      by_cases ho : overlaps sys ⟨b, b', sys.beta * u.left + prefixOffset sys.length (sys.word u.label) j,
          sys.beta * v.left + prefixOffset sys.length (sys.word v.label) k⟩ = true
      · simp [ho]
      · have hno : ¬ InteriorOverlap sys ⟨b, b', sys.beta * u.left + prefixOffset sys.length (sys.word u.label) j,
            sys.beta * v.left + prefixOffset sys.length (sys.word v.label) k⟩ := by
          rw [← overlaps_iff]; exact ho
        simp [ho, hG _ hno]

theorem list_sum_comm {α β : Type*} (f : α → β → ℝ) (B : List β) : ∀ A : List α,
    (A.map fun a => (B.map fun b => f a b).sum).sum = (B.map fun b => (A.map fun a => f a b).sum).sum
  | [] => by simp
  | a :: A => by
    simp only [List.map_cons, List.sum_cons, list_sum_comm f B A]
    rw [← List.sum_map_add]

theorem ncLen_separated (hell : ∀ a, 0 ≤ sys.length a) (hb : 0 < sys.beta)
    (hlen : ∀ a, wordLength sys.length (sys.word a) = sys.beta * sys.length a) :
    ∀ (n : ℕ) (t : PairState Label ℝ), ¬ InteriorOverlap sys t → ncLen sys n t = 0
  | 0, t, h => by
    simp only [ncLen]
    split_ifs
    · rfl
    · exact nonoverlap_mass_zero sys t h
  | n+1, t, h => by
    simp only [ncLen, separated_no_children sys hell hb hlen t h, List.map_nil, List.sum_nil]

/-- `ncLen` is the non-coincident overlap length summed over pairs of level-`n` subtiles. -/
theorem ncLen_sub (hell : ∀ a, 0 ≤ sys.length a) (hb : 0 < sys.beta)
    (hlen : ∀ a, wordLength sys.length (sys.word a) = sys.beta * sys.length a) :
    ∀ (n : ℕ) (u v : PTile Label), ncLen sys n (pairOf u v) =
      ((sub sys n u).map fun u' => ((sub sys n v).map fun v' => ncPair sys u' v').sum).sum
  | 0, u, v => by
    simp only [sub, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ncLen, ncPair,
      pairOf]
    cases u; cases v
    simp only [PTile.mk.injEq]
    rfl
  | n+1, u, v => by
    simp only [ncLen]
    rw [children_sum sys u v (ncLen sys n) (ncLen_separated sys hell hb hlen n)]
    simp only [sub]
    rw [List.map_flatMap, sum_flatMap']
    congr 1
    apply List.map_congr_left
    intro c _
    have inner : ∀ u', (((kids sys v).flatMap (sub sys n)).map fun v' => ncPair sys u' v').sum =
        ((kids sys v).map fun c' => ((sub sys n c').map fun v' => ncPair sys u' v').sum).sum := by
      intro u'; rw [List.map_flatMap, sum_flatMap']
    simp only [inner]
    rw [list_sum_comm (fun u' c' => ((sub sys n c').map fun v' => ncPair sys u' v').sum) (kids sys v)
      (sub sys n c)]
    congr 1
    apply List.map_congr_left
    intro c' _
    rw [ncLen_sub hell hb hlen n c c']

open MeasureTheory Set in
theorem volume_ivl_inter (u v : PTile Label) :
    volume (u.ivl sys.length ∩ v.ivl sys.length) =
      ENNReal.ofReal (intervalOverlap u.left (u.left + sys.length u.label) v.left (v.left + sys.length v.label)) := by
  simp only [PTile.ivl, Ioo_inter_Ioo, Real.volume_Ioo, intervalOverlap]
  by_cases h : 0 ≤ min (u.left + sys.length u.label) (v.left + sys.length v.label) - max u.left v.left
  · rw [max_eq_right h]
  · push Not at h
    rw [max_eq_left h.le, ENNReal.ofReal_of_nonpos h.le, ENNReal.ofReal_zero]

theorem ncPair_nonneg (u v : PTile Label) : 0 ≤ ncPair sys u v := by
  unfold ncPair intervalOverlap; split_ifs <;> simp

open MeasureTheory Set Classical in
/-- One term of `ncMass` is at most the non-coincident overlap length; equal when the overlap lies in `J`. -/
theorem term_le (u v : PTile Label) (J : Set ℝ) :
    (if u = v then 0 else volume (u.ivl sys.length ∩ v.ivl sys.length ∩ J)) ≤ ENNReal.ofReal (ncPair sys u v) := by
  unfold ncPair
  split_ifs
  · simp
  · rw [← volume_ivl_inter]; exact measure_mono inter_subset_left

open MeasureTheory Set Classical in
theorem term_eq (u v : PTile Label) (J : Set ℝ) (hJ : u.ivl sys.length ∩ v.ivl sys.length ⊆ J) :
    (if u = v then 0 else volume (u.ivl sys.length ∩ v.ivl sys.length ∩ J)) = ENNReal.ofReal (ncPair sys u v) := by
  unfold ncPair
  split_ifs
  · simp
  · rw [inter_eq_left.mpr hJ, volume_ivl_inter]

theorem sub_nodup (hell : ∀ a, 0 < sys.length a) (hb : 0 < sys.beta)
    (hlen : ∀ a, wordLength sys.length (sys.word a) = sys.beta * sys.length a) (n : ℕ) (u : PTile Label) :
    (sub sys n u).Nodup := by
  apply (sub_sorted sys hell hb hlen n u).imp
  intro c d h hcd
  subst hcd
  unfold Before at h
  linarith [hell c.label]

theorem ofReal_list_sum : ∀ (l : List ℝ), (∀ x ∈ l, 0 ≤ x) →
    ENNReal.ofReal l.sum = (l.map ENNReal.ofReal).sum
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.sum_cons, List.map_cons]
    rw [ENNReal.ofReal_add (h a (by simp)) (List.sum_nonneg fun x hx => h x (by simp [hx])),
      ofReal_list_sum l (fun x hx => h x (by simp [hx]))]

open Classical in
/-- The subtile double sum, as a Finset sum of `ofReal`, is `ofReal (ncLen n (pairOf u v))`. -/
theorem sub_sum_ofReal (hell : ∀ a, 0 < sys.length a) (hb : 0 < sys.beta)
    (hlen : ∀ a, wordLength sys.length (sys.word a) = sys.beta * sys.length a) (n : ℕ) (u v : PTile Label) :
    ∑ u' ∈ (sub sys n u).toFinset, ∑ v' ∈ (sub sys n v).toFinset, ENNReal.ofReal (ncPair sys u' v') =
      ENNReal.ofReal (ncLen sys n (pairOf u v)) := by
  rw [ncLen_sub sys (fun a => (hell a).le) (by linarith) hlen n u v]
  rw [List.sum_toFinset _ (sub_nodup sys hell hb hlen n u)]
  have inner : ∀ u', ∑ v' ∈ (sub sys n v).toFinset, ENNReal.ofReal (ncPair sys u' v') =
      ENNReal.ofReal ((sub sys n v).map fun v' => ncPair sys u' v').sum := by
    intro u'
    rw [List.sum_toFinset _ (sub_nodup sys hell hb hlen n v),
      ofReal_list_sum _ (fun x hx => by
        obtain ⟨v', _, rfl⟩ := List.mem_map.mp hx; exact ncPair_nonneg sys u' v'), List.map_map]
    rfl
  simp only [inner]
  rw [ofReal_list_sum _ (fun x hx => by
    obtain ⟨u', _, rfl⟩ := List.mem_map.mp hx
    exact List.sum_nonneg fun y hy => by
      obtain ⟨v', _, rfl⟩ := List.mem_map.mp hy; exact ncPair_nonneg sys u' v'), List.map_map]
  rfl

open MeasureTheory Set Classical in
/-- The end families: the non-coincident measure over the inflated overlap is `ncLen`. -/
theorem end_ncMass (hell : ∀ a, 0 < sys.length a) (hb : 0 < sys.beta)
    (hlen : ∀ a, wordLength sys.length (sys.word a) = sys.beta * sys.length a) (n : ℕ) (u v : PTile Label) :
    ncMass sys.length (subFamily sys n {u}) (subFamily sys n {v})
      (Ioo (sys.beta ^ n * max u.left v.left)
        (sys.beta ^ n * min (u.left + sys.length u.label) (v.left + sys.length v.label))) =
      ENNReal.ofReal (ncLen sys n (pairOf u v)) := by
  have bn : 0 < sys.beta ^ n := pow_pos (by linarith) n
  simp only [subFamily, Finset.singleton_biUnion, ncMass]
  rw [← sub_sum_ofReal sys hell hb hlen n u v]
  apply Finset.sum_congr rfl
  intro u' hu'
  apply Finset.sum_congr rfl
  intro v' hv'
  apply term_eq
  obtain ⟨u1, u2⟩ := sub_inside sys hell hb hlen n u u' (List.mem_toFinset.mp hu')
  obtain ⟨v1, v2⟩ := sub_inside sys hell hb hlen n v v' (List.mem_toFinset.mp hv')
  rintro x ⟨⟨xu1, xu2⟩, ⟨xv1, xv2⟩⟩
  rw [mul_max_of_nonneg _ _ bn.le, mul_min_of_nonneg _ _ bn.le]
  exact ⟨max_lt (by linarith) (by linarith), lt_min (by linarith) (by linarith)⟩

theorem sum_biUnion_le' {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α) (f : α → ENNReal) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    calc ∑ x ∈ t a ∪ s.biUnion t, f x
        ≤ (∑ x ∈ t a ∪ s.biUnion t, f x) + ∑ x ∈ t a ∩ s.biUnion t, f x := le_self_add
      _ = ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := Finset.sum_union_inter
      _ ≤ _ := add_le_add_right ih _

open MeasureTheory Set Classical in
/-- Adjacent families: the non-coincident measure is at most the sum of `ncLen` over level-0 pairs. -/
theorem adjacent_ncMass_le (hell : ∀ a, 0 < sys.length a) (hb : 0 < sys.beta)
    (hlen : ∀ a, wordLength sys.length (sys.word a) = sys.beta * sys.length a) (n : ℕ)
    (F G : Finset (PTile Label)) (J : Set ℝ) :
    ncMass sys.length (subFamily sys n F) (subFamily sys n G) J ≤
      ∑ u ∈ F, ∑ v ∈ G, ENNReal.ofReal (ncLen sys n (pairOf u v)) := by
  unfold ncMass subFamily
  calc ∑ u' ∈ F.biUnion (fun u => (sub sys n u).toFinset), ∑ v' ∈ G.biUnion (fun v => (sub sys n v).toFinset),
        (if u' = v' then 0 else volume (u'.ivl sys.length ∩ v'.ivl sys.length ∩ J))
      ≤ ∑ u ∈ F, ∑ u' ∈ (sub sys n u).toFinset, ∑ v' ∈ G.biUnion (fun v => (sub sys n v).toFinset),
          (if u' = v' then 0 else volume (u'.ivl sys.length ∩ v'.ivl sys.length ∩ J)) :=
        sum_biUnion_le' _ _ _
    _ ≤ ∑ u ∈ F, ∑ u' ∈ (sub sys n u).toFinset, ∑ v ∈ G, ∑ v' ∈ (sub sys n v).toFinset,
          ENNReal.ofReal (ncPair sys u' v') := by
        gcongr with u _ u' _
        exact (sum_biUnion_le' _ _ _).trans (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun v' _ =>
          term_le sys u' v' J)
    _ = ∑ u ∈ F, ∑ v ∈ G, ENNReal.ofReal (ncLen sys n (pairOf u v)) := by
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro v _
        exact sub_sum_ofReal sys hell hb hlen n u v

end Subtiles

section Kernel

variable {Node : Type*} [Fintype Node] [DecidableEq Node] (C : CompletePacket Label Node ℝ)

/-- The kernel link: surviving NC mass at level n is the level-n non-coincident length. -/
theorem ncLen_eq_survival (hell : ∀ a, 0 ≤ C.system.length a) :
    ∀ (n : ℕ) (i : C.NC), C.system.beta ^ n * C.mass i.val * C.ncKernel.survival () n i =
      ncLen C.system n (C.state i.val)
  | 0, i => by
    have hnc := i.property
    simp only [CompletePacket.coincidence, decide_eq_false_iff_not] at hnc
    have : ¬ ((C.state i.val).plusLabel = (C.state i.val).minusLabel ∧
        (C.state i.val).plusLeft = (C.state i.val).minusLeft) := by
      rintro ⟨h1, h2⟩
      exact hnc ⟨h1, by simp [separation, h2]⟩
    simp only [pow_zero, one_mul, ncLen, if_neg this]
    change C.mass i.val * 1 = _
    rw [mul_one]
    rfl
  | n+1, i => by
    have bp : 0 < C.system.beta := zero_lt_one.trans_le C.one_le_beta
    have mi := C.mass_positive i.val
    -- left side: Σ_j count(i,j) · β^n m_j surv_n(j)
    have lhs : C.system.beta ^ (n+1) * C.mass i.val * C.ncKernel.survival () (n+1) i =
        ∑ j : C.NC, (C.countMatrix i.val j.val : ℝ) * ncLen C.system n (C.state j.val) := by
      change C.system.beta ^ (n+1) * C.mass i.val *
          (∑ j : C.NC, C.neutralSurvival i j * C.ncKernel.survival () n j) = _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← ncLen_eq_survival hell n j]
      simp only [CompletePacket.neutralSurvival, survivalMatrix, CompletePacket.ncCountMatrix]
      field_simp
      ring
    rw [lhs]
    -- right side: children normalize to their targets; coincident targets contribute nothing
    have rhs : ncLen C.system (n+1) (C.state i.val) =
        ∑ v : Node, (C.countMatrix i.val v : ℝ) * ncLen C.system n (C.state v) := by
      simp only [ncLen]
      have step : (overlappingChildren C.system (C.state i.val)).map (fun e => ncLen C.system n e.2) =
          (C.targets i.val).map (fun v => ncLen C.system n (C.state v)) := by
        unfold CompletePacket.targets CompletePacket.children
        rw [List.map_map]
        apply List.map_congr_left
        intro e he
        simp only [Function.comp]
        rw [← C.child_normalises i.val e he, normalise_eq_translate, ncLen_translate]
      rw [step, ← CompletePacket.weighted_list_count]
      rfl
    rw [rhs]
    have split := Fintype.sum_subtype_add_sum_subtype (fun v => C.coincidence v = false)
      (fun v => (C.countMatrix i.val v : ℝ) * ncLen C.system n (C.state v))
    rw [← split]
    have coin : ∑ v : {v // ¬ C.coincidence v = false},
        (C.countMatrix i.val v.val : ℝ) * ncLen C.system n (C.state v.val) = 0 := by
      apply Finset.sum_eq_zero
      intro v _
      have hv := v.property
      simp only [Bool.not_eq_false, CompletePacket.coincidence, decide_eq_true_eq] at hv
      rw [ncLen_coincident C.system hell n _ hv.1 (by
        have := hv.2; simp only [separation, sub_eq_zero] at this; exact this.symm), mul_zero]
    rw [coin, add_zero]

end Kernel

end Foundations.Substitutions.Model

/-! ### The short-return reduction -/

namespace PisotSpec.SourceMassBudget.Packet

open Foundations.Substitutions.Model PairedOccurrenceEnumeration TranslateCover MeasureTheory Set

variable {Label V : Type*} [DecidableEq Label] [Fintype V] [DecidableEq V]
    (C : CompletePacket Label V ℝ)

/-- The plus and minus tiles of a packet state. -/
def plusTile (i : V) : PTile Label := ⟨(C.state i).plusLabel, (C.state i).plusLeft⟩
def minusTile (i : V) : PTile Label := ⟨(C.state i).minusLabel, (C.state i).minusLeft⟩

open Classical in
/-- Short-return reduction. Compare successive translates over the overlap interval of a seed `ω`: the
first family is ω's plus tile, the last its minus tile, every family is interior-disjoint and covers the
interval up to finitely many points, and every overlapping non-coincident pair of adjacent families is a
state of the short-return carrier. If every state of that carrier has a coincidence witness, no closed trap
is reachable from `ω`. -/
theorem short_return_reduction (seeds : Finset V) (lmin M : ℝ) (hl0 : 0 < lmin)
    (hl : ∀ a, lmin ≤ C.system.length a) (hM : ∀ i : C.NC, C.mass i.val ≤ M)
    (D : ℕ) (hD : 0 < D) (hq : lmin / (C.system.beta ^ D * M) ≤ 1)
    (wit : ∀ s : live C seeds, ∃ d ≤ D, C.CoincidenceWitness d s.val)
    (ω : C.NC) (m : ℕ) (F : ℕ → Finset (PTile Label))
    (hF0 : F 0 = {plusTile C ω.val}) (hFm : F m = {minusTile C ω.val})
    (disj : ∀ i ∈ Finset.range (m+1), TileDisjoint C.system.length (F i))
    (cov : ∀ i ∈ Finset.range (m+1), CoversFin C.system (F i)
      (Ioo (max (plusTile C ω.val).left (minusTile C ω.val).left)
        (min ((plusTile C ω.val).left + C.system.length (plusTile C ω.val).label)
          ((minusTile C ω.val).left + C.system.length (minusTile C ω.val).label))))
    (adjacent : ∀ i < m, ∀ u ∈ F i, ∀ v ∈ F (i+1), InteriorOverlap C.system (pairOf u v) → u ≠ v →
      ∃ s : live C seeds, C.state s.val.val = normalise (pairOf u v)) :
    ¬ ReachesTrap C ω := by
  set sys := C.system
  have hell : ∀ a, 0 < sys.length a := C.length_positive
  have hb : 0 < sys.beta := zero_lt_one.trans_le C.one_le_beta
  have hlen : ∀ a, wordLength sys.length (sys.word a) = sys.beta * sys.length a := C.substitution_length
  -- the good adjacent pairs, indexed by (i, (u, v))
  let S0 : Finset (Σ _ : ℕ, PTile Label × PTile Label) := (Finset.range m).sigma fun i =>
    ((F i) ×ˢ (F (i+1))).filter fun uv => InteriorOverlap sys (pairOf uv.1 uv.2) ∧ uv.1 ≠ uv.2
  have good : ∀ x ∈ S0, ∃ s : live C seeds, C.state s.val.val = normalise (pairOf x.2.1 x.2.2) := by
    intro x hx
    simp only [S0, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_product] at hx
    exact adjacent x.1 hx.1 _ hx.2.1.1 _ hx.2.1.2 hx.2.2.1 hx.2.2.2
  let cover : S0 → live C seeds := fun x => Classical.choose (good x.val x.property)
  have hcover : ∀ x : S0, C.state (cover x).val.val = normalise (pairOf x.val.2.1 x.val.2.2) :=
    fun x => Classical.choose_spec (good x.val x.property)
  apply no_trap_of_covering C seeds lmin M hl0 hl hM D hD hq wit ω S0.attach cover
    (fun x => C.mass (cover x).val.val) (fun x => (C.mass_positive _).le)
  intro n
  have bn : 0 < sys.beta ^ n := pow_pos (by linarith) n
  -- level-n non-coincident length of a pair of adjacent tiles, through the kernel
  have pairLen : ∀ x : S0, ncLen sys n (pairOf x.val.2.1 x.val.2.2) =
      sys.beta ^ n * C.mass (cover x).val.val * C.ncKernel.survival () n (cover x).val := by
    intro x
    rw [ncLen_eq_survival C (fun a => (hell a).le) n (cover x).val, hcover x, normalise_eq_translate,
      ncLen_translate]
  -- the chain inequality at level n
  set J := Ioo (sys.beta ^ n * max (plusTile C ω.val).left (minusTile C ω.val).left)
    (sys.beta ^ n * min ((plusTile C ω.val).left + sys.length (plusTile C ω.val).label)
      ((minusTile C ω.val).left + sys.length (minusTile C ω.val).label)) with hJ
  have chain := chain_ncMass_le sys.length (fun i => subFamily sys n (F i)) m J measurableSet_Ioo
    (subFamily_disjoint sys hell hb hlen n _ (disj 0 (by simp)))
    (subFamily_disjoint sys hell hb hlen n _ (disj m (by simp)))
    (fun i hi => (subFamily_covers sys hb hlen n (F i) _ _ (cov i hi)).covers)
  rw [hF0, hFm, end_ncMass sys hell hb hlen n] at chain
  have adj := fun i => adjacent_ncMass_le sys hell hb hlen n (F i) (F (i+1)) J
  have total : ENNReal.ofReal (ncLen sys n (pairOf (plusTile C ω.val) (minusTile C ω.val))) ≤
      ∑ x ∈ S0.attach, ENNReal.ofReal (sys.beta ^ n * C.mass (cover x).val.val *
        C.ncKernel.survival () n (cover x).val) := by
    refine chain.trans ((Finset.sum_le_sum fun i _ => adj i).trans (le_of_eq ?_))
    calc ∑ i ∈ Finset.range m, ∑ u ∈ F i, ∑ v ∈ F (i+1), ENNReal.ofReal (ncLen sys n (pairOf u v))
        = ∑ x ∈ S0, ENNReal.ofReal (ncLen sys n (pairOf x.2.1 x.2.2)) := by
          rw [Finset.sum_sigma]
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.sum_product' (f := fun u v => ENNReal.ofReal (ncLen sys n (pairOf u v))),
            ← Finset.sum_filter_add_sum_filter_not (F i ×ˢ F (i+1))
              (fun uv => InteriorOverlap sys (pairOf uv.1 uv.2) ∧ uv.1 ≠ uv.2)]
          have zero : ∑ uv ∈ (F i ×ˢ F (i+1)).filter
              (fun uv => ¬ (InteriorOverlap sys (pairOf uv.1 uv.2) ∧ uv.1 ≠ uv.2)),
              ENNReal.ofReal (ncLen sys n (pairOf uv.1 uv.2)) = 0 := by
            apply Finset.sum_eq_zero
            intro uv huv
            simp only [Finset.mem_filter, not_and_or, not_not] at huv
            rcases huv.2 with h | h
            · rw [ncLen_separated sys (fun a => (hell a).le) (by linarith) hlen n _ h, ENNReal.ofReal_zero]
            · rw [h, ncLen_coincident sys (fun a => (hell a).le) n _ rfl rfl, ENNReal.ofReal_zero]
          rw [zero, add_zero]
      _ = ∑ x ∈ S0.attach, ENNReal.ofReal (ncLen sys n (pairOf x.val.2.1 x.val.2.2)) :=
          (Finset.sum_attach S0 (fun x => ENNReal.ofReal (ncLen sys n (pairOf x.2.1 x.2.2)))).symm
      _ = _ := Finset.sum_congr rfl fun x _ => by rw [pairLen x]
  have hω : C.state ω.val = pairOf (plusTile C ω.val) (minusTile C ω.val) := rfl
  rw [← hω, ← ncLen_eq_survival C (fun a => (hell a).le) n ω] at total
  have nonneg : ∀ x : S0, 0 ≤ sys.beta ^ n * C.mass (cover x).val.val * C.ncKernel.survival () n (cover x).val :=
    fun x => mul_nonneg (mul_nonneg bn.le (C.mass_positive _).le) (C.ncKernel.survival_nonneg () n _)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => nonneg x),
    ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun x _ => nonneg x)] at total
  have scaled : sys.beta ^ n * (C.mass ω.val * C.ncKernel.survival () n ω) ≤
      sys.beta ^ n * ∑ x ∈ S0.attach, C.mass (cover x).val.val * C.ncKernel.survival () n (cover x).val := by
    rw [Finset.mul_sum]
    convert total using 1
    · ring
    · apply Finset.sum_congr rfl; intro x _; ring
  exact le_of_mul_le_mul_left scaled bn

end PisotSpec.SourceMassBudget.Packet

/-! ### The tiling fact: successive translates inside one supertile -/

namespace TranslateCover

open PairedOccurrenceEnumeration

variable {Label : Type*} (sys : SubstitutionData Label ℝ)

theorem mem_sub_succ' : ∀ (n : ℕ) (t u : PTile Label),
    u ∈ sub sys (n+1) t ↔ ∃ w ∈ sub sys n t, u ∈ kids sys w
  | 0, t, u => by simp [sub]
  | n+1, t, u => by
    have h1 : sub sys (n+1+1) t = (kids sys t).flatMap (sub sys (n+1)) := rfl
    have h2 : sub sys (n+1) t = (kids sys t).flatMap (sub sys n) := rfl
    rw [h1, List.mem_flatMap, h2]
    simp only [List.mem_flatMap]
    constructor
    · rintro ⟨c, hc, hu⟩
      obtain ⟨w, hw, hu'⟩ := (mem_sub_succ' n c u).mp hu
      exact ⟨w, ⟨c, hc, hw⟩, hu'⟩
    · rintro ⟨w, ⟨c, hc, hw⟩, hu⟩
      exact ⟨c, hc, (mem_sub_succ' n c u).mpr ⟨w, hw, hu⟩⟩

/-- The tiles of the supertile σ^k(r) (placed at 0) are the level-`k` subtiles of `r`. -/
theorem inSupertile_iff (r : Label) : ∀ (k : ℕ) (a : Label) (x : ℝ),
    InSupertile sys r k a x ↔ (⟨a, x⟩ : PTile Label) ∈ sub sys k ⟨r, 0⟩
  | 0, a, x => by
    constructor
    · intro h; cases h; simp [sub]
    · intro h
      simp only [sub, List.mem_singleton, PTile.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact InSupertile.root
  | k+1, a, x => by
    rw [mem_sub_succ']
    constructor
    · intro h
      cases h with
      | child _ A _ X j hA parent =>
        refine ⟨⟨A, X⟩, (inSupertile_iff r k A X).mp parent, ?_⟩
        have jlt : j < (sys.word A).length := by
          by_contra hj; push Not at hj; rw [List.getElem?_eq_none hj] at hA; simp at hA
        rw [List.getElem?_eq_getElem jlt, Option.some.injEq] at hA
        exact (mem_layout sys _ _ _).mpr ⟨j, jlt, by simp [hA]⟩
    · rintro ⟨⟨A, X⟩, hw, hu⟩
      obtain ⟨j, hj, he⟩ := (mem_layout sys _ _ _).mp hu
      simp only [PTile.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact InSupertile.child k A _ X j (List.getElem?_eq_getElem hj) ((inSupertile_iff r k A X).mpr hw)

end TranslateCover

namespace TranslateCover

open PairedOccurrenceEnumeration Set

variable {Label : Type*} (sys : SubstitutionData Label ℝ)

/-- A placed tile translated by `-d`. -/
def PTile.shift (t : PTile Label) (d : ℝ) : PTile Label := ⟨t.label, t.left - d⟩

open Classical in
/-- A supertile's tiles, translated by `-d`. -/
noncomputable def shiftedFamily (K : ℕ) (r : Label) (d : ℝ) : Finset (PTile Label) :=
  ((sub sys K ⟨r, 0⟩).map (PTile.shift · d)).toFinset

variable (hell : ∀ a, 0 < sys.length a) (hb : 0 < sys.beta)
    (hlen : ∀ a, wordLength sys.length (sys.word a) = sys.beta * sys.length a)

include hell hb hlen in
theorem shiftedFamily_disjoint (K : ℕ) (r : Label) (d : ℝ) :
    TileDisjoint sys.length (shiftedFamily sys K r d) := by
  classical
  intro u hu v hv huv
  simp only [shiftedFamily, List.mem_toFinset, List.mem_map] at hu hv
  obtain ⟨u0, hu0, rfl⟩ := hu
  obtain ⟨v0, hv0, rfl⟩ := hv
  have h0 : u0 ≠ v0 := fun h => huv (by rw [h])
  rcases pairwise_or (sub_sorted sys hell hb hlen K ⟨r, 0⟩) hu0 hv0 h0 with h | h
  · apply before_disjoint sys
    unfold Before at h ⊢; simp only [PTile.shift]; linarith
  · apply (before_disjoint sys _).symm
    unfold Before at h ⊢; simp only [PTile.shift]; linarith

include hlen in
theorem shiftedFamily_covers (K : ℕ) (r : Label) (d : ℝ) (J : Set ℝ)
    (hJ : J ⊆ Ioo (-d) (sys.beta ^ K * sys.length r - d)) :
    CoversFin sys (shiftedFamily sys K r d) J := by
  classical
  have hchain := sub_chain sys hlen K ⟨r, 0⟩
  simp only [mul_zero, zero_add] at hchain
  apply ((List.finite_toSet ((sub sys K ⟨r, 0⟩).map PTile.left)).image (fun z => z - d)).subset
  rintro t ⟨htJ, hnot⟩
  have hin : t + d ∈ Ioo (0 : ℝ) (sys.beta ^ K * sys.length r) := by
    obtain ⟨h1, h2⟩ := hJ htJ
    exact ⟨by linarith, by linarith⟩
  have hnot' : t + d ∉ ⋃ u ∈ sub sys K ⟨r, 0⟩, u.ivl sys.length := by
    intro hm
    apply hnot
    simp only [mem_iUnion, exists_prop] at hm ⊢
    obtain ⟨u, hu, ⟨h1, h2⟩⟩ := hm
    refine ⟨PTile.shift u d, ?_, ?_⟩
    · simp only [shiftedFamily, List.mem_toFinset, List.mem_map]; exact ⟨u, hu, rfl⟩
    · simp only [PTile.ivl, PTile.shift, mem_Ioo]; constructor <;> linarith
  obtain ⟨u, hu, hleft⟩ := chain_cover sys _ _ _ hchain ⟨hin, hnot'⟩
  refine ⟨u.left, ?_, by simp only; linarith⟩
  simp only [List.coe_toFinset, List.mem_map, mem_setOf_eq, List.mem_toFinset]
  exact ⟨u, hu, rfl⟩

end TranslateCover

namespace PisotSpec.SourceMassBudget.Packet

open Foundations.Substitutions.Model PairedOccurrenceEnumeration TranslateCover Set

variable {Label V : Type*} [DecidableEq Label] [Fintype V] [DecidableEq V]
    (C : CompletePacket Label V ℝ)

theorem normalise_translate' (c : ℝ) (s : PairState Label ℝ) :
    normalise (PairedOccurrenceEnumeration.translate c s) = normalise s := by
  simp [normalise, PairedOccurrenceEnumeration.translate, separation]

/-- A gap between consecutive occurrences of the label `c` in the supertile σ^K(r): a short return. -/
def GapReturn (K : ℕ) (r c : Label) (g : ℝ) : Prop :=
  ∃ x, InSupertile C.system r K c x ∧ InSupertile C.system r K c (x + g) ∧ 0 < g ∧
    ∀ z, InSupertile C.system r K c z → ¬ (x < z ∧ z < x + g)

open Classical in
/-- The tiling fact. In one supertile σ^K(r) take the seed's two tiles (a at P_a, b at P_b) and the consecutive
occurrences q₀ < … < q_m of a label c spanning the return y = q_m − q₀. The successive translates of the
supertile by q_i − q₀ give the families of `short_return_reduction`; their adjacent overlaps are overlaps of
two supertile tiles at a short return (a gap between consecutive c's). If the short-return carrier contains
those overlaps and every carrier state has a coincidence witness, no closed trap is reachable from the seed. -/
theorem short_return_tiling (seeds : Finset V) (lmin M : ℝ) (hl0 : 0 < lmin)
    (hl : ∀ a, lmin ≤ C.system.length a) (hM : ∀ i : C.NC, C.mass i.val ≤ M)
    (D : ℕ) (hD : 0 < D) (hq : lmin / (C.system.beta ^ D * M) ≤ 1)
    (wit : ∀ s : live C seeds, ∃ d ≤ D, C.CoincidenceWitness d s.val)
    (K : ℕ) (r a b c : Label) (Pa Pb : ℝ)
    (ha : InSupertile C.system r K a Pa) (hbt : InSupertile C.system r K b Pb)
    (m : ℕ) (hm : 0 < m) (q : ℕ → ℝ) (hc : ∀ i ≤ m, InSupertile C.system r K c (q i))
    (strict : ∀ i < m, q i < q (i+1))
    (consecutive : ∀ i < m, ∀ z, InSupertile C.system r K c z → ¬ (q i < z ∧ z < q (i+1)))
    (ω : C.NC) (hω : C.state ω.val = normalise (pairOf ⟨a, Pa⟩ ⟨b, Pb - (q m - q 0)⟩))
    (carrier : ∀ g, GapReturn C K r c g → ∀ u0 ∈ sub C.system K ⟨r, 0⟩, ∀ v0 ∈ sub C.system K ⟨r, 0⟩,
      InteriorOverlap C.system (pairOf u0 (PTile.shift v0 g)) → u0 ≠ PTile.shift v0 g →
      ∃ s : live C seeds, C.state s.val.val = normalise (pairOf u0 (PTile.shift v0 g))) :
    ¬ ReachesTrap C ω := by
  set sys := C.system with hsys
  have hell : ∀ a, 0 < sys.length a := C.length_positive
  have hb : 0 < sys.beta := zero_lt_one.trans_le C.one_le_beta
  have hlen : ∀ a, wordLength sys.length (sys.word a) = sys.beta * sys.length a := C.substitution_length
  have haP : (⟨a, Pa⟩ : PTile Label) ∈ sub sys K ⟨r, 0⟩ := (inSupertile_iff sys r K a Pa).mp ha
  have hbP : (⟨b, Pb⟩ : PTile Label) ∈ sub sys K ⟨r, 0⟩ := (inSupertile_iff sys r K b Pb).mp hbt
  -- the shifts s_i = q_i − q_0 lie in [0, y]
  have up : ∀ i k, i + k ≤ m → q i ≤ q (i + k) := by
    intro i k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih => intro h; exact (ih (by omega)).trans (strict (i + k) (by omega)).le
  set y := q m - q 0 with hy
  have s0 : ∀ i ≤ m, 0 ≤ q i - q 0 := fun i hi => by have := up 0 i (by omega); simp at this; linarith
  have sy : ∀ i ≤ m, q i - q 0 ≤ y := fun i hi => by
    have := up i (m - i) (by omega); rw [show i + (m - i) = m by omega] at this; rw [hy]; linarith
  set x := Pb - y - Pa with hx
  let Fam : ℕ → Finset (PTile Label) := fun i =>
    if i = 0 then {⟨a, 0⟩} else if i = m then {⟨b, x⟩} else shiftedFamily sys K r (Pa + (q i - q 0))
  have plusEq : plusTile C ω.val = ⟨a, 0⟩ := by
    simp only [plusTile, hω, normalise, pairOf]
  have minusEq : minusTile C ω.val = ⟨b, x⟩ := by
    simp only [minusTile, hω, normalise, pairOf, separation, hx]
  -- supertile tiles lie in [0, β^K ℓ_r]
  obtain ⟨pa0, _⟩ := sub_inside sys hell hb hlen K ⟨r, 0⟩ ⟨a, Pa⟩ haP
  obtain ⟨_, pb1⟩ := sub_inside sys hell hb hlen K ⟨r, 0⟩ ⟨b, Pb⟩ hbP
  simp only [mul_zero, zero_add] at pa0 pb1
  -- every tile of a family is a shifted supertile tile
  have rep : ∀ i ≤ m, ∀ u ∈ Fam i, ∃ u0 ∈ sub sys K ⟨r, 0⟩, u = PTile.shift u0 (Pa + (q i - q 0)) := by
    intro i hi u hu
    simp only [Fam] at hu
    split_ifs at hu with h0 hmi
    · rw [Finset.mem_singleton] at hu
      subst hu h0
      exact ⟨⟨a, Pa⟩, haP, by simp [PTile.shift]⟩
    · rw [Finset.mem_singleton] at hu
      subst hu hmi
      exact ⟨⟨b, Pb⟩, hbP, by simp only [PTile.shift, PTile.mk.injEq, true_and, hx, hy]; ring⟩
    · simp only [shiftedFamily, List.mem_toFinset, List.mem_map] at hu
      obtain ⟨u0, hu0, rfl⟩ := hu
      exact ⟨u0, hu0, rfl⟩
  apply short_return_reduction C seeds lmin M hl0 hl hM D hD hq wit ω m Fam
  · simp [Fam, plusEq]
  · simp [Fam, hm.ne', minusEq]
  · -- disjointness
    intro i _
    simp only [Fam]
    split_ifs
    · intro u hu v hv huv; rw [Finset.mem_singleton] at hu hv; exact absurd (hu.trans hv.symm) huv
    · intro u hu v hv huv; rw [Finset.mem_singleton] at hu hv; exact absurd (hu.trans hv.symm) huv
    · exact shiftedFamily_disjoint sys hell hb hlen K r _
  · -- coverage of the seed's overlap interval
    intro i hi
    have hi' : i ≤ m := by simpa [Nat.lt_succ_iff] using hi
    rw [plusEq, minusEq]
    simp only [zero_add]
    simp only [Fam]
    split_ifs with h0 hmi
    · apply (Set.finite_empty).subset
      rintro t ⟨⟨t1, t2⟩, hnot⟩
      apply hnot
      simp only [Finset.mem_singleton, iUnion_iUnion_eq_left, PTile.ivl, zero_add, mem_Ioo]
      exact ⟨(le_max_left _ _).trans_lt t1, t2.trans_le (min_le_left _ _)⟩
    · apply (Set.finite_empty).subset
      rintro t ⟨⟨t1, t2⟩, hnot⟩
      apply hnot
      simp only [Finset.mem_singleton, iUnion_iUnion_eq_left, PTile.ivl, mem_Ioo]
      exact ⟨(le_max_right _ _).trans_lt t1, t2.trans_le (min_le_right _ _)⟩
    · apply shiftedFamily_covers sys hlen K r _ _
      rintro t ⟨t1, t2⟩
      have hs0 := s0 i hi'
      have hsy := sy i hi'
      have tpos : 0 < t := (le_max_left _ _).trans_lt t1
      have tup : t < x + sys.length b := t2.trans_le (min_le_right _ _)
      constructor
      · linarith
      · rw [hx] at tup; linarith
  · -- adjacent overlaps are carrier states
    intro i hi u hu v hv hov hne
    obtain ⟨u0, hu0, rfl⟩ := rep i hi.le u hu
    obtain ⟨v0, hv0, rfl⟩ := rep (i+1) hi v hv
    set g := q (i+1) - q i with hg
    have gap : GapReturn C K r c g := ⟨q i, hc i hi.le, by rw [hg]; simpa using hc (i+1) hi,
      by rw [hg]; linarith [strict i hi], fun z hz => by rw [hg]; simpa using consecutive i hi z hz⟩
    have htrans : pairOf (PTile.shift u0 (Pa + (q i - q 0))) (PTile.shift v0 (Pa + (q (i+1) - q 0))) =
        PairedOccurrenceEnumeration.translate (-(Pa + (q i - q 0))) (pairOf u0 (PTile.shift v0 g)) := by
      simp only [pairOf, PTile.shift, PairedOccurrenceEnumeration.translate, PairState.mk.injEq, true_and, hg]
      constructor <;> ring
    rw [htrans] at hov ⊢
    rw [translate_overlap_iff] at hov
    have hne' : u0 ≠ PTile.shift v0 g := by
      intro h; apply hne
      rw [h]
      simp only [PTile.shift, PTile.mk.injEq, true_and, hg]
      ring
    obtain ⟨s, hs⟩ := carrier g gap u0 hu0 v0 hv0 hov hne'
    exact ⟨s, by rw [hs, normalise_translate']⟩

end PisotSpec.SourceMassBudget.Packet

/-! ### Gaps between consecutive occurrences are short -/

namespace TranslateCover

open PairedOccurrenceEnumeration

variable {Label : Type*} (sys : SubstitutionData Label ℝ)

/-- Subdivision composes: a level-(n+m) subtile is a level-n subtile of a level-m subtile. -/
theorem mem_sub_add : ∀ (n m : ℕ) (t u : PTile Label),
    u ∈ sub sys (n + m) t ↔ ∃ w ∈ sub sys m t, u ∈ sub sys n w
  | 0, m, t, u => by simp [sub]
  | n+1, m, t, u => by
    rw [show n + 1 + m = (n + m) + 1 by omega, mem_sub_succ']
    simp only [mem_sub_add n m]
    constructor
    · rintro ⟨w', ⟨w, hw, hw'⟩, hu⟩; exact ⟨w, hw, (mem_sub_succ' sys n w u).mpr ⟨w', hw', hu⟩⟩
    · rintro ⟨w, hw, hu⟩
      obtain ⟨w', hw', hu'⟩ := (mem_sub_succ' sys n w u).mp hu
      exact ⟨w', ⟨w, hw, hw'⟩, hu'⟩

theorem layout_translate : ∀ (w : List Label) (x d : ℝ),
    layout sys w (x + d) = (layout sys w x).map fun u => ⟨u.label, u.left + d⟩
  | [], _, _ => rfl
  | a :: w, x, d => by
    simp only [layout, List.map_cons, List.cons.injEq, true_and]
    rw [show x + d + sys.length a = (x + sys.length a) + d by ring]
    exact layout_translate w _ d

/-- Translating a tile translates its level-`n` subtiles by βⁿ times as much. -/
theorem sub_translate : ∀ (n : ℕ) (Z : Label) (X d : ℝ) (u : PTile Label),
    u ∈ sub sys n ⟨Z, X⟩ → (⟨u.label, u.left + sys.beta ^ n * d⟩ : PTile Label) ∈ sub sys n ⟨Z, X + d⟩
  | 0, Z, X, d, u, hu => by
    simp only [sub, List.mem_singleton] at hu ⊢
    subst hu; simp
  | n+1, Z, X, d, u, hu => by
    simp only [sub, List.mem_flatMap] at hu ⊢
    obtain ⟨c, hc, huc⟩ := hu
    refine ⟨⟨c.label, c.left + sys.beta * d⟩, ?_, ?_⟩
    · unfold kids at hc ⊢
      rw [show sys.beta * (X + d) = sys.beta * X + sys.beta * d by ring, layout_translate]
      exact List.mem_map.mpr ⟨c, hc, rfl⟩
    · have := sub_translate n c.label c.left (sys.beta * d) u huc
      rw [show sys.beta ^ (n+1) * d = sys.beta ^ n * (sys.beta * d) by ring]
      exact this

/-- In a contiguous chain, a tile ending before the end is followed by a tile starting where it ends. -/
theorem chain_next : ∀ (l : List (PTile Label)) (a b : ℝ), Chain sys l a b → ∀ u ∈ l,
    u.left + sys.length u.label ≠ b → ∃ v ∈ l, v.left = u.left + sys.length u.label
  | [], _, _, _, u, hu, _ => absurd hu List.not_mem_nil
  | w :: l, a, b, ⟨h1, h2⟩, u, hu, hne => by
    rcases List.mem_cons.mp hu with rfl | hu'
    · cases l with
      | nil => exact absurd h2 hne
      | cons v l' => exact ⟨v, by simp, h2.1⟩
    · obtain ⟨v, hv, hvl⟩ := chain_next l _ b h2 u hu' hne
      exact ⟨v, List.mem_cons_of_mem w hv, hvl⟩

variable (hell : ∀ a, 0 < sys.length a) (hb : 0 < sys.beta)
    (hlen : ∀ a, wordLength sys.length (sys.word a) = sys.beta * sys.length a)

include hell hb hlen in
/-- Gaps between consecutive occurrences of a label in a supertile are at most 2 β^p ℓ_max, when every
level-p supertile σ^p(Z) contains that label. -/
theorem gap_le (K p : ℕ) (hp : p ≤ K) (r c : Label) (Lmax : ℝ) (hL : ∀ Z, sys.length Z ≤ Lmax)
    (every : ∀ Z, ∃ x, InSupertile sys Z p c x)
    (x g : ℝ) (hx : InSupertile sys r K c x) (hxg : InSupertile sys r K c (x + g))
    (none : ∀ z, InSupertile sys r K c z → ¬ (x < z ∧ z < x + g)) (hg : 0 < g) :
    g ≤ 2 * sys.beta ^ p * Lmax := by
  have bp : 0 < sys.beta ^ p := pow_pos (by linarith) p
  have hcx := (inSupertile_iff sys r K c x).mp hx
  have hcxg := (inSupertile_iff sys r K c (x + g)).mp hxg
  rw [show K = p + (K - p) by omega] at hcx hcxg
  -- the level-(K−p) tile Z1 at X1 whose block holds the occurrence at x
  obtain ⟨⟨Z1, X1⟩, hZ1, hxB⟩ := (mem_sub_add sys p (K - p) _ _).mp hcx
  obtain ⟨b1, b2⟩ := sub_inside sys hell hb hlen p ⟨Z1, X1⟩ ⟨c, x⟩ hxB
  simp only at b1 b2
  set E := X1 + sys.length Z1 with hE
  by_cases inside : x + g < sys.beta ^ p * E
  · have := hL Z1
    have : sys.beta ^ p * sys.length Z1 ≤ sys.beta ^ p * Lmax := mul_le_mul_of_nonneg_left this bp.le
    linear_combination inside + 2 * b1 + 2 * this + b2 + hell c + 2 * sys.beta ^ p * hE
  · push Not at inside
    -- a level-(K−p) tile starts at E: otherwise E is the end of the supertile and x + g lies past it
    have hchain := sub_chain sys hlen (K - p) ⟨r, 0⟩
    simp only [mul_zero, zero_add] at hchain
    have hnext : ∃ v ∈ sub sys (K - p) ⟨r, 0⟩, v.left = E := by
      by_cases hend : E = sys.beta ^ (K - p) * sys.length r
      · exfalso
        obtain ⟨⟨W, Y⟩, _, hxgB⟩ := (mem_sub_add sys p (K - p) _ _).mp hcxg
        obtain ⟨_, e2⟩ := sub_inside sys hell hb hlen (p + (K - p)) ⟨r, 0⟩ ⟨c, x + g⟩ hcxg
        simp only [mul_zero, zero_add] at e2
        have : sys.beta ^ (p + (K - p)) * sys.length r = sys.beta ^ p * E := by rw [hend, pow_add]; ring
        exact lt_irrefl (0:ℝ) (by linear_combination e2 + this + inside + hell c)
      · exact chain_next sys _ _ _ hchain ⟨Z1, X1⟩ hZ1 hend
    obtain ⟨⟨Z2, X2⟩, hZ2, hX2⟩ := hnext
    simp only at hX2
    -- the block of Z2 contains an occurrence w
    obtain ⟨x0, hx0⟩ := every Z2
    have hw0 := (inSupertile_iff sys Z2 p c x0).mp hx0
    have hw := sub_translate sys p Z2 0 X2 ⟨c, x0⟩ hw0
    simp only [zero_add] at hw
    set w := x0 + sys.beta ^ p * X2
    obtain ⟨w1, w2⟩ := sub_inside sys hell hb hlen p ⟨Z2, X2⟩ ⟨c, w⟩ hw
    simp only at w1 w2
    -- w is an occurrence of the supertile, strictly after x
    have hwK : InSupertile sys r K c w := by
      rw [inSupertile_iff, show K = p + (K - p) by omega, mem_sub_add]
      exact ⟨⟨Z2, X2⟩, hZ2, hw⟩
    have wx : x < w := by rw [hX2] at w1; linear_combination b2 + w1 + hell c
    have wg : x + g ≤ w := by
      by_contra h; push Not at h; exact none w hwK ⟨wx, h⟩
    have := hL Z1
    have := hL Z2
    rw [hX2] at w2
    have e1 : sys.beta ^ p * (E + sys.length Z2) = sys.beta ^ p * X1 + sys.beta ^ p * sys.length Z1 +
        sys.beta ^ p * sys.length Z2 := by rw [hE]; ring
    have m1 : sys.beta ^ p * sys.length Z1 ≤ sys.beta ^ p * Lmax := mul_le_mul_of_nonneg_left (hL Z1) bp.le
    have m2 : sys.beta ^ p * sys.length Z2 ≤ sys.beta ^ p * Lmax := mul_le_mul_of_nonneg_left (hL Z2) bp.le
    linear_combination wg + w2 + e1 + m1 + m2 + b1 + hell c

end TranslateCover

/-! ### The consecutive-gap chain of an arbitrary return -/

namespace PisotSpec.SourceMassBudget.Packet

open Foundations.Substitutions.Model PairedOccurrenceEnumeration TranslateCover Set

variable {Label V : Type*} [DecidableEq Label] [Fintype V] [DecidableEq V]
    (C : CompletePacket Label V ℝ)

open Classical in
/-- Every return-licensed seed. A return y is witnessed by two occurrences of a label c at Q and Q + y in a
supertile σ^K(r) that also holds the seed's tiles. The occurrences of c between them, in the supertile's order,
form the consecutive-gap chain of `short_return_tiling`. Hence: if the short-return carrier contains the
gap-licensed overlaps and every carrier state has a coincidence witness, no closed trap is reachable from the
seed. -/
theorem return_seed_no_trap (seeds : Finset V) (lmin M : ℝ) (hl0 : 0 < lmin)
    (hl : ∀ a, lmin ≤ C.system.length a) (hM : ∀ i : C.NC, C.mass i.val ≤ M)
    (D : ℕ) (hD : 0 < D) (hq : lmin / (C.system.beta ^ D * M) ≤ 1)
    (wit : ∀ s : live C seeds, ∃ d ≤ D, C.CoincidenceWitness d s.val)
    (K : ℕ) (r a b c : Label) (Pa Pb Q y : ℝ) (hy : 0 < y)
    (ha : InSupertile C.system r K a Pa) (hbt : InSupertile C.system r K b Pb)
    (hQ : InSupertile C.system r K c Q) (hQy : InSupertile C.system r K c (Q + y))
    (ω : C.NC) (hω : C.state ω.val = normalise (pairOf ⟨a, Pa⟩ ⟨b, Pb - y⟩))
    (carrier : ∀ g, GapReturn C K r c g → ∀ u0 ∈ sub C.system K ⟨r, 0⟩, ∀ v0 ∈ sub C.system K ⟨r, 0⟩,
      InteriorOverlap C.system (pairOf u0 (PTile.shift v0 g)) → u0 ≠ PTile.shift v0 g →
      ∃ s : live C seeds, C.state s.val.val = normalise (pairOf u0 (PTile.shift v0 g))) :
    ¬ ReachesTrap C ω := by
  set sys := C.system
  have hell : ∀ a, 0 < sys.length a := C.length_positive
  have hb : 0 < sys.beta := zero_lt_one.trans_le C.one_le_beta
  have hlen : ∀ a, wordLength sys.length (sys.word a) = sys.beta * sys.length a := C.substitution_length
  set P := sub sys K ⟨r, 0⟩ with hP
  -- the positions of the occurrences of c in [Q, Q + y], in increasing order
  set cs := (P.filter fun u => decide (u.label = c ∧ Q ≤ u.left ∧ u.left ≤ Q + y)).map PTile.left with hcs
  have sorted : cs.Pairwise (· < ·) := by
    rw [hcs, List.pairwise_map]
    apply (List.Pairwise.filter _ (sub_sorted sys hell hb hlen K ⟨r, 0⟩)).imp
    intro u v h; unfold Before at h; linarith [hell u.label]
  have memcs : ∀ z, z ∈ cs ↔ InSupertile sys r K c z ∧ Q ≤ z ∧ z ≤ Q + y := by
    intro z
    simp only [hcs, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨u, ⟨hu, hlab, h1, h2⟩, rfl⟩
      refine ⟨(inSupertile_iff sys r K c u.left).mpr ?_, h1, h2⟩
      rw [← hlab]; exact hu
    · rintro ⟨hz, h1, h2⟩
      exact ⟨⟨c, z⟩, ⟨(inSupertile_iff sys r K c z).mp hz, rfl, h1, h2⟩, rfl⟩
  have Qin : Q ∈ cs := (memcs Q).mpr ⟨hQ, le_rfl, by linarith⟩
  have Qyin : Q + y ∈ cs := (memcs (Q + y)).mpr ⟨hQy, by linarith, le_rfl⟩
  have slt : cs.SortedLT := List.sortedLT_iff_pairwise.mpr sorted
  have smono := slt.strictMono_get
  -- index of an element, and its order
  have idx : ∀ z ∈ cs, ∃ k : Fin cs.length, cs.get k = z := fun z hz => List.get_of_mem hz
  have len2 : 2 ≤ cs.length := by
    obtain ⟨k1, hk1⟩ := idx Q Qin
    obtain ⟨k2, hk2⟩ := idx (Q + y) Qyin
    have : k1 ≠ k2 := fun h => by rw [h] at hk1; linarith
    have := Fin.val_ne_of_ne this
    omega
  set m := cs.length - 1 with hm
  have mpos : 0 < m := by omega
  let q : ℕ → ℝ := fun i => cs.getD i 0
  have qget : ∀ (i : ℕ) (hi : i < cs.length), q i = cs.get ⟨i, hi⟩ := by
    intro i hi
    show cs.getD i 0 = cs.get ⟨i, hi⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  have bounds : ∀ (i : ℕ) (hi : i < cs.length), Q ≤ q i ∧ q i ≤ Q + y := by
    intro i hi
    have := (memcs (q i)).mp (by rw [qget i hi]; exact List.get_mem _ _)
    exact ⟨this.2.1, this.2.2⟩
  -- first and last
  have q0 : q 0 = Q := by
    obtain ⟨k, hk⟩ := idx Q Qin
    have h0 : q 0 ≤ Q := by
      rw [qget 0 (by omega)]
      exact (smono.monotone (show (⟨0, by omega⟩ : Fin cs.length) ≤ k from
        Fin.mk_le_mk.mpr (Nat.zero_le _))).trans hk.le
    linarith [(bounds 0 (by omega)).1]
  have qm : q m = Q + y := by
    obtain ⟨k, hk⟩ := idx (Q + y) Qyin
    have h1 : Q + y ≤ q m := by
      rw [qget m (by omega)]
      exact hk.symm.le.trans (smono.monotone (show k ≤ ⟨m, by omega⟩ from Fin.mk_le_mk.mpr (by omega)))
    linarith [(bounds m (by omega)).2]
  have strict : ∀ i < m, q i < q (i+1) := by
    intro i hi
    rw [qget i (by omega), qget (i+1) (by omega)]
    exact smono (Fin.mk_lt_mk.mpr (by omega))
  have hc : ∀ i ≤ m, InSupertile sys r K c (q i) := by
    intro i hi
    exact ((memcs (q i)).mp (by rw [qget i (by omega)]; exact List.get_mem _ _)).1
  have consecutive : ∀ i < m, ∀ z, InSupertile sys r K c z → ¬ (q i < z ∧ z < q (i+1)) := by
    rintro i hi z hz ⟨h1, h2⟩
    have zin : z ∈ cs := (memcs z).mpr ⟨hz, by linarith [(bounds i (by omega)).1],
      by linarith [(bounds (i+1) (by omega)).2]⟩
    obtain ⟨k, hk⟩ := idx z zin
    rw [qget i (by omega), ← hk] at h1
    rw [qget (i+1) (by omega), ← hk] at h2
    have a1 := smono.lt_iff_lt.mp h1
    have a2 := smono.lt_iff_lt.mp h2
    simp only [Fin.lt_def] at a1 a2
    omega
  have hy' : q m - q 0 = y := by rw [qm, q0]; ring
  apply short_return_tiling C seeds lmin M hl0 hl hM D hD hq wit K r a b c Pa Pb ha hbt m mpos q hc strict
    consecutive ω (by rw [hy']; exact hω) carrier

end PisotSpec.SourceMassBudget.Packet

/-! ### Witness coverage or a trap: the remaining obligation, as a dichotomy -/

namespace PisotSpec.SourceMassBudget.Packet

open Foundations.Substitutions.Model

variable {Label V : Type*} [DecidableEq Label] [Fintype V] [DecidableEq V]
    (C : CompletePacket Label V ℝ)

/-- Either every live state of a carrier has a coincidence witness, or a live state reaches a closed trap
(its witness-free states are child-closed and have full rows). So (H2) for the short-return carrier is exactly
the absence of a trap in that finite carrier. -/
theorem witnessed_or_trap (seeds : Finset V) :
    (∀ s : live C seeds, ∃ d, C.CoincidenceWitness d s.val) ∨
      ∃ s ∈ live C seeds, ReachesTrap C s := by
  classical
  by_cases h : ∀ s : live C seeds, ∃ d, C.CoincidenceWitness d s.val
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨⟨s, hs⟩, hsw⟩ := h
  -- the witness-free live states
  let Z : Finset C.NC := (live C seeds).filter fun t => ∀ d, ¬ C.CoincidenceWitness d t
  have closedZ : ∀ z ∈ Z, (∑ j, C.neutralSurvival z j) = 1 ∧ ∀ j, 0 < C.neutralSurvival z j → j ∈ Z := by
    intro z hz
    simp only [Z, Finset.mem_filter] at hz
    obtain ⟨hzl, hzw⟩ := hz
    refine ⟨(full_row_iff C z).mpr ?_, ?_⟩
    · -- no coincident child: otherwise a witness of depth one
      intro t ht
      by_contra hc
      obtain ⟨e, he, hte⟩ := ht
      exact hzw 1 (CompletePacket.CoincidenceWitness.exit z e he (by
        rw [hte]; simpa using hc))
    · intro j hj
      simp only [Z, Finset.mem_filter]
      refine ⟨positive_stays C seeds hzl hj, fun d hd => ?_⟩
      obtain ⟨e, he, hte⟩ := (positive_iff C z j).mp hj
      exact hzw (d+1) (CompletePacket.CoincidenceWitness.step d z j e he hte hd)
  exact ⟨s, hs, Z, closedZ, s, by simp [Z, hs, hsw], Relation.ReflTransGen.refl⟩

end PisotSpec.SourceMassBudget.Packet

namespace PisotSpec.SourceMassBudget.Packet

open Foundations.Substitutions.Model PairedOccurrenceEnumeration TranslateCover

variable {Label V : Type*} [DecidableEq Label] [Fintype V] [DecidableEq V]
    (C : CompletePacket Label V ℝ)

open Classical in
/-- **Capstone.** If the finite short-return carrier contains no trap, and it contains every gap-licensed
overlap (H1), then no return-licensed seed reaches a trap. Overlap coincidence for σ is thereby reduced to
the absence of a trap in one explicit finite carrier — a finite check, which the census performs per level. -/
theorem return_seed_no_trap_of_trapfree (seeds : Finset V) (lmin M : ℝ) (hl0 : 0 < lmin)
    (hl : ∀ a, lmin ≤ C.system.length a) (hM : ∀ i : C.NC, C.mass i.val ≤ M) (hLM : lmin ≤ M)
    (trapfree : ¬ ∃ s ∈ live C seeds, ReachesTrap C s)
    (K : ℕ) (r a b c : Label) (Pa Pb Q y : ℝ) (hy : 0 < y)
    (ha : InSupertile C.system r K a Pa) (hbt : InSupertile C.system r K b Pb)
    (hQ : InSupertile C.system r K c Q) (hQy : InSupertile C.system r K c (Q + y))
    (ω : C.NC) (hω : C.state ω.val = normalise (pairOf ⟨a, Pa⟩ ⟨b, Pb - y⟩))
    (carrier : ∀ g, GapReturn C K r c g → ∀ u0 ∈ sub C.system K ⟨r, 0⟩, ∀ v0 ∈ sub C.system K ⟨r, 0⟩,
      InteriorOverlap C.system (pairOf u0 (PTile.shift v0 g)) → u0 ≠ PTile.shift v0 g →
      ∃ s : live C seeds, C.state s.val.val = normalise (pairOf u0 (PTile.shift v0 g))) :
    ¬ ReachesTrap C ω := by
  have every : ∀ s : live C seeds, ∃ d, C.CoincidenceWitness d s.val := by
    rcases witnessed_or_trap C seeds with h | ⟨s, hs, ht⟩
    · exact h
    · exact absurd ⟨s, hs, ht⟩ trapfree
  choose depth hdepth using every
  -- one uniform depth for the finite carrier (witness depths are at least one)
  let D := max 1 ((Finset.univ : Finset (live C seeds)).sup depth)
  have wit : ∀ s : live C seeds, ∃ d ≤ D, C.CoincidenceWitness d s.val := fun s =>
    ⟨depth s, (Finset.le_sup (f := depth) (Finset.mem_univ s)).trans (le_max_right _ _), hdepth s⟩
  have hD : 0 < D := lt_of_lt_of_le one_pos (le_max_left _ _)
  have bp : 0 < C.system.beta := zero_lt_one.trans_le C.one_le_beta
  have hM0 : 0 < M := lt_of_lt_of_le hl0 hLM
  have hq : lmin / (C.system.beta ^ D * M) ≤ 1 := by
    rw [div_le_one (mul_pos (pow_pos bp D) hM0)]
    have : 1 ≤ C.system.beta ^ D := one_le_pow₀ C.one_le_beta
    linear_combination hLM + mul_le_mul_of_nonneg_left this hM0.le
  exact return_seed_no_trap C seeds lmin M hl0 hl hM D hD hq wit K r a b c Pa Pb Q y hy ha hbt hQ hQy ω hω
    carrier

end PisotSpec.SourceMassBudget.Packet
