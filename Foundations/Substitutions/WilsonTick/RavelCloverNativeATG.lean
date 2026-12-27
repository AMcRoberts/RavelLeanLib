import Foundations.Substitutions.Dynamics.LevelCarrier
import Foundations.Substitutions.WilsonTick.RavelCloverNativeWaitingSurvivors

/-! The native Wilson marks form a changing population for the level carrier
principle. Each mark retains its birth index. Its first payment is its only
exit. A newly born mark has no parent in the preceding population. -/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ATG
open Ravel.LevelCarrier YangMills Set Bands.Wordwise MeasureTheory Filter
open UV.Recut UV.Recut.SpectralBalance
open scoped Classical
noncomputable section

variable (ν : History.Law) (i k : ℕ)

theorem at_mark (j d : ℕ) : j ∈ free ν i d ↔ j ≤ d ∧ ¬ caught ν i j d := by
  exact free_iff

theorem earlier {j d r : ℕ} (born : j ≤ d) (survives : j ∈ free ν i (d+r)) :
    j ∈ free ν i d := by
  refine (at_mark ν i j d).mpr ⟨born,?_⟩
  rintro ⟨h,hk,le,p,b⟩
  exact ((at_mark ν i j _).mp survives).2 ⟨h,hk.trans_le (Nat.le_add_right _ _),le,p,b⟩

/-- The one directive advances the original Wilson cut by one.
Multiplicity counts the same mark exactly once while it is present. -/
def geometry : Geometry Unit ℕ ℝ where
  A _ := Finset.univ
  X h := free ν i (k+h.length)
  m _ _ := 1
  β _ _ := 1
  N h _ j l := if j = l ∧ j ∈ free ν i (k+(h.length+1)) then 1 else 0
  e h _ j := if j ∈ free ν i (k+(h.length+1)) then 0 else 1
  m_pos _ _ _ := one_pos
  β_pos _ _ _ := one_pos
  e_nonneg _ _ _ _ _ := by split <;> first | exact le_rfl | exact zero_le_one
  partition h a _ j _ := by
    by_cases hit : j ∈ free ν i (k+(h.length+1))
    · simp only [List.length_cons,hit,and_true,if_true,apply_ite Nat.cast,Nat.cast_one,
        Nat.cast_zero,mul_one,Finset.sum_ite_eq,add_zero]
    · simp only [List.length_cons,hit,and_false,if_false,Nat.cast_zero,mul_one,
        Finset.sum_const_zero,zero_add]

theorem admitted (h : List Unit) : (geometry ν i k).Adm h := by
  induction h with
  | nil => trivial
  | cons a h ih => exact ⟨ih,Finset.mem_univ _⟩

theorem history_entry {j : ℕ} (born : j ≤ k) (h : List Unit) (l : ℕ)
    (hl : l ∈ free ν i (k+h.length)) :
    (geometry ν i k).path h j l = if j = l then 1 else 0 := by
  induction h generalizing l with
  | nil => rfl
  | cons a h ih =>
    rw [Geometry.path]
    change (∑ x ∈ free ν i (k+h.length), (geometry ν i k).path h j x *
      (if x = l ∧ x ∈ free ν i (k+(h.length+1)) then 1 else 0)) = _
    have eq : (∑ x ∈ free ν i (k+h.length), (geometry ν i k).path h j x *
        (if x = l ∧ x ∈ free ν i (k+(h.length+1)) then 1 else 0)) =
        ∑ x ∈ free ν i (k+h.length), if x = l then (if j = l then 1 else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [ih x hx]
      by_cases e : x = l
      · subst x
        have ok : l ∈ free ν i (k+(h.length+1)) := hl
        simp only [ok,and_self,if_true,mul_one]
      · simp only [e,false_and,if_false,mul_zero]
    rw [eq,Finset.sum_ite_eq']
    by_cases same : j = l
    · subst l
      have prev : j ∈ free ν i (k+h.length) :=
        earlier ν i (r := 1) (born.trans (Nat.le_add_right _ _)) (by rw [Nat.add_assoc]; exact hl)
      rw [if_pos prev]
    · rw [if_neg same,ite_self]

theorem lost {j : ℕ} (born : j ≤ k) (h : List Unit) :
    (geometry ν i k).defect h j = if j ∈ free ν i (k+h.length) then 0 else 1 := by
  have scale : (geometry ν i k).B h = 1 := by
    induction h with
    | nil => rfl
    | cons a h ih => rw [Geometry.B,ih,one_mul]; rfl
  rw [Geometry.defect,scale]
  change 1 * (1:ℝ) - (∑ l ∈ free ν i (k+h.length), ((geometry ν i k).path h j l : ℝ) * 1) = _
  have eq : (∑ l ∈ free ν i (k+h.length), ((geometry ν i k).path h j l : ℝ) * 1) =
      ∑ l ∈ free ν i (k+h.length), if j = l then (1:ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [history_entry ν i k born h l hl,mul_one]
    split <;> first | exact Nat.cast_one | exact Nat.cast_zero
  rw [eq,Finset.sum_ite_eq,one_mul]
  split <;> first | exact sub_self _ | exact sub_zero _

theorem surviving (r j : ℕ) :
    j ∈ (geometry ν i k).sat r ↔ j ≤ k ∧ ¬ caught ν i j (k+r) := by
  rw [Geometry.sat,Finset.mem_filter]
  constructor
  · rintro ⟨root,h⟩
    have born := ((at_mark ν i j k).mp root).1
    let w := List.replicate r ()
    have len : w.length = r := List.length_replicate
    have eq := h w (((geometry ν i k).mem_level _ _).mpr ⟨admitted ν i k w,len⟩)
    rw [lost ν i k born,len] at eq
    split at eq
    · next hit => exact ⟨born,((at_mark ν i _ _).mp hit).2⟩
    · exact (one_ne_zero eq).elim
  · rintro ⟨born,unpaid⟩
    have hr := (at_mark ν i j (k+r)).mpr ⟨born.trans (Nat.le_add_right _ _),unpaid⟩
    refine ⟨earlier ν i born hr,fun h hh => ?_⟩
    rw [lost ν i k born,(((geometry ν i k).mem_level _ _).mp hh).2,if_pos hr]

theorem inherited_eq (r : ℕ) :
    inherited ν i k r = ((geometry ν i k).sat r).card := by
  have eq : (geometry ν i k).sat r =
      (Finset.range (k+1)).filter (fun j => ¬ caught ν i j (k+r)) := by
    ext j
    rw [surviving,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
  rw [eq,← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro j _
  rw [live,ite_not]

theorem count_eq : count ν i k = ((geometry ν i k).sat 0).card :=
  inherited_eq ν i k 0

theorem ledger (K : ℕ) :
    costAt ν i K = ∑ d ∈ Finset.range K,
      tick (i+d) * ((geometry ν i d).sat 0).card := by
  apply Finset.sum_congr rfl
  intro d _
  exact congrArg (tick (i+d) * ·) (count_eq ν i d)

theorem persistent_iff :
    (∀ r, ((geometry ν i k).capacity r).det = 0) ↔
      ∃ j ≤ k, ∀ r, ¬ caught ν i j (k+r) := by
  constructor
  · intro all
    have nonempty (r : ℕ) := ((geometry ν i k).det_capacity_eq_zero_iff r).mp (all r)
    obtain ⟨j,_,every⟩ := (geometry ν i k).common_representative
      (fun _ _ => Finset.univ_nonempty) nonempty
    exact ⟨j,((surviving ν i k 0 j).mp (every 0)).1,
      fun r => ((surviving ν i k r j).mp (every r)).2⟩
  · rintro ⟨j,hj,never⟩ r
    exact ((geometry ν i k).det_capacity_eq_zero_iff r).mpr
      ⟨j,(surviving ν i k r j).mpr ⟨hj,never r⟩⟩

/-- Count the singular levels ending at this cut, including the newborn mark.
Every matrix is the original level capacity on the Wilson population. -/
def census (d : ℕ) :=
  ((Finset.range (d+1)).filter fun r =>
    ((geometry ν i (d-r)).capacity r).det = 0).card

def price (K : ℕ) :=
  ∑ d ∈ Finset.range K, tick (i+d) * (census ν i d : ℝ)

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  (C : Record A W S row base rows) (hs : 0 < slope)
  {i : ℕ} (fit : radius i ≤ traceRadius)
include hs fit

theorem singular_cut (d r : ℕ) (le : r ≤ d) :
    ((geometry C.law i (d-r)).capacity r).det = 0 ↔
      r < ((geometry C.law i d).sat 0).card := by
  have eq := inherited_exact C hs fit (d-r) r
  rw [Nat.sub_add_cancel le,inherited_eq,count_eq] at eq
  rw [Geometry.det_capacity_eq_zero_iff,← Finset.card_pos]
  have test : (0:ℝ) < (((geometry C.law i (d-r)).sat r).card : ℝ) ↔
      (r:ℝ) < ((geometry C.law i d).sat 0).card := by
    rw [eq,lt_max_iff,lt_self_iff_false,false_or,sub_pos]
  rwa [Nat.cast_pos,Nat.cast_lt] at test

theorem census_eq (d : ℕ) : census C.law i d = ((geometry C.law i d).sat 0).card := by
  have le : ((geometry C.law i d).sat 0).card ≤ d+1 := by
    have h := elementary C.law i d
    rw [count_eq,← Nat.cast_one (R := ℝ),← Nat.cast_add,Nat.cast_le] at h
    exact h
  unfold census
  have eq : (Finset.range (d+1)).filter (fun r =>
      ((geometry C.law i (d-r)).capacity r).det = 0) =
      Finset.range ((geometry C.law i d).sat 0).card := by
    ext r
    rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range,Nat.lt_succ_iff]
    exact ⟨fun h => (singular_cut C hs fit d r h.1).mp h.2,
      fun h => ⟨Nat.le_of_lt_succ (h.trans_le le),
        (singular_cut C hs fit d r (Nat.le_of_lt_succ (h.trans_le le))).mpr h⟩⟩
  rw [eq,Finset.card_range]

theorem price_eq : price C.law i = costAt C.law i := by
  funext K
  rw [ledger,price]
  exact Finset.sum_congr rfl fun d _ => by rw [census_eq C hs fit]

/-- At each fixed horizon one ordered grid supports the prefix readings
and the comparison with the ATG price simultaneously. -/
theorem grid_prefix (K R : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ a in CloverSplit.nested, C.Prefix i K R ε a ∧
      Passage.cost g slope m o i K a ≤ price C.law i K := by
  rw [price_eq C hs fit]
  exact same_prefix C fit K R ep

theorem grid_iff :
    BddAbove (range (price C.law i)) ↔ ∃ B, Passage.Bound g slope m o i B := by
  constructor
  · rintro ⟨B,cap⟩
    refine ⟨B,fun K => ?_⟩
    exact ((grid_prefix C hs fit K 1 one_pos).mono fun _ h =>
      h.2.trans (cap (mem_range_self K))).frequently
  · rintro ⟨B,h⟩
    rw [price_eq C hs fit]
    exact passage_back C hs fit h

theorem spectral_price :
    BddAbove (range (price C.law i)) ↔
      S.spectrum ≠ 0 ∧ Summable (fun k => excess S.spectrum (i+k)) := by
  rw [price_eq C hs fit]
  exact exact_cost C hs fit

omit hs fit in
theorem funded_iff (C : Record A W S row base rows) (hs : 0 < slope) :
    Funded C.law ↔ ∃ i, radius i ≤ traceRadius ∧ BddAbove (range (price C.law i)) := by
  constructor
  · rintro ⟨i,fit,h⟩
    exact ⟨i,fit,(price_eq C hs fit).symm ▸ h⟩
  · rintro ⟨i,fit,h⟩
    exact ⟨i,fit,price_eq C hs fit ▸ h⟩

omit hs fit in
theorem regular_depth (ν : History.Law) (i : ℕ) {r : ℕ}
    (ok : ∀ d, ((geometry ν i d).capacity (r+1)).det ≠ 0) :
    ∀ K, costAt ν i K ≤ radius i * ((r:ℝ)+1) := by
  have hit (d : ℕ) : caught ν i d (d+r+1) := by
    by_contra miss
    apply ok d
    apply ((geometry ν i d).det_capacity_eq_zero_iff _).mpr
    exact ⟨d,(surviving ν i d _ d).mpr ⟨le_rfl,by rw [← Nat.add_assoc]; exact miss⟩⟩
  exact pay_of_count ν i (add_nonneg (Nat.cast_nonneg _) zero_le_one)
    (depth_count (depth_iff.mpr hit))

open ReCut

omit hs fit in
/-- Every fixed population is eventually regular precisely when every
birth has a first exit. The depth may depend on the population. -/
theorem clears (ν : History.Law) (i : ℕ) :
    (∀ d, ∃ r, ((geometry ν i d).capacity r).det ≠ 0) ↔
      ∀ j, ∃ t, j ∈ exits ν i t := by
  constructor
  · intro h j
    obtain ⟨r,ok⟩ := h j
    have paid : caught ν i j (j+r) := by
      by_contra miss
      exact ok (((geometry ν i j).det_capacity_eq_zero_iff r).mpr
        ⟨j,(surviving ν i j r j).mpr ⟨le_rfl,miss⟩⟩)
    obtain ⟨t,⟨_,before,after⟩,_⟩ := owner paid
    exact ⟨t,exits_iff.mpr ⟨before,after⟩⟩
  · intro all d
    by_contra none
    have each (r : ℕ) : ((geometry ν i d).capacity r).det = 0 :=
      not_not.mp (fun ne => none ⟨r,ne⟩)
    obtain ⟨j,_,never⟩ := (persistent_iff ν i d).mp each
    obtain ⟨t,ht⟩ := all j
    exact never (t+1) (carry (Nat.le_add_left _ _) (exits_iff.mp ht).2)

/-- A single permanent representative is equivalent to integrability
of the energy coordinate for the selected Wilson spectrum. -/
theorem singular_moment :
    (∃ d, ∀ r, ((geometry C.law i d).capacity r).det = 0) ↔
      Integrable (fun E : ℝ => E) S.spectrum := by
  obtain ⟨cut,hn,_⟩ := S.pair.spectral
  have access := ((clears C.law i).trans (Survivor.spectral_access C hs fit)).trans
    (Survivor.speed_iff cut hn)
  rw [← not_iff_not,not_exists]
  simp only [not_forall]
  exact access

theorem payment (hg : g.IsSimple) :
    ((∀ d, ∃ r, ((geometry C.law i d).capacity r).det ≠ 0) ∧
      Summable (Survivor.waitingBefore C.law i)) ↔
      Summable (fun k => tick (i+k)*(census C.law i k : ℝ)) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ c, S.Calibrated c) := by
  have eq (k : ℕ) : (census C.law i k : ℝ) = count C.law i k := by
    rw [census_eq C hs fit,count_eq]
  simp only [eq]
  rw [clears,Survivor.spectral_access C hs fit]
  exact Survivor.native_payment hg hs C fit

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ATG

#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ATG.inherited_eq
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ATG.persistent_iff
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ATG.price_eq
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ATG.singular_moment
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ATG.payment
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ATG.regular_depth
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ATG.grid_iff
