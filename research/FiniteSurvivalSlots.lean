import Foundations.Logic.FiniteSurvival
import research.CausalCylinderHistorySlots
import research.CausalCylinderSlotSmear

namespace Foundations.Logic.Survival.WilsonSlots
open PisotSpec PisotSpec.Subst PisotSpec.IntrinsicTiling
open Foundations.Substitutions.Evolution
open Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Waiting.ReturnPair Waiting.ReturnPair.HistorySlots
open UV.Recut _root_.YangMills


open FaceOracle TileChains UnmatchedDecay
open scoped Classical
noncomputable section

variable {n : ℕ} {u v : List (Fin n)} (eq : ab u = ab v)

abbrev ruleAt (seq : List (Rule n)) (k : ℕ) := Ravel.CA.rule (Ravel.CA.blocks seq k)
abbrev Pos (τ : Subst n) (w : List (Fin n)) := Fin (w.flatMap τ.img).length

/-- Both slots occupy the prescribed output position. -/
abbrev PairAt (τ : Subst n) (j : Pos τ u) :=
  {z : Slot τ u × Slot τ v // place τ u z.1 = j ∧
    place τ v z.2 = finCongr (same_width τ eq) j}

theorem inhabited_column (τ : Subst n) (j : Pos τ u) : Nonempty (PairAt eq τ j) := by
  obtain ⟨z,h,_⟩ := column_unique τ eq j
  exact ⟨⟨z,h⟩⟩

theorem column_singleton (τ : Subst n) (j : Pos τ u) : Subsingleton (PairAt eq τ j) := by
  constructor
  intro a b
  exact Subtype.ext ((column_unique τ eq j).unique a.property b.property)

/-- Retain the entire assignment at every cut up to and including k. -/
abbrev HistoryAt (seq : List (Rule n)) (k : ℕ) :=
  ∀ r : Fin (k+1), ∀ j : Pos (ruleAt seq r.val) u, PairAt eq (ruleAt seq r.val) j

def forget (seq : List (Rule n)) (k : ℕ) (h : HistoryAt eq seq (k+1)) :
    HistoryAt eq seq k := fun r => h r.castSucc

theorem unique_assignment (seq : List (Rule n)) :
    ∃! b : ∀ k, HistoryAt eq seq k, IsThread (forget eq seq) b := by
  let : ∀ k, Nonempty (HistoryAt eq seq k) :=
    fun _ => ⟨fun _ j => Classical.choice (inhabited_column eq _ j)⟩
  obtain ⟨b,hb⟩ := thread_exists (forget eq seq)
  refine ⟨b,hb,fun c _ => ?_⟩
  funext k r j
  exact (column_singleton eq _ j).elim _ _

theorem old_columns_fixed (seq : List (Rule n)) (k m : ℕ) (h : k ≤ m)
    (p : HistoryAt eq seq m) (b : Thread (forget eq seq)) :
    project (forget eq seq) h p = b.val k := by
  funext r j
  exact (column_singleton eq _ j).elim _ _

/-- No consistency of an independently selected sequence of positions is
assumed. Each position can be looked up on the complete history. -/
theorem on_thread (seq : List (Rule n)) (b : Thread (forget eq seq)) (k : ℕ)
    (j : Pos (ruleAt seq k) u) :
    let z := (b.val k (Fin.last k) j).val
    Compatible (ruleAt seq k) u v z.1 z.2 ∧
      partner (ruleAt seq k) eq z.1 = z.2 := by
  let z := b.val k (Fin.last k) j
  have matchPos : Compatible (ruleAt seq k) u v z.val.1 z.val.2 :=
    (congrArg Fin.val z.property.1).trans (congrArg Fin.val z.property.2).symm
  exact ⟨matchPos,(compatible_iff _ eq _ _).mp matchPos⟩

variable {g : GaugeGroup} {s : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
    {S : Row g s m o hm F} {A : History.Family g s} {W : Recut.Tables}
    {row base : ℕ → History.Law} {rows : Bands.Rows}
    (C : Record A W S row base rows)

theorem wilson_thread (x y : Fin n) (i : ℕ) (hs : 0 < s)
    (fit : radius i ≤ traceRadius) (H : ℕ) :
    ∃ u v : List (Fin n), ∃ e : ab u = ab v,
      netSheet x y C.law i fit H = chain u 0 - chain v 0 ∧
      ∀ seq : List (Rule n),
        (∃! b : ∀ k, HistoryAt e seq k, IsThread (forget e seq) b) ∧
        ∀ k, accounted (ruleAt seq k) e ∧
          HistorySlots.difference (ruleAt seq k) u v =
            infl (Ravel.CA.rule seq) k (netSheet x y C.law i fit H) := by
  obtain ⟨u,v,e,root,levels,_⟩ := wilson_levels C x y i hs fit H
  refine ⟨u,v,e,root,fun seq => ⟨unique_assignment e seq,fun k => ?_⟩⟩
  exact (levels seq (fun _ => false) k).2.2


/-- Read the partner from the recorded column, keeping both occurrences. -/
def recordedPartner (seq : List (Rule n)) (b : Thread (forget eq seq))
    (k : ℕ) (l : Slot (ruleAt seq k) u) : Slot (ruleAt seq k) v :=
  (b.val k (Fin.last k) (place (ruleAt seq k) u l)).val.2

theorem partner_exact (seq : List (Rule n)) (b : Thread (forget eq seq))
    (k : ℕ) (l : Slot (ruleAt seq k) u) :
    recordedPartner eq seq b k l = partner (ruleAt seq k) eq l := by
  let τ := ruleAt seq k
  let j := place τ u l
  let z := b.val k (Fin.last k) j
  have left : z.val.1 = l := (place_bijective τ u).1 z.property.1
  exact (on_thread eq seq b k j).2.symm.trans (congrArg (partner τ eq) left)

def recordedBill (seq : List (Rule n)) (b : Thread (forget eq seq))
    (k : ℕ) (y : Fin n) (cost : (Fin n → ℤ) → ℝ) :=
  let τ := ruleAt seq k
  ∑ l ∈ (matched τ eq)ᶜ, (SlowSpan.ev cost (tl (readSlot τ u l) y) -
    SlowSpan.ev cost (tl (readSlot τ v (recordedPartner eq seq b k l)) y))

theorem bill_on_thread (seq : List (Rule n)) (b : Thread (forget eq seq))
    (k : ℕ) (y : Fin n) (cost : (Fin n → ℤ) → ℝ) :
    recordedBill eq seq b k y cost = slotBill (ruleAt seq k) eq y cost := by
  unfold recordedBill slotBill
  simp only [partner_exact]

open _root_.NativePisotInterface.Singular.Past.Wilson Repoint Waiting
variable (K : Record (allWords (grid g s) A) W S row base rows)

/-- Use one thread for every depth of the automaton on this pair of words.
The Wilson horizon H remains the horizon of the original reserve. -/
theorem reserve_on_thread (x y : Fin n) (ne : x ≠ y) (i : ℕ)
    (hs : 0 < s) (fit : radius i ≤ traceRadius) (H : ℕ) :
    ∃ u v : List (Fin n), ∃ e : ab u = ab v,
      netSheet x y K.law i fit H = chain u 0 - chain v 0 ∧
      ∀ seq : List (Rule n), ∃! b : Thread (forget e seq),
        (∀ k, accounted (ruleAt seq k) e) ∧
        relativeReserve K.law (i+H) =
          (zoomWeight (radius (i+H)) +
            if size K.law (i+H) = 0 then 0 else
              Real.exp (recordedBill e seq b 0 y (weightedPrice x y i) +
                (∑ j ∈ Finset.range H, edges K.law i fit j) + logReading K.law i))⁻¹ := by
  obtain ⟨u,v,e,levels,root,read⟩ := slot_reserve K x y ne i hs fit H
  refine ⟨u,v,e,root,fun seq => ?_⟩
  obtain ⟨b,hb,only⟩ := unique_assignment e seq
  refine ⟨⟨b,hb⟩,⟨levels seq,?_⟩,fun c _ => Subtype.ext (only _ c.property)⟩
  rw [bill_on_thread]
  exact read

/-- An unpointed pair chooses a position as well as its two occupants. -/
abbrev Pair (τ : Subst n) (u v : List (Fin n)) :=
  {z : Slot τ u × Slot τ v // Compatible τ u v z.1 z.2}

def pairEquiv (eq : ab u = ab v) (τ : Subst n) : Pair τ u v ≃ Pos τ u where
  toFun z := place τ u z.val.1
  invFun j := (fun a : PairAt eq τ j =>
      ⟨a.val,(congrArg Fin.val a.property.1).trans (congrArg Fin.val a.property.2).symm⟩)
    (Classical.choice (inhabited_column eq τ j))
  left_inv z := by
    let j := place τ u z.val.1
    let a := Classical.choice (inhabited_column eq τ j)
    have h : place τ v z.val.2 = finCongr (same_width τ eq) j := Fin.ext z.property.symm
    have same := (column_singleton eq τ j).elim a ⟨z.val,rfl,h⟩
    exact Subtype.ext (congrArg (fun t : PairAt eq τ j => t.val) same)
  right_inv j := (Classical.choice (inhabited_column eq τ j)).property.1

theorem pair_count (eq : ab u = ab v) (τ : Subst n) : Fintype.card (Pair τ u v) = (u.flatMap τ.img).length := by
  rw [Fintype.card_congr (pairEquiv eq τ), Fintype.card_fin]


abbrev Table {U V : ℕ → List (Fin n)} (e : ∀ h, ab (U h) = ab (V h))
    (seq : List (Rule n)) (k : ℕ) :=
  ∀ h : Fin (k+1), HistoryAt (e h.val) seq k

def restrictTable {U V : ℕ → List (Fin n)} (e : ∀ h, ab (U h) = ab (V h))
    (seq : List (Rule n)) (k : ℕ) (p : Table e seq (k+1)) : Table e seq k :=
  fun h => forget (e h.val) seq k (p h.castSucc)

/-- One inverse system records both the growing Wilson horizon and the growing
automaton depth. A retained entry includes its indices at both cuts. -/
theorem all_horizons (x y : Fin n) (ne : x ≠ y) (i : ℕ)
    (hs : 0 < s) (fit : radius i ≤ traceRadius) :
    ∃ U V : ℕ → List (Fin n), ∃ e : ∀ h, ab (U h) = ab (V h),
      (∀ h, netSheet x y K.law i fit h = chain (U h) 0 - chain (V h) 0) ∧
      ∀ seq : List (Rule n), ∃! b : Thread (restrictTable e seq),
        (∀ h k, accounted (ruleAt seq k) (e h)) ∧
        ∀ k (h : Fin (k+1)),
          relativeReserve K.law (i+h.val) =
            (zoomWeight (radius (i+h.val)) +
              if size K.law (i+h.val) = 0 then 0 else
                Real.exp (recordedBill (e h.val) seq
                  ⟨fun r a => b.val (k+r) ⟨h.val,by omega⟩
                    ⟨a.val,by omega⟩,by
                      intro r
                      funext a j
                      exact (column_singleton _ _ j).elim _ _⟩
                  0 y (weightedPrice x y i) +
                  (∑ j ∈ Finset.range h.val, edges K.law i fit j) +
                  logReading K.law i))⁻¹ := by
  choose U V e data using fun H => slot_reserve K x y ne i hs fit H
  refine ⟨U,V,e,fun h => (data h).2.1,fun seq => ?_⟩
  let : ∀ k, Nonempty (Table e seq k) :=
    fun _ => ⟨fun h _ j => Classical.choice (inhabited_column (e h.val) _ j)⟩
  obtain ⟨b,hb⟩ := thread_exists (restrictTable e seq)
  refine ⟨⟨b,hb⟩,⟨fun h => (data h).1 seq,?_⟩,fun c _ => ?_⟩
  · intro k h
    rw [bill_on_thread]
    exact (data h.val).2.2
  · apply Subtype.ext
    funext k h r j
    exact (column_singleton (e h.val) _ j).elim _ _

open Filter Topology Bands Bands.Wordwise
abbrev stationary (w : List (Fin 1)) (_ : ℕ) :=
  id (α := Pair (Ravel.CA.rule []) w w)

def singleIndex : Pair (Ravel.CA.rule []) [(0 : Fin 1)] [0] ≃ Fin 1 :=
  pairEquiv (u := [(0 : Fin 1)]) (v := [0]) rfl _

theorem one_pair_thread : ∃! b : ℕ → Pair (Ravel.CA.rule []) [(0 : Fin 1)] [0],
    IsThread (stationary [0]) b := by
  let : Nonempty (Pair (Ravel.CA.rule []) [(0 : Fin 1)] [0]) := ⟨singleIndex.symm 0⟩
  obtain ⟨b,hb⟩ := thread_exists (L := fun _ => Pair (Ravel.CA.rule []) [(0 : Fin 1)] [0])
    (stationary [0])
  refine ⟨b,hb,fun c _ => ?_⟩
  funext k
  exact singleIndex.injective (Subsingleton.elim _ _)

theorem single_slot_reading (g : GaugeGroup) (f : Fin 1 → Directions) (p : ℕ) :
    let W := Orbit.meshModel g 1 id strictMono_id
    let v := basis ∘ (plaq ∘ f)
    ∃ t : WilsonFamily.SeparatedTest 1, W.suitable p t ∧
      (∃ z : ℂ, Tendsto (fun N => slotSmear W N p singleIndex v t) atTop (𝓝 z)) ∧
      ¬ ∃ z : ℂ, ∀ᶠ N in atTop, slotSmear W N p singleIndex v t = z := by
  obtain ⟨t,fit,changes⟩ := mesh_and_slots strictMono_id g (s := 1) zero_lt_one f p
  obtain ⟨_,row,mesh,_⟩ := plaquette_orders strictMono_id g (s := 1) zero_lt_one strictMono_id f t
  refine ⟨t,fit,⟨row p, (mesh p fit).congr ?_⟩,?_⟩
  · exact fun N => (smear_exact _ N p singleIndex _ _).symm
  · rintro ⟨z,hz⟩
    obtain ⟨a,ha⟩ := eventually_atTop.1 hz
    obtain ⟨N,change,le⟩ := ((changes _ (fun _ => inferInstance) (fun _ => singleIndex)).and_eventually
      (eventually_ge_atTop a)).exists
    exact change ((ha N le).trans (ha (N+1) (Nat.le_succ_of_le le)).symm)


/-- Restrict to the specified output positions in the complete record. -/
abbrev Pointed (seq : List (Rule n)) (j : ∀ k, Pos (ruleAt seq k) u) (k : ℕ) :=
  ∀ r : Fin (k+1), PairAt eq (ruleAt seq r.val) (j r.val)

def columnRestriction (seq : List (Rule n)) (j : ∀ k, Pos (ruleAt seq k) u)
    (k : ℕ) (p : Pointed eq seq j (k+1)) : Pointed eq seq j k :=
  fun r => p r.castSucc

theorem pointed_thread (seq : List (Rule n)) (j : ∀ k, Pos (ruleAt seq k) u) :
    ∃! b : ∀ k, Pointed eq seq j k,
      IsThread (columnRestriction eq seq j) b ∧
      ∀ t : Thread (forget eq seq), ∀ k r, b k r = t.val k r (j r.val) := by
  let : ∀ k, Nonempty (Pointed eq seq j k) :=
    fun _ => ⟨fun r => Classical.choice (inhabited_column eq _ (j r.val))⟩
  obtain ⟨b,hb⟩ := thread_exists (columnRestriction eq seq j)
  refine ⟨b,⟨hb,fun _ _ r => (column_singleton eq _ (j r.val)).elim _ _⟩,fun c _ => ?_⟩
  funext k r
  exact (column_singleton eq _ (j r.val)).elim _ _

/-- Even for the actual paired words, an erasing block leaves a unique
complete table and no position from which to select a pair. -/
theorem erased_wilson_level (x y : Fin n) (i : ℕ) (hs : 0 < s)
    (fit : radius i ≤ traceRadius) (H : ℕ) :
    let seq : List (Rule n) := [fun _ => []]
    ∃ u v : List (Fin n), ∃ e : ab u = ab v,
      netSheet x y C.law i fit H = chain u 0 - chain v 0 ∧
      (∃! b : ∀ k, HistoryAt e seq k, IsThread (forget e seq) b) ∧
      IsEmpty (Pair (ruleAt seq 1) u v) := by
  obtain ⟨u,v,e,root⟩ := paired_paths x y i C hs fit H
  let seq : List (Rule n) := [fun _ => []]
  refine ⟨u,v,e,root,unique_assignment e seq,⟨fun z => ?_⟩⟩
  have width : ∀ w : List (Fin n), (w.flatMap (ruleAt seq 1).img).length = 0 := by
    intro w
    induction w with
    | nil => rfl
    | cons a w ih =>
      rw [List.flatMap_cons,show (ruleAt seq 1).img a = [] from rfl,List.nil_append]
      exact ih
  have lt := (pairEquiv e (ruleAt seq 1) z).isLt
  exact Nat.not_lt_zero _ (lt.trans_eq (width u))

/-- With the identity rule the two occurrences survive separately. -/
theorem two_positions :
    ∃ a b : Thread (L := fun _ => Pair (Ravel.CA.rule []) [(0 : Fin 1),0] [0,0])
      (stationary [0,0]), a ≠ b := by
  let e : Pair (Ravel.CA.rule []) [(0 : Fin 1),0] [0,0] ≃ Fin 2 :=
    pairEquiv (u := [(0 : Fin 1),0]) (v := [0,0]) rfl _
  refine ⟨⟨fun _ => e.symm 0,fun _ => rfl⟩,⟨fun _ => e.symm 1,fun _ => rfl⟩,?_⟩
  intro h
  have he : e.symm 0 = e.symm 1 := congrArg (fun t => t.val 0) h
  exact (by decide : (0 : Fin 2) ≠ 1) (e.symm.injective he)

end

#print axioms inhabited_column
#print axioms column_singleton
#print axioms unique_assignment
#print axioms old_columns_fixed
#print axioms on_thread
#print axioms wilson_thread
#print axioms partner_exact
#print axioms bill_on_thread
#print axioms reserve_on_thread
#print axioms pair_count
#print axioms all_horizons
#print axioms one_pair_thread
#print axioms single_slot_reading
#print axioms pointed_thread
#print axioms erased_wilson_level
#print axioms two_positions
end Foundations.Logic.Survival.WilsonSlots
