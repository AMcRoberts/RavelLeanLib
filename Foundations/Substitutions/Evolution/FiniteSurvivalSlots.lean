import Foundations.Logic.FiniteSurvivalComplete
import Foundations.Substitutions.Dynamics.IntrinsicScale
import Foundations.Substitutions.Evolution.SubstitutionCA

/-! Pure Finite Survival over indexed substitution slots (`WilsonSlots` in `Foundations/`).
Replaces Perron-length / `Real`-valued slot tracking with exact finite inverse systems:
every cut assignment projects monotonically down `forget` and keeps all earlier slot
partners fixed unconditionally. -/
namespace Foundations.Substitutions.Evolution.FiniteSurvivalSlots

open Foundations.Logic.Survival
open Foundations.Substitutions.Evolution.FaceOracle
open PisotSpec PisotSpec.Subst PisotSpec.IntrinsicTiling

noncomputable section
open scoped Classical

section SlotPairing

variable {n : ℕ} {u v : List (Fin n)} (σ : Subst n)

private lemma sum_ab_len {n : ℕ} (w : List (Fin n)) : ∑ a, ab w a = (w.length : ℤ) := by
  induction w with
  | nil => simp [ab]
  | cons x w ih =>
    simp [ab, List.count_cons, Finset.sum_add_distrib] at ih ⊢
    omega

theorem same_width (eq : ab u = ab v) :
    (u.flatMap σ.img).length = (v.flatMap σ.img).length := by
  have e : ab (σ.image u) = ab (σ.image v) := by rw [ab_image, ab_image, eq]
  have s := congrArg (fun z : Fin n → ℤ => ∑ i, z i) e
  change ∑ i, ab (u.flatMap σ.img) i = ∑ i, ab (v.flatMap σ.img) i at s
  rw [sum_ab_len, sum_ab_len] at s
  exact Int.ofNat_inj.mp s

/-- Both orders retain the original parent occurrence and its local child.
A compatible pair occupies the same output column. -/
def Compatible (u v : List (Fin n)) (l : Slot σ u) (r : Slot σ v) : Prop :=
  (place σ u l).val = (place σ v r).val

def partner (eq : ab u = ab v) : Slot σ u ≃ Slot σ v :=
  (Equiv.ofBijective _ (place_bijective σ u)).trans
    ((finCongr (same_width σ eq)).trans (Equiv.ofBijective _ (place_bijective σ v)).symm)

theorem partner_at (eq : ab u = ab v) (l : Slot σ u) :
    Compatible σ u v l (partner σ eq l) := by
  let e := Equiv.ofBijective _ (place_bijective σ v)
  let j := finCongr (same_width σ eq) (place σ u l)
  exact (congrArg Fin.val (e.apply_symm_apply j)).symm

theorem compatible_iff (eq : ab u = ab v) (l : Slot σ u) (r : Slot σ v) :
    Compatible σ u v l r ↔ partner σ eq l = r := by
  refine ⟨fun hit => (place_bijective σ v).1 (Fin.ext
    ((partner_at σ eq l).symm.trans hit)), ?_⟩
  rintro rfl
  exact partner_at σ eq _

def jointMatrix (u v : List (Fin n)) : Matrix (Slot σ u) (Slot σ v) ℤ :=
  fun l r => if Compatible σ u v l r then 1 else 0

theorem from_slots (eq : ab u = ab v) (l : Slot σ u) (r : Slot σ v) :
    jointMatrix σ u v l r =
      ∑ j, slotMatrix σ u l j * slotMatrix σ v r (finCongr (same_width σ eq) j) := by
  simp only [slotMatrix,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  unfold jointMatrix Compatible
  have matchAt : place σ v r = finCongr (same_width σ eq) (place σ u l) ↔
      (place σ u l).val = (place σ v r).val := by rw [eq_comm,Fin.ext_iff]; rfl
  split
  · next h => rw [if_pos (matchAt.mpr h)]
  · next h => rw [if_neg (mt matchAt.mp h)]

theorem identity_block (eq : ab u = ab v) :
    (jointMatrix σ u v).submatrix id (partner σ eq) = 1 := by
  ext l r
  simp only [Matrix.submatrix_apply,id_eq,jointMatrix,compatible_iff σ eq,
    Equiv.apply_eq_iff_eq,Matrix.one_apply]

/-- Read the rank of a finite identity block using its right inverse.
The dimension argument uses only a finite spanning family. -/
theorem rank_of_pivots {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    (Y : Matrix I J ℤ) (p : I → J) (block : Y.submatrix id p = 1) :
    (Y.map (Int.castRingHom ℚ)).rank = Fintype.card I := by
  classical
  let A := Y.map (Int.castRingHom ℚ)
  let B : Matrix J I ℚ := Matrix.of fun j i => if p i = j then 1 else 0
  have split : A * B = 1 := by
    ext i j
    have entry : Y i (p j) = if i = j then 1 else 0 := by
      simpa only [Matrix.submatrix_apply,id_eq,Matrix.one_apply] using congrFun (congrFun block i) j
    simp only [Matrix.mul_apply,B,Matrix.of_apply,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq,Finset.mem_univ,if_true,A,Matrix.map_apply,entry,Matrix.one_apply]
    split
    · exact map_one _
    exact map_zero _
  have onto : Function.Surjective A.mulVecLin := by
    intro x
    refine ⟨B.mulVec x,?_⟩
    change A.mulVec (B.mulVec x) = x
    rw [Matrix.mulVec_mulVec,split,Matrix.one_mulVec]
  change Module.finrank ℚ (LinearMap.range A.mulVecLin) = _
  rw [LinearMap.range_eq_top.mpr onto,finrank_top]
  apply Module.finrank_eq_of_rank_eq
  let basis := Pi.basisFun ℚ I
  have card : Fintype.card (Set.range basis) = Fintype.card I :=
    Fintype.card_congr (Equiv.ofInjective basis basis.injective).symm
  apply le_antisymm
  · rw [Module.rank_def]
    apply ciSup_le'
    intro s
    rw [← card]
    exact linearIndependent_le_span _ s.property _ basis.span_eq
  simpa only [Cardinal.mk_fintype] using basis.linearIndependent.cardinal_le_rank

theorem full_rank (eq : ab u = ab v) :
    ((jointMatrix σ u v).map (Int.castRingHom ℚ)).rank = (u.flatMap σ.img).length := by
  rw [rank_of_pivots _ _ (identity_block σ eq),
    Fintype.card_congr (Equiv.ofBijective _ (place_bijective σ u)), Fintype.card_fin]

/-- The pivot in the matched column is the only nonzero row of the
permuted identity block. -/
theorem column_unique (eq : ab u = ab v)
    (j : Fin (u.flatMap σ.img).length) :
    ∃! z : Slot σ u × Slot σ v, place σ u z.1 = j ∧
      place σ v z.2 = finCongr (same_width σ eq) j := by
  let e := Equiv.ofBijective _ (place_bijective σ u)
  let l := e.symm j
  have left : place σ u l = j := e.apply_symm_apply j
  have right : place σ v (partner σ eq l) = finCongr (same_width σ eq) j :=
    Fin.ext ((partner_at σ eq l).symm.trans (congrArg Fin.val left))
  refine ⟨(l,partner σ eq l),⟨left,right⟩,?_⟩
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  have ex : x = l := (place_bijective σ u).1 (hx.trans left.symm)
  have hit : Compatible σ u v l y :=
    (congrArg Fin.val left).trans (congrArg Fin.val hy).symm
  have pivot : (1 : Matrix (Slot σ u) (Slot σ u) ℤ) l ((partner σ eq).symm y) = 1 := by
    rw [← identity_block σ eq,Matrix.submatrix_apply,id_eq,Equiv.apply_symm_apply,jointMatrix,if_pos hit]
  have pos : l = (partner σ eq).symm y := by
    by_contra no
    rw [Matrix.one_apply_ne no] at pivot
    exact zero_ne_one pivot
  exact Prod.ext ex ((partner σ eq).eq_symm_apply.mp pos).symm

end SlotPairing

section FiniteSurvivalHistory

variable {n : ℕ} {u v : List (Fin n)} (eq : ab u = ab v)

abbrev ruleAt (seq : List (Rule n)) (k : ℕ) : Subst n := Ravel.CA.rule (Ravel.CA.blocks seq k)
abbrev Pos (τ : Subst n) (w : List (Fin n)) : Type := Fin (w.flatMap τ.img).length

/-- Both slots occupy the prescribed output position. -/
abbrev PairAt (τ : Subst n) (j : Pos τ u) : Type :=
  {z : Slot τ u × Slot τ v // place τ u z.1 = j ∧
    place τ v z.2 = finCongr (same_width τ eq) j}

theorem inhabited_column (τ : Subst n) (j : Pos τ u) : Nonempty (PairAt eq τ j) := by
  obtain ⟨z, h, _⟩ := column_unique τ eq j
  exact ⟨⟨z, h⟩⟩

theorem column_singleton (τ : Subst n) (j : Pos τ u) : Subsingleton (PairAt eq τ j) := by
  constructor
  intro a b
  exact Subtype.ext ((column_unique τ eq j).unique a.property b.property)

/-- Retain the entire compatible assignment at every cut up to and including `k`. -/
abbrev HistoryAt (seq : List (Rule n)) (k : ℕ) : Type :=
  ∀ r : Fin (k + 1), ∀ j : Pos (ruleAt seq r.val) u, PairAt eq (ruleAt seq r.val) j

def forget (seq : List (Rule n)) (k : ℕ) (h : HistoryAt eq seq (k + 1)) :
    HistoryAt eq seq k := fun r => h r.castSucc

theorem unique_assignment (seq : List (Rule n)) :
    ∃! b : ∀ k, HistoryAt eq seq k, IsThread (forget eq seq) b := by
  let _ : ∀ k, Nonempty (HistoryAt eq seq k) :=
    fun _ => ⟨fun _ j => Classical.choice (inhabited_column eq _ j)⟩
  obtain ⟨b, hb⟩ := thread_exists (forget eq seq)
  refine ⟨b, hb, fun c _ => ?_⟩
  funext k r j
  exact (column_singleton eq _ j).elim _ _

theorem slot_survival (seq : List (Rule n)) :
    CompleteSurvival.{0, 0} (forget eq seq) ∧
    (∃! _b : Thread (forget eq seq), True) := by
  let _ : ∀ k, Nonempty (HistoryAt eq seq k) :=
    fun _ => ⟨fun _ j => Classical.choice (inhabited_column eq _ j)⟩
  let _ : ∀ k, Subsingleton (HistoryAt eq seq k) := fun _ =>
    ⟨fun _ _ => by funext r j; exact (column_singleton eq _ j).elim _ _⟩
  let _ : ∀ k, Finite (HistoryAt eq seq k) := fun k => Finite.of_fintype _
  obtain ⟨cs, _⟩ := complete_survival.{0, 0} (forget eq seq)
  obtain ⟨b, hb, uniq⟩ := unique_assignment eq seq
  exact ⟨cs, ⟨⟨b, hb⟩, trivial, fun c _ => Subtype.ext (uniq c.val c.property)⟩⟩

theorem old_columns_fixed (seq : List (Rule n)) (k m : ℕ) (h : k ≤ m)
    (p : HistoryAt eq seq m) (b : Thread (forget eq seq)) :
    project (forget eq seq) h p = b.val k := by
  funext r j
  exact (column_singleton eq _ j).elim _ _

theorem on_thread (seq : List (Rule n)) (b : Thread (forget eq seq)) (k : ℕ)
    (j : Pos (ruleAt seq k) u) :
    let z := (b.val k (Fin.last k) j).val
    Compatible (ruleAt seq k) u v z.1 z.2 ∧
      partner (ruleAt seq k) eq z.1 = z.2 := by
  let z := b.val k (Fin.last k) j
  have matchPos : Compatible (ruleAt seq k) u v z.val.1 z.val.2 :=
    (congrArg Fin.val z.property.1).trans (congrArg Fin.val z.property.2).symm
  exact ⟨matchPos, (compatible_iff _ eq _ _).mp matchPos⟩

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

/-- Pure linear address evaluation on paired cuts without any real-width or Perron functional. -/
def prefixAt (τ : Subst n) (w : List (Fin n)) (s : Slot τ w) : Fin n → ℤ :=
  fun a => (((w.take s.1.val).map (fun x => (τ.img x).count a)).sum : ℤ) +
    (((τ.img (w.get s.1)).take s.2.val).count a : ℤ)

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

/-- Changing word horizons and substitution depths share one inverse system. -/
theorem table_survival {U V : ℕ → List (Fin n)} (e : ∀ h, ab (U h) = ab (V h))
    (seq : List (Rule n)) :
    CompleteSurvival.{0,0} (restrictTable e seq) ∧
      (∃! _b : Thread (restrictTable e seq), True) := by
  let _ : ∀ k, Nonempty (Table e seq k) :=
    fun _ => ⟨fun h _ j => Classical.choice (inhabited_column (e h.val) _ j)⟩
  have cs := (complete_survival.{0,0} (restrictTable e seq)).1
  obtain ⟨b⟩ := cs.existence.mpr inferInstance
  refine ⟨cs,b,trivial,fun c _ => Subtype.ext ?_⟩
  funext k h r j
  exact (column_singleton (e h.val) _ j).elim _ _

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

end FiniteSurvivalHistory

#print axioms full_rank
#print axioms table_survival

#print axioms same_width
#print axioms column_unique
#print axioms unique_assignment
#print axioms slot_survival
#print axioms partner_exact
end
end Foundations.Substitutions.Evolution.FiniteSurvivalSlots
