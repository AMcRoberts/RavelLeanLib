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

theorem column_unique (eq : ab u = ab v)
    (j : Fin (u.flatMap σ.img).length) :
    ∃! z : Slot σ u × Slot σ v, place σ u z.1 = j ∧
      place σ v z.2 = finCongr (same_width σ eq) j := by
  obtain ⟨l, hl⟩ := (place_bijective σ u).2 j
  obtain ⟨r, hr⟩ := (place_bijective σ v).2 (finCongr (same_width σ eq) j)
  exact ⟨(l, r), ⟨hl, hr⟩, fun z h => Prod.ext ((place_bijective σ u).1 (h.1.trans hl.symm))
    ((place_bijective σ v).1 (h.2.trans hr.symm))⟩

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

end FiniteSurvivalHistory

#print axioms same_width
#print axioms column_unique
#print axioms unique_assignment
#print axioms slot_survival
#print axioms partner_exact
end
end Foundations.Substitutions.Evolution.FiniteSurvivalSlots
