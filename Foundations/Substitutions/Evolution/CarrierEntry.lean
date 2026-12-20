import Foundations.Substitutions.Evolution.LiveRefinement
import Foundations.Substitutions.Evolution.FaceTrace
import Foundations.Substitutions.Dynamics.CompatibleReturnCarrier

/-! Local first entry on a refined edge through a running cut.
The ordered incidence columns carry a prefix displacement. Actual
ancestry is relative to a fixed origin in numerator coordinates. -/
namespace Foundations.Substitutions.Evolution.CarrierEntry
open Foundations Foundations.Substitutions.Dynamics Foundations.LevelNaturality Foundations.FirstEntryCarrier
open Foundations.FiniteAdelicCarrier Foundations.Spectral Foundations.WordSubstitution
open CausalSectors BoundaryClock AncestryMemory FaceOracle
open PisotSpec.NonunitReturnSeparation
noncomputable section
variable {n : ℕ}

def blockTower (M : Matrix (Fin n) (Fin n) ℤ) : ForwardLevelTower M where
  carrier k := {
    carrier := Set.range (advance M k)
    zero_mem' := ⟨0, by
      have h := advance_additive M k 0 0
      simp at h
      exact h⟩
    add_mem' := by
      rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      exact ⟨a+b,advance_additive M k a b⟩
    neg_mem' := by
      rintro _ ⟨a,rfl⟩
      exact ⟨-a,advance_neg M k a⟩ }
  step k x := by
    rintro ⟨v,rfl⟩
    exact ⟨v,advance_succ M k v⟩

def blockHistory (M : Matrix (Fin n) (Fin n) ℤ) (v : Addr n) :
    CompatibleSection M (blockTower M) where
  value k := advance M k v
  mem _ := ⟨v,rfl⟩
  natural k := advance_succ M k v

theorem block_adelic {σ : Substitution (Fin n)} (P : PerronData σ)
    (places : PrimeFamily) (v : Addr n) (m k : ℕ) :
    let h := blockHistory (incidenceMatrixInt σ) v
    embedLattice places P (h.value (m+k)) =
      carrierAdvance places P k (embedLattice places P (h.value m)) := by
  dsimp only
  rw [CompatibleSection.value_add,embedLattice_advance]

/-- An Oracle occurrence fixes the unique displacement of the *same*
source. No chosen rule for clocks or update times enters this identity. -/
theorem unique_descendant {q p : TracePoint n} {col : Fin n → Vec n}
    {s : Rule n} {k : Nat} (h : retreat q col s k = some p)
    (v w : Addr n) :
    q.2 - w = p.2 - v ↔ w = v + width col ((s q.1).take k) := by
  have e : q.2 = p.2 + width col ((s q.1).take k) := by
    funext i
    exact ((retreat_displacement h).2 i).symm
  constructor
  · intro a
    rw [e] at a
    apply sub_eq_zero.mp
    calc
      _ = (p.2 - v) - (p.2 + width col ((s q.1).take k) - w) := by abel
      _ = 0 := sub_eq_zero.mpr a.symm
  · intro a
    rw [a,e]
    abel

theorem unique_from_clock {σ : PisotSpec.Subst n} {β : ℝ} {u : Fin n → ℝ}
    (det : σ.mat.det ≠ 0) (p : PisotSpec.IsPisotPoly σ.mat.charpoly β)
    (cost : σ.LengthVec β u) (v d w : Addr n) :
    observedLength u w = observedLength u v + observedLength u d ↔ w = v+d := by
  have e : observedLength u (v+d) = observedLength u v + observedLength u d := by
    simp [observedLength,mul_add,Finset.sum_add_distrib]
  rw [← e]
  exact (RefinementClock.time_injective det p cost).eq_iff

variable {S : Finset (Addr n)} {u : Fin n → ℝ}

/-- The oriented face enters at its producer's firing and is consumed
at its receiver. -/
def crossing (T : Addr n → ℝ) (p q : Addr n) (t : ℝ) :=
  T p ≤ t ∧ t < T q

theorem first_crossing (T : Addr n → ℝ) (p q : Addr n) (lt : T p < T q) :
    IsLeast {t | crossing T p q t} (T p) :=
  ⟨⟨le_rfl,lt⟩,fun _ h => h.1⟩

/-- Deadline at a common target while the active parent is p. -/
def deadline (S : Finset (Addr n)) (u : Fin n → ℝ) (p y : Addr n) :=
  observedLength u (y - origin S u p)

theorem via_parent {p : Addr n} (hp : p ∈ S) (y : Addr n) :
    deadline S u p y = date S u p + (observedLength u y - observedLength u p) := by
  rw [deadline,difference,date,(origin_spec u hp).2.2]
  ring

theorem jump_eq_wait {p q : Addr n} (hp : p ∈ S) (hq : q ∈ S)
    (i : Fin n) (edge : q = p + Pi.single i 1) (y : Addr n) :
    deadline S u q y - deadline S u p y = date S u q - (date S u p + u i) := by
  rw [via_parent hq,via_parent hp,edge,weight_step]
  ring

/-- A parent change switches the carried origin exactly at a strict wait. -/
theorem switches {σ : PisotSpec.Subst n} {β : ℝ}
    (det : σ.mat.det ≠ 0) (pol : PisotSpec.IsPisotPoly σ.mat.charpoly β)
    (cost : σ.LengthVec β u) {p q : Addr n} (hp : p ∈ S) (hq : q ∈ S)
    (i : Fin n) (edge : q = p + Pi.single i 1) :
    origin S u p ≠ origin S u q ↔ date S u p + u i < date S u q := by
  have law := jump_eq_wait (u:=u) hp hq i edge q
  have legal : date S u p + u i ≤ date S u q := by
    rw [edge] at hq ⊢
    exact (date_legal S u).2 p hp i hq
  constructor
  · intro ne
    apply lt_of_le_of_ne legal
    intro eq
    have same : deadline S u q q = deadline S u p q := by linarith
    unfold deadline at same
    have same' := RefinementClock.time_injective det pol cost same
    apply ne; exact (sub_left_inj.mp (show origin S u p - q = origin S u q - q by linear_combination same'))
  · intro h same
    unfold deadline at law
    rw [same] at law
    linarith


/-- A word has one internal handoff at each of the indices below n.
The event indexed by i is the transition from producer i to i+1.
Hit sets are defined by observation of the carrier itself. -/
def changed (S : Finset (Addr n)) (u : Fin n → ℝ) (N : ℕ) (k : ℕ) :
    Set (ℕ → Addr n) :=
  {v | k < N ∧ origin S u (v k) ≠ origin S u (v (k+1))}

theorem first_change {σ : PisotSpec.Subst n} {β : ℝ}
    (det : σ.mat.det ≠ 0) (pol : PisotSpec.IsPisotPoly σ.mat.charpoly β)
    (cost : σ.LengthVec β u) (N : ℕ) (v : ℕ → Addr n) (axis : ℕ → Fin n)
    (live : ∀ i, i ≤ N → v i ∈ S)
    (steps : ∀ i, i < N → v (i+1) = v i + Pi.single (axis i) 1)
    (k : ℕ) :
    v ∈ firstEntry (changed S u N) k ↔
      k < N ∧ date S u (v k) + u (axis k) < date S u (v (k+1)) ∧
      ∀ j < k, date S u (v (j+1)) = date S u (v j) + u (axis j) := by
  have sw (i : ℕ) (hi : i < N) := switches det pol cost (live i hi.le)
    (live (i+1) hi) (axis i) (steps i hi)
  constructor
  · rintro ⟨⟨lt,ne⟩,earlier⟩
    refine ⟨lt,(sw k lt).mp ne,?_⟩
    intro j hj
    have jn := hj.trans lt
    have no : ¬ origin S u (v j) ≠ origin S u (v (j+1)) := by
      intro h
      exact earlier (Set.mem_iUnion.mpr ⟨⟨j,hj⟩,jn,h⟩)
    have eq := not_not.mp no
    rw [date,date,(origin_spec u (live (j+1) jn)).2.2,
      (origin_spec u (live j jn.le)).2.2,eq]
    rw [steps j jn,weight_step]
    ring
  · rintro ⟨lt,h,prev⟩
    refine ⟨⟨lt,(sw k lt).mpr h⟩,?_⟩
    intro bad
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp bad
    have e := (sw j.val (j.isLt.trans lt)).mp hj.2
    exact e.ne (prev j.val j.isLt).symm

theorem first_change_time {σ : PisotSpec.Subst n} {β : ℝ}
    (det : σ.mat.det ≠ 0) (pol : PisotSpec.IsPisotPoly σ.mat.charpoly β)
    (cost : σ.LengthVec β u) (N : ℕ) (v : ℕ → Addr n) (axis : ℕ → Fin n)
    (live : ∀ i, i ≤ N → v i ∈ S)
    (steps : ∀ i, i < N → v (i+1) = v i + Pi.single (axis i) 1)
    (existsHit : v ∈ ⋃ k, changed S u N k) (k : ℕ) :
    firstTime (changed S u N) ⟨v,existsHit⟩ = k ↔
      k < N ∧ date S u (v k) + u (axis k) < date S u (v (k+1)) ∧
      ∀ j < k, date S u (v (j+1)) = date S u (v j) + u (axis j) := by
  exact (mem_firstEntry_iff_firstTime_eq _ ⟨v,existsHit⟩ k).symm.trans
    (first_change det pol cost N v axis live steps k)


/-- The carrier for an ordered prefix is computed directly from the
occurrences, advancing their basis labels through incidence. -/
def columnsAt (M : Matrix (Fin n) (Fin n) ℤ) (level : ℕ) (i : Fin n) :=
  (blockHistory M (basisVector i)).value level

theorem prefix_vector (M : Matrix (Fin n) (Fin n) ℤ) (level : ℕ) (w : List (Fin n)) :
    width (columnsAt M level) w = advance M level (wordVector w) := by
  induction w with
  | nil =>
    rw [wordVector_nil,show advance M level 0 = 0 by
      have e := advance_additive M level 0 0
      simp at e
      exact e]
    funext i
    simp [width]
  | cons a w ih =>
    rw [show wordVector (a::w) = basisVector a + wordVector w by
      simpa using wordVector_append [a] w, advance_additive,← ih]
    funext i
    simp [width,columnsAt,blockHistory]

/-- Retaining the embedded source along one actual Oracle child
forces the prefix rule, with no candidate weights or output map given. -/
theorem adelic_transport {σ : Substitution (Fin n)} (P : PerronData σ)
    (places : PrimeFamily) (hne : 0 < places.count)
    (level : ℕ) {q p : TracePoint n} {s : Rule n} {j : ℕ}
    (edge : retreat q (columnsAt (incidenceMatrixInt σ) level) s j = some p)
    (v w : Addr n) :
    embedLattice places P (q.2 - w) = embedLattice places P (p.2 - v) ↔
      embedLattice places P (w-v) =
        carrierAdvance places P level (embedLattice places P (wordVector ((s q.1).take j))) := by
  rw [← embedLattice_advance, (embedLattice_injective_of_nonempty places P hne).eq_iff,
      (embedLattice_injective_of_nonempty places P hne).eq_iff,
      unique_descendant edge, prefix_vector, sub_eq_iff_eq_add']
  
/-- Each face's first crossing is the first native cut containing it. -/
def faceHit (T : Addr n → ℝ) (clock : ℕ → ℝ) (k : ℕ) :
    Set (Addr n × Addr n) := {e | crossing T e.1 e.2 (clock k)}

theorem first_at_emission (T : Addr n → ℝ) (clock : ℕ → ℝ) (p q : Addr n)
    (k : ℕ) (dateEq : clock k = T p) (lt : T p < T q)
    (prior : ∀ i < k, clock i < clock k) :
    (p,q) ∈ firstEntry (faceHit T clock) k := by
  constructor
  · exact ⟨dateEq.ge,dateEq.trans_lt lt⟩
  · intro early
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp early
    exact (prior j.val j.isLt).not_ge (dateEq.le.trans hj.1)

end
end Foundations.Substitutions.Evolution.CarrierEntry
