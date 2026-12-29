import Foundations.Logic.FiniteSurvival

/-! All five finite survival conclusions on inverse systems that may have
empty levels. A failed system has a first empty level and no stable point
at any earlier or later level. -/
namespace Foundations.Logic.Survival
universe u v
variable {L : ℕ → Type u} (f : ∀ m, L (m+1) → L m)

structure CompleteSurvival : Prop where
  existence : Nonempty (Thread f) ↔ ∀ m, Nonempty (L m)
  extension : ∀ m (x : L m), (∃ b : Thread f, b.val m = x) ↔ x ∈ stableImage f m
  stabilization : ∀ m, ∃ j : ℕ, ∀ k ≥ j,
    Set.range (project f (Nat.le_add_right m k)) = stableImage f m
  determinacy : ∀ (N : ℕ) (A : Set Baire), (∀ σ τ σ' τ' : Strategy,
    (∀ i : Fin N, play σ τ i = play σ' τ' i) →
    (play σ τ ∈ A ↔ play σ' τ' ∈ A)) → Determined A
  observation : ∀ (Y : Type v) (m : ℕ) (obs : Thread f → Y),
    (∀ a b, (∀ k ≤ m, a.val k = b.val k) → obs a = obs b) ↔
    ∃! g : stableImage f m → Y, ∀ b, g (atCut m b) = obs b

def FirstEmpty (L : ℕ → Type u) (m : ℕ) :=
  (∀ k < m, Nonempty (L k)) ∧ ∀ k ≥ m, IsEmpty (L k)

theorem complete_survival [∀ m, Finite (L m)] :
    CompleteSurvival.{u,v} f ∧
    (Nonempty (Thread f) ∨ (∃! m, FirstEmpty L m) ∧ ∀ k, stableImage f k = ∅) := by
  classical
  have necessary : Nonempty (Thread f) → ∀ m, Nonempty (L m) :=
    fun ⟨b⟩ m => ⟨b.val m⟩
  by_cases live : ∀ m, Nonempty (L m)
  · let _ : ∀ m, Nonempty (L m) := live
    obtain ⟨⟨b,hb⟩,ext,stable,game,obs⟩ := finite_compatibilist_survival.{u,v} f
    have existsThread : Nonempty (Thread f) := ⟨⟨b,hb⟩⟩
    exact ⟨⟨⟨necessary,fun _ => existsThread⟩,ext,stable,game,obs⟩,Or.inl existsThread⟩
  have dead := not_forall.mp live
  let m := Nat.find dead
  have empty (k : ℕ) (le : m ≤ k) : IsEmpty (L k) :=
    ⟨fun y => Nat.find_spec dead ⟨project f le y⟩⟩
  have none (b : Thread f) : False := (empty m le_rfl).false (b.val m)
  have void (k : ℕ) {x : L k} (hx : x ∈ stableImage f k) : False := by
    obtain ⟨y,_⟩ := hx m
    exact (empty _ (Nat.le_add_left _ _)).false y
  have prior (k : ℕ) (lt : k < m) : Nonempty (L k) :=
    not_not.mp (Nat.find_min dead lt)
  refine ⟨⟨⟨necessary,fun h => (live h).elim⟩,?_,images_stabilize f,finite_determined,?_⟩,
    Or.inr ⟨⟨m,⟨prior,empty⟩,?_⟩,?_⟩⟩
  · exact fun k x => ⟨fun ⟨b,_⟩ => (none b).elim,fun h => (void k h).elim⟩
  · intro Y k obs
    constructor
    · intro _
      exact ⟨fun x => (void k x.property).elim,fun b => (none b).elim,
        fun _ _ => funext fun x => (void k x.property).elim⟩
    exact fun _ b => (none b).elim
  · intro j hj
    rcases lt_trichotomy j m with lt|eq|lt
    · exact ((prior j lt).elim (hj.2 j le_rfl).false).elim
    · exact eq
    exact ((hj.1 m lt).elim (empty m le_rfl).false).elim
  intro k
  exact Set.eq_empty_iff_forall_notMem.mpr fun _ hx => void k hx

#print axioms complete_survival
end Foundations.Logic.Survival
