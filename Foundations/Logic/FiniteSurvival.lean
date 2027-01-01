import Foundations.Logic.CapacityRank
import Foundations.Logic.Survival
import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.CategoryTheory.Functor.OfSequence

/-! Finite inverse systems and finite-horizon games. -/
namespace Foundations.Logic.Survival
open CategoryTheory CategoryTheory.FunctorToTypes Opposite

universe u v
section Levels

variable {L : ℕ → Type u} (f : ∀ n, L (n + 1) → L n)

def IsThread (b : ∀ n, L n) : Prop := ∀ n, f n (b (n+1)) = b n

abbrev Thread := {b : ∀ n, L n // IsThread f b}

def diagram : ℕᵒᵖ ⥤ Type u :=
  Functor.ofOpSequence (X := L) (fun n => ↾(f n))

def project {n m : ℕ} (h : n ≤ m) : L m → L n :=
  (diagram f).map (homOfLE h).op

theorem project_next (n : ℕ) (x : L (n+1)) :
    project f (Nat.le_succ n) x = f n x := by
  unfold project diagram
  rw [Functor.ofOpSequence_map_homOfLE_succ]
  rfl

theorem project_comp {n m k : ℕ} (a : n ≤ m) (b : m ≤ k) (x : L k) :
    project f (a.trans b) x = project f a (project f b x) := by
  unfold project
  rw [show (homOfLE (a.trans b)).op = (homOfLE b).op ≫ (homOfLE a).op from
    Subsingleton.elim _ _, Functor.map_comp]
  rfl

theorem project_thread (b : Thread f) {n m : ℕ} (h : n ≤ m) :
    project f h (b.val m) = b.val n := by
  induction m, h using Nat.le_induction with
  | base =>
    unfold project
    rw [show (homOfLE (le_refl n)).op = 𝟙 (op n) from Subsingleton.elim _ _,(diagram f).map_id]
    rfl
  | succ m h ih =>
    rw [project_comp f h (Nat.le_succ m),project_next,b.property,ih]

def stableImage (n : ℕ) : Set (L n) :=
  {x | ∀ j : ℕ, x ∈ Set.range (project f (Nat.le_add_right n j))}

theorem stable_iff (n : ℕ) (x : L n) :
    x ∈ stableImage f n ↔ x ∈ (diagram f).eventualRange (op n) := by
  refine Iff.trans ?_ ((diagram f).mem_eventualRange_iff (j := op n) (x := x)).symm
  constructor
  · intro hx i h
    obtain ⟨m⟩ := i
    have le : n ≤ m := leOfHom h.unop
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [show h = (homOfLE (Nat.le_add_right n j)).op from Subsingleton.elim _ _]
    exact hx j
  · intro hx j
    exact hx (homOfLE (Nat.le_add_right n j)).op

def ofSection (b : (diagram f).sections) : Thread f :=
  ⟨fun n => b.val (op n),fun n =>
    (project_next f n _).symm.trans (b.property (homOfLE (Nat.le_succ n)).op)⟩

variable [∀ n, Finite (L n)]

open Foundations.Logic.CapacityRank

/-- The reachable coordinates span a descending sequence of subspaces
in the fixed output space at n. A final rank fixes the actual image. -/
theorem images_stabilize (n : ℕ) :
    ∃ j : ℕ, ∀ k ≥ j, Set.range (project f (Nat.le_add_right n k)) = stableImage f n := by
  classical
  let _ := Fintype.ofFinite (L n)
  let R := fun j => Set.range (project f (Nat.le_add_right n j))
  have desc : Antitone R := by
    intro j k le
    rintro _ ⟨y,rfl⟩
    exact ⟨project f (Nat.add_le_add_left le n) y,
      (project_comp f (Nat.le_add_right n j) (Nat.add_le_add_left le n) y).symm⟩
  obtain ⟨j,fixed⟩ := stabilize R desc
  refine ⟨j,fun k hk => Set.Subset.antisymm ?_ (fun _ hx => hx k)⟩
  intro x hx d
  have incl : R k ⊆ R (max k d) :=
    ((fixed k hk).trans (fixed _ (hk.trans (le_max_left k d))).symm).le
  exact desc (le_max_right k d) (incl hx)

theorem mittagLeffler : (diagram f).IsMittagLeffler := by
  apply (diagram f).isMittagLeffler_iff_eventualRange.mpr
  rintro ⟨n⟩
  obtain ⟨j,stable⟩ := images_stabilize f n
  refine ⟨op (n+j),(homOfLE (Nat.le_add_right n j)).op,?_⟩
  exact (Set.ext (stable_iff f n)).symm.trans (stable j le_rfl).symm

/-- Lift a stable coordinate through the next stabilized image. -/
theorem stable_lift (n : ℕ) (x : stableImage f n) :
    ∃ y : stableImage f (n+1), f n y.val = x.val := by
  obtain ⟨j,hj⟩ := images_stabilize f (n+1)
  have reach (m : ℕ) (h : n ≤ m) : x.val ∈ Set.range (project f h) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    exact x.property k
  have mem := reach (n+1+j) ((Nat.le_succ n).trans (Nat.le_add_right _ j))
  obtain ⟨z,hz⟩ := mem
  refine ⟨⟨project f (Nat.le_add_right (n+1) j) z,?_⟩,?_⟩
  · rw [← hj j le_rfl]
    exact Set.mem_range_self _
  exact (project_next f n _).symm.trans
    ((project_comp f (Nat.le_succ n) (Nat.le_add_right (n+1) j) z).symm.trans hz)

theorem extends_iff (n : ℕ) (x : L n) :
    (∃ b : Thread f, b.val n = x) ↔ x ∈ stableImage f n := by
  constructor
  · rintro ⟨b,rfl⟩ j
    exact ⟨b.val (n+j),project_thread f b _⟩
  intro hx
  let y : ∀ k, stableImage f (n+k) := Nat.rec (motive := fun k => stableImage f (n+k))
    ⟨x,hx⟩ (fun k a => (stable_lift f (n+k) a).choose)
  have step (k : ℕ) : f (n+k) (y (k+1)).val = (y k).val :=
    (stable_lift f (n+k) (y k)).choose_spec
  let b : ∀ k, L k := fun k => project f (Nat.le_add_left k n) (y k).val
  have chain : IsThread f b := by
    intro j
    unfold b
    rw [← project_next f j, ← project_comp f, ← step j, ← project_next f (n+j), ← project_comp f]
  have back (k : ℕ) : project f (Nat.le_add_right n k) (y k).val = x := by
    induction k with
    | zero =>
      change (diagram f).map (homOfLE (le_refl n)).op x = x
      rw [show (homOfLE (le_refl n)).op = 𝟙 (op n) from Subsingleton.elim _ _, (diagram f).map_id]
      rfl
    | succ k ih =>
      rw [project_comp f (Nat.le_add_right n k) (Nat.le_succ (n+k)),project_next,step]
      exact ih
  exact ⟨⟨b,chain⟩,back n⟩

variable [∀ n, Nonempty (L n)]

theorem thread_exists : ∃ b : ∀ n, L n, IsThread f b := by
  obtain ⟨j,stable⟩ := images_stabilize f 0
  let y : L (0+j) := Classical.choice inferInstance
  have mem := Set.mem_range_self (f := project f (Nat.le_add_right 0 j)) y
  rw [stable j le_rfl] at mem
  obtain ⟨b,_⟩ := (extends_iff f 0 _).mpr mem
  exact ⟨b.val,b.property⟩

end Levels

section Game

abbrev Strategy := List ℕ → ℕ

theorem run_length (σ τ : Strategy) (n : ℕ) : (run σ τ n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run,List.length_append,ih,List.length_singleton]

theorem run_prefix {σ τ σ' τ' : Strategy} {n : ℕ} (same : run σ τ n = run σ' τ' n) :
    ∀ i : Fin n, play σ τ i = play σ' τ' i := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    change run σ τ n ++ [play σ τ n] = run σ' τ' n ++ [play σ' τ' n] at same
    have h := congrArg List.reverse same
    simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,List.cons.injEq] at h
    intro i
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with lt|eq
    · exact ih (List.reverse_injective h.2) ⟨i,lt⟩
    · rw [eq]
      exact h.1

/-- The terminal test only needs histories that are actually reached. -/
def win (A : Set Baire) : ℕ → List ℕ → Prop
  | 0, h => ∃ σ τ : Strategy, run σ τ h.length = h ∧ play σ τ ∈ A
  | k+1, h => if h.length % 2 = 0 then ∃ x, win A k (h ++ [x])
              else ∀ x, win A k (h ++ [x])

private noncomputable def moveFor (P : ℕ → Prop) : ℕ := by
  classical
  exact if h : ∃ i, P i then h.choose else 0

private theorem moveFor_spec {P : ℕ → Prop} (h : ∃ i, P i) : P (moveFor P) := by
  rw [moveFor,dif_pos h]
  exact h.choose_spec

noncomputable def firstStrategy (N : ℕ) (A : Set Baire) : Strategy :=
  fun h => moveFor fun i => win A (N - (h.length+1)) (h ++ [i])

noncomputable def secondStrategy (N : ℕ) (A : Set Baire) : Strategy :=
  fun h => moveFor fun i => ¬ win A (N - (h.length+1)) (h ++ [i])

theorem first_wins (A : Set Baire) (N : ℕ) (τ : Strategy) (k n : ℕ)
    (endAt : n + k = N) :
    win A k (run (firstStrategy N A) τ n) → win A 0 (run (firstStrategy N A) τ N) := by
  induction k generalizing n with
  | zero => rw [Nat.add_zero] at endAt; rw [endAt]; exact id
  | succ k ih =>
    let σ := firstStrategy N A
    let h := run σ τ n
    have len : h.length = n := run_length _ _ _
    intro good
    apply ih (n+1) (by omega)
    change win A (k+1) h at good
    rw [win,len] at good
    change win A k (h ++ [if n % 2 = 0 then σ h else τ h])
    by_cases turn : n % 2 = 0
    · rw [if_pos turn] at good ⊢
      have rem : N - (h.length+1) = k := by omega
      unfold σ firstStrategy
      rw [rem]
      exact moveFor_spec good
    · rw [if_neg turn] at good ⊢
      exact good (τ h)

theorem second_wins (A : Set Baire) (N : ℕ) (σ : Strategy) (k n : ℕ)
    (endAt : n + k = N) :
    ¬ win A k (run σ (secondStrategy N A) n) → ¬ win A 0 (run σ (secondStrategy N A) N) := by
  induction k generalizing n with
  | zero => rw [Nat.add_zero] at endAt; rw [endAt]; exact id
  | succ k ih =>
    let τ := secondStrategy N A
    let h := run σ τ n
    have len : h.length = n := run_length _ _ _
    intro bad
    apply ih (n+1) (by omega)
    change ¬ win A (k+1) h at bad
    rw [win,len] at bad
    change ¬ win A k (h ++ [if n % 2 = 0 then σ h else τ h])
    by_cases turn : n % 2 = 0
    · rw [if_pos turn] at bad ⊢
      exact fun ok => bad ⟨σ h,ok⟩
    · rw [if_neg turn] at bad ⊢
      have rem : N - (h.length+1) = k := by omega
      unfold τ secondStrategy
      rw [rem]
      exact moveFor_spec (not_forall.mp bad)

/-- Zermelo determinacy, with no bound on the number of choices per turn. -/
theorem finite_determined (N : ℕ) (A : Set Baire)
    (horizon : ∀ σ τ σ' τ' : Strategy, (∀ i : Fin N, play σ τ i = play σ' τ' i) →
      (play σ τ ∈ A ↔ play σ' τ' ∈ A)) : Determined A := by
  by_cases start : win A N []
  · refine Or.inl ⟨firstStrategy N A,fun τ => ?_⟩
    have terminal := first_wins A N τ N 0 (Nat.zero_add N) start
    rw [win,run_length] at terminal
    obtain ⟨σ',τ',same,mem⟩ := terminal
    exact (horizon _ _ _ _ (run_prefix same)).mp mem
  · refine Or.inr ⟨secondStrategy N A,fun σ mem => ?_⟩
    apply second_wins A N σ N 0 (Nat.zero_add N) start
    rw [win,run_length]
    exact ⟨σ,secondStrategy N A,rfl,mem⟩

#print axioms moveFor_spec
end Game

section Observation
variable {L : ℕ → Type u} {f : ∀ n, L (n+1) → L n}

/-- Agreement at one cut already implies agreement on the entire past. -/
theorem agree_below {a b : Thread f} {n : ℕ} (same : a.val n = b.val n)
    (k : ℕ) (hk : k ≤ n) : a.val k = b.val k := by
  rw [← project_thread f a hk,← project_thread f b hk,same]

theorem observation_eq {Y : Type v} (n : ℕ) (obs : Thread f → Y)
    (locality : ∀ a b, (∀ k ≤ n, a.val k = b.val k) → obs a = obs b)
    {a b : Thread f} (agree : ∀ k ≤ n, a.val k = b.val k) : obs a = obs b :=
  locality a b agree

theorem observation_at_cut {Y : Type v} (n : ℕ) (obs : Thread f → Y)
    (locality : ∀ a b, (∀ k ≤ n, a.val k = b.val k) → obs a = obs b)
    {a b : Thread f} (same : a.val n = b.val n) : obs a = obs b :=
  observation_eq n obs locality (agree_below same)

end Observation

section Selector
variable {L : ℕ → Type u} {f : ∀ n, L (n+1) → L n}

/-- A thread always reads in the stable image. -/
def atCut (n : ℕ) (b : Thread f) : stableImage f n :=
  ⟨b.val n,fun j => ⟨b.val (n+j),project_thread f b _⟩⟩

variable [∀ n, Finite (L n)]

theorem atCut_surjective (n : ℕ) : Function.Surjective (atCut (f := f) n) := by
  intro x
  obtain ⟨b,hb⟩ := (extends_iff f n x.val).mpr x.property
  exact ⟨b,Subtype.ext hb⟩

/-- The surviving carriers at the cut are an exact observation space. -/
theorem observation_factors {Y : Type v} (n : ℕ) (obs : Thread f → Y) :
    (∀ a b, (∀ k ≤ n, a.val k = b.val k) → obs a = obs b) ↔
    ∃! g : stableImage f n → Y, ∀ b, g (atCut n b) = obs b := by
  constructor
  · intro localObs
    choose lift right using atCut_surjective (f := f) n
    refine ⟨fun x => obs (lift x),fun b => ?_,fun g hg => ?_⟩
    · exact observation_at_cut n obs localObs (congrArg Subtype.val (right (atCut n b)))
    · funext x
      exact (congrArg g (right x)).symm.trans (hg (lift x))
  · rintro ⟨g,hg,_⟩ a b same
    rw [← hg a,← hg b,show atCut n a = atCut n b from Subtype.ext (same n le_rfl)]

variable [∀ n, Nonempty (L n)]

theorem unique_thread_iff (f : ∀ n, L (n+1) → L n) :
    (∃! b : ∀ n, L n, IsThread f b) ↔ ∀ n, Subsingleton (stableImage f n) := by
  constructor
  · rintro ⟨b,hb,only⟩ n
    constructor
    intro x y
    obtain ⟨a,rfl⟩ := atCut_surjective (f := f) n x
    obtain ⟨c,rfl⟩ := atCut_surjective (f := f) n y
    exact congrArg (atCut n) (show a = c from Subtype.ext
      ((only _ a.property).trans (only _ c.property).symm))
  intro one
  obtain ⟨b,hb⟩ := thread_exists f
  refine ⟨b,hb,fun c hc => ?_⟩
  funext n
  exact congrArg Subtype.val ((one n).elim (atCut n (⟨c,hc⟩ : Thread f)) (atCut n ⟨b,hb⟩))

end Selector

/-- Unique compatible histories can have changing finite readings. -/
def toggleLevel (n : ℕ) := {b : Bool // b = decide (n % 2 = 0)}

def toggle (n : ℕ) (_ : toggleLevel (n+1)) : toggleLevel n := ⟨_,rfl⟩

theorem unique_but_changing :
    (∃! b : ∀ n, toggleLevel n, IsThread toggle b) ∧
    ∀ b : Thread toggle, ¬ ∃ N, ∀ k ≥ N, (b.val k).val = (b.val N).val := by
  constructor
  · refine ⟨fun _ => ⟨_,rfl⟩,fun _ => rfl,fun c _ => ?_⟩
    funext n
    exact Subtype.ext (c n).property
  · rintro b ⟨N,h⟩
    have e := h (N+1) (Nat.le_succ N)
    rw [(b.val (N+1)).property,(b.val N).property] at e
    by_cases even : N % 2 = 0
    · have odd : (N+1) % 2 ≠ 0 := by omega
      simp [odd,even] at e
    · have odd : (N+1) % 2 = 0 := by omega
      simp [odd,even] at e


/-- A unique thread fixes a given earlier coordinate after finite lookahead.
The cutoff may depend on that coordinate. -/
theorem eventually_fixed_projection {L : ℕ → Type u} [∀ n, Finite (L n)]
    [∀ n, Nonempty (L n)] (f : ∀ n, L (n+1) → L n) :
    (∃! b : ∀ n, L n, IsThread f b) ↔
      ∀ n, ∃ x : L n, ∃ j : ℕ, ∀ k ≥ j, ∀ y : L (n+k),
        project f (Nat.le_add_right n k) y = x := by
  rw [unique_thread_iff]
  constructor
  · intro one n
    obtain ⟨b,hb⟩ := thread_exists f
    obtain ⟨j,hj⟩ := images_stabilize f n
    refine ⟨b n,j,fun k hk y => ?_⟩
    have mem := Set.mem_range_self (f := project f (Nat.le_add_right n k)) y
    rw [hj k hk] at mem
    exact congrArg Subtype.val ((one n).elim ⟨_,mem⟩ (atCut n (⟨b,hb⟩ : Thread f)))
  intro fixed n
  obtain ⟨x,j,h⟩ := fixed n
  have value (z : stableImage f n) : z.val = x := by
    obtain ⟨y,hy⟩ := z.property j
    exact hy.symm.trans (h j le_rfl y)
  exact ⟨fun a b => Subtype.ext ((value a).trans (value b).symm)⟩

/-- A thread exists. Exactly the carriers in the stabilized images extend
to threads. Every finite-horizon payoff is determined, and every observation
of a finite past factors uniquely through its last surviving carrier. -/
theorem finite_compatibilist_survival {L : ℕ → Type u}
    [∀ n, Finite (L n)] [∀ n, Nonempty (L n)] (f : ∀ n, L (n+1) → L n) :
    (∃ b : ∀ n, L n, IsThread f b) ∧
    (∀ n (x : L n), (∃ b : Thread f, b.val n = x) ↔ x ∈ stableImage f n) ∧
    (∀ n, ∃ j : ℕ, ∀ k ≥ j, Set.range (project f (Nat.le_add_right n k)) =
      stableImage f n) ∧
    (∀ (N : ℕ) (A : Set Baire), (∀ σ τ σ' τ' : Strategy,
      (∀ i : Fin N, play σ τ i = play σ' τ' i) →
      (play σ τ ∈ A ↔ play σ' τ' ∈ A)) → Determined A) ∧
    (∀ (Y : Type v) (n : ℕ) (obs : Thread f → Y),
      (∀ a b, (∀ k ≤ n, a.val k = b.val k) → obs a = obs b) ↔
      ∃! g : stableImage f n → Y, ∀ b, g (atCut n b) = obs b) :=
  ⟨thread_exists f, extends_iff f, images_stabilize f, finite_determined,
    fun _ n obs => observation_factors n obs⟩

#print axioms finite_compatibilist_survival
end Foundations.Logic.Survival

#print axioms Foundations.Logic.Survival.project_next
#print axioms Foundations.Logic.Survival.project_comp
#print axioms Foundations.Logic.Survival.project_thread
#print axioms Foundations.Logic.Survival.stable_iff
#print axioms Foundations.Logic.Survival.mittagLeffler
#print axioms Foundations.Logic.Survival.images_stabilize
#print axioms Foundations.Logic.Survival.thread_exists
#print axioms Foundations.Logic.Survival.extends_iff
#print axioms Foundations.Logic.Survival.run_length
#print axioms Foundations.Logic.Survival.run_prefix
#print axioms Foundations.Logic.Survival.first_wins
#print axioms Foundations.Logic.Survival.second_wins
#print axioms Foundations.Logic.Survival.finite_determined
#print axioms Foundations.Logic.Survival.agree_below
#print axioms Foundations.Logic.Survival.observation_eq
#print axioms Foundations.Logic.Survival.observation_at_cut
#print axioms Foundations.Logic.Survival.atCut_surjective
#print axioms Foundations.Logic.Survival.observation_factors
#print axioms Foundations.Logic.Survival.unique_thread_iff
#print axioms Foundations.Logic.Survival.unique_but_changing
#print axioms Foundations.Logic.Survival.eventually_fixed_projection
