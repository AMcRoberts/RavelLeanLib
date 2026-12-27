import Foundations.Substitutions.Dynamics.ATGMain

/-! Word growth and tilings for every substitution. The decision reads the
source rules alone and includes erasures and reducible incidence matrices. -/
namespace PisotSpec.IntrinsicTiling

open Subst Foundations.Substitutions.Geometry.PhysicalWordRealization
open CompactOriginalPhysicalSource MeasureTheory

variable {n : ℕ}

/-- The width measured in descendant letters at the specified horizon. -/
def width (σ : Subst n) (k : ℕ) (a : Fin n) : ℕ := (σ.iter k a).length

theorem width_add (σ : Subst n) (k m : ℕ) (a : Fin n) :
    width σ (k+m) a = ((σ.iter k a).map (width σ m)).sum := by
  rw [width,σ.iter_add,List.length_flatMap]
  rfl

theorem width_succ (σ : Subst n) (k : ℕ) (a : Fin n) :
    width σ (k+1) a = ((σ.img a).map (width σ k)).sum := by
  rw [Nat.add_comm,width_add]
  have one : σ.iter 1 a = σ.img a := σ.iter_one a
  rw [one]

/-- A descending family of letter sets obtained by iterating the same
rule stabilizes by the alphabet size. -/
private theorem stable (S : ℕ → Finset (Fin n))
    (down : ∀ k, S (k+1) ⊆ S k)
    (again : ∀ k, S k = S (k+1) → S (k+1) = S (k+2)) :
    ∀ m, n ≤ m → S m = S n := by
  have steady (k : ℕ) (eq : S k = S (k+1)) (j : ℕ) (hj : k ≤ j) :
      S j = S (j+1) := by
    induction j, hj using Nat.le_induction with
    | base => exact eq
    | succ j _ ih => exact again j ih
  have fix : S n = S (n+1) := by
    by_contra bad
    have strict (k : ℕ) (hk : k ≤ n) : (S (k+1)).card < (S k).card := by
      apply Finset.card_lt_card
      exact ⟨down k,fun h => bad (steady k (Finset.Subset.antisymm h (down k)) n hk)⟩
    have size (k : ℕ) (hk : k ≤ n+1) : (S k).card + k ≤ n := by
      induction k with
      | zero => simpa using (Finset.card_le_univ (S 0))
      | succ k ih =>
        have := strict k (by omega)
        have := ih (by omega)
        omega
    have := size (n+1) le_rfl
    omega
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m h ih => exact (steady n fix m h).symm.trans ih

def survivors (σ : Subst n) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun a => σ.iter k a ≠ []

def population (σ : Subst n) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.biUnion fun a => (σ.iter k a).toFinset

theorem survives (σ : Subst n) (k : ℕ) (a : Fin n) :
    a ∈ survivors σ k ↔ σ.iter k a ≠ [] := by simp [survivors]

theorem occurs (σ : Subst n) (k : ℕ) (a : Fin n) :
    a ∈ population σ k ↔ ∃ b, a ∈ σ.iter k b := by simp [population]

theorem survives_succ (σ : Subst n) (k : ℕ) (a : Fin n) :
    a ∈ survivors σ (k+1) ↔ ∃ b ∈ σ.img a, b ∈ survivors σ k := by
  rw [survives,Nat.add_comm,σ.iter_add,σ.iter_one,ne_eq,List.flatMap_eq_nil_iff]
  simp only [survives,ne_eq]
  push Not
  rfl

theorem occurs_succ (σ : Subst n) (k : ℕ) (a : Fin n) :
    a ∈ population σ (k+1) ↔ ∃ b ∈ population σ k, a ∈ σ.img b := by
  simp only [occurs,Subst.iter_succ,List.mem_flatMap]
  constructor
  · rintro ⟨x,b,hb,ha⟩
    exact ⟨b,⟨x,hb⟩,ha⟩
  · rintro ⟨b,⟨x,hb⟩,ha⟩
    exact ⟨x,b,hb,ha⟩

theorem survivors_stable (σ : Subst n) (m : ℕ) (hm : n ≤ m) :
    survivors σ m = survivors σ n := by
  apply stable (survivors σ) _ _ m hm
  · intro k a
    rw [survives,survives,Subst.iter_succ]
    exact fun h e => h (by rw [e,List.flatMap_nil])
  · intro k eq
    ext a
    rw [survives_succ σ k,survives_succ σ (k+1),← eq]

theorem population_stable (σ : Subst n) (m : ℕ) (hm : n ≤ m) :
    population σ m = population σ n := by
  apply stable (population σ) _ _ m hm
  · intro k a h
    obtain ⟨b,hb⟩ := (occurs σ _ _).mp h
    rw [Nat.add_comm,σ.iter_add,List.mem_flatMap] at hb
    obtain ⟨c,_,hc⟩ := hb
    exact (occurs σ _ _).mpr ⟨c,hc⟩
  · intro k eq
    ext a
    rw [occurs_succ σ k,occurs_succ σ (k+1),← eq]


/-- Only letters having descendants after n steps count here. -/
def live (σ : Subst n) (a : Fin n) : ℕ := if a ∈ survivors σ n then 1 else 0

def offspring (σ : Subst n) (a : Fin n) : ℕ := ((σ.img a).map (live σ)).sum

def liveWidth (σ : Subst n) (k : ℕ) (a : Fin n) : ℕ :=
  ((σ.iter k a).map (live σ)).sum

def total (σ : Subst n) (k : ℕ) : ℕ := ∑ a, liveWidth σ k a

/-- A finite test for arbitrary word growth. Multiple occurrences of
a surviving child count separately. -/
def grows (σ : Subst n) : Bool :=
  decide (∃ a ∈ population σ n, 1 < offspring σ a)

theorem grows_iff (σ : Subst n) : grows σ = true ↔
    ∃ a ∈ population σ n, 1 < offspring σ a := by simp [grows]

theorem offspring_pos (σ : Subst n) (a : Fin n) :
    0 < offspring σ a ↔ a ∈ survivors σ n := by
  rw [← survivors_stable σ (n+1) (by omega),survives_succ]
  constructor
  · intro h
    by_contra! miss
    have eq : (σ.img a).map (live σ) = (σ.img a).map (fun _ => (0:ℕ)) :=
      List.map_congr_left fun b hb => if_neg (miss b hb)
    simp [offspring,eq,List.map_const'] at h
  · rintro ⟨b,hb,surv⟩
    obtain ⟨u,v,e⟩ := List.append_of_mem hb
    simp [offspring,e,live,surv]

theorem live_le (σ : Subst n) (a : Fin n) : live σ a ≤ offspring σ a := by
  unfold live
  split
  · rename_i hs
    exact (offspring_pos σ a).mpr hs
  · exact Nat.zero_le _

theorem liveWidth_step (σ : Subst n) (k : ℕ) (a : Fin n) :
    liveWidth σ (k+1) a = ((σ.iter k a).map (offspring σ)).sum := by
  rw [liveWidth,Subst.iter_succ]
  generalize σ.iter k a = w
  induction w with
  | nil => simp
  | cons a w ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons,ih,offspring]

theorem total_increases {σ : Subst n} (h : grows σ = true) (k : ℕ) (hk : n ≤ k) :
    total σ k < total σ (k+1) := by
  unfold total
  simp_rw [liveWidth_step]
  obtain ⟨b,mem,more⟩ := (grows_iff σ).mp h
  rw [← population_stable σ k hk] at mem
  obtain ⟨a,occ⟩ := (occurs σ k b).mp mem
  refine Finset.sum_lt_sum (fun i _ => List.sum_le_sum (fun j _ => live_le σ j))
    ⟨a,Finset.mem_univ _,?_⟩
  exact List.sum_lt_sum _ _ (fun j _ => live_le σ j) ⟨b,occ,
    lt_of_le_of_lt (by unfold live;split <;> omega : live σ b ≤ 1) more⟩

theorem liveWidth_stops {σ : Subst n} (h : grows σ = false) (a : Fin n)
    {k : ℕ} (hk : n ≤ k) : liveWidth σ k a = liveWidth σ n a := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [liveWidth_step,← ih,liveWidth]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b hb
    have pop := (occurs σ k b).mpr ⟨a,hb⟩
    rw [population_stable σ k hk] at pop
    have small : offspring σ b ≤ 1 := le_of_not_gt fun gt =>
      Bool.false_ne_true (h.symm.trans ((grows_iff σ).mpr ⟨b,pop,gt⟩))
    have pos := offspring_pos σ b
    unfold live
    split
    · rename_i hs
      have := pos.mpr hs
      omega
    · rename_i hs
      have := mt pos.mp hs
      omega

theorem width_dominates (σ : Subst n) (k : ℕ) (a : Fin n) :
    liveWidth σ k a ≤ width σ k a := by
  calc
    _ ≤ ((σ.iter k a).map (fun _ => (1:ℕ))).sum := by
      exact List.sum_le_sum fun b _ => by unfold live; split <;> omega
    _ = _ := by simp [width,List.map_const']


/-- An actual arbitrarily long iterate, without any normalization. -/
def Long (σ : Subst n) : Prop := ∀ N : ℕ, ∃ k a, N ≤ width σ k a

theorem long_of_grows {σ : Subst n} (h : grows σ = true) : Long σ := by
  have rise (j : ℕ) : j ≤ total σ (n+j) := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have more := total_increases h (n+j) (by omega)
      exact lt_of_le_of_lt ih more
  intro N
  let j := n*N + 1
  by_contra! small
  have too : total σ (n+j) ≤ n*N := calc
    _ ≤ ∑ _ : Fin n, N := Finset.sum_le_sum fun a _ =>
      (width_dominates σ _ a).trans (small (n+j) a).le
    _ = _ := by simp
  exact (Nat.not_succ_le_self _ ((rise j).trans too))

theorem not_long_of_stops {σ : Subst n} (h : grows σ = false) : ¬ Long σ := by
  let B := ∑ b, width σ n b
  let A := ∑ k ∈ Finset.range n, ∑ b, width σ k b
  intro long
  obtain ⟨k,a,high⟩ := long (A+B*total σ n+1)
  by_cases low : k < n
  · have low₁ : width σ k a ≤ ∑ b, width σ k b :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    have low₂ : (∑ b, width σ k b) ≤ A :=
      Finset.single_le_sum (f := fun j => ∑ b, width σ j b)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr low)
    omega
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt low)
    have flat (i : ℕ) : liveWidth σ i a ≤ total σ n := by
      have mono : Monotone (fun t => liveWidth σ t a) := by
        apply monotone_nat_of_le_succ
        intro j
        rw [liveWidth_step]
        exact List.sum_le_sum fun b _ => live_le σ b
      have mn : liveWidth σ i a ≤ liveWidth σ (n+i) a := mono (Nat.le_add_left i n)
      rw [liveWidth_stops h a (Nat.le_add_right _ _)] at mn
      exact mn.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
    have per (b : Fin n) : width σ n b ≤ B * live σ b := by
      by_cases liveB : b ∈ survivors σ n
      · rw [live,if_pos liveB,mul_one]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
      · have empty := not_not.mp (mt (survives σ n b).mpr liveB)
        rw [width,empty,List.length_nil]
        exact Nat.zero_le _
    have small : width σ (n+m) a ≤ B*total σ n := calc
      _ = ((σ.iter m a).map (width σ n)).sum := by rw [Nat.add_comm, width_add]
      _ ≤ ((σ.iter m a).map (fun b => B * live σ b)).sum :=
        List.sum_le_sum fun b _ => per b
      _ = B * liveWidth σ m a := List.sum_map_mul_left _ _ _
      _ ≤ _ := Nat.mul_le_mul_left B (flat m)
    omega

theorem grows_iff_long (σ : Subst n) : grows σ = true ↔ Long σ :=
  ⟨long_of_grows,fun long => by
    cases eq : grows σ with
    | true => rfl
    | false => exact (not_long_of_stops eq long).elim⟩


/-- Compute both sets without expanding the words of depth n. -/
def prune (σ : Subst n) : ℕ → Finset (Fin n) × Finset (Fin n)
  | 0 => (Finset.univ, Finset.univ)
  | k+1 =>
    let (alive,seen) := prune σ k
    (Finset.univ.filter (fun a => ∃ b ∈ (σ.img a).toFinset, b ∈ alive),
      seen.biUnion fun a => (σ.img a).toFinset)

theorem prune_eq (σ : Subst n) (k : ℕ) :
    prune σ k = (survivors σ k,population σ k) := by
  induction k with
  | zero =>
    apply Prod.ext
    · ext a; simp [prune,survives,Subst.iter]
    · ext a; simp [prune,occurs,Subst.iter]
  | succ k ih =>
    rw [prune,ih]
    apply Prod.ext
    · ext a; simp [survives_succ]
    · ext a; simp [occurs_succ]

/-- Finite decision on the original substitution. Repeated child slots
must be counted with their original multiplicities. -/
def hasTiling (σ : Subst n) : Bool :=
  let (alive,seen) := prune σ n
  decide (∃ a ∈ seen, 1 < ((σ.img a).map (fun b => if b ∈ alive then 1 else 0) : List ℕ).sum)

theorem hasTiling_iff_long (σ : Subst n) : hasTiling σ = true ↔ Long σ := by
  rw [hasTiling,prune_eq,← grows_iff_long]
  rw [grows_iff]
  simp only [decide_eq_true_eq]
  rfl

theorem long_of_tiling (σ : Subst n) (ℓ : Fin n → ℝ)
    (t : PhysicalTiling σ.img ℓ) : Long σ := by
  induction t using Quotient.inductionOn with
  | h C =>
    intro N
    obtain ⟨k,a,h⟩ := C.legal 0 N
    refine ⟨k,a,?_⟩
    rw [width,SingularTiling.iter_eq_substituteIterate]
    simpa only [List.length_map,List.length_range] using h.length_le

/-- Tiling existence depends only on the language. Any positive
placement works and all conclusions can be read at unit lengths. -/
theorem tiling_iff (σ : Subst n) (ℓ : Fin n → ℝ) (pos : ∀ a, 0 < ℓ a) :
    Nonempty (PhysicalTiling σ.img ℓ) ↔ hasTiling σ = true := by
  rw [hasTiling_iff_long]
  constructor
  · exact fun ⟨t⟩ => long_of_tiling σ ℓ t
  · intro long
    obtain ⟨_,a,_⟩ := long 1
    have big (N : ℕ) : ∃ k b, N ≤ (Foundations.WordSubstitution.substituteIterate σ.img k b).length := by
      obtain ⟨k,b,h⟩ := long N
      exact ⟨k,b,by rw [← SingularTiling.iter_eq_substituteIterate];exact h⟩
    obtain ⟨u⟩ := OriginalLegalWordExistence.legalSpace_nonempty_of_long_words σ.img a big
    exact ⟨actualPhysical σ.img ℓ pos u 0⟩

def InvariantFlow (σ : Subst n) (ℓ : Fin n → ℝ) : Prop :=
  ∃ μ : Measure (PhysicalTiling σ.img ℓ), IsProbabilityMeasure μ ∧
    ∀ t, MeasurePreserving ((physicalFlow σ.img ℓ).act t) μ μ

theorem flow_iff (σ : Subst n) (ℓ : Fin n → ℝ) (pos : ∀ a, 0 < ℓ a) :
    InvariantFlow σ ℓ ↔ hasTiling σ = true := by
  rw [← tiling_iff σ ℓ pos]
  constructor
  · rintro ⟨μ,prob,_⟩
    by_contra empty
    have := not_nonempty_iff.mp empty
    exact IsProbabilityMeasure.ne_zero μ (Measure.eq_zero_of_isEmpty μ)
  · intro inhabited
    have := physical_source_compact σ.img ℓ pos
    have := SpectralBridge.HullObservables.hull_metrizable (σ := σ.img) pos
    exact SpectralBridge.InvariantMeasure.exists_invariant (physicalFlow σ.img ℓ)
      (physicalFlow_continuous σ.img ℓ) (physicalFlow_orbit_continuous σ.img ℓ)

/-- No eigenvector, primitivity, expansion, or nonerasure assumption. -/
theorem every_substitution (σ : Subst n) :
    (hasTiling σ = true ∧ Nonempty (PhysicalTiling σ.img (fun _ => 1)) ∧
      InvariantFlow σ (fun _ => 1) ∧
      ∀ ℓ : Fin n → ℝ, (∀ a, 0 < ℓ a) →
        Nonempty (PhysicalTiling σ.img ℓ) ∧ InvariantFlow σ ℓ) ∨
    (hasTiling σ = false ∧ (∃ N, ∀ k a, width σ k a < N) ∧
      ∀ ℓ : Fin n → ℝ, IsEmpty (PhysicalTiling σ.img ℓ)) := by
  cases e : hasTiling σ with
  | true =>
    left
    have all (ℓ : Fin n → ℝ) (p : ∀ a, 0 < ℓ a) :=
      And.intro ((tiling_iff σ ℓ p).mpr e) ((flow_iff σ ℓ p).mpr e)
    obtain ⟨a,b⟩ := all (fun _ => 1) (fun _ => zero_lt_one)
    exact ⟨rfl,a,b,all⟩
  | false =>
    have h : ¬ Long σ := fun g => Bool.false_ne_true (e.symm.trans ((hasTiling_iff_long σ).mpr g))
    refine Or.inr ⟨rfl,?_,fun ℓ => ⟨fun t => h (long_of_tiling σ ℓ t)⟩⟩
    unfold Long at h
    push Not at h
    exact h

end PisotSpec.IntrinsicTiling
