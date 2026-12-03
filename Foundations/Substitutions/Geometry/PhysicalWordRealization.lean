import Foundations.Substitutions.ComponentActions.NestedSourceHistory
import Foundations.CentralTileGeometricBridge

/-! Physical realization of legal bi-infinite words with positive tile lengths.
Endpoints are finite signed sums. Increasing order and real-line coverage are
proved by the constructor, rather than requested as producer inputs. Integer
index marks are forgotten by the physical quotient. -/
namespace Foundations.Substitutions.Geometry.PhysicalWordRealization
open Foundations.WordSubstitution
open Foundations.FiniteAdelicCarrier.Executable

variable {A : Type*} [Fintype A] [DecidableEq A]

def LegalWord (σ : Substitution A) (w : List A) : Prop :=
  ∃ depth a, w.IsInfix (substituteIterate σ depth a)

structure LegalBiInfiniteWord (σ : Substitution A) where
  label : ℤ → A
  legal : ∀ i n, LegalWord σ ((List.range n).map (fun j : ℕ => label (i+(j : ℤ))))

noncomputable def forwardMass (length : A → ℝ) (label : ℤ → A) : ℕ → ℝ
  | 0 => 0
  | n+1 => forwardMass length label n + length (label (n : ℤ))

noncomputable def backwardMass (length : A → ℝ) (label : ℤ → A) : ℕ → ℝ
  | 0 => 0
  | n+1 => backwardMass length label n + length (label (-((n : ℤ)+1)))

noncomputable def endpoint (length : A → ℝ) (label : ℤ → A) (origin : ℝ) : ℤ → ℝ
  | .ofNat n => origin + forwardMass length label n
  | .negSucc n => origin - backwardMass length label (n+1)

theorem endpoint_zero (length : A → ℝ) (label : ℤ → A) (origin : ℝ) :
    endpoint length label origin 0 = origin := by simp [endpoint,forwardMass]

theorem endpoint_step (length : A → ℝ) (label : ℤ → A) (origin : ℝ) (i : ℤ) :
    endpoint length label origin (i+1) = endpoint length label origin i + length (label i) := by
  cases i with
  | ofNat n =>
      change origin + (forwardMass length label n + length (label (n : ℤ))) =
        (origin + forwardMass length label n) + length (label (n : ℤ))
      ring
  | negSucc n =>
      cases n with
      | zero => simp [endpoint,forwardMass,backwardMass]
      | succ n =>
        change origin-backwardMass length label (n+1) =
          (origin-backwardMass length label (n+2)) + length (label (-((n : ℤ)+2)))
        rw [show backwardMass length label (n+2) =
          backwardMass length label (n+1) + length (label (-(((n+1 : ℕ) : ℤ)+1))) from rfl]
        have index : -(((n+1 : ℕ) : ℤ)+1) = -((n : ℤ)+2) := by omega
        rw [index]
        ring

theorem endpoint_strictMono (length : A → ℝ) (positive : ∀ a, 0 < length a)
    (label : ℤ → A) (origin : ℝ) : StrictMono (endpoint length label origin) := by
  apply strictMono_int_of_lt_succ
  intro i
  rw [endpoint_step]
  exact lt_add_of_pos_right _ (positive (label i))

theorem endpoint_growth (length : A → ℝ) (label : ℤ → A) (origin minimum : ℝ)
    (bounded : ∀ a, minimum ≤ length a) (i : ℤ) (n : ℕ) :
    endpoint length label origin i + (n : ℝ)*minimum ≤
      endpoint length label origin (i+(n : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step := endpoint_step length label origin (i+(n : ℤ))
    have bound := bounded (label (i+(n : ℤ)))
    have index : i+((n+1 : ℕ) : ℤ) = (i+(n : ℤ))+1 := by omega
    rw [index]
    push_cast
    linarith

theorem uniform_positive_length (length : A → ℝ) (positive : ∀ a, 0 < length a)
    (a : A) : ∃ minimum : ℝ, 0 < minimum ∧ ∀ b, minimum ≤ length b := by
  classical
  obtain ⟨b,_,least⟩ := Finset.exists_min_image Finset.univ length ⟨a,Finset.mem_univ a⟩
  exact ⟨length b,positive b,fun c => least c (Finset.mem_univ c)⟩

/-- Every real position has a half-open owning tile. Positivity on the finite
alphabet supplies both unbounded tails; no covering assumption is supplied. -/
theorem endpoint_covers (length : A → ℝ) (positive : ∀ a, 0 < length a)
    (label : ℤ → A) (origin x : ℝ) :
    ∃ i : ℤ, endpoint length label origin i ≤ x ∧
      x < endpoint length label origin (i+1) := by
  classical
  obtain ⟨minimum,pos,bounded⟩ := uniform_positive_length length positive (label 0)
  obtain ⟨n,hn⟩ := exists_nat_gt ((origin-x)/minimum)
  have multiplied : origin-x < (n : ℝ)*minimum := (div_lt_iff₀ pos).mp hn
  let lower : ℤ := -(n : ℤ)
  have growth := endpoint_growth length label origin minimum bounded lower n
  have cancel : lower+(n : ℤ) = 0 := by dsimp [lower]; omega
  rw [cancel,endpoint_zero] at growth
  have lower_bound : endpoint length label origin lower ≤ x := by linarith
  obtain ⟨m,hm⟩ := exists_nat_gt ((x-endpoint length label origin lower)/minimum)
  have multiplied' : x-endpoint length label origin lower < (m : ℝ)*minimum :=
    (div_lt_iff₀ pos).mp hm
  have above : ∃ step : ℕ, x < endpoint length label origin (lower+(step : ℤ)+1) := by
    refine ⟨m,?_⟩
    have gm := endpoint_growth length label origin minimum bounded lower m
    have step := endpoint_strictMono length positive label origin
      (show lower+(m : ℤ) < lower+(m : ℤ)+1 by omega)
    linarith
  let first := Nat.find above
  refine ⟨lower+(first : ℤ),?_,Nat.find_spec above⟩
  by_cases zero : first = 0
  · simpa [zero] using lower_bound
  · have before : first-1 < Nat.find above := by dsimp [first] at *; omega
    have not_above := Nat.find_min above before
    have index : lower+((first-1 : ℕ) : ℤ)+1 = lower+(first : ℤ) := by omega
    rw [index] at not_above
    exact le_of_not_gt not_above

structure Configuration (σ : Substitution A) (length : A → ℝ) where
  label : ℤ → A
  endpoint : ℤ → ℝ
  increasing : StrictMono endpoint
  length_eq : ∀ i, endpoint (i+1) = endpoint i + length (label i)
  covers : ∀ x, ∃ i, endpoint i ≤ x ∧ x < endpoint (i+1)
  legal : ∀ i n, LegalWord σ ((List.range n).map (fun j : ℕ => label (i+(j : ℤ))))

/-- Actual physical endpoints constructed from source letters and an origin. -/
noncomputable def realizeWord (σ : Substitution A) (length : A → ℝ)
    (positive : ∀ a, 0 < length a) (word : LegalBiInfiniteWord σ) (origin : ℝ) :
    Configuration σ length where
  label := word.label
  endpoint := endpoint length word.label origin
  increasing := endpoint_strictMono length positive word.label origin
  length_eq := endpoint_step length word.label origin
  covers := endpoint_covers length positive word.label origin
  legal := word.legal

noncomputable def translate {σ : Substitution A} {length : A → ℝ}
    (t : ℝ) (C : Configuration σ length) : Configuration σ length where
  label := C.label
  endpoint i := C.endpoint i+t
  increasing := by
    intro i j ordered
    simpa [add_comm] using add_lt_add_right (C.increasing ordered) t
  length_eq := by intro i; rw [C.length_eq]; ring
  covers := by
    intro x
    obtain ⟨i,left,right⟩ := C.covers (x-t)
    exact ⟨i,by linarith,by linarith⟩
  legal := C.legal

@[ext] theorem Configuration.ext {σ : Substitution A} {length : A → ℝ}
    {C D : Configuration σ length} (labels : C.label = D.label) (points : C.endpoint = D.endpoint) :
    C = D := by cases C; cases D; cases labels; cases points; rfl

theorem realization_translation (σ : Substitution A) (length : A → ℝ)
    (positive : ∀ a, 0 < length a) (word : LegalBiInfiniteWord σ) (origin t : ℝ) :
    realizeWord σ length positive word (origin+t) = translate t (realizeWord σ length positive word origin) := by
  apply Configuration.ext
  · rfl
  · funext i; cases i <;> simp [realizeWord,translate,endpoint] <;> ring

def tileSet {σ : Substitution A} {length : A → ℝ} (C : Configuration σ length) : Set (ℝ × A) :=
  Set.range (fun i => (C.endpoint i,C.label i))

def physicalSetoid (σ : Substitution A) (length : A → ℝ) : Setoid (Configuration σ length) where
  r C D := tileSet C = tileSet D
  iseqv := ⟨fun _ => rfl,fun h => h.symm,fun h k => h.trans k⟩

def PhysicalTiling (σ : Substitution A) (length : A → ℝ) := Quotient (physicalSetoid σ length)

theorem tileSet_translate {σ : Substitution A} {length : A → ℝ}
    (C : Configuration σ length) (t : ℝ) :
    tileSet (translate t C) = (fun p : ℝ × A => (p.1+t,p.2)) '' tileSet C := by
  ext p
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨(C.endpoint i,C.label i),⟨i,rfl⟩,rfl⟩
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩

noncomputable def physicalTranslate {σ : Substitution A} {length : A → ℝ} (t : ℝ) :
    PhysicalTiling σ length → PhysicalTiling σ length :=
  Quotient.map (translate t) (by
    intro C D same
    change tileSet (translate t C) = tileSet (translate t D)
    rw [tileSet_translate,tileSet_translate,same])

/-- The physical output forgets the integer mark but preserves labels and endpoints. -/
noncomputable def realizePhysical (σ : Substitution A) (length : A → ℝ)
    (positive : ∀ a, 0 < length a) (word : LegalBiInfiniteWord σ) (origin : ℝ) :
    PhysicalTiling σ length := Quotient.mk _ (realizeWord σ length positive word origin)

theorem physical_realization_translation (σ : Substitution A) (length : A → ℝ)
    (positive : ∀ a, 0 < length a) (word : LegalBiInfiniteWord σ) (origin t : ℝ) :
    realizePhysical σ length positive word (origin+t) =
      physicalTranslate t (realizePhysical σ length positive word origin) :=
  congrArg (Quotient.mk _) (realization_translation σ length positive word origin t)

def windowIndices {σ : Substitution A} {length : A → ℝ}
    (C : Configuration σ length) (lo hi : ℝ) : Set ℤ :=
  {i | C.endpoint i < hi ∧ lo < C.endpoint (i+1)}

theorem windowIndices_finite {σ : Substitution A} {length : A → ℝ}
    (C : Configuration σ length) (lo hi : ℝ) : (windowIndices C lo hi).Finite := by
  obtain ⟨a,left,_⟩ := C.covers lo
  obtain ⟨b,_,right⟩ := C.covers hi
  apply (Set.finite_Icc a b).subset
  intro i present
  change C.endpoint i < hi ∧ lo < C.endpoint (i+1) at present
  constructor
  · by_contra h
    have below : i+1 ≤ a := by omega
    have order := C.increasing.monotone below
    linarith
  · by_contra h
    have above : b+1 ≤ i := by omega
    have order := C.increasing.monotone above
    linarith

#print axioms realizeWord
#print axioms physical_realization_translation
#print axioms windowIndices_finite
end Foundations.Substitutions.Geometry.PhysicalWordRealization
