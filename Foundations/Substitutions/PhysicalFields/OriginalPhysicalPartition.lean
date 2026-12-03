import Mathlib
import Foundations.Substitutions.PhysicalFields.OriginalLegalSourceInterface
import Foundations.Substitutions.Geometry.IntervalTilingEnumeration

/-! Construct actual interval partitions from the ORIGINAL legal-word
physical configuration. Covering and disjointness are derived, not supplied
as source producer hypotheses. All positive original lengths are allowed. -/
namespace OriginalPhysicalPartition
open Foundations.WordSubstitution OriginalLegalWordSpace OriginalLegalSourceInterface
open Foundations.Substitutions.Geometry
open Foundations.Substitutions.Geometry.PhysicalWordRealization
noncomputable section
variable {A : Type*} [Fintype A] [DecidableEq A]

theorem partition_ext {ell : A → ℝ} (P Q : LabelledIntervalPartition A ell)
    (h : P.tiles=Q.tiles) : P=Q := by
  cases P
  cases Q
  cases h
  rfl

def partition {sigma : A → List A} {ell : A → ℝ}
    (hell : ∀ a, 0 < ell a) (C : Configuration sigma ell) : LabelledIntervalPartition A ell where
  tiles := tileSet C
  length_pos := hell
  cover x := by
    obtain ⟨i,hl,hu⟩ := C.covers x
    refine ⟨(C.endpoint i,C.label i),⟨i,rfl⟩,hl,?_⟩
    simpa only [C.length_eq] using hu
  disjoint t ht q hq hne := by
    obtain ⟨i,rfl⟩ := ht
    obtain ⟨j,rfl⟩ := hq
    apply Set.disjoint_left.mpr
    intro x hx hy
    change C.endpoint i ≤ x ∧ x < C.endpoint i+ell (C.label i) at hx
    change C.endpoint j ≤ x ∧ x < C.endpoint j+ell (C.label j) at hy
    rcases lt_trichotomy i j with hij | hij | hij
    · have hm := C.increasing.monotone (by omega : i+1 ≤ j)
      rw [C.length_eq] at hm
      linarith [hx.2,hy.1]
    · subst j
      exact hne rfl
    · have hm := C.increasing.monotone (by omega : j+1 ≤ i)
      rw [C.length_eq] at hm
      linarith [hy.2,hx.1]

theorem partition_reindex {sigma : A → List A} {ell : A → ℝ}
    (hell : ∀ a, 0 < ell a) (C : Configuration sigma ell) (k : ℤ) :
    partition hell (reindex C k)=partition hell C :=
  partition_ext _ _ (tileSet_reindex C k)

/-- Exact physical translation convention: source time s shifts tile
starts by -s. This is the convention used by the Cauchy operator. -/
theorem partition_translate_neg {sigma : A → List A} {ell : A → ℝ}
    (hell : ∀ a, 0 < ell a) (C : Configuration sigma ell) (s x : ℝ) (a : A) :
    (x,a) ∈ (partition hell (translate (-s) C)).tiles ↔
      (x+s,a) ∈ (partition hell C).tiles := by
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨i,?_⟩
    apply Prod.ext
    · have h := congrArg Prod.fst hi
      dsimp [PhysicalWordRealization.translate] at h ⊢
      linarith
    · simpa only [PhysicalWordRealization.translate] using congrArg Prod.snd hi
  · rintro ⟨i,hi⟩
    refine ⟨i,?_⟩
    apply Prod.ext
    · have h := congrArg Prod.fst hi
      dsimp [PhysicalWordRealization.translate] at h ⊢
      linarith
    · simpa only [PhysicalWordRealization.translate] using congrArg Prod.snd hi

section Source
variable [TopologicalSpace A] [DiscreteTopology A]

def rawPartition (sigma : A → List A) (ell : A → ℝ) (hell : ∀ a, 0 < ell a)
    (u : Space sigma) (t : ℝ) : LabelledIntervalPartition A ell :=
  partition hell (physicalConfiguration sigma ell hell u (-t))

/-- Actual roof gluing is merely the already-proved physical repointing.
No source factor with a pure-point spectrum is used. -/
theorem rawPartition_roof (sigma : A → List A) (ell : A → ℝ) (hell : ∀ a, 0 < ell a)
    (u : Space sigma) (t : ℝ) :
    rawPartition sigma ell hell ((1:ℤ) +ᵥ u) (t-ell (originLabel sigma u))=
      rawPartition sigma ell hell u t := by
  have hr := physical_configuration_repoint sigma ell hell u (-t) (1:ℤ)
  have he : endpoint ell u.val (-t) 1= -(t-ell (originLabel sigma u)) := by
    have h := endpoint_step ell u.val (-t) 0
    rw [endpoint_zero] at h
    change endpoint ell u.val (-t) 1= -t+ell (u.val 0) at h
    rw [h]
    unfold originLabel
    ring
  rw [he] at hr
  unfold rawPartition
  rw [hr]
  exact partition_reindex hell _ 1
end Source

#print axioms partition_ext
#print axioms partition
#print axioms partition_reindex
#print axioms partition_translate_neg
#print axioms rawPartition_roof
end
end OriginalPhysicalPartition
