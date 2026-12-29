import research.WilsonCarrierSurvival

/-! Observer-local Hecke words on arbitrary input sections. A consumed
step keeps both summands, with multiplicity, in chronological order.
At fixed level their sum is the original responseAt. -/
namespace Foundations.Logic.Survival.ExactWilson.Local.Collective
open Foundations.NumberTheory.AbelianSurfaces.Scalar Betti MultiPrime SpinHistory
open MultiPrime.Support Betti.ThetaTest Betti.SpinSheets ArithmeticDiagram SheetSelection
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] MultiPrime.primeFact MultiPrime.finiteCosets MultiPrime.finer
open Foundations.Substitutions.Evolution HistorySupport LorentzChart
open Foundations.Substitutions.WilsonTick CloverNative CloverNative.Assembly Waiting Horizon
open PisotSpec.AdelicSadic Filter
universe v
variable {A : Surface.Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {bad : Finset (Surface.Place ℚ)} (D : ℕ → Datum A bad)
    {F : Family 4} (O : Observer F) (s : F.ι) (k : ℕ) (y : Event 3)
    (t : ℕ → GroupAt) (N : ℕ)
local notation "V₀" => MultiPrime.Lift t N
local notation "Words" => List (Datum A bad)

def localWords (start : ℕ) : ℕ → List Words
  | 0 => if arrived O s k start y then [[]] else []
  | j+1 =>
    let l := localWords start j
    if heard O s k (start+j) y then l ++ l.map (List.cons (D j)) else l

theorem words_at (start m : ℕ) :
    ([] ∈ localWords D O s k y start m ↔ arrived O s k start y) ∧
    ∀ w ∈ localWords D O s k y start m, arrived O s k start y := by
  induction m with
  | zero =>
    rw [localWords]
    split
    · rename_i h
      exact ⟨⟨fun _ => h,fun _ => List.mem_singleton_self []⟩,fun _ _ => h⟩
    rename_i h
    exact ⟨⟨fun a => (List.not_mem_nil a).elim,fun a => (h a).elim⟩,
      fun _ a => (List.not_mem_nil a).elim⟩
  | succ j ih =>
    rw [localWords]
    split
    · have active : ∀ w ∈ localWords D O s k y start j ++
          (localWords D O s k y start j).map (List.cons (D j)), arrived O s k start y := by
        intro w hw
        rcases List.mem_append.mp hw with h|h
        · exact ih.2 w h
        obtain ⟨u,hu,_⟩ := List.mem_map.mp h
        exact ih.2 u hu
      exact ⟨⟨active [],fun h => List.mem_append.mpr (Or.inl (ih.1.mpr h))⟩,active⟩
    exact ih

theorem response_words (start m : ℕ) (f : V₀) :
    responseAt D O s k y t N start f m =
      ((localWords D O s k y start m).map (fun w => actWord A bad t N w f)).sum := by
  induction m with
  | zero =>
    rw [responseAt,localWords]
    split
    · rw [List.map_singleton,List.sum_singleton,actWord]
    rfl
  | succ j ih =>
    rw [responseAt,localWords]
    split
    · rw [ih,List.map_append,List.sum_append,map_list_sum,List.map_map,List.map_map]
      rfl
    exact ih

variable {I : Type} (birth : I → ℕ) (B : I → MultiPrime.Lift t N) (m : ℕ)

abbrev LocalIndex := (i : I) × Fin (localWords D O s k y (birth i) m).length

def localRows (z : LocalIndex D O s k y birth m) : V₀ :=
  actWord A bad t N ((localWords D O s k y (birth z.1) m).get z.2) (B z.1)

def entries (i : I) : V₀ := if arrived O s k (birth i) y then B i else 0

theorem received_hull :
    heckeHull A bad t N (localRows D O s k y t N birth B m) =
      heckeHull A bad t N (entries O s k y t N birth B) := by
  apply le_antisymm
  · apply (hull_le A bad t N _ (hull_stable A bad t N _)).mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,r⟩,rfl⟩
    let l := localWords D O s k y (birth i) m
    have heardAt := (words_at D O s k y (birth i) m).2 (l.get r) (List.get_mem l r)
    apply Submodule.subset_span
    refine ⟨(i,l.get r),?_⟩
    change actWord A bad t N (l.get r) (entries O s k y t N birth B i) = _
    rw [entries,if_pos heardAt]
    rfl
  apply (hull_le A bad t N _ (hull_stable A bad t N _)).mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [entries]
  split
  · rename_i h
    obtain ⟨r,hget⟩ := List.mem_iff_get.mp ((words_at D O s k y (birth i) m).1.mpr h)
    apply extend_rows
    apply Submodule.subset_span
    refine ⟨⟨i,r⟩,?_⟩
    change actWord A bad t N ((localWords D O s k y (birth i) m).get r) (B i) = _
    rw [hget,actWord]
  exact Submodule.zero_mem _

theorem received_in {U : Submodule ℂ V₀} (stable : HeckeStable A bad t N U) :
    heckeHull A bad t N (localRows D O s k y t N birth B m) ≤ U ↔
      ∀ i, arrived O s k (birth i) y → B i ∈ U := by
  rw [received_hull,hull_le A bad t N _ stable]
  constructor
  · intro sub i h
    have mem : entries O s k y t N birth B i ∈ U := sub (Submodule.subset_span (Set.mem_range_self i))
    rwa [entries,if_pos h] at mem
  intro h
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [entries]
  split
  · rename_i hit
    exact h i hit
  exact U.zero_mem

#print axioms words_at
#print axioms response_words
#print axioms received_hull
#print axioms received_in
end
end Foundations.Logic.Survival.ExactWilson.Local.Collective
