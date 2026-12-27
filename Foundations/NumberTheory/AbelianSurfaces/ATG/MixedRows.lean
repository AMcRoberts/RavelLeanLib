import Foundations.NumberTheory.AbelianSurfaces.ATG.Stamp
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Scalar.Cusp Matrix NumberField
open Classical
noncomputable section

open IsDedekindDomain HeightOneSpectrum
open scoped NumberField.AdeleRing RestrictedProduct

variable {p : ℕ} {bad : Finset (Surface.Place ℚ)}
def Ordinary (w : List (Label p bad)) := ∀ i ∈ w, i.2 ≠ 0

theorem degree_counts (w : List (Label p bad)) (v : Good p bad) :
    shape w v = (w.count (v,1) + 2 * w.count (v,2),w.count (v,1) + w.count (v,2)) := by
  change totalsAt v w = _
  induction w with
  | nil => rfl
  | cons i w ih =>
    obtain ⟨u,j⟩ := i
    unfold totalsAt at ih
    rw [totalsAt,List.map_cons,List.sum_cons,ih]
    by_cases e : v = u
    · subst u
      fin_cases j <;> simp [degree,Prod.mk_add_mk] <;> omega
    · simp [degree,e,Ne.symm e]

theorem same_order_data {a b : List (Label p bad)} (ha : Ordinary a) (hb : Ordinary b)
    (same : shape a = shape b) : a.Perm b := by
  apply List.perm_iff_count.mpr
  rintro ⟨v,j⟩
  have eq := congrFun same v
  rw [degree_counts,degree_counts,Prod.mk.injEq] at eq
  fin_cases j
  · rw [List.count_eq_zero.mpr (fun h => ha _ h rfl),
      List.count_eq_zero.mpr (fun h => hb _ h rfl)]
  · change a.count (v,1) = b.count (v,1)
    omega
  · change a.count (v,2) = b.count (v,2)
    omega

/-- A choice of cut order for each multiset, made before assigning the values. -/
abbrev Sector (p : ℕ) (bad : Finset (Surface.Place ℚ)) :=
  {s : Shape p bad // ∃ w, Ordinary w ∧ shape w = s}

structure Ordering (p : ℕ) (bad : Finset (Surface.Place ℚ)) where
  word : Sector p bad → List (Label p bad)
  ordinary : ∀ s, Ordinary (word s)
  degree_eq : ∀ s, shape (word s) = s.val

def anyOrdering (p : ℕ) (bad : Finset (Surface.Place ℚ)) : Ordering p bad where
  word s := s.property.choose
  ordinary s := s.property.choose_spec.1
  degree_eq s := s.property.choose_spec.2

theorem order_row (o : Ordering p bad) (w : List (Label p bad)) (h : Ordinary w) :
    ∃ s, (o.word s).Perm w := by
  let s : Sector p bad := ⟨shape w,w,h,rfl⟩
  exact ⟨s,same_order_data (o.ordinary s) h (o.degree_eq s)⟩

variable (K : Subgroup FiniteG) [∀ g, Fintype (Sheets K g)]
    (compact : IsCompact (K : Set FiniteG)) (integral : K ≤ integralLevel)
abbrev Paths (w : List (Label p bad)) := History K (w.map (heckeElement ℚ p bad))
abbrev endAt (w : List (Label p bad)) := endpoint K (w.map (heckeElement ℚ p bad))
def mixedRow (w : List (Label p bad)) : Stamp p bad →₀ ℂ :=
  ∑ i : Paths K w, Finsupp.single (stamp K p bad (endAt K w i)) 1

theorem top_live (w : List (Label p bad)) :
    mixedRow K w (topStamp K w) ≠ 0 := by
  obtain ⟨i,hi⟩ := top_occurs K w
  have ne : (Finset.univ.filter fun a : Paths K w =>
      stamp K p bad (endAt K w a) = topStamp K w).Nonempty :=
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  rw [mixedRow,Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ne).ne'

include compact integral in
theorem top_zero (w w' : List (Label p bad)) (miss : ¬ shape w ≤ shape w') :
    mixedRow K w' (topStamp K w) = 0 := by
  rw [mixedRow,Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro a _
  have ne : stamp K p bad (endAt K w' a) ≠ topStamp K w :=
    fun eq => miss (degree_le_of_occurs K compact integral w w' a eq)
  simp [ne]

include compact integral in
theorem independent_mixed (o : Ordering p bad) :
    LinearIndependent ℂ (fun s => mixedRow K (o.word s)) := by
  rw [linearIndependent_iff']
  intro S a ha i hi
  by_contra hbad
  let T := S.filter fun j => a j ≠ 0
  obtain ⟨s,hs,max⟩ := Finset.exists_maximalFor (fun j : Sector p bad => j.val) T
    ⟨i,Finset.mem_filter.mpr ⟨hi,hbad⟩⟩
  have live := Finset.mem_filter.mp hs
  have eq := congrArg (fun f : Stamp p bad →₀ ℂ => f (topStamp K (o.word s))) ha
  change (∑ j ∈ S, a j • mixedRow K (o.word j)) (topStamp K (o.word s)) = 0 at eq
  rw [Finsupp.finsetSum_apply,Finset.sum_eq_single_of_mem s live.1] at eq
  · exact (mul_ne_zero live.2 (top_live K _)) eq
  intro j hj diff
  by_cases zero : a j = 0
  · simp [zero]
  · have miss : ¬ shape (o.word s) ≤ shape (o.word j) := by
      rw [o.degree_eq,o.degree_eq]
      intro le
      exact diff (Subtype.ext (le_antisymm (max (Finset.mem_filter.mpr ⟨hj,zero⟩) le) le))
    simp [top_zero K compact integral _ _ miss]

def readStamp (L : (Stamp p bad →₀ ℂ) →ₗ[ℂ] ℂ) (b : FiniteG) :=
  L (Finsupp.single (stamp K p bad b) 1)

theorem read_mixed (L : (Stamp p bad →₀ ℂ) →ₗ[ℂ] ℂ) (w : List (Label p bad)) :
    L (mixedRow K w) = ∑ i, readStamp K L (endAt K w i) := by
  rw [mixedRow,map_sum]
  rfl

include compact integral in
theorem assign_rows (o : Ordering p bad) (target : List (Label p bad) → ℂ) :
    ∃ L : (Stamp p bad →₀ ℂ) →ₗ[ℂ] ℂ, ∀ s, L (mixedRow K (o.word s)) = target (o.word s) := by
  let f := Finsupp.linearCombination ℂ (fun s => mixedRow K (o.word s))
  let e := LinearEquiv.ofInjective f (independent_mixed K compact integral o)
  let h := (Finsupp.linearCombination ℂ (fun s => target (o.word s))).comp e.symm.toLinearMap
  obtain ⟨L,eq⟩ := LinearMap.exists_extend h
  refine ⟨L,fun s => ?_⟩
  have val := LinearMap.congr_fun eq (e (Finsupp.single s 1))
  change L (f (Finsupp.single s 1)) =
    Finsupp.linearCombination ℂ (fun s => target (o.word s)) (e.symm (e (Finsupp.single s 1))) at val
  simpa only [f,e.symm_apply_apply,Finsupp.linearCombination_single,one_smul] using val
end
end Foundations.NumberTheory.AbelianSurfaces.ATG

