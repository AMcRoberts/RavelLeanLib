import Foundations.NumberTheory.AbelianSurfaces.ATG.Height
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Scalar.Cusp Matrix NumberField
open Classical
noncomputable section

/-- An entry occurring at depth n and at no earlier depth gives
linear independence of the full rows including multiplicities. -/
theorem independent_rows {α : Type} (R : ℕ → α →₀ ℂ) (x : ℕ → α)
    (live : ∀ n, R n (x n) ≠ 0) (new : ∀ i n, i < n → R i (x n) = 0) :
    LinearIndependent ℂ R := by
  rw [linearIndependent_iff']
  intro S a ha i hi
  by_contra bad
  let T := S.filter fun i => a i ≠ 0
  have ne : T.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,bad⟩⟩
  let n := T.max' ne
  have hn := Finset.mem_filter.mp (show n ∈ T from Finset.max'_mem _ _)
  have eq := congrArg (fun f : α →₀ ℂ => f (x n)) ha
  change (∑ i ∈ S, a i • R i) (x n) = 0 at eq
  rw [Finsupp.finsetSum_apply,Finset.sum_eq_single_of_mem n hn.1] at eq
  · exact (mul_ne_zero hn.2 (live n)) eq
  · intro j hj diff
    by_cases h : a j = 0
    · simp [h]
    · have lt : j < n := lt_of_le_of_ne
        (Finset.le_max' T j (Finset.mem_filter.mpr ⟨hj,h⟩)) diff
      simp [new j n lt]

theorem realize_rows {α : Type} (R : ℕ → α →₀ ℂ) (ind : LinearIndependent ℂ R)
    (target : ℕ → ℂ) : ∃ L : (α →₀ ℂ) →ₗ[ℂ] ℂ, ∀ n, L (R n) = target n := by
  let f := Finsupp.linearCombination ℂ R
  let e := LinearEquiv.ofInjective f ind
  let h := (Finsupp.linearCombination ℂ target).comp e.symm.toLinearMap
  obtain ⟨L,eq⟩ := LinearMap.exists_extend h
  refine ⟨L,fun n => ?_⟩
  have val := LinearMap.congr_fun eq (e (Finsupp.single n 1))
  change L (f (Finsupp.single n 1)) =
    Finsupp.linearCombination ℂ target (e.symm (e (Finsupp.single n 1))) at val
  simpa only [f,e.symm_apply_apply,Finsupp.linearCombination_single,one_smul] using val

variable {p : ℕ} {bad : Finset (Surface.Place ℚ)} (K : Subgroup FiniteG)
    [∀ a, Fintype (Sheets K a)] (compact : IsCompact (K : Set FiniteG)) (v : Good p bad)

def above (x : ℝ) : ℝ →₀ ℂ :=
  if crest K compact v 1 < x then Finsupp.single x 1 else 0

def profileRow (n : ℕ) : ℝ →₀ ℂ :=
  ∑ i, above K compact v (heightAt K compact v (spinPath K v (n+2) i))

theorem profile_live (n : ℕ) :
    profileRow K compact v n (crest K compact v (n+2)) ≠ 0 := by
  let H := crest K compact v (n+2)
  let P (i : Fin (spinRow K v (n+2)).length) := heightAt K compact v (spinPath K v (n+2) i)
  have positive : crest K compact v 1 < H := crest_strict K compact v (by omega)
  have e (i) : above K compact v (P i) H = if P i = H then 1 else 0 := by
    by_cases eq : P i = H
    · simp [above,eq,positive]
    · by_cases lt : crest K compact v 1 < P i <;> simp [above,lt,eq]
  have ne : (Finset.univ.filter fun i => P i = H).Nonempty :=
    ⟨(exists_row_max K compact v (n+2)).choose,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  change (∑ i, above K compact v (P i)) H ≠ 0
  rw [Finsupp.finsetSum_apply]
  simp only [e,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ne).ne'

theorem profile_independent : LinearIndependent ℂ (profileRow K compact v) := by
  apply independent_rows _ (fun n => crest K compact v (n+2)) (profile_live K compact v)
  intro i n lt
  rw [profileRow,Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro j _
  have ne := ((below_crest K compact v (i+2) j).trans_lt
    (crest_strict K compact v (Nat.add_lt_add_right lt 2))).ne
  rw [above]
  split <;> simp [ne]

/-- One function interpolates every prescribed row total starting at
depth two, with its whole first layer fixed at zero. -/
theorem row_interpolation (g : ℕ → ℂ) :
    ∃ U : ℝ → ℂ, (∀ x, x ≤ crest K compact v 1 → U x = 0) ∧
      ∀ n, ∑ i, U (heightAt K compact v (spinPath K v (n+2) i)) = g (n+2) := by
  obtain ⟨L,eq⟩ := realize_rows _ (profile_independent K compact v) (fun n => g (n+2))
  refine ⟨fun x => L (above K compact v x),fun x le => ?_,fun n => ?_⟩
  · simp [above,not_lt_of_ge le]
  · rw [← map_sum]
    exact eq n

omit [∀ a, Fintype (Sheets K a)] in
theorem height_local {a b : FiniteG} (same : coordinates (placeOf v) a = coordinates (placeOf v) b) :
    heightAt K compact v a = heightAt K compact v b := by
  have eq (k : K) : relativeSize v (a*k.val) = relativeSize v (b*k.val) := by
    have e : coordinates (placeOf v) (a*k.val) = coordinates (placeOf v) (b*k.val) := by
      rw [coordinates_mul,coordinates_mul,same]
    have pr : (standard _ (a*k.val)).val (.inl 0) (.inl 0) (placeOf v) =
        (standard _ (b*k.val)).val (.inl 0) (.inl 0) (placeOf v) :=
      congrFun (congrFun (congrArg Prod.fst e) (.inl 0)) (.inl 0)
    have m : (multiplier _ (a*k.val)).val (placeOf v) =
        (multiplier _ (b*k.val)).val (placeOf v) := congrArg Prod.snd e
    simp only [relativeSize,modulus,probe,inv_one,one_mul,placeOf] at m pr ⊢
    rw [pr,m]
  obtain ⟨l,hl⟩ := height_eq K compact v a
  obtain ⟨r,hr⟩ := height_eq K compact v b
  exact le_antisymm ((hl.trans (eq l)).le.trans (le_height K compact v b l))
    ((hr.trans (eq r).symm).le.trans (le_height K compact v a r))

theorem first_level (k : K) :
    heightAt K compact v (k.val * heckeElement ℚ p bad (v,1)) ≤ crest K compact v 1 := by
  let t := heckeElement ℚ p bad (v,1)
  obtain ⟨j,hj⟩ := (sheet_full K (heckeElement ℚ p bad) (v,1)).surjective
    (QuotientGroup.mk k)
  have e := congrArg (column K t) hj
  change column K t (QuotientGroup.mk (sheetRep K (heckeElement ℚ p bad) (v,1) j)) =
    column K t (QuotientGroup.mk k) at e
  rw [column_eq,column_eq,QuotientGroup.eq] at e
  let l : K := ⟨_,e⟩
  let i : Fin (spinRow K v 0).length := ⟨0,by rw [spinRow,row_length,pow_zero]; decide⟩
  let r := address (spinRow K v 0) (i,j)
  have a : spinPath K v 1 r = move K (heckeElement ℚ p bad) (v,1) j :=
    (path_at K (heckeElement ℚ p bad) (v,1) 0 i j).trans (one_mul _)
  have b : spinPath K v 1 r * l.val = k.val*t := by
    rw [a]
    exact mul_inv_cancel_left _ _
  change heightAt K compact v (k.val*t) ≤ _
  rw [← b,height_level]
  exact below_crest K compact v 1 r
end
end Foundations.NumberTheory.AbelianSurfaces.ATG

