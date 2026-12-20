/- Ravel Project, various models
Three explicit symplectic matrices suffice for the packet test.
No assumption of full symplectic image or absolute irreducibility
is needed in the spanning calculation. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PacketTests
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Spin
open Matrix Betti TraceComparison
noncomputable section
variable (K : Type) [Field K]

def exchange : Four K :=
  fromBlocks !![0,1;1,0] 0 0 !![0,1;1,0]

def shear : Four K := 1 + Matrix.single (.inl 0) (.inr 0) 1

theorem exchange_symplectic : exchange K ∈ symplecticGroup (Fin 2) K := by
  rw [SymplecticGroup.mem_iff]
  simp only [exchange,Matrix.J,fromBlocks_transpose,fromBlocks_multiply,
    transpose_zero,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,Matrix.mul_neg,
    Matrix.neg_mul,Matrix.mul_one]
  congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,vecMul,dotProduct]

theorem shear_symplectic : shear K ∈ symplecticGroup (Fin 2) K := by
  rw [SymplecticGroup.mem_iff]
  have block : shear K = fromBlocks 1 (!![1,0;0,0] : Two K) 0 1 := by
    ext i j
    cases i <;> cases j <;> rename_i i j <;> fin_cases i <;> fin_cases j <;>
      simp [shear]
  have sym : (!![1,0;0,0] : Two K)ᵀ = !![1,0;0,0] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  simp [block,Matrix.J,fromBlocks_transpose,fromBlocks_multiply,sym]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

variable {K} {G : Type} [Monoid G] (ρ : G →* Four K)

private theorem columns (s j : G) (hs : ρ s = exchange K) (hj : ρ j = Matrix.J (Fin 2) K)
    (i : Index) : ∃ g : G, ∀ r, ρ g r (.inl 0) = if i = r then 1 else 0 := by
  rcases i with i|i <;> fin_cases i
  · refine ⟨1,fun r => ?_⟩
    rw [map_one,Matrix.one_apply]; simp [eq_comm]
  · refine ⟨s,fun r => ?_⟩
    cases r <;> rename_i r <;> fin_cases r <;> simp [hs,exchange]
  · refine ⟨j,fun r => ?_⟩
    cases r <;> rename_i r <;> fin_cases r <;> simp [hj,Matrix.J]
  · refine ⟨s*j,fun r => ?_⟩
    rw [map_mul,hs,hj]
    cases r <;> rename_i r <;> fin_cases r <;>
      simp [exchange,Matrix.J,fromBlocks_multiply]

private theorem rows (s j : G) (hs : ρ s = exchange K) (hj : ρ j = Matrix.J (Fin 2) K)
    (i : Index) : ∃ g : G, ∀ c, ρ g (.inr 0) c = if i = c then 1 else 0 := by
  rcases i with i|i <;> fin_cases i
  · refine ⟨j,fun c => ?_⟩
    cases c <;> rename_i c <;> fin_cases c <;> simp [hj,Matrix.J]
  · refine ⟨j*s,fun c => ?_⟩
    rw [map_mul,hj,hs]
    cases c <;> rename_i c <;> fin_cases c <;>
      simp [exchange,Matrix.J,fromBlocks_multiply]
  · refine ⟨1,fun c => ?_⟩
    rw [map_one,Matrix.one_apply]; rfl
  · refine ⟨s,fun c => ?_⟩
    cases c <;> rename_i c <;> fin_cases c <;> simp [hs,exchange]

theorem single_word (s j t : G) (hs : ρ s = exchange K) (hj : ρ j = Matrix.J (Fin 2) K)
    (ht : ρ t = shear K) (i k : Index) :
    ∃ a b : G, ρ a - ρ b = Matrix.single i k 1 := by
  obtain ⟨u,hu⟩ := columns ρ s j hs hj i
  obtain ⟨w,hw⟩ := rows ρ s j hs hj k
  refine ⟨u*t*w,u*w,?_⟩
  rw [map_mul,map_mul,map_mul,ht,shear,Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,
    add_sub_cancel_left]
  ext r c
  simp [Matrix.mul_apply,Matrix.single_apply,ite_and,hu,hw,ite_mul,mul_ite]

theorem span_three (s j t : G) (hs : ρ s = exchange K) (hj : ρ j = Matrix.J (Fin 2) K)
    (ht : ρ t = shear K) :
    Submodule.span K (Set.range ρ) = ⊤ := by
  apply top_unique
  intro M _
  rw [Matrix.matrix_eq_sum_single M]
  apply Submodule.sum_mem; intro i _
  apply Submodule.sum_mem; intro k _
  obtain ⟨a,b,e⟩ := single_word ρ s j t hs hj ht i k
  have mem : Matrix.single i k 1 ∈ Submodule.span K (Set.range ρ) :=
    e ▸ Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self a))
      (Submodule.subset_span (Set.mem_range_self b))
  simpa [Matrix.smul_single] using (Submodule.span K (Set.range ρ)).smul_mem (M i k) mem

theorem three_gram (s j t : G) (hs : ρ s = exchange K) (hj : ρ j = Matrix.J (Fin 2) K)
    (ht : ρ t = shear K) :
    ∃ a : Fin 16 → G, (gram (ρ ∘ a)).det ≠ 0 := by
  have h := select_words _ (span_three ρ s j t hs hj ht)
  rw [show Fintype.card Index * Fintype.card Index = 16 by simp [Index]] at h
  exact h
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Spin
