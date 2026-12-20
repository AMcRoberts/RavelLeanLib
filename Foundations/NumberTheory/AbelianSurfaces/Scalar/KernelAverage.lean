/- Ravel Project, various models
The coarse kernel projector on two simultaneous finite actions. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.DiagramReturn
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
open Matrix
open scoped Classical
noncomputable section
variable {T V W R : Type} [Group T] [Fintype T] (N : Subgroup T)
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [CommRing R]
    (a : T →* Matrix V V R) (s : T →* Matrix W W R)

def average (c : R) := c • ∑ n : N, a n

theorem average_fixed (c : R) (n : N) :
    a n * average N a c = average N a c := by
  rw [average,Matrix.mul_smul,Finset.mul_sum]
  congr 1
  simp_rw [← map_mul]
  exact Equiv.sum_comp (Equiv.mulLeft n) (fun m : N => a m)

theorem average_idem (c : R) (norm : c * Fintype.card N = 1) :
    average N a c * average N a c = average N a c := by
  conv_lhs => lhs; unfold average
  rw [Matrix.smul_mul,Finset.sum_mul]
  simp_rw [average_fixed]
  rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul R,smul_smul,norm,one_smul]

theorem average_comm [N.Normal] (c : R) (g : T) :
    average N a c * a g = a g * average N a c := by
  rw [average,Matrix.smul_mul,Matrix.mul_smul,Finset.sum_mul,Finset.mul_sum]
  congr 1
  let e : N ≃ N := {
    toFun := fun x => ⟨g⁻¹*x.val*g,by
      simpa using (inferInstance : N.Normal).conj_mem x.val x.property g⁻¹⟩
    invFun := fun x => ⟨g*x.val*g⁻¹,(inferInstance : N.Normal).conj_mem x.val x.property g⟩
    left_inv := fun x => Subtype.ext (by dsimp; group)
    right_inv := fun x => Subtype.ext (by dsimp; group) }
  apply Fintype.sum_equiv e
  intro n
  rw [← map_mul,← map_mul]
  exact congrArg a (show n.val*g = g*(g⁻¹*n.val*g) by group)

theorem average_trivial (c : R) (norm : c * Fintype.card N = 1) (triv : ∀ n : N, s n = 1) :
    average N s c = 1 := by
  unfold average
  simp_rw [triv]
  rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul R,smul_smul,norm,one_smul]

theorem average_push (D : Matrix W V R) (inter : ∀ t, D * a t = s t * D)
    (triv : ∀ n : N, s n = 1) (c : R) (norm : c * Fintype.card N = 1) :
    D * average N a c = D := by
  rw [average,Matrix.mul_smul,Matrix.mul_sum]
  simp_rw [inter,triv,Matrix.one_mul]
  rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul R,smul_smul,norm,one_smul]

def averageTable (c : R) (i j : T) : R := ∑ n : N, if n.val*i = j then c else 0

theorem average_table {L : Type} [Field L] (A : T →* Matrix V V L) (c : L) (i : T) :
    combine A (averageTable N c i) = average N A c * A i := by
  simp only [combine,averageTable,Finset.sum_smul,ite_smul,zero_smul]
  rw [Finset.sum_comm,average,Matrix.smul_mul,Finset.sum_mul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp [map_mul]

theorem map_average {L : Type} [CommRing L] (φ : R →+* L) (c : R) :
    (average N a c).map φ =
      average N (φ.mapMatrix.toMonoidHom.comp a) (φ c) := by
  ext i j
  simp [average,Matrix.sum_apply,Matrix.smul_apply,map_sum]

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
