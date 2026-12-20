/- Ravel Project, various models
Taylor arrows from an equivariant projection, and the separating
difference of coordinates exchanged inside one coarse fibre. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.KernelAverage
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
open Matrix
open scoped Classical
noncomputable section
variable {T V W R E : Type} [Group T] [Fintype T] (N : Subgroup T)
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [CommRing R] [Field E]
    (a : T →* Matrix V V R) (s : T →* Matrix W W R)
    (triv : ∀ n : N, s n = 1) (c : R) (norm : c * Fintype.card N = 1)

def kernelArrows (D : Matrix W V R) (inter : ∀ t, D * a t = s t * D)
    (π : R →+* E) (n : ℕ) (tr : ∀ k : N, s k = 1) (nc : c * Fintype.card N = 1) :
    Arrows π n a s (fun _ : Unit => average N a c) 1 (fun _ => D.map π) :=
  let q : R →+* Jet π n := Ideal.Quotient.mk _
  have push : D.map q * (average N a c).map q = D.map q := by
    rw [← Matrix.map_mul,average_push N a s D inter tr c nc]
  { D := D.map q
    u := fun _ => 1
    e := fun _ => D.map q
    r := fun _ => D.map q
    b := fun _ => 0
    inter := fun i => by
      change D.map q * (a i).map q = (s i).map q * D.map q
      rw [← Matrix.map_mul,inter,Matrix.map_mul]
    up := fun _ => by rw [Matrix.one_mul]; exact push
    edge := fun _ => by
      change D.map q * (1:Matrix V V R).map q = D.map q * (average N a c).map q + 0 * D.map q
      rw [push,Matrix.zero_mul,add_zero,Matrix.map_one,Matrix.mul_one] <;> simp
    reduce := fun _ => rfl }

include triv norm in
theorem kernel_reading [N.Normal] (φ : R →+* E) (i j : V) (ne : i ≠ j)
    (n : N) (swap : ∀ y : V → E, ((a n).map φ *ᵥ y) i = y j) :
    Nonempty (Reading φ a s (fun _ : Unit => average N a c) (1 : Matrix V V R)) := by
  let A := φ.mapMatrix.toMonoidHom.comp a
  let S := φ.mapMatrix.toMonoidHom.comp s
  let H := (average N a c).map φ
  let d : (V → E) →ₗ[E] E := {
    toFun := fun x => x i - x j
    map_add' := by intros; simp only [Pi.add_apply]; ring
    map_smul' := by intros; simp [mul_sub] }
  have kill (y : V → E) : d (H *ᵥ y) = 0 := by
    have fixed : (a n).map φ * H = H := by
      unfold H
      rw [← Matrix.map_mul,average_fixed]
    have eq := swap (H *ᵥ y)
    rw [mulVec_mulVec,fixed] at eq
    exact sub_eq_zero.mpr eq
  have cn : φ c * Fintype.card N = 1 := by rw [← map_natCast φ,← map_mul,norm,map_one]
  have one : average N S (φ c) = 1 := average_trivial N S (φ c) cn (fun k => by
    change (s k).map φ = 1
    rw [triv]; simp)
  refine ⟨{
    B := H
    C := 1
    one := fun t => if t = 1 then 1 else 0
    table := averageTable N (φ c)
    oneA := by simp [combine,ite_smul]
    oneS := by simp [combine,ite_smul]
    mulA := fun i => by
      unfold H
      rw [map_average]
      exact average_table N A (φ c) i
    mulS := fun i => by
      have eq := average_table N S (φ c) i
      rw [one] at eq
      exact eq
    out := d
    r := 0
    nz := by
      intro e
      have h := DFunLike.congr_fun e (Pi.single i 1)
      simp [d,Ne.symm ne] at h
    law := fun x => by simp [kill]
    gap := by simp [Matrix.charpoly_one]
    commute := fun _ _ => rfl
    idem := fun _ => by rw [← Matrix.map_mul,average_idem N a c norm]
    kills := fun _ x => by simp; exact kill x
    compat := fun _ t => by rw [← Matrix.map_mul,← Matrix.map_mul,average_comm] }⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
