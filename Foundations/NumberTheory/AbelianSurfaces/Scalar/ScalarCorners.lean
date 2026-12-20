/- Ravel Project, various models
Scalar geometric endomorphisms on a single factor force simultaneous
annihilation of all lifted torsion tuples by a map on the fourth power. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TorsionOrbit
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti Matrix
open scoped CategoryTheory.MonObj
noncomputable section
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom]

def geometricMap (f : Points A →+ Points A) : Prop :=
  ∃ u : baseExt A ⟶ baseExt A, u ≫ projection A = projection A ∧
    ∀ x, liftPoint A x ≫ u = liftPoint A (f x)

def scalarGeometry : Prop :=
  ∀ f : Points A →+ Points A, geometricMap A f → ∃ z : ℤ, ∀ x, f x = z • x

def corner (f : Quad A →+ Quad A) (i j : Index) : Points A →+ Points A where
  toFun x := f (Pi.single j x) i
  map_zero' := by simp
  map_add' x y := by rw [Pi.single_add,map_add]; rfl

theorem integer_rows (sc : scalarGeometry A) (f : Quad A →+ Quad A)
    (geom : ∀ i j, geometricMap A (corner A f i j)) :
    ∃ Z : Four ℤ, ∀ x i, f x i = ∑ j, Z i j • x j := by
  choose Z hz using fun i j => sc _ (geom i j)
  refine ⟨Z,fun x i => ?_⟩
  calc
    _ = f (∑ j, Pi.single j (x j)) i := by rw [Finset.univ_sum_single]
    _ = ∑ j, Z i j • x j := by
      rw [map_sum,Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => hz i j (x j)

variable (b : Module.Basis Index ℤ_[p] (Integral A p))

theorem eval_integer (z : ℤ) (x : Integral A p) (n : ℕ) :
    ((z : ℤ_[p]) • x : Integral A p).val n = z • x.val n := by
  rw [Int.cast_smul_eq_zsmul]
  exact congrArg (fun y : ℕ → Points A => y n) (map_zsmul (Tate.threads p (Points A)).subtype z x)

theorem row_zero (n : ℕ) (z : Index → ℤ)
    (hz : ∑ i, z i • (b i).val n = 0) (j : Index) :
    PadicInt.toZModPow n ((z j : ℤ) : ℤ_[p]) = 0 := by
  let X : Four ℤ_[p] := Matrix.of fun _ k => (z k : ℤ_[p])
  have h : (Tate.synth b (X j)).val n = (0 : Integral A p).val n := by
    rw [Tate.synth_level]
    change _ = (0 : Points A)
    rw [← hz]
    apply Finset.sum_congr rfl
    intro k _
    exact eval_integer A (z k) (b k) n
  have e := coord_eq b n _ _ h j
  rw [synth_row,map_zero,Finsupp.zero_apply,map_zero] at e
  exact e

theorem scalar_kill (sc : scalarGeometry A) (f : Quad A →+ Quad A)
    (geom : ∀ i j, geometricMap A (corner A f i j))
    (n : ℕ) (kill : f (fun i => (b i).val n) = 0)
    (x : Index → Integral A p) : f (fun i => (x i).val n) = 0 := by
  obtain ⟨Z,hZ⟩ := integer_rows A sc f geom
  funext i
  rw [hZ]
  apply Finset.sum_eq_zero
  intro j _
  have z := row_zero A b n (Z i) (by rw [← hZ (fun k => (b k).val n) i,kill]; rfl) j
  rw [← eval_integer A (Z i j) (x j) n,Tate.eval_smul,Tate.digit,z,ZMod.val_zero,zero_smul]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
