/- Ravel Project, various models
Return maps on the actual additive quotients by the ordered-frame
orbits. The reverse map is induced by multiplication, not chosen. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ScalarCorners
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti Matrix TraceComparison
open scoped CategoryTheory.MonObj
noncomputable section
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (b : Module.Basis Index ℤ_[p] (Integral A p))
  (H : Subgroup Galois)

abbrev orbitQuotient (n : ℕ) := Quad A ⧸ orbitKernel A b H n
def projectOrbit (n : ℕ) : Quad A →+ orbitQuotient A b H n :=
  QuotientAddGroup.mk' _

theorem project_zero (n : ℕ) (x : Quad A) :
    projectOrbit A b H n x = 0 ↔ x ∈ orbitKernel A b H n :=
  QuotientAddGroup.eq_zero_iff x

def reverseOrbit (n : ℕ) : orbitQuotient A b H n →+ Quad A :=
  QuotientAddGroup.lift _ (p^n • AddMonoidHom.id (Quad A) : Quad A →+ Quad A)
    (fun x hx => orbit_killed A b H n x hx)

theorem back_forward (n : ℕ) (x : Quad A) :
    reverseOrbit A b H n (projectOrbit A b H n x) = p^n • x := rfl

theorem forward_back (n : ℕ) (x : orbitQuotient A b H n) :
    projectOrbit A b H n (reverseOrbit A b H n x) = p^n • x := by
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective (orbitKernel A b H n) x
  change projectOrbit A b H n (reverseOrbit A b H n (projectOrbit A b H n y)) = _
  rw [back_forward,map_nsmul]; rfl

def throughOrbit (n m : ℕ) (e : orbitQuotient A b H n ≃+ orbitQuotient A b H m) :=
  (reverseOrbit A b H m).comp (e.toAddMonoidHom.comp (projectOrbit A b H n))

def geometricReturn (n m : ℕ) : Prop :=
  ∃ e : orbitQuotient A b H n ≃+ orbitQuotient A b H m,
    ∀ i j, geometricMap A (corner A (throughOrbit A b H n m e) i j)

theorem return_torsion (sc : scalarGeometry A) {n m : ℕ}
    (r : geometricReturn A b H n m) (x : Index → Integral A p) :
    p^m • (fun i => (x i).val n) ∈ orbitKernel A b H n := by
  obtain ⟨e,geom⟩ := r
  have kill : throughOrbit A b H n m e (fun i => (b i).val n) = 0 := by
    change reverseOrbit A b H m (e (projectOrbit A b H n _)) = _
    rw [(project_zero A b H n _).mpr (orbit_base A b H n),map_zero,map_zero]
  have h := scalar_kill A b sc _ geom n kill x
  let y : Quad A := fun i => (x i).val n
  change reverseOrbit A b H m (e (projectOrbit A b H n y)) = 0 at h
  have t := congrArg (projectOrbit A b H m) h
  rw [forward_back,map_zero,← map_nsmul,← map_nsmul] at t
  exact (project_zero A b H n _).mp (e.injective (t.trans (map_zero e).symm))

theorem lift_to_depth (k n : ℕ) (le : k ≤ n) (x : Index → Integral A p)
    (mem : (fun i => (x i).val n) ∈ orbitKernel A b H n) :
    (fun i => (x i).val k) ∈ orbitKernel A b H k := by
  suffices h : ∀ y ∈ orbitKernel A b H n, p^(n-k) • y ∈ orbitKernel A b H k by
    simpa only [Pi.smul_def,show ∀ i, p^(n-k) • (x i).val n = (x i).val k from
      fun i => by simpa only [Nat.add_sub_of_le le] using Tate.drop (x i) (n-k) k] using h _ mem
  intro y hy
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨g,rfl⟩ := hy
    apply AddSubgroup.subset_closure
    refine ⟨g,?_⟩
    funext i
    change action A g.val ((b i).val k) = p^(n-k) • action A g.val ((b i).val n)
    rw [← map_nsmul]
    exact congrArg (action A g.val) (by
      simpa only [Nat.add_sub_of_le le] using (Tate.drop (b i) (n-k) k).symm)
  | zero => rw [smul_zero]; exact AddSubgroup.zero_mem _
  | add _ _ _ _ a c => rw [smul_add]; exact AddSubgroup.add_mem _ a c
  | neg _ _ a => rw [smul_neg]; exact AddSubgroup.neg_mem _ a

theorem return_at_depth (sc : scalarGeometry A) {n m k M : ℕ}
    (r : geometricReturn A b H n m) (kn : k ≤ n) (mm : m ≤ M)
    (X : Four ℤ_[p]) :
    matrixPoints A b k (((p : ℤ_[p])^M) • X) ∈ orbitKernel A b H k := by
  apply lift_to_depth A b H k n kn (fun i => Tate.synth b ((((p : ℤ_[p])^M) • X) i))
  have e : matrixPoints A b n (((p : ℤ_[p])^M) • X) = p^M • matrixPoints A b n X := by
    funext i
    change (Tate.synth b (((p : ℤ_[p])^M) • X i)).val n =
      p^M • (Tate.synth b (X i)).val n
    rw [map_smul,← Nat.cast_pow,Tate.eval_nat]
  change matrixPoints A b n _ ∈ _
  rw [e,show p^M = p^(M-m)*p^m by rw [← pow_add,Nat.sub_add_cancel mm],mul_smul]
  exact AddSubgroup.nsmul_mem _ (return_torsion A b H sc r (fun i => Tate.synth b (X i))) _
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
