/- Ravel Project, various models
Apply matrix separation to the actual ordered-frame quotients. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ColumnSeparation
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti TraceComparison CategoryTheory AlgebraicGeometry Spin
open scoped CategoryTheory.MonObj
noncomputable section
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "R" => integralDual d.basis (action A)
local notation "S" => readable (R) (H)
local notation "P" => matrixPoints A d.basis
local notation "Q" => projectOrbit A d.basis (H)

theorem readable_full (h : (S) = ⊤) : uniformFrames A d.basis := by
  obtain ⟨a,ha⟩ := gram_of_readable (R) (H) (by rw [h]; trivial)
    (by rw [h]; trivial) (by rw [h]; trivial)
  change (gram (fun i => (integralDual d.basis (action A) (a i)).map
    (algebraMap ℤ_[p] ℚ_[p]))).det ≠ 0 at ha
  simp only [scalar_extension] at ha
  rw [uniform_iff_principal]
  let Z := fun i => matrixAction d.basis (action A) (a i)
  apply top_unique
  intro M _
  obtain ⟨c,rfl⟩ := (full Z (by simp [Index]) ha).2 M
  change (∑ i, c i • Z i) ∈ _
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨a i,rfl⟩)

def liftDigit (X : Four (ZMod p)) : Four ℤ_[p] :=
  X.map (fun t => (t.val : ℤ_[p]))

theorem reduce_lift (X : Four (ZMod p)) :
    (residueMap p).mapMatrix (liftDigit X) = X := by
  ext i j
  change (residueMap p) ((X i j).val : ℤ_[p]) = X i j
  rw [map_natCast,ZMod.natCast_zmod_val]

def digitRead (n : ℕ) (X : Four (ZMod p)) : lost A d n 1 :=
  ⟨(Q) (n+1) ((P) 1 (liftDigit X)),_,show p^1 • (P) 1 (liftDigit X) = 0 from
    funext fun i => Tate.torsion (Tate.synth d.basis (liftDigit X i)) 1,rfl⟩

theorem digit_difference (n : ℕ) (X Y : Four (ZMod p))
    (e : digitRead A d n X = digitRead A d n Y) : X-Y ∈ (S) := by
  have hit : (P) 1 (liftDigit X - liftDigit Y) ∈ orbitKernel A d.basis (H) (n+1) := by
    have t : (P) 1 (liftDigit X - liftDigit Y) = (P) 1 (liftDigit X) - (P) 1 (liftDigit Y) := by
      funext i
      change (Tate.synth d.basis (liftDigit X i - liftDigit Y i)).val 1 = _
      rw [map_sub]; rfl
    rw [t,← project_zero,map_sub,sub_eq_zero]
    exact congrArg Subtype.val e
  obtain ⟨U,u,eu⟩ := mem_of_hit A d.basis (H) _ hit
  refine ⟨U,u,?_⟩
  have lift : (residueMap p).mapMatrix U =
      (residueMap p).mapMatrix (liftDigit X - liftDigit Y) := by
    exact congrArg ((ZMod.ringEquivCongr (pow_one p)).toRingHom.mapMatrix) eu
  rw [lift,map_sub,reduce_lift,reduce_lift]

theorem three_floor (h : ¬ uniformFrames A d.basis) (m k : ℕ) :
    p^(3*k) ≤ lossCount A d m k := by
  induction k with
  | zero => rw [loss_nil,mul_zero,pow_zero]
  | succ k ih =>
    rw [loss_step,Nat.mul_succ,pow_add]
    have := lost_finite A d (m+k) 1
    exact Nat.mul_le_mul ih (column_separation (S) (fun t => h (readable_full A d t))
      (digitRead A d (m+k)) (digit_difference A d (m+k)))

theorem three_or_zero (M r : ℕ) (g : ∀ m ≥ M, ∀ k, lossCount A d m k = p^(r*k)) :
    r = 0 ∨ 3 ≤ r := by
  by_cases h : uniformFrames A d.basis
  · obtain ⟨N,b⟩ := uniform_forces_one A d h
    have t := b (M+N) (by omega)
    rw [g _ (by omega),mul_one] at t
    left
    by_contra ne
    exact (one_lt_pow₀ (Fact.out : p.Prime).one_lt ne).ne t.symm
  · have t := three_floor A d h M 1
    rw [g _ le_rfl,mul_one,mul_one] at t
    exact Or.inr ((Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp t)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
