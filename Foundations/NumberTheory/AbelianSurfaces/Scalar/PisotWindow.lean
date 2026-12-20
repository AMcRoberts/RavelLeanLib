/- Ravel Project, various models
The two Pisot trajectories after quotienting by all eventual identifications.
A single repeat beyond the determinant precision forces geometric return. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.StableWindow
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti TraceComparison CategoryTheory AlgebraicGeometry Spin
open scoped CategoryTheory.MonObj
noncomputable section
section
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "K" => orbitKernel A d.basis (H)
local notation "P" => matrixPoints A d.basis

def tracePair (T U : Four ℤ_[p]) (k : ℕ) :=
  (stableRead A d ((P) k T),stableRead A d ((P) k U))

theorem trace_drop (T U : Four ℤ_[p]) (k j : ℕ) :
    p^j • tracePair A d T U (k+j) = tracePair A d T U k := by
  have dr (X : Four ℤ_[p]) : p^j • (P) (k+j) X = (P) k X :=
    funext fun i => Tate.drop (Tate.synth d.basis (X i)) j k
  exact Prod.ext (by change p^j • stableRead A d ((P) (k+j) T) = stableRead A d ((P) k T)
                     rw [← map_nsmul,dr])
    (by change p^j • stableRead A d ((P) (k+j) U) = stableRead A d ((P) k U)
        rw [← map_nsmul,dr])

theorem trace_kill (T U : Four ℤ_[p]) (k : ℕ) :
    p^k • tracePair A d T U k = 0 := by
  have dr (X : Four ℤ_[p]) : p^k • (P) k X = 0 :=
    funext fun i => Tate.torsion (Tate.synth d.basis (X i)) k
  exact Prod.ext (by change p^k • stableRead A d ((P) k T) = 0
                     rw [← map_nsmul,dr,map_zero])
    (by change p^k • stableRead A d ((P) k U) = 0
        rw [← map_nsmul,dr,map_zero])

theorem trace_zero (T U : Four ℤ_[p]) (k : ℕ) :
    tracePair A d T U k = 0 ↔ hitPair A d.basis k T U := by
  have z (x : Quad A) : stableRead A d x = 0 ↔ ∃ m, x ∈ (K) m :=
    QuotientAddGroup.eq_zero_iff _
  change (_,_) = ((0,0) : _ × _) ↔ _
  rw [Prod.mk.injEq,z,z]
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨a+b,kernel_mono A d.basis _ (by omega : a ≤ a+b+k) ha,
      kernel_mono A d.basis _ (by omega : b ≤ a+b+k) hb⟩
  · rintro ⟨m,h,g⟩
    exact ⟨⟨_,h⟩,⟨_,g⟩⟩

theorem trace_repeat (T U : Four ℤ_[p]) {m n : ℕ} (lt : m < n)
    (e : tracePair A d T U m = tracePair A d T U n) :
    tracePair A d T U n = 0 := by
  let y := tracePair A d T U n
  have f : p^(n-m) • y = y := by
    simpa only [Nat.add_sub_of_le lt.le,y] using (trace_drop A d T U m (n-m)).trans e
  have loop (s : ℕ) : p^(s*(n-m)) • y = y := by
    induction s with
    | zero => simp
    | succ s ih => rw [Nat.succ_mul,pow_add,mul_smul,f,ih]
  have le : n ≤ n*(n-m) := Nat.le_mul_of_pos_right n (by omega)
  have h : p^(n*(n-m)) • y = 0 := by
    rw [← Nat.sub_add_cancel le,pow_add,mul_smul,show p^n • y = 0 from trace_kill A d T U n,
      smul_zero]
  exact (loop n).symm.trans h

theorem trace_alternative (T U : Four ℤ_[p]) (t : ℕ) (g : goodDigits p t T U) :
    (uniformFrames A d.basis ∧ ∀ k, tracePair A d T U k = 0) ∨
      Function.Injective (fun n => tracePair A d T U (t+n)) := by
  by_cases h : uniformFrames A d.basis
  · obtain ⟨m,hm⟩ := bounded_delay A d h
    refine Or.inl ⟨h,fun k => (trace_zero A d T U k).mpr ⟨m,?_⟩⟩
    have b (X : Four ℤ_[p]) : (P) k X ∈ (K) (m+k) := by
      have eq := hm k (m+k) le_rfl ((P) k X) (funext fun i => Tate.torsion (Tate.synth d.basis (X i)) k)
      have mem : (P) k X ∈ (pointProjection A d (H) (m+k)).ker := eq
      rwa [exact_kernel] at mem
    exact ⟨b T,b U⟩
  · have ne (m n : ℕ) (lt : m < n) (e : tracePair A d T U (t+m) = tracePair A d T U (t+n)) :
        False := by
      have z := trace_repeat A d T U (Nat.add_lt_add_left lt t) e
      have w := trace_drop A d T U t n
      rw [z,smul_zero] at w
      exact h ((hit_iff_uniform A d.basis t T U g).mp ((trace_zero A d T U t).mp w.symm))
    right
    intro m n e
    exact le_antisymm (le_of_not_gt fun lt => ne n m lt e.symm) (le_of_not_gt fun lt => ne m n lt e)
end
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
