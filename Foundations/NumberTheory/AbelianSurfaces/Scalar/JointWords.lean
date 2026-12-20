/- Ravel Project, various models
Joint integral test words. Pick once before specialization. The two
actions need not be faithful, semisimple, or of the same dimension. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticFibre
import Foundations.NumberTheory.AbelianSurfaces.Scalar.Support
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
open Matrix
noncomputable section

variable {R G V W : Type} [CommRing R] [IsNoetherianRing R] [Monoid G]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (A : G →* Matrix V V R) (S : G →* Matrix W W R)

theorem joint_words :
    ∃ (n : ℕ) (w : Fin n → G) (c : G → Fin n → R), ∀ g,
      (∑ i, c g i • A (w i)) = A g ∧ (∑ i, c g i • S (w i)) = S g := by
  let f := fun g => (A g,S g)
  obtain ⟨s,sub,span⟩ := finite_tests (R := R) (Set.range f)
  let e := (Fintype.equivFin s).symm
  choose w hw using fun i => show ∃ g, f g = (e i).val from sub (e i).property
  choose c hc using fun g => span (f g) (Set.mem_range_self g)
  refine ⟨_,w,fun g i => c g (e i),fun g => ?_⟩
  have h : ∑ i, c g (e i) • f (w i) = f g := by
    simp_rw [hw]
    exact (e.sum_comp (fun j => c g j • j.val)).trans (hc g)
  constructor
  · simpa [f] using congrArg (LinearMap.fst R (Matrix V V R) (Matrix W W R)) h
  · simpa [f] using congrArg (LinearMap.snd R (Matrix V V R) (Matrix W W R)) h

omit [IsNoetherianRing R] in
theorem base_sum {K : Type} [CommRing K] (φ : R →+* K)
    {n : ℕ} (w : Fin n → G) (c : Fin n → R) (g : G)
    (eq : ∑ i, c i • A (w i) = A g) :
    ∑ i, φ (c i) • (A (w i)).map φ = (A g).map φ := by
  ext j k
  rw [← eq]
  simp [Matrix.sum_apply,Matrix.smul_apply]

theorem all_tables :
    ∃ (n : ℕ) (w : Fin n → G) (c : G → Fin n → R),
      ∀ {K : Type} [Field K] (φ : R →+* K),
        combine (fun i => (A (w i)).map φ) (φ ∘ c 1) = 1 ∧
        combine (fun i => (S (w i)).map φ) (φ ∘ c 1) = 1 ∧
        ∀ g i,
          combine (fun j => (A (w j)).map φ) (φ ∘ c (g*w i)) =
            (A g).map φ * (A (w i)).map φ ∧
          combine (fun j => (S (w j)).map φ) (φ ∘ c (g*w i)) =
            (S g).map φ * (S (w i)).map φ := by
  obtain ⟨n,w,c,h⟩ := joint_words A S
  refine ⟨n,w,c,fun {K} _ φ => ⟨?_,?_,fun g i => ⟨?_,?_⟩⟩⟩
  · simpa [combine] using base_sum A φ w _ 1 (h 1).1
  · simpa [combine] using base_sum S φ w _ 1 (h 1).2
  · simpa [combine,map_mul,Matrix.map_mul] using base_sum A φ w _ (g*w i) (h _).1
  · simpa [combine,map_mul,Matrix.map_mul] using base_sum S φ w _ (g*w i) (h _).2

omit [Fintype W] [DecidableEq W] in
theorem finite_trace_tests (B : G →* Matrix V V R) :
    ∃ (n : ℕ) (w : Fin n → G), ∀ {K : Type} [CommRing K] (φ : R →+* K),
      (∀ i, φ (A (w i)).trace = φ (B (w i)).trace) ↔
      ∀ g, φ (A g).trace = φ (B g).trace := by
  obtain ⟨n,w,c,h⟩ := joint_words A B
  refine ⟨n,w,fun {K} _ φ => ⟨fun test g => ?_,fun all i => all (w i)⟩⟩
  rw [← (h g).1,← (h g).2]
  simp only [Matrix.trace_sum,trace_smul,smul_eq_mul,map_sum,map_mul,test]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
