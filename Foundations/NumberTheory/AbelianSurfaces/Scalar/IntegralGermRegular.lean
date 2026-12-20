/- Ravel Project, various models
**Regular sequences give torsion-free formal kernels: (S) from regularity of `(π, f₁, …, f_d)`.**

* `smulRegular_quot_of_isWeaklyRegular_cons`: in a Noetherian local ring `S`, if
  `(π, f₁, …, f_d)` is a weakly regular sequence in the maximal ideal, then `π` is a
  nonzerodivisor on `S ⧸ (f₁, …, f_d)` (permute to `(f₁, …, f_d, π)`,
  `IsLocalRing.isWeaklyRegular_of_perm_of_subset_maximalIdeal`).
* `kernel_torsionFree_of_isWeaklyRegular`: hence for every `k`, `π^k x ∈ (f) ⇒ x ∈ (f)`:
  the formal kernel ring `S ⧸ (f₁, …, f_d)` has no `π`-torsion.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralGermFlat
import Mathlib.RingTheory.Regular.RegularSequence
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open RingTheory.Sequence

section RegularKernel
variable {S : Type*} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]

theorem smulRegular_quot_of_isWeaklyRegular_cons {π : S} {fs : List S}
    (h : IsWeaklyRegular S (π :: fs)) (hπ : π ∈ IsLocalRing.maximalIdeal S)
    (hf : ∀ f ∈ fs, f ∈ IsLocalRing.maximalIdeal S) {x : S} (hx : π * x ∈ Ideal.ofList fs) :
    x ∈ Ideal.ofList fs := by
  have hperm : List.Perm (π :: fs) (fs ++ [π]) := (List.perm_append_singleton π fs).symm
  have h' := IsLocalRing.isWeaklyRegular_of_perm_of_subset_maximalIdeal h hperm
    (fun r hr => by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hπ
      · exact hf r hr)
  have hreg : IsSMulRegular (S ⧸ (Ideal.ofList fs • ⊤ : Submodule S S)) π :=
    (isWeaklyRegular_singleton_iff _ π).mp ((isWeaklyRegular_append_iff S fs [π]).mp h').2
  have htop : (Ideal.ofList fs • ⊤ : Submodule S S) = Ideal.ofList fs := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  have h0 : π • (Submodule.Quotient.mk x : S ⧸ (Ideal.ofList fs • ⊤ : Submodule S S)) =
      π • 0 := by
    rw [← Submodule.Quotient.mk_smul, smul_zero, Submodule.Quotient.mk_eq_zero, htop, smul_eq_mul]
    exact hx
  have := (Submodule.Quotient.mk_eq_zero _).mp (hreg h0)
  rwa [htop] at this

theorem kernel_torsionFree_of_isWeaklyRegular {π : S} {fs : List S}
    (h : IsWeaklyRegular S (π :: fs)) (hπ : π ∈ IsLocalRing.maximalIdeal S)
    (hf : ∀ f ∈ fs, f ∈ IsLocalRing.maximalIdeal S) (k : ℕ) {x : S}
    (hx : π ^ k * x ∈ Ideal.ofList fs) : x ∈ Ideal.ofList fs := by
  induction k generalizing x with
  | zero => simpa using hx
  | succ k ih =>
    refine ih (smulRegular_quot_of_isWeaklyRegular_cons h hπ hf ?_)
    rw [← mul_assoc, ← pow_succ']
    exact hx

end RegularKernel

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
