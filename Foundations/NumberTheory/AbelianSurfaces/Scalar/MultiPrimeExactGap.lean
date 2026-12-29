import Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrimeOccurrence
import Foundations.Logic.FiniteSurvivalComplete

/-! Exact mode calculation on the span of the given sections. The
projection is the product of the actual Hecke row corrections. Its
characteristic polynomial retains multiplicities even for dependent
input vectors and repeated equations. -/
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime.Modes
open SheetSelection Polynomial Module
open scoped Classical
noncomputable section
variable {V I T : Type} [AddCommGroup V] [Module ℂ V] [Fintype I]
    (B : I → V) (r : T → V →ₗ[ℂ] ℂ)

def tests (l : List (T × V)) : space B →ₗ[ℂ] (Fin l.length → ℂ) :=
  LinearMap.pi fun j => (r (l.get j).1).comp (space B).subtype

def fixed : Submodule ℂ (space B) :=
  LinearMap.ker (LinearMap.pi fun z => (r z).comp (space B).subtype)

theorem projector :
    ∃ l : List (T × V), l.length ≤ Fintype.card I ∧
      LinearMap.ker (tests B r l) = fixed B r ∧
      ∃ P : Module.End ℂ (space B), LinearMap.IsProj (fixed B r) P ∧
        ∀ x : space B, (P x).val = run r l x.val := by
  obtain ⟨l,size,_,image,fix⟩ := select r Finset.univ B
    (fun j absent => (absent (Finset.mem_univ j)).elim)
  let U := space B
  have result (x : U) : run r l x.val ∈ U ∧ ∀ z, r z (run r l x.val) = 0 := by
    have sub : U ≤ (space (run r l ∘ B)).comap (run r l) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span (Set.mem_range_self (f := run r l ∘ B) i)
    exact (image _).mp (sub x.property)
  let P := ((run r l).comp U.subtype).codRestrict U (fun x => (result x).1)
  have hp : LinearMap.IsProj (fixed B r) P := by
    constructor
    · intro x
      exact LinearMap.mem_ker.mpr (funext (result x).2)
    intro x hx
    apply Subtype.ext
    exact fix x.val x.property fun z _ => congrFun (LinearMap.mem_ker.mp hx) z.1
  refine ⟨l,size,?_,P,hp,fun _ => rfl⟩
  apply le_antisymm
  · intro x hx
    apply hp.mem_iff_map_id.mpr
    apply Subtype.ext
    apply fix x.val x.property
    intro z hz
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hz
    exact congrFun (LinearMap.mem_ker.mp hx) j
  intro x hx
  exact LinearMap.mem_ker.mpr (funext fun j =>
    congrFun (LinearMap.mem_ker.mp hx) (l.get j).1)

section Spectrum
variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {U : Submodule ℂ W} {P : Module.End ℂ W}

theorem split_modes (hp : LinearMap.IsProj U P) :
    P.charpoly = (X-1)^finrank ℂ U * X^finrank ℂ (LinearMap.ker P) ∧
    P.charpoly.rootMultiplicity 1 = finrank ℂ U ∧
    (∀ K : ℕ, ∀ x : W, (P^K) x = P x + (0:ℂ)^K • (x - P x)) ∧
    (∀ K : ℕ, LinearMap.trace ℂ W (P^K) =
      (finrank ℂ U : ℂ) + (finrank ℂ (LinearMap.ker P) : ℂ) * 0^K) := by
  have poly : P.charpoly = (X-1)^finrank ℂ U * X^finrank ℂ (LinearMap.ker P) := by
    conv => lhs; rw [hp.eq_conj_prodMap]
    rw [LinearEquiv.charpoly_conj,LinearMap.charpoly_prodMap,← Module.End.one_eq_id,
      LinearMap.charpoly_one,LinearMap.charpoly_zero]
  refine ⟨poly,?_,?_,?_⟩
  · have nz := P.charpoly_monic.ne_zero
    rw [poly] at nz ⊢
    rw [rootMultiplicity_mul nz,rootMultiplicity_eq_zero
      (show ¬(X ^ finrank ℂ (LinearMap.ker P) : ℂ[X]).IsRoot 1 by simp [IsRoot]),add_zero]
    simpa only [map_one] using rootMultiplicity_X_sub_C_pow (1:ℂ) (finrank ℂ U)
  · intro K x
    cases K with
    | zero => rw [pow_zero,Module.End.one_apply,pow_zero,one_smul,add_sub_cancel]
    | succ k => rw [hp.isIdempotentElem.pow_succ_eq,zero_pow (Nat.succ_ne_zero k),zero_smul,add_zero]
  intro K
  cases K with
  | zero =>
    have total := Submodule.finrank_add_eq_of_isCompl hp.isCompl
    rw [pow_zero,LinearMap.trace_one,pow_zero,mul_one,← Nat.cast_add,total]
  | succ k =>
    rw [hp.isIdempotentElem.pow_succ_eq,hp.trace,zero_pow (Nat.succ_ne_zero k),mul_zero,add_zero]

end Spectrum
#print axioms projector
#print axioms split_modes
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime.Modes
