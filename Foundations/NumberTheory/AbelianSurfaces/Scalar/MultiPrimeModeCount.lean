import Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrimeExactGap

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime.Modes
open SheetSelection Polynomial Module
open scoped Classical
noncomputable section
variable {V I T : Type} [AddCommGroup V] [Module ℂ V] [Fintype I]
    (B : I → V) (r : T → V →ₗ[ℂ] ℂ)

local instance dimSpace : FiniteDimensional ℂ (space B) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range B)

def multiplicity := finrank ℂ (fixed B r)

theorem positive :
    0 < multiplicity B r ↔ ∃ f ∈ space B, f ≠ 0 ∧ ∀ z, r z f = 0 := by
  unfold multiplicity
  rw [finrank_pos_iff_of_free]
  constructor
  · intro h
    obtain ⟨x,hx⟩ := exists_ne (0 : fixed B r)
    exact ⟨x.val.val,x.val.property,fun e => hx (Subtype.ext (Subtype.ext e)),
      fun z => congrFun (LinearMap.mem_ker.mp x.property) z⟩
  rintro ⟨f,hf,nz,zero⟩
  let x : fixed B r := ⟨⟨f,hf⟩,LinearMap.mem_ker.mpr (funext zero)⟩
  exact ⟨x,0,fun e => nz (congrArg (fun y : fixed B r => y.val.val) e)⟩

/-- The actual rank of the finite probe matrix is the multiplicity of
the zero mode. The unit mode records all simultaneous sections. -/
structure Count where
  plan : List (T × V)
  size : plan.length ≤ Fintype.card I
  P : Module.End ℂ (space B)
  step : ∀ x : space B, (P x).val = run r plan x.val
  fixed_iff : ∀ x : space B, P x = x ↔ ∀ z, r z x.val = 0
  balance : multiplicity B r + finrank ℂ (LinearMap.range (tests B r plan)) =
    finrank ℂ (space B)
  polynomial : P.charpoly = (X-1)^multiplicity B r *
    X^finrank ℂ (LinearMap.range (tests B r plan))
  root : P.charpoly.rootMultiplicity 1 = multiplicity B r
  entries : ∀ K : ℕ, ∀ x : space B, (P^K) x = P x + (0:ℂ)^K • (x - P x)
  counts : ∀ K : ℕ, LinearMap.trace ℂ (space B) (P^K) = (multiplicity B r : ℂ) +
    (finrank ℂ (LinearMap.range (tests B r plan)) : ℂ) * 0^K

theorem exact_counts : Nonempty (Count B r) := by
  obtain ⟨l,size,ker,P,hp,step⟩ := projector B r
  obtain ⟨poly,root,entries,counts⟩ := split_modes hp
  have balance := (tests B r l).finrank_range_add_finrank_ker
  rw [ker,add_comm] at balance
  have loss : finrank ℂ (LinearMap.ker P) = finrank ℂ (LinearMap.range (tests B r l)) :=
    Nat.add_left_cancel ((Submodule.finrank_add_eq_of_isCompl hp.isCompl).trans balance.symm)
  rw [loss] at poly counts
  refine ⟨⟨l,size,P,step,?_,balance,poly,root,entries,counts⟩⟩
  intro x
  rw [← hp.mem_iff_map_id]
  exact ⟨fun h z => congrFun (LinearMap.mem_ker.mp h) z,
    fun h => LinearMap.mem_ker.mpr (funext h)⟩

theorem exact_gap (C : Count B r) (K : ℕ) (x : space B) :
    (C.P^(K+1)) x = C.P x ∧
    LinearMap.trace ℂ (space B) (C.P^(K+1)) = (multiplicity B r : ℂ) := by
  rw [C.entries,C.counts,zero_pow (Nat.succ_ne_zero K),zero_smul,add_zero,mul_zero,add_zero]
  exact ⟨rfl,rfl⟩

#print axioms positive
#print axioms exact_counts
#print axioms exact_gap
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime.Modes
