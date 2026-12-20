/- Ravel Project, various models
Stabilization of the canonical step-kernel integral subrings, augmentation ideals,
cotangent modules `I_k / I_k²`, and trace codifferents along the `L`-rational
isogeny tower `D_n = A⁴ / K_n`.

Upgrades `KernelRingStabilization.integralKernelSubmodule` to an actual ascending
chain of `Subring`s inside `G_M → 𝒪_{F_M}`, and proves:
1. `integralKernelSubring_stabilizes`: `∃ M k₀, ∀ k ≥ k₀, R_k = R_{k₀}`.
2. `augIdeal`: the augmentation ideal `ker(ev_1 : R_k → 𝒪_{F_M})` of sections vanishing
   at the identity `1 ∈ G_M`.
3. `kernelCotangent`: the cotangent module `I_k / I_k²` at the identity of the
   canonical step-kernel ring `R_k`.
4. `kernelCotangent_stabilizes`: for all `k ≥ k₀`, `kernelCotangent M k ≃+ kernelCotangent M k₀`
   and `Nat.card (kernelCotangent M k) = Nat.card (kernelCotangent M k₀)`.
5. `kernelDualSubmodule`: the trace-dual (codifferent) of `R_k` inside `G_M → F_M` with
   respect to the canonical step trace `⟨φ, ψ⟩ = ∑_{q ∈ G_M} φ(q) ψ(q)`, and
   `kernelDual_stabilizes`: `R_k^∨ = R_{k₀}^∨` for all `k ≥ k₀`.
6. `kernelTrace_eq_relTrace`: the trace sum `∑_{q ∈ G_M} φ(q)` agrees with `evalZero (relTrace x)`
   for every section `x` representing `φ ∈ R_k`. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.KernelRingStabilization
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField
open scoped BigOperators CategoryTheory.MonObj
noncomputable section

section StepKernelSubring
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
local notation "HG" => L.fixingSubgroup

attribute [local instance] levelAction

/-- The canonical transported integral step-kernel subring at depth `M + k`
inside `G_M → 𝒪_{F_M}`. -/
def integralKernelSubring (M k : ℕ) :
    Subring (stepDeckGroup A d L M → NumberField.RingOfIntegers (stepField A d L M)) where
  carrier := (integralKernelSubmodule A d L M k : Set _)
  one_mem' := by
    refine ⟨1, (canFixed A d L (M + k + 2) (M + k + 1)).one_mem, fun g => map_one _, fun q => ?_⟩
    refine Quotient.inductionOn' q fun t => ?_
    rw [kerEvalFun_mk]
    change (1 : Closure) = evalZero A (p := p) (M + k + 2) (t.1 • 1)
    rw [smul_one, map_one]
  mul_mem' := by
    rintro φ₁ φ₂ ⟨x₁, hx₁, hH₁, h₁⟩ ⟨x₂, hx₂, hH₂, h₂⟩
    refine ⟨x₁ * x₂, (canFixed A d L (M + k + 2) (M + k + 1)).mul_mem hx₁ hx₂,
      fun g => by rw [map_mul, hH₁ g, hH₂ g], fun q => ?_⟩
    refine Quotient.inductionOn' q fun t => ?_
    have e₁ := h₁ (QuotientGroup.mk t)
    have e₂ := h₂ (QuotientGroup.mk t)
    rw [kerEvalFun_mk] at e₁ e₂ ⊢
    change ((φ₁ (iterDeckHom A d L M k (QuotientGroup.mk t))).1 : Closure) *
      ((φ₂ (iterDeckHom A d L M k (QuotientGroup.mk t))).1 : Closure) = _
    rw [e₁, e₂, smul_mul', map_mul]
  zero_mem' := (integralKernelSubmodule A d L M k).zero_mem
  add_mem' := fun h₁ h₂ => (integralKernelSubmodule A d L M k).add_mem h₁ h₂
  neg_mem' := fun h => (integralKernelSubmodule A d L M k).neg_mem h

theorem integralKernelSubring_mono (M k : ℕ) :
    integralKernelSubring A d L M k ≤ integralKernelSubring A d L M (k + 1) :=
  integralKernelSubmodule_mono A d L M k

/-- **Stabilization of the canonical step-kernel integral subrings.** -/
theorem integralKernelSubring_stabilizes (eq : L.fixingSubgroup = principalFrame A d.basis) :
    ∃ M : ℕ, (∀ n ≥ M, Function.Bijective (deckStepHom A d L n)) ∧ ∃ k₀ : ℕ,
      ∀ k ≥ k₀, integralKernelSubring A d L M k = integralKernelSubring A d L M k₀ := by
  obtain ⟨M, hbij, k₀, hstab⟩ := kernel_ring_stabilizes A d L eq
  refine ⟨M, hbij, k₀, fun k hk => ?_⟩
  apply SetLike.ext
  intro φ
  exact SetLike.ext_iff.mp (hstab k hk) φ

/-- Generic cotangent module `I / I²` of the augmentation ideal `ker(ev|_S)` of a subring `S ≤ R`. -/
abbrev subringAugIdeal {R B : Type*} [CommRing R] [CommRing B] (ev : R →+* B) (S : Subring R) :
    Ideal S :=
  RingHom.ker (ev.comp S.subtype)

abbrev subringCotangent {R B : Type*} [CommRing R] [CommRing B] (ev : R →+* B) (S : Subring R) :=
  subringAugIdeal ev S ⧸ Submodule.comap (subringAugIdeal ev S).subtype (subringAugIdeal ev S ^ 2)

/-- Equal subrings have canonically isomorphic augmentation cotangent modules. -/
def subringCotangentEquiv {R B : Type*} [CommRing R] [CommRing B] (ev : R →+* B)
    {S₁ S₂ : Subring R} (h : S₁ = S₂) :
    subringCotangent ev S₁ ≃+ subringCotangent ev S₂ := by
  subst h
  exact AddEquiv.refl _

/-- Evaluation at the identity `1 ∈ G_M` on `G_M → 𝒪_{F_M}`. -/
def evalOneRingHom (M : ℕ) :
    (stepDeckGroup A d L M → NumberField.RingOfIntegers (stepField A d L M)) →+*
      NumberField.RingOfIntegers (stepField A d L M) :=
  Pi.evalRingHom _ 1

/-- The augmentation ideal `I_k := ker(ev_1 : R_k → 𝒪_{F_M})` of sections vanishing at `1 ∈ G_M`. -/
abbrev augIdeal (M k : ℕ) : Ideal (integralKernelSubring A d L M k) :=
  subringAugIdeal (evalOneRingHom A d L M) (integralKernelSubring A d L M k)

/-- The cotangent module `I_k / I_k²` at the identity of the canonical step-kernel ring `R_k`. -/
abbrev kernelCotangent (M k : ℕ) :=
  subringCotangent (evalOneRingHom A d L M) (integralKernelSubring A d L M k)

/-- **Stabilization of the canonical step-kernel cotangent module `I_k / I_k²`.**
Beyond `k₀`, the cotangent modules `kernelCotangent M k` are all canonically isomorphic
and have constant cardinality. -/
theorem kernelCotangent_stabilizes (eq : L.fixingSubgroup = principalFrame A d.basis) :
    ∃ M : ℕ, (∀ n ≥ M, Function.Bijective (deckStepHom A d L n)) ∧ ∃ k₀ : ℕ,
      ∀ k ≥ k₀,
        Nonempty (kernelCotangent A d L M k ≃+ kernelCotangent A d L M k₀) ∧
        Nat.card (kernelCotangent A d L M k) = Nat.card (kernelCotangent A d L M k₀) := by
  obtain ⟨M, hbij, k₀, hstab⟩ := integralKernelSubring_stabilizes A d L eq
  refine ⟨M, hbij, k₀, fun k hk => ?_⟩
  let e := subringCotangentEquiv (evalOneRingHom A d L M) (hstab k hk)
  exact ⟨⟨e⟩, Nat.card_congr e.toEquiv⟩

end StepKernelSubring

section TraceCodifferent
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
local notation "HG" => L.fixingSubgroup

attribute [local instance] levelAction

/-- The canonical trace-dual (codifferent) of `integralKernelSubring M k` inside
`G_M → stepField M`: functions `ψ : G_M → F_M` whose trace pairing `∑ q, φ(q) ψ(q)`
with every `φ ∈ R_k` lies in `𝒪_{F_M}`. -/
def kernelDualSubmodule (M k : ℕ) [Fintype (stepDeckGroup A d L M)] :
    Submodule ℤ (stepDeckGroup A d L M → stepField A d L M) where
  carrier := {ψ | ∀ φ ∈ integralKernelSubring A d L M k,
    (∑ q : stepDeckGroup A d L M, ((φ q : NumberField.RingOfIntegers (stepField A d L M)) :
      stepField A d L M) * ψ q) ∈ integralClosure ℤ (stepField A d L M)}
  zero_mem' := fun _ _ => by simp
  add_mem' := fun h₁ h₂ φ hφ => by
    simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    exact (integralClosure ℤ (stepField A d L M)).add_mem (h₁ φ hφ) (h₂ φ hφ)
  smul_mem' := fun c ψ hψ φ hφ => by
    simp_rw [Pi.smul_apply, zsmul_eq_mul, mul_left_comm, ← Finset.mul_sum]
    exact (integralClosure ℤ (stepField A d L M)).mul_mem
      ((integralClosure ℤ (stepField A d L M)).intCast_mem c) (hψ φ hφ)

/-- **Antitonicity of the trace codifferent**: `R_k ≤ R_{k+1}` implies `R_{k+1}^∨ ≤ R_k^∨`. -/
theorem kernelDualSubmodule_anti (M k : ℕ) [Fintype (stepDeckGroup A d L M)] :
    kernelDualSubmodule A d L M (k + 1) ≤ kernelDualSubmodule A d L M k :=
  fun _ hψ φ hφ => hψ φ (integralKernelSubring_mono A d L M k hφ)

/-- **Stabilization of the trace codifferent `R_k^∨`.** -/
theorem kernelDual_stabilizes (eq : L.fixingSubgroup = principalFrame A d.basis) :
    ∃ M : ℕ, (∀ n ≥ M, Function.Bijective (deckStepHom A d L n)) ∧ ∃ k₀ : ℕ,
      ∀ [Fintype (stepDeckGroup A d L M)], ∀ k ≥ k₀,
        kernelDualSubmodule A d L M k = kernelDualSubmodule A d L M k₀ := by
  obtain ⟨M, hbij, k₀, hstab⟩ := integralKernelSubring_stabilizes A d L eq
  refine ⟨M, hbij, k₀, fun k hk => ?_⟩
  ext ψ
  simp only [kernelDualSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, hstab k hk]

/-- **Trace compatibility on `R_k`**: for any `φ ∈ R_k` represented by `x ∈ canFixed`,
the sum `∑_{q ∈ G_M} φ(q)` equals `evalZero (relTrace x)`. -/
theorem kernelTrace_eq_relTrace (M k : ℕ)
    (hbij : ∀ n ≥ M, Function.Bijective (deckStepHom A d L n))
    [Fintype (stepDeckGroup A d L M)] [Fintype (stepDeckGroup A d L (M + k))]
    (φ : stepDeckGroup A d L M → NumberField.RingOfIntegers (stepField A d L M))
    (x : levelRing A (originBox A) (p := p) (M + k + 2))
    (hx : x ∈ canFixed A d L (M + k + 2) (M + k + 1))
    (hφ : ∀ q : stepDeckGroup A d L (M + k),
      ((φ (iterDeckHom A d L M k q)).1 : Closure) =
        kerEvalFun A d L (M + k) x (fun t ht => hx.2 t ht) q) :
    (∑ q : stepDeckGroup A d L M, ((φ q).1 : Closure)) =
      evalZero A (p := p) (M + k + 2)
        (relTrace (levelSubgroup_mono A d.basis (HG) (M + k + 2) (Nat.le_succ (M + k + 1)))
          x (fun t ht => hx.2 t ht)) := by
  have hbi := iterDeckHom_bijective A d L M hbij k
  let e : stepDeckGroup A d L (M + k) ≃ stepDeckGroup A d L M := Equiv.ofBijective _ hbi
  have hsum : (∑ q : stepDeckGroup A d L (M + k),
      kerEvalFun A d L (M + k) x (fun t ht => hx.2 t ht) q) =
      ∑ q : stepDeckGroup A d L M, ((φ q).1 : Closure) :=
    Fintype.sum_equiv e _ _ (fun q => (hφ q).symm)
  exact hsum.symm.trans (kerEval_relTrace A d L (M + k) x (fun t ht => hx.2 t ht))

end TraceCodifferent

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
