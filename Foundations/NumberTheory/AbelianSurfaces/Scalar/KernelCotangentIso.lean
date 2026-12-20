/- Ravel Project, various models
**The step-kernel cotangent is the cotangent of the integral kernel-evaluation ring.**

`CanonicalCotangentBridge.kernelCotToKerCot` sends the step-kernel cotangent `I_k/I_k²` of
`R_k = integralKernelSubring M k ⊆ (G_M → 𝒪_{F_M})` into the cotangent of the full kernel-evaluation
ring `kerImage (M+k)`.  That target forgets two conditions on `R_k` (`HG`-invariance of the chart
function and integrality of its values), so the map is not onto.  Here we single out the exact image:

* `intKerImage M k ⊆ (G_{M+k} → Closure)`: kernel evaluations `kerEval x` of `HG`-invariant
  canonical chart functions `x ∈ canFixed (M+k+2) (M+k+1)` with all values in `𝒪_{F_M}`;
* `kernelToInt : R_k →+* intKerImage M k` (pull-up along `iterDeckHom`), injective when
  `iterDeckHom` is onto, bijective when `iterDeckHom` is bijective (`kernelIntEquiv`);
* `kernelCotIntEquiv : I_k/I_k² ≃+ intKerCot M k` (augmentation cotangent of `intKerImage` at `1`);
* `kernelCotToKerCot_factor`: `kernelCotToKerCot = intToKerCot ∘ kernelCotToInt`, where
  `intToKerCot` is induced by the inclusion `intKerImage M k ≤ kerImage (M+k)`;
* `intKerCot_stabilizes`: beyond the stable depth `M`, `#intKerCot M k = #(I_k/I_k²)` and these
  cardinalities are constant for `k ≥ k₀`.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CanonicalCotangentBridge
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField
open scoped BigOperators CategoryTheory.MonObj
noncomputable section

section SubringCotEquiv
/-- **A ring isomorphism of subrings compatible with the augmentations induces an isomorphism of
augmentation cotangent modules.** -/
def subringCotEquiv {R₁ R₂ B₁ B₂ : Type*} [CommRing R₁] [CommRing R₂] [CommRing B₁] [CommRing B₂]
    (ev₁ : R₁ →+* B₁) (ev₂ : R₂ →+* B₂) (S₁ : Subring R₁) (S₂ : Subring R₂) (e : S₁ ≃+* S₂)
    (he : ∀ x : S₁, ev₂ (e x : R₂) = 0 ↔ ev₁ (x : R₁) = 0) :
    subringCotangent ev₁ S₁ ≃+ subringCotangent ev₂ S₂ where
  toFun := subringCotMap ev₁ ev₂ S₁ S₂ e.toRingHom fun x hx => (he x).2 hx
  invFun := subringCotMap ev₂ ev₁ S₂ S₁ e.symm.toRingHom fun y hy => by
    have h := (he (e.symm y)).1
    rw [RingEquiv.apply_symm_apply] at h
    exact h hy
  left_inv z := by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact congrArg (Submodule.Quotient.mk (M := subringAugIdeal ev₁ S₁))
      (Subtype.ext (e.symm_apply_apply z.1))
  right_inv z := by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact congrArg (Submodule.Quotient.mk (M := subringAugIdeal ev₂ S₂))
      (Subtype.ext (e.apply_symm_apply z.1))
  map_add' := map_add _

theorem subringCotMap_mk {R₁ R₂ B₁ B₂ : Type*} [CommRing R₁] [CommRing R₂] [CommRing B₁] [CommRing B₂]
    (ev₁ : R₁ →+* B₁) (ev₂ : R₂ →+* B₂) (S₁ : Subring R₁) (S₂ : Subring R₂) (ψ : S₁ →+* S₂)
    (hψ : ∀ x : S₁, ev₁ x = 0 → ev₂ (ψ x) = 0) (x : subringAugIdeal ev₁ S₁) :
    subringCotMap ev₁ ev₂ S₁ S₂ ψ hψ (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨ψ x.1, hψ x.1 x.2⟩ := rfl
end SubringCotEquiv

section IntegralKernelImage
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] levelAction
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)

local notation "HG" => L.fixingSubgroup

/-- The embedding `𝒪_{F_M} → F_M → Closure`. -/
def intEmbed (M : ℕ) : NumberField.RingOfIntegers (stepField A d L M) →+* Closure :=
  (stepField A d L M).val.toRingHom.comp
    (algebraMap (NumberField.RingOfIntegers (stepField A d L M)) (stepField A d L M))

theorem intEmbed_injective (M : ℕ) : Function.Injective (intEmbed A d L M) :=
  (stepField A d L M).val.toRingHom.injective.comp NumberField.RingOfIntegers.coe_injective

theorem iterPull_eq_intEmbed (M k : ℕ)
    (φ : stepDeckGroup A d L M → NumberField.RingOfIntegers (stepField A d L M))
    (q : stepDeckGroup A d L (M + k)) :
    iterPull A d L M k φ q = intEmbed A d L M (φ (iterDeckHom A d L M k q)) := rfl

/-- **The integral kernel-evaluation ring** at depth `M + k`: kernel evaluations along
`G_{M+k}` of `HG`-invariant canonical chart functions of `D_{M+k+1}` whose values all lie in
`𝒪_{F_M}`. -/
def intKerImage (M k : ℕ) : Subring (stepDeckGroup A d L (M + k) → Closure) where
  carrier := {f | ∃ x : canFixed A d L (M + k + 2) (M + k + 1),
    (∀ g : HG, (fieldChart A (originBox A) (p ^ (M + k + 2)) g.val).appTop.hom x.1 = x.1) ∧
    (∀ q, f q ∈ (intEmbed A d L M).range) ∧
    kerEval A d L (M + k) (canRing A d L (M + k + 2)) x = f}
  one_mem' := ⟨1, fun _ => map_one _, fun _ => Subring.one_mem _, map_one _⟩
  mul_mem' := by
    rintro f₁ f₂ ⟨x₁, hH₁, hv₁, rfl⟩ ⟨x₂, hH₂, hv₂, rfl⟩
    refine ⟨x₁ * x₂, fun g => ?_, fun q => Subring.mul_mem _ (hv₁ q) (hv₂ q), map_mul _ _ _⟩
    change (fieldChart A (originBox A) (p ^ (M + k + 2)) g.val).appTop.hom (x₁.1 * x₂.1) =
      x₁.1 * x₂.1
    rw [map_mul, hH₁ g, hH₂ g]
  zero_mem' := ⟨0, fun _ => map_zero _, fun _ => Subring.zero_mem _, map_zero _⟩
  add_mem' := by
    rintro f₁ f₂ ⟨x₁, hH₁, hv₁, rfl⟩ ⟨x₂, hH₂, hv₂, rfl⟩
    refine ⟨x₁ + x₂, fun g => ?_, fun q => Subring.add_mem _ (hv₁ q) (hv₂ q), map_add _ _ _⟩
    change (fieldChart A (originBox A) (p ^ (M + k + 2)) g.val).appTop.hom (x₁.1 + x₂.1) =
      x₁.1 + x₂.1
    rw [map_add, hH₁ g, hH₂ g]
  neg_mem' := by
    rintro f ⟨x, hH, hv, rfl⟩
    refine ⟨-x, fun g => ?_, fun q => Subring.neg_mem _ (hv q), map_neg _ _⟩
    change (fieldChart A (originBox A) (p ^ (M + k + 2)) g.val).appTop.hom (-x.1) = -x.1
    rw [map_neg, hH g]

/-- The augmentation cotangent of the integral kernel-evaluation ring at `1 ∈ G_{M+k}`. -/
abbrev intKerCot (M k : ℕ) := subringCotangent (kerEvalOne A d L (M + k)) (intKerImage A d L M k)

theorem intKerImage_le (M k : ℕ) : intKerImage A d L M k ≤ kerImage A d L (M + k) :=
  fun _ ⟨x, _, _, hf⟩ => ⟨x, hf⟩

theorem iterPull_mem_int (M k : ℕ) {φ} (hφ : φ ∈ integralKernelSubring A d L M k) :
    iterPull A d L M k φ ∈ intKerImage A d L M k := by
  obtain ⟨x, hx, hH, h⟩ := hφ
  refine ⟨⟨x, hx⟩, hH, fun q => ⟨φ (iterDeckHom A d L M k q), rfl⟩, funext fun q => ?_⟩
  rw [iterPull_apply, h q]
  rfl

/-- **`R_k →+* intKerImage M k`**: pull-up along `iterDeckHom`. -/
def kernelToInt (M k : ℕ) : integralKernelSubring A d L M k →+* intKerImage A d L M k :=
  (iterPull A d L M k).restrict _ _ fun _ hφ => iterPull_mem_int A d L M k hφ

theorem kernelToInt_injective (M k : ℕ) (hs : Function.Surjective (iterDeckHom A d L M k)) :
    Function.Injective (kernelToInt A d L M k) := by
  intro φ ψ h
  apply Subtype.ext
  funext q
  obtain ⟨q', rfl⟩ := hs q
  exact intEmbed_injective A d L M (congrFun (congrArg Subtype.val h) q')

theorem kernelToInt_surjective (M k : ℕ) (hb : Function.Bijective (iterDeckHom A d L M k)) :
    Function.Surjective (kernelToInt A d L M k) := by
  rintro ⟨_, x, hH, hv, rfl⟩
  choose a ha using fun q => hv q
  refine ⟨⟨fun q => a ((Equiv.ofBijective _ hb).symm q), x.1, x.2, hH, fun q => ?_⟩, ?_⟩
  · change intEmbed A d L M (a ((Equiv.ofBijective _ hb).symm (iterDeckHom A d L M k q))) =
      kerEvalFun A d L (M + k) x.1 (fun t ht => x.2.2 t ht) q
    rw [Equiv.ofBijective_symm_apply_apply, ha q]
    rfl
  · apply Subtype.ext
    funext q
    change intEmbed A d L M (a ((Equiv.ofBijective _ hb).symm (iterDeckHom A d L M k q))) = _
    rw [Equiv.ofBijective_symm_apply_apply, ha q]

/-- **`R_k ≃+* intKerImage M k`** once `iterDeckHom` is bijective. -/
def kernelIntEquiv (M k : ℕ) (hb : Function.Bijective (iterDeckHom A d L M k)) :
    integralKernelSubring A d L M k ≃+* intKerImage A d L M k :=
  RingEquiv.ofBijective (kernelToInt A d L M k)
    ⟨kernelToInt_injective A d L M k hb.2, kernelToInt_surjective A d L M k hb⟩

/-- `kernelToInt` matches the augmentations exactly: `φ(1) = 0 ↔ (kernelToInt φ)(1) = 0`. -/
theorem kernelToInt_aug_iff (M k : ℕ) (φ : integralKernelSubring A d L M k) :
    kerEvalOne A d L (M + k) (kernelToInt A d L M k φ : stepDeckGroup A d L (M + k) → Closure) = 0 ↔
      evalOneRingHom A d L M (φ : stepDeckGroup A d L M →
        NumberField.RingOfIntegers (stepField A d L M)) = 0 := by
  change intEmbed A d L M (φ.1 (iterDeckHom A d L M k 1)) = 0 ↔ φ.1 1 = 0
  rw [map_one]
  exact (intEmbed_injective A d L M).eq_iff' (map_zero _)

/-- The cotangent map `I_k/I_k² →+ intKerCot M k`. -/
def kernelCotToInt (M k : ℕ) : kernelCotangent A d L M k →+ intKerCot A d L M k :=
  subringCotMap _ _ _ _ (kernelToInt A d L M k) fun φ hφ => (kernelToInt_aug_iff A d L M k φ).2 hφ

/-- **`I_k/I_k² ≃+ intKerCot M k`** once `iterDeckHom` is bijective. -/
def kernelCotIntEquiv (M k : ℕ) (hb : Function.Bijective (iterDeckHom A d L M k)) :
    kernelCotangent A d L M k ≃+ intKerCot A d L M k :=
  subringCotEquiv _ _ _ _ (kernelIntEquiv A d L M k hb) (kernelToInt_aug_iff A d L M k)

theorem kernelCotIntEquiv_apply (M k : ℕ) (hb : Function.Bijective (iterDeckHom A d L M k))
    (z : kernelCotangent A d L M k) :
    kernelCotIntEquiv A d L M k hb z = kernelCotToInt A d L M k z := rfl

/-- The cotangent map induced by `intKerImage M k ≤ kerImage (M+k)`. -/
def intToKerCot (M k : ℕ) : intKerCot A d L M k →+ kerCot A d L (M + k) :=
  subringCotMap _ _ _ _ (Subring.inclusion (intKerImage_le A d L M k)) fun _ h => h

/-- **Factorization of the bridge map**: `kernelCotToKerCot = intToKerCot ∘ kernelCotToInt`. -/
theorem kernelCotToKerCot_factor (M k : ℕ) :
    kernelCotToKerCot A d L M k = (intToKerCot A d L M k).comp (kernelCotToInt A d L M k) := by
  refine AddMonoidHom.ext fun z => ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [AddMonoidHom.comp_apply, kernelCotToKerCot, kernelCotToInt, intToKerCot, subringCotMap_mk,
    subringCotMap_mk, subringCotMap_mk]
  exact congrArg (Submodule.Quotient.mk (M := subringAugIdeal (kerEvalOne A d L (M + k)) (kerImage A d L (M + k))))
    (Subtype.ext (Subtype.ext rfl))

/-- **Stabilization of the integral kernel-evaluation cotangent.** Beyond the stable depth `M`,
`#intKerCot M k = #(I_k/I_k²)` for every `k`, and both are constant for `k ≥ k₀`. -/
theorem intKerCot_stabilizes (eq : L.fixingSubgroup = principalFrame A d.basis) :
    ∃ M : ℕ, (∀ n ≥ M, Function.Bijective (deckStepHom A d L n)) ∧
      (∀ k, Nat.card (intKerCot A d L M k) = Nat.card (kernelCotangent A d L M k)) ∧
      ∃ k₀ : ℕ, ∀ k ≥ k₀, Nat.card (intKerCot A d L M k) = Nat.card (intKerCot A d L M k₀) := by
  obtain ⟨M, hbij, k₀, hk₀⟩ := kernelCotangent_stabilizes A d L eq
  have hcard : ∀ k, Nat.card (intKerCot A d L M k) = Nat.card (kernelCotangent A d L M k) :=
    fun k => (Nat.card_congr
      (kernelCotIntEquiv A d L M k (iterDeckHom_bijective A d L M hbij k)).toEquiv).symm
  refine ⟨M, hbij, hcard, k₀, fun k hk => ?_⟩
  rw [hcard, hcard, (hk₀ k hk).2]

end IntegralKernelImage

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
