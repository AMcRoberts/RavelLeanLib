/- Ravel Project, various models
**The step index of the `𝒪_L`-dual canonical cotangent tower:**
`#(L_n^* ⧸ L_{n+1}^*) = p ^ canStepExp n`.

1. `canTower_smul_mem`: the canonical lattices `L_n` are `𝒪_L`-stable.
2. `traceDual_surjective`: `τ : Hom_L(T, L) → Hom_ℚ(T, ℚ)`, `ω ↦ Tr_{L/ℚ} ∘ ω`, is onto
   (non-degeneracy of the trace form).
3. `codiff` is the codifferent `𝔇⁻¹ = {c ∈ L | Tr(c 𝒪_L) ⊆ ℤ}`, and `dinvDual M` consists of the
   `𝔇⁻¹`-valued `L`-linear forms on `M`. For `𝒪_L`-stable `M`, `τ` identifies `dinvDual M` with
   the `ℤ`-dual `M^∨` (`traceDual_mem_iff`), so `dinvDual L_n ⧸ dinvDual L_{n+1} ≃ Ω_n ⧸ Ω_{n+1}`.
4. `exists_codiff_coprime`: from the two-generator property of the Dedekind domain `𝒪_L` applied to
   `𝔇 · p𝒪_L ≤ 𝔇`, there are `α ∈ 𝔇`, `δ ∈ 𝔇⁻¹`, `b ∈ 𝒪_L` with `α 𝔇⁻¹ ⊆ 𝒪_L` and
   `α δ + p b = 1`.
5. `alphaStep_bijective`: for `p • N ≤ M`, multiplication by `α` induces a bijection
   `dinvDual M ⧸ dinvDual N → M^* ⧸ N^*` (inverse induced by `δ`).
6. `canLDual_step_card`: `#(L_n^* ⧸ L_{n+1}^*) = #(Ω_n ⧸ Ω_{n+1}) = p ^ canStepExp n`.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralRepCotangent
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField
open scoped BigOperators CategoryTheory.MonObj nonZeroDivisors
noncomputable section

section CodifferentIdeal
variable (L : IntermediateField ℚ Closure) [NumberField L]

/-- **The codifferent** `𝔇⁻¹ = {c ∈ L | ∀ a ∈ 𝒪_L, Tr_{L/ℚ}(c a) ∈ ℤ}`. -/
def codiff : AddSubgroup L where
  carrier := {c | ∀ a ∈ integralClosure ℤ L, ∃ z : ℤ, Algebra.trace ℚ L (c * a) = z}
  zero_mem' := fun a _ => ⟨0, by rw [zero_mul, map_zero, Int.cast_zero]⟩
  add_mem' := by
    rintro c₁ c₂ h₁ h₂ a ha
    obtain ⟨z₁, e₁⟩ := h₁ a ha
    obtain ⟨z₂, e₂⟩ := h₂ a ha
    exact ⟨z₁ + z₂, by rw [add_mul, map_add, e₁, e₂, Int.cast_add]⟩
  neg_mem' := by
    rintro c h a ha
    obtain ⟨z, e⟩ := h a ha
    exact ⟨-z, by rw [neg_mul, map_neg, e, Int.cast_neg]⟩

omit [NumberField L] in
theorem codiff_mul {c r : L} (hc : c ∈ codiff L) (hr : r ∈ integralClosure ℤ L) :
    c * r ∈ codiff L := fun a ha => by
  rw [mul_assoc]
  exact hc _ ((integralClosure ℤ L).mul_mem hr ha)

omit [NumberField L] in
theorem one_mem_integralClosure : (1 : L) ∈ integralClosure ℤ L := (integralClosure ℤ L).one_mem

/-- **A codifferent multiplier coprime to `p`.** There are `α, δ ∈ L`, `b ∈ 𝒪_L` with
`α 𝔇⁻¹ ⊆ 𝒪_L`, `δ ∈ 𝔇⁻¹` and `α δ + p b = 1`. -/
theorem exists_codiff_coprime (p : ℕ) (hp : p ≠ 0) :
    ∃ α : L, (∀ c ∈ codiff L, α * c ∈ integralClosure ℤ L) ∧
      ∃ δ ∈ codiff L, ∃ b ∈ integralClosure ℤ L, α * δ + p * b = 1 := by
  classical
  set F : FractionalIdeal (NumberField.RingOfIntegers L)⁰ L :=
    FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (NumberField.RingOfIntegers L)⁰ L) with hFdef
  have h1ne : (1 : FractionalIdeal (NumberField.RingOfIntegers L)⁰ L) ≠ 0 := one_ne_zero
  have hF : F ≠ 0 := FractionalIdeal.dual_ne_zero ℤ ℚ h1ne
  have hD : ((differentIdeal ℤ (NumberField.RingOfIntegers L) : Ideal (NumberField.RingOfIntegers L)) :
      FractionalIdeal (NumberField.RingOfIntegers L)⁰ L) = F⁻¹ :=
    coeIdeal_differentIdeal (A := ℤ) (K := ℚ) (L := L) (B := NumberField.RingOfIntegers L)
  have hDne : differentIdeal ℤ (NumberField.RingOfIntegers L) ≠ ⊥ := fun h =>
    inv_ne_zero hF (by rw [← hD, h, FractionalIdeal.coeIdeal_bot])
  have h𝔞 : Ideal.span {((p : ℕ) : NumberField.RingOfIntegers L)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    intro h
    have h' := congrArg (algebraMap (NumberField.RingOfIntegers L) L) h
    rw [map_natCast, map_zero, Nat.cast_eq_zero] at h'
    exact hp h'
  obtain ⟨x, hx⟩ := IsDedekindDomain.exists_sup_span_eq
    (Ideal.mul_le.mpr fun a ha b _ => Ideal.mul_mem_right b _ ha :
      differentIdeal ℤ (NumberField.RingOfIntegers L) *
      Ideal.span {((p : ℕ) : NumberField.RingOfIntegers L)} ≤ differentIdeal ℤ _)
    (mul_ne_zero hDne h𝔞)
  have mem_F : ∀ c ∈ codiff L, c ∈ F := fun c hc => by
    rw [hFdef, FractionalIdeal.mem_dual h1ne]
    intro a ha
    obtain ⟨a', rfl⟩ := (FractionalIdeal.mem_one_iff _).mp ha
    obtain ⟨z, hz⟩ := hc _ (NumberField.RingOfIntegers.isIntegral_coe a')
    exact ⟨z, by rw [Algebra.traceForm_apply, eq_intCast, ← hz]⟩
  have F_mem : ∀ c ∈ F, c ∈ codiff L := fun c hc a ha => by
    rw [hFdef, FractionalIdeal.mem_dual h1ne] at hc
    obtain ⟨z, hz⟩ := hc a ((FractionalIdeal.mem_one_iff _).mpr
      ⟨⟨a, ha⟩, rfl⟩)
    exact ⟨z, by rw [← Algebra.traceForm_apply, ← hz, eq_intCast]⟩
  have hxD : algebraMap (NumberField.RingOfIntegers L) L x ∈ F⁻¹ := by
    rw [← hD]
    exact FractionalIdeal.mem_coeIdeal_of_mem _
      (hx ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self x))
  refine ⟨algebraMap (NumberField.RingOfIntegers L) L x, fun c hc => ?_, ?_⟩
  · have h := FractionalIdeal.mul_mem_mul hxD (mem_F c hc)
    rw [inv_mul_cancel₀ hF, FractionalIdeal.mem_one_iff] at h
    obtain ⟨b, hb⟩ := h
    rw [← hb]
    exact NumberField.RingOfIntegers.isIntegral_coe b
  · have hcoe := congrArg (fun I : Ideal (NumberField.RingOfIntegers L) =>
      (I : FractionalIdeal (NumberField.RingOfIntegers L)⁰ L)) hx
    simp only [FractionalIdeal.coeIdeal_sup, FractionalIdeal.coeIdeal_mul,
      FractionalIdeal.coeIdeal_span_singleton, hD] at hcoe
    have h1 : (1 : L) ∈ FractionalIdeal.spanSingleton (NumberField.RingOfIntegers L)⁰
        (algebraMap (NumberField.RingOfIntegers L) L (p : NumberField.RingOfIntegers L)) +
        FractionalIdeal.spanSingleton (NumberField.RingOfIntegers L)⁰
          (algebraMap (NumberField.RingOfIntegers L) L x) * F := by
      have h2 := congrArg (F * ·) hcoe
      simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ hF, one_mul] at h2
      rw [mul_comm _ F, h2]
      exact (FractionalIdeal.mem_one_iff _).mpr ⟨1, map_one _⟩
    obtain ⟨u, hu, v, hv, huv⟩ := (FractionalIdeal.mem_add _ _ _).mp h1
    obtain ⟨z, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).mp hu
    obtain ⟨δ, hδ, rfl⟩ := FractionalIdeal.mem_singleton_mul.mp hv
    refine ⟨δ, F_mem δ hδ, algebraMap (NumberField.RingOfIntegers L) L z,
      NumberField.RingOfIntegers.isIntegral_coe z, ?_⟩
    rw [← huv, Algebra.smul_def, map_natCast]
    ring
end CodifferentIdeal

section CodifferentDual
set_option backward.isDefEq.respectTransparency true
set_option backward.defeqAttrib.useBackward false
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
  [NumberField L] (eq : L.fixingSubgroup = principalFrame A d.basis)

attribute [local instance] tangentModule
attribute [local instance] tangentQ

omit [NumberField L] in
/-- **The canonical lattices are `𝒪_L`-stable.** -/
theorem canTower_smul_mem (n : ℕ) {c : L} (hc : c ∈ integralClosure ℤ L)
    {x : Additive (tangent (closedPoint L) (arithObject A d L 0))}
    (hx : x ∈ canTowerLattice A d L eq n) : c • x ∈ canTowerLattice A d L eq n := by
  intro s hs
  change stalkDeriv L _ (tangentLinearMap L (canMap A d L eq n) (c • x)) s ∈ _
  rw [LinearMap.map_smul, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
  exact (integralClosure ℤ L).mul_mem hc (hx s hs)

/-- Elements of `L` are determined by their trace pairings. -/
theorem eq_of_trace_mul {y₁ y₂ : L}
    (h : ∀ c : L, Algebra.trace ℚ L (y₁ * c) = Algebra.trace ℚ L (y₂ * c)) : y₁ = y₂ := by
  rw [← sub_eq_zero]
  refine (traceForm_nondegenerate ℚ L).1 (y₁ - y₂) fun c => ?_
  rw [Algebra.traceForm_apply, sub_mul, map_sub, h, sub_self]

/-- **`τ` is onto.** -/
theorem traceDual_surjective : Function.Surjective (traceDual A d L) := by
  intro f
  let T := (Algebra.traceForm ℚ L).toDual (traceForm_nondegenerate ℚ L)
  let w : Additive (tangent (closedPoint L) (arithObject A d L 0)) → L := fun x =>
    T.symm (f.comp ((LinearMap.toSpanSingleton L _ x).restrictScalars ℚ))
  have hw : ∀ x c, Algebra.trace ℚ L (w x * c) = f (c • x) := fun x c => by
    rw [← Algebra.traceForm_apply]
    exact LinearMap.BilinForm.apply_toDual_symm_apply _ _
  let ω : Module.Dual L (Additive (tangent (closedPoint L) (arithObject A d L 0))) :=
    { toFun := w
      map_add' := fun x y => eq_of_trace_mul L fun c => by
        rw [add_mul, map_add, hw, hw, hw, smul_add, map_add]
      map_smul' := fun a x => eq_of_trace_mul L fun c => by
        rw [hw, smul_smul, RingHom.id_apply, smul_eq_mul, mul_comm a, mul_assoc, hw]
        rw [mul_comm c a] }
  refine ⟨ω, LinearMap.ext fun x => ?_⟩
  rw [traceDual_apply]
  change Algebra.trace ℚ L (w x) = f x
  rw [← mul_one (w x), hw, one_smul]

/-- `𝔇⁻¹`-valued `L`-linear forms on `M`. -/
def dinvDual (M : AddSubgroup (Additive (tangent (closedPoint L) (arithObject A d L 0)))) :
    AddSubgroup (Module.Dual L (Additive (tangent (closedPoint L) (arithObject A d L 0)))) where
  carrier := {ω | ∀ x ∈ M, ω x ∈ codiff L}
  zero_mem' := fun _ _ => (codiff L).zero_mem
  add_mem' := fun hf hg x hx => (codiff L).add_mem (hf x hx) (hg x hx)
  neg_mem' := fun hf x hx => (codiff L).neg_mem (hf x hx)

omit [NumberField L] in
theorem dinvDual_traceDual {M : AddSubgroup (Additive (tangent (closedPoint L) (arithObject A d L 0)))}
    {ω} (hω : ω ∈ dinvDual A d L M) : traceDual A d L ω ∈ zDualLattice M := fun x hx => by
  obtain ⟨z, hz⟩ := hω x hx 1 (one_mem_integralClosure L)
  exact ⟨z, by rw [traceDual_apply, ← hz, mul_one]⟩

omit [NumberField L] in
/-- **For `𝒪_L`-stable `M`, `τ ω ∈ M^∨ ↔ ω ∈ dinvDual M`.** -/
theorem traceDual_mem_dinv {M : AddSubgroup (Additive (tangent (closedPoint L) (arithObject A d L 0)))}
    (hM : ∀ c ∈ integralClosure ℤ L, ∀ x ∈ M, c • x ∈ M) {ω}
    (hω : traceDual A d L ω ∈ zDualLattice M) : ω ∈ dinvDual A d L M := fun x hx a ha => by
  obtain ⟨z, hz⟩ := hω (a • x) (hM a ha x hx)
  refine ⟨z, ?_⟩
  rw [← hz, traceDual_apply, map_smul, smul_eq_mul, mul_comm]

/-- `τ` on the step quotients of `dinvDual`. -/
def traceDinvStep (M N : AddSubgroup (Additive (tangent (closedPoint L) (arithObject A d L 0)))) :
    dinvDual A d L M ⧸ (dinvDual A d L N).addSubgroupOf (dinvDual A d L M) →+
      zDualLattice M ⧸ (zDualLattice N).addSubgroupOf (zDualLattice M) :=
  QuotientAddGroup.map _ _
    (((traceDual A d L).comp (dinvDual A d L M).subtype).codRestrict _
      fun ω => dinvDual_traceDual A d L ω.2)
    (fun _ hω => dinvDual_traceDual A d L (M := N) hω)

theorem traceDinvStep_bijective
    {M N : AddSubgroup (Additive (tangent (closedPoint L) (arithObject A d L 0)))}
    (hM : ∀ c ∈ integralClosure ℤ L, ∀ x ∈ M, c • x ∈ M)
    (hN : ∀ c ∈ integralClosure ℤ L, ∀ x ∈ N, c • x ∈ N) :
    Function.Bijective (traceDinvStep A d L M N) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun z hz => ?_, fun z => ?_⟩
  · induction z using QuotientAddGroup.induction_on with
    | H ω =>
      have h := (QuotientAddGroup.eq_zero_iff _).mp hz
      exact (QuotientAddGroup.eq_zero_iff _).mpr (traceDual_mem_dinv A d L hN h)
  · induction z using QuotientAddGroup.induction_on with
    | H f =>
      obtain ⟨ω, hω⟩ := traceDual_surjective A d L f.1
      have hmem : ω ∈ dinvDual A d L M :=
        traceDual_mem_dinv A d L hM (by rw [hω]; exact f.2)
      exact ⟨QuotientAddGroup.mk ⟨ω, hmem⟩, congrArg QuotientAddGroup.mk (Subtype.ext hω)⟩

/-- Multiplication by `α` from `dinvDual M` to `M^*`. -/
def alphaMul {α : L} (hα : ∀ c ∈ codiff L, α * c ∈ integralClosure ℤ L)
    (M : AddSubgroup (Additive (tangent (closedPoint L) (arithObject A d L 0)))) :
    dinvDual A d L M →+ oDualLattice (K := L) M :=
  ((DistribSMul.toAddMonoidHom _ α).comp (dinvDual A d L M).subtype).codRestrict _
    fun ω x hx => hα _ (ω.2 x hx)

/-- Multiplication by `α` on the step quotients. -/
def alphaStep {α : L} (hα : ∀ c ∈ codiff L, α * c ∈ integralClosure ℤ L)
    (M N : AddSubgroup (Additive (tangent (closedPoint L) (arithObject A d L 0)))) :
    dinvDual A d L M ⧸ (dinvDual A d L N).addSubgroupOf (dinvDual A d L M) →+
      oDualLattice (K := L) M ⧸ (oDualLattice (K := L) N).addSubgroupOf (oDualLattice M) :=
  QuotientAddGroup.map _ _ (alphaMul A d L hα M)
    (fun _ hω x hx => hα _ (hω x hx))

omit [NumberField L] in
/-- **Multiplication by a codifferent multiplier coprime to `p` is a bijection of step quotients.** -/
theorem alphaStep_bijective {α δ b : L} (hα : ∀ c ∈ codiff L, α * c ∈ integralClosure ℤ L)
    (hδ : δ ∈ codiff L) (hb : b ∈ integralClosure ℤ L) (hab : α * δ + p * b = 1)
    {M N : AddSubgroup (Additive (tangent (closedPoint L) (arithObject A d L 0)))}
    (hp : smulSubgroup p N ≤ M) : Function.Bijective (alphaStep A d L hα M N) := by
  have hpx : ∀ x ∈ N, p • x ∈ M := fun x hx => hp ((mem_smulSubgroup p N _).mpr ⟨x, hx, rfl⟩)
  refine ⟨(injective_iff_map_eq_zero _).mpr fun z hz => ?_, fun z => ?_⟩
  · induction z using QuotientAddGroup.induction_on with
    | H ω =>
      have h := (QuotientAddGroup.eq_zero_iff _).mp hz
      refine (QuotientAddGroup.eq_zero_iff _).mpr fun x hx => ?_
      have hαy : α * ω.1 x ∈ integralClosure ℤ L := h x hx
      have hpy : (p : L) * ω.1 x ∈ codiff L := by
        have h2 : ω.1 (p • x) ∈ codiff L := ω.2 (p • x) (hpx x hx)
        rwa [map_nsmul, nsmul_eq_mul] at h2
      have hy : ω.1 x = δ * (α * ω.1 x) + ((p : L) * ω.1 x) * b := by
        linear_combination (-(ω.1 x)) * hab
      change ω.1 x ∈ codiff L
      rw [hy]
      exact (codiff L).add_mem (codiff_mul L hδ hαy) (codiff_mul L hpy hb)
  · induction z using QuotientAddGroup.induction_on with
    | H ω' =>
      have hmem : δ • ω'.1 ∈ dinvDual A d L M := fun x hx => codiff_mul L hδ (ω'.2 x hx)
      refine ⟨QuotientAddGroup.mk ⟨δ • ω'.1, hmem⟩, ?_⟩
      change (QuotientAddGroup.mk (alphaMul A d L hα M ⟨δ • ω'.1, hmem⟩) :
        oDualLattice (K := L) M ⧸ (oDualLattice (K := L) N).addSubgroupOf (oDualLattice M)) = _
      refine QuotientAddGroup.eq.mpr fun x hx => ?_
      change -(α * (δ * ω'.1 x)) + ω'.1 x ∈ integralClosure ℤ L
      have hy : -(α * (δ * ω'.1 x)) + ω'.1 x = b * ω'.1 (p • x) := by
        rw [map_nsmul, nsmul_eq_mul]
        linear_combination (-(ω'.1 x)) * hab
      rw [hy]
      exact (integralClosure ℤ L).mul_mem hb (ω'.2 _ (hpx x hx))

/-- **The step index of the `𝒪_L`-dual canonical cotangent tower:**
`#(L_n^* ⧸ L_{n+1}^*) = p ^ canStepExp n`. -/
theorem canLDual_step_card (n : ℕ) :
    Nat.card (canLDual A d L eq n ⧸ (canLDual A d L eq (n + 1)).addSubgroupOf (canLDual A d L eq n)) =
      p ^ canStepExp A d L eq n := by
  obtain ⟨α, hα, δ, hδ, b, hb, hab⟩ := exists_codiff_coprime L p (Fact.out : p.Prime).ne_zero
  have e₁ := Nat.card_congr (Equiv.ofBijective _
    (alphaStep_bijective A d L hα hδ hb hab (canTower_p A d L eq n)))
  have e₂ := Nat.card_congr (Equiv.ofBijective _
    (traceDinvStep_bijective A d L (fun c hc x hx => canTower_smul_mem A d L eq n hc hx)
      (fun c hc x hx => canTower_smul_mem A d L eq (n + 1) hc hx)))
  rw [← e₁, e₂]
  exact (canCotangent_tower_spec A d L eq n).2.2

end CodifferentDual

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
