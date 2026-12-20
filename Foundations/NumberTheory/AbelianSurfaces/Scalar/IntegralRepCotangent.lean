/- Ravel Project, various models
**The `𝒪_L`-dual cotangent tower and integral representatives.**

1. `oDualLattice M = {ω : V →ₗ[K] K | ω(M) ⊆ 𝒪_K}`; `canLDual n = L_n^*` for the canonical
   lattice tower `L_n ⊆ T_0(D_0)`. `L_{n+1}^* ≤ L_n^*` and `p • L_n^* ≤ L_{n+1}^*`.
2. `ldiff n : 𝒪_{D_n,0} →+ Hom_L(T_0(D_0), L)`, `s ↦ ∂_{d(canMap n)(·)} s` (no trace factor).
   Canonical germs land in `L_n^*` (`ldiff_mem`, directly from the definition of `L_n`), and
   `traceDiff = τ ∘ ldiff` with `τ ω = Tr_{L/ℚ} ∘ ω`; `τ(L_n^*) ⊆ Ω_n` (`traceDual_mem`).
3. `lcotMap : I_n/I_n^{(2)} →+ L_n^*`, `stepLCotMap : stepCot n →+ L_n^* ⧸ L_{n+1}^*`, and
   `stepCotMap = traceStep ∘ stepLCotMap` (`stepCotMap_factor`); same for `repCotToLDual`.
4. `intRep M k`: canonical representatives at `0 ∈ D_{M+k+1}` whose chart function is
   `HG`-invariant and whose kernel values along `G_{M+k}` are `𝒪_{F_M}`-integral; their
   cotangent `intRepCot M k` maps to `intKerCot M k` (`intRepCotToInt`), hence to the step-kernel
   cotangent `I_k/I_k²` (`intRepCotToKernel`), and to `L_{M+k+1}^* ⧸ L_{M+k+2}^*`
   (`intRepCotToLDual`). The square with `repCotToKer` commutes (`intRepCot_square`). The kernel of
   `intRepCotToInt` is exactly the classes whose kernel evaluation lies in the square of the
   augmentation ideal (`intRepCotToInt_mk_eq_zero_iff`); sections vanishing identically on
   `G_{M+k}` lie in it (`intRepCotToInt_vanish`).
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.KernelCotangentIso
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField
open scoped BigOperators CategoryTheory.MonObj
noncomputable section

section ODual
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The `𝒪_K`-dual lattice `M^* = {ω : V →ₗ[K] K | ∀ x ∈ M, ω x ∈ 𝒪_K}`. -/
def oDualLattice (M : AddSubgroup V) : AddSubgroup (Module.Dual K V) where
  carrier := {ω | ∀ x ∈ M, ω x ∈ integralClosure ℤ K}
  zero_mem' := fun _ _ => (integralClosure ℤ K).zero_mem
  add_mem' := fun hf hg x hx => (integralClosure ℤ K).add_mem (hf x hx) (hg x hx)
  neg_mem' := fun hf x hx => (integralClosure ℤ K).neg_mem (hf x hx)

theorem mem_oDualLattice (M : AddSubgroup V) (ω : Module.Dual K V) :
    ω ∈ oDualLattice M ↔ ∀ x ∈ M, ω x ∈ integralClosure ℤ K := Iff.rfl

theorem oDualLattice_anti {M N : AddSubgroup V} (h : M ≤ N) :
    oDualLattice (K := K) N ≤ oDualLattice M :=
  fun _ hf x hx => hf x (h hx)

theorem oDualLattice_smul (p : ℕ) {M N : AddSubgroup V} (hp : smulSubgroup p N ≤ M) :
    smulSubgroup p (oDualLattice (K := K) M) ≤ oDualLattice N := by
  rintro _ ⟨f, hf, rfl⟩ x hx
  have hpx : p • x ∈ M := hp ((mem_smulSubgroup p N _).mpr ⟨x, hx, rfl⟩)
  change (p • f) x ∈ integralClosure ℤ K
  rw [LinearMap.smul_apply, ← map_nsmul]
  exact hf _ hpx

/-- If `p • N ≤ M` then `M^* ⧸ N^*` is killed by `p`. -/
theorem oDual_quot_ptorsion (p : ℕ) {M N : AddSubgroup V} (hp : smulSubgroup p N ≤ M)
    (z : oDualLattice (K := K) M ⧸ (oDualLattice N).addSubgroupOf (oDualLattice M)) : p • z = 0 := by
  induction z using QuotientAddGroup.induction_on with
  | H ω =>
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact oDualLattice_smul p hp ⟨ω.1, ω.2, rfl⟩
end ODual

section LDualTower
set_option backward.isDefEq.respectTransparency true
set_option backward.defeqAttrib.useBackward false
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
  [NumberField L] (eq : L.fixingSubgroup = principalFrame A d.basis)

attribute [local instance] tangentModule
attribute [local instance] tangentQ

/-- **The `𝒪_L`-dual canonical cotangent lattice** `L_n^*`. -/
abbrev canLDual (n : ℕ) :
    AddSubgroup (Module.Dual L (Additive (tangent (closedPoint L) (arithObject A d L 0)))) :=
  oDualLattice (canTowerLattice A d L eq n)

omit [NumberField L] in
theorem canLDual_anti (n : ℕ) : canLDual A d L eq (n + 1) ≤ canLDual A d L eq n :=
  oDualLattice_anti (canTower_mono A d L eq n)

omit [NumberField L] in
theorem canLDual_p (n : ℕ) :
    smulSubgroup p (canLDual A d L eq n) ≤ canLDual A d L eq (n + 1) :=
  oDualLattice_smul p (canTower_p A d L eq n)

omit [NumberField L] in
theorem canLDual_quot_ptorsion (n : ℕ)
    (z : canLDual A d L eq n ⧸ (canLDual A d L eq (n + 1)).addSubgroupOf (canLDual A d L eq n)) :
    p • z = 0 :=
  oDual_quot_ptorsion p (canTower_p A d L eq n) z

/-- `τ ω = Tr_{L/ℚ} ∘ ω`. -/
def traceDual :
    Module.Dual L (Additive (tangent (closedPoint L) (arithObject A d L 0))) →+
      Module.Dual ℚ (Additive (tangent (closedPoint L) (arithObject A d L 0))) where
  toFun ω := (Algebra.trace ℚ L).comp (ω.restrictScalars ℚ)
  map_zero' := by
    ext x
    change Algebra.trace ℚ L 0 = 0
    exact map_zero _
  map_add' a b := by
    ext x
    change Algebra.trace ℚ L (a x + b x) = Algebra.trace ℚ L (a x) + Algebra.trace ℚ L (b x)
    exact map_add _ _ _

omit [NumberField L] in
theorem traceDual_apply (ω : Module.Dual L (Additive (tangent (closedPoint L) (arithObject A d L 0))))
    (x : Additive (tangent (closedPoint L) (arithObject A d L 0))) :
    traceDual A d L ω x = Algebra.trace ℚ L (ω x) := rfl

/-- **`τ(M^*) ⊆ M^∨`**: an `𝒪_L`-valued form has `ℤ`-valued trace. -/
theorem traceDual_mem {M : AddSubgroup (Additive (tangent (closedPoint L) (arithObject A d L 0)))}
    {ω} (hω : ω ∈ oDualLattice (K := L) M) : traceDual A d L ω ∈ zDualLattice M := by
  intro x hx
  have hint : _root_.IsIntegral ℤ (Algebra.trace ℚ L (ω x)) := Algebra.isIntegral_trace (hω x hx)
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact ⟨z, hz.symm⟩

/-- The `L`-linear differential of a germ at `0 ∈ D_n`: `x ↦ ∂_{d(canMap n) x} s`. -/
def ldiffFun (n : ℕ) (s : identityStalk L (arithObject A d L n)) :
    Module.Dual L (Additive (tangent (closedPoint L) (arithObject A d L 0))) :=
  (LinearMap.proj s).comp ((stalkDeriv L (arithObject A d L n)).comp
    (tangentLinearMap L (canMap A d L eq n)))

omit [NumberField L] in
theorem ldiffFun_apply (n : ℕ) (s : identityStalk L (arithObject A d L n))
    (x : Additive (tangent (closedPoint L) (arithObject A d L 0))) :
    ldiffFun A d L eq n s x =
      stalkDeriv L (arithObject A d L n) (tangentLinearMap L (canMap A d L eq n) x) s := rfl

/-- **The `L`-linear differential map** `𝒪_{D_n,0} →+ Hom_L(T_0(D_0), L)`. -/
def ldiff (n : ℕ) :
    identityStalk L (arithObject A d L n) →+
      Module.Dual L (Additive (tangent (closedPoint L) (arithObject A d L 0))) where
  toFun := ldiffFun A d L eq n
  map_zero' := by
    ext x; rw [ldiffFun_apply, stalkDeriv_zero_right]; rfl
  map_add' a b := by
    ext x
    rw [LinearMap.add_apply, ldiffFun_apply, ldiffFun_apply, ldiffFun_apply, stalkDeriv_add_right]

omit [NumberField L] in
/-- **`traceDiff = τ ∘ ldiff`.** -/
theorem traceDual_ldiff (n : ℕ) (s : identityStalk L (arithObject A d L n)) :
    traceDual A d L (ldiff A d L eq n s) = traceDiff A d L eq n s :=
  LinearMap.ext fun _ => rfl

omit [NumberField L] in
/-- **Canonical germs have differential in `L_n^*`** (this is the definition of `L_n`). -/
theorem ldiff_mem (n : ℕ) {s : identityStalk L (arithObject A d L n)}
    (hs : s ∈ canSet A d L eq n) : ldiff A d L eq n s ∈ canLDual A d L eq n :=
  fun _ hx => hx s hs

omit [NumberField L] in
theorem ldiff_mul_vanish (n : ℕ) {a b : identityStalk L (arithObject A d L n)}
    (ha : stalkEval L _ a = 0) (hb : stalkEval L _ b = 0) : ldiff A d L eq n (a * b) = 0 := by
  refine LinearMap.ext fun x => ?_
  change ldiffFun A d L eq n (a * b) x = 0
  rw [ldiffFun_apply, stalkDeriv_mul_vanishing L _ a b ha hb]

omit [NumberField L] in
theorem ldiff_step (n : ℕ) (s : identityStalk L (arithObject A d L (n + 1))) :
    ldiff A d L eq n ((identityStalkMap L (stepIsogeny A d L n)).hom s) =
      ldiff A d L eq (n + 1) s := by
  refine LinearMap.ext fun x => ?_
  change ldiffFun A d L eq n _ x = ldiffFun A d L eq (n + 1) s x
  rw [ldiffFun_apply, ldiffFun_apply, stalkDeriv_map, tangent_canMap_step]

omit [NumberField L] in
theorem ldiff_vanSq (n : ℕ) {s : identityStalk L (arithObject A d L n)}
    (hs : s ∈ vanSq A d L eq n) : ldiff A d L eq n s = 0 := by
  have : vanSq A d L eq n ≤ (ldiff A d L eq n).ker := by
    rw [vanSq, AddSubgroup.closure_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ldiff_mul_vanish A d L eq n ha.2 hb.2
  exact this hs

omit [NumberField L] in
theorem ldiff_vanIdeal (n : ℕ) {s : identityStalk L (arithObject A d L n)}
    (hs : s ∈ vanIdeal A d L eq n) : ldiff A d L eq n s ∈ canLDual A d L eq n := by
  have : vanIdeal A d L eq n ≤ (canLDual A d L eq n).comap (ldiff A d L eq n) := by
    rw [vanIdeal, AddSubgroup.closure_le]
    rintro s (hs | ⟨a, ha, b, hb, rfl⟩)
    · exact ldiff_mem A d L eq n hs.1
    · rw [SetLike.mem_coe, AddSubgroup.mem_comap, ldiff_mul_vanish A d L eq n ha.2 hb.2]
      exact zero_mem _
  exact this hs

/-- **The `L`-linear differential on the cotangent module**, `I_n/I_n^{(2)} →+ L_n^*`. -/
def lcotMap (n : ℕ) : canCot A d L eq n →+ canLDual A d L eq n :=
  QuotientAddGroup.lift _
    (((ldiff A d L eq n).comp (vanIdeal A d L eq n).subtype).codRestrict _
      fun s => ldiff_vanIdeal A d L eq n s.2)
    (fun _ hs => Subtype.ext (ldiff_vanSq A d L eq n hs))

omit [NumberField L] in
theorem lcotMap_mk (n : ℕ) (s : vanIdeal A d L eq n) :
    (lcotMap A d L eq n (QuotientAddGroup.mk s)).1 = ldiff A d L eq n s := rfl

omit [NumberField L] in
theorem lcotMap_cotStep_mem (n : ℕ) (z : canCot A d L eq (n + 1)) :
    (lcotMap A d L eq n (cotStep A d L eq n z)).1 ∈ canLDual A d L eq (n + 1) := by
  induction z using QuotientAddGroup.induction_on with
  | H s =>
    change ldiff A d L eq n ((identityStalkMap L (stepIsogeny A d L n)).hom s.1) ∈ _
    rw [ldiff_step]
    exact ldiff_vanIdeal A d L eq (n + 1) s.2

/-- **The step-cotangent module maps to `L_n^* ⧸ L_{n+1}^*`.** -/
def stepLCotMap (n : ℕ) :
    stepCot A d L eq n →+ canLDual A d L eq n ⧸
      (canLDual A d L eq (n + 1)).addSubgroupOf (canLDual A d L eq n) :=
  QuotientAddGroup.lift _ ((QuotientAddGroup.mk' _).comp (lcotMap A d L eq n)) (by
    rintro _ ⟨z, rfl⟩
    exact (QuotientAddGroup.eq_zero_iff _).mpr (lcotMap_cotStep_mem A d L eq n z))

/-- `τ` on the step quotients, `L_n^* ⧸ L_{n+1}^* →+ Ω_n ⧸ Ω_{n+1}`. -/
def traceStep (n : ℕ) :
    canLDual A d L eq n ⧸ (canLDual A d L eq (n + 1)).addSubgroupOf (canLDual A d L eq n) →+
      canOmega A d L eq n ⧸ (canOmega A d L eq (n + 1)).addSubgroupOf (canOmega A d L eq n) :=
  QuotientAddGroup.map _ _
    (((traceDual A d L).comp (canLDual A d L eq n).subtype).codRestrict _
      fun ω => traceDual_mem A d L ω.2)
    (fun _ hω => traceDual_mem A d L (M := canTowerLattice A d L eq (n + 1)) hω)

/-- **The trace-differential step map factors through the `𝒪_L`-dual step quotient:**
`stepCotMap n = traceStep n ∘ stepLCotMap n`. -/
theorem stepCotMap_factor (n : ℕ) :
    stepCotMap A d L eq n = (traceStep A d L eq n).comp (stepLCotMap A d L eq n) := by
  refine AddMonoidHom.ext fun z => ?_
  induction z using QuotientAddGroup.induction_on with
  | H z =>
    induction z using QuotientAddGroup.induction_on with
    | H s =>
      change (QuotientAddGroup.mk (cotMap A d L eq n (QuotientAddGroup.mk s)) :
        canOmega A d L eq n ⧸ (canOmega A d L eq (n + 1)).addSubgroupOf (canOmega A d L eq n)) = _
      exact congrArg QuotientAddGroup.mk (Subtype.ext (traceDual_ldiff A d L eq n s.1).symm)

/-- **The representative cotangent maps to `L_{n+1}^* ⧸ L_{n+2}^*`.** -/
def repCotToLDual (n : ℕ) : repCot A d L eq n →+ canLDual A d L eq (n + 1) ⧸
    (canLDual A d L eq (n + 1 + 1)).addSubgroupOf (canLDual A d L eq (n + 1)) :=
  ((stepLCotMap A d L eq (n + 1)).comp (stepCotMk A d L eq (n + 1))).comp (repCotToCanCot A d L eq n)

theorem repCotToOmega_factor (n : ℕ) :
    repCotToOmega A d L eq n = (traceStep A d L eq (n + 1)).comp (repCotToLDual A d L eq n) := by
  rw [repCotToOmega, repCotToLDual, stepCotMap_factor]
  rfl

end LDualTower

section IntegralRep
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
  (eq : L.fixingSubgroup = principalFrame A d.basis)
attribute [local instance] levelAction

local notation "HG" => L.fixingSubgroup

/-- **Integral canonical representatives** at `0 ∈ D_{M+k+1}`: canonical representatives whose
chart function is `HG`-invariant and whose kernel values along `G_{M+k}` lie in `𝒪_{F_M}`. -/
def intRep (M k : ℕ) :
    Set (identityStalk L (arithObject A d L (M + k + 1)) ×
      levelRing A (originBox A) (p := p) (M + k + 2)) :=
  {z | ∃ hz : z ∈ canRep A d L eq (M + k),
    (∀ g : HG, (fieldChart A (originBox A) (p ^ (M + k + 2)) g.val).appTop.hom z.2 = z.2) ∧
    ∀ q, kerEval A d L (M + k) (canRing A d L (M + k + 2)) ⟨z.2, (canRep_snd A d L eq hz).1⟩ q ∈
      (intEmbed A d L M).range}

def intRepProd (M k : ℕ) :
    Set (identityStalk L (arithObject A d L (M + k + 1)) ×
      levelRing A (originBox A) (p := p) (M + k + 2)) :=
  {z | ∃ a ∈ intRep A d L eq M k, ∃ b ∈ intRep A d L eq M k, z = a * b}

def intRepIdeal (M k : ℕ) := AddSubgroup.closure (intRep A d L eq M k ∪ intRepProd A d L eq M k)
def intRepSq (M k : ℕ) := AddSubgroup.closure (intRepProd A d L eq M k)

theorem intRepSq_le (M k : ℕ) : intRepSq A d L eq M k ≤ intRepIdeal A d L eq M k :=
  AddSubgroup.closure_mono Set.subset_union_right

/-- The integral representative cotangent module. -/
abbrev intRepCot (M k : ℕ) :=
  intRepIdeal A d L eq M k ⧸ (intRepSq A d L eq M k).addSubgroupOf (intRepIdeal A d L eq M k)

theorem intRep_sub (M k : ℕ) : intRep A d L eq M k ⊆ canRep A d L eq (M + k) :=
  fun _ ⟨hz, _⟩ => hz

theorem intRepIdeal_le (M k : ℕ) : intRepIdeal A d L eq M k ≤ repIdeal A d L eq (M + k) := by
  rw [intRepIdeal, AddSubgroup.closure_le]
  rintro z (hz | ⟨a, ha, b, hb, rfl⟩)
  · exact AddSubgroup.subset_closure (Or.inl (intRep_sub A d L eq M k hz))
  · exact AddSubgroup.subset_closure (Or.inr ⟨a, intRep_sub A d L eq M k ha, b,
      intRep_sub A d L eq M k hb, rfl⟩)

theorem intRepSq_le_repSq (M k : ℕ) : intRepSq A d L eq M k ≤ repSq A d L eq (M + k) := by
  rw [intRepSq, AddSubgroup.closure_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact AddSubgroup.subset_closure ⟨a, intRep_sub A d L eq M k ha, b,
    intRep_sub A d L eq M k hb, rfl⟩

/-- `intRepCot M k →+ repCot (M+k)`. -/
def intRepCotToRepCot (M k : ℕ) : intRepCot A d L eq M k →+ repCot A d L eq (M + k) :=
  QuotientAddGroup.map _ _ (AddSubgroup.inclusion (intRepIdeal_le A d L eq M k))
    (fun _ hz => intRepSq_le_repSq A d L eq M k hz)

/-- Pairs whose chart coordinate is an `HG`-invariant canonical chart function vanishing at `0`
with `𝒪_{F_M}`-integral kernel values. -/
def intChartVan (M k : ℕ) :
    AddSubgroup (identityStalk L (arithObject A d L (M + k + 1)) ×
      levelRing A (originBox A) (p := p) (M + k + 2)) where
  carrier := {z | ∃ x : canFixed A d L (M + k + 2) (M + k + 1), x.1 = z.2 ∧
    (∀ g : HG, (fieldChart A (originBox A) (p ^ (M + k + 2)) g.val).appTop.hom x.1 = x.1) ∧
    (∀ q, kerEval A d L (M + k) (canRing A d L (M + k + 2)) x q ∈ (intEmbed A d L M).range) ∧
    evalZero A (p := p) (M + k + 2) x.1 = 0}
  zero_mem' := ⟨0, rfl, fun _ => map_zero _, fun q => by
    rw [map_zero]; exact Subring.zero_mem _, map_zero _⟩
  add_mem' := by
    rintro z₁ z₂ ⟨x₁, e₁, hH₁, hv₁, h₁⟩ ⟨x₂, e₂, hH₂, hv₂, h₂⟩
    refine ⟨x₁ + x₂, ?_, fun g => ?_, fun q => ?_, ?_⟩
    · change x₁.1 + x₂.1 = z₁.2 + z₂.2
      rw [e₁, e₂]
    · change (fieldChart A (originBox A) (p ^ (M + k + 2)) g.val).appTop.hom (x₁.1 + x₂.1) =
        x₁.1 + x₂.1
      rw [map_add, hH₁ g, hH₂ g]
    · rw [map_add]; exact Subring.add_mem _ (hv₁ q) (hv₂ q)
    · change evalZero A (p := p) (M + k + 2) (x₁.1 + x₂.1) = 0
      rw [map_add, h₁, h₂, add_zero]
  neg_mem' := by
    rintro z ⟨x, e, hH, hv, h⟩
    refine ⟨-x, ?_, fun g => ?_, fun q => ?_, ?_⟩
    · change -x.1 = -z.2
      rw [e]
    · change (fieldChart A (originBox A) (p ^ (M + k + 2)) g.val).appTop.hom (-x.1) = -x.1
      rw [map_neg, hH g]
    · rw [map_neg]; exact Subring.neg_mem _ (hv q)
    · change evalZero A (p := p) (M + k + 2) (-x.1) = 0
      rw [map_neg, h, neg_zero]

theorem intRep_mem_intChartVan (M k : ℕ) {z} (hz : z ∈ intRep A d L eq M k) :
    z ∈ intChartVan A d L M k := by
  obtain ⟨hc, hH, hv⟩ := hz
  exact ⟨⟨z.2, (canRep_snd A d L eq hc).1⟩, rfl, hH, hv, (canRep_snd A d L eq hc).2⟩

theorem intRepIdeal_le_intChartVan (M k : ℕ) :
    intRepIdeal A d L eq M k ≤ intChartVan A d L M k := by
  rw [intRepIdeal, AddSubgroup.closure_le]
  rintro z (hz | ⟨a, ha, b, hb, rfl⟩)
  · exact intRep_mem_intChartVan A d L eq M k hz
  · obtain ⟨xa, ea, hHa, hva, ha0⟩ := intRep_mem_intChartVan A d L eq M k ha
    obtain ⟨xb, eb, hHb, hvb, hb0⟩ := intRep_mem_intChartVan A d L eq M k hb
    refine ⟨xa * xb, ?_, fun g => ?_, fun q => ?_, ?_⟩
    · change xa.1 * xb.1 = a.2 * b.2
      rw [ea, eb]
    · change (fieldChart A (originBox A) (p ^ (M + k + 2)) g.val).appTop.hom (xa.1 * xb.1) =
        xa.1 * xb.1
      rw [map_mul, hHa g, hHb g]
    · rw [map_mul]; exact Subring.mul_mem _ (hva q) (hvb q)
    · change evalZero A (p := p) (M + k + 2) (xa.1 * xb.1) = 0
      rw [map_mul, ha0, zero_mul]

theorem intChartVan_canFixed (M k : ℕ) (z : intChartVan A d L M k) :
    z.1.2 ∈ canFixed A d L (M + k + 2) (M + k + 1) := by
  obtain ⟨x, e, -⟩ := z.2
  exact e ▸ x.2

/-- The chart coordinate of an element of `intChartVan`. -/
def intChartSnd (M k : ℕ) : intChartVan A d L M k →+ canFixed A d L (M + k + 2) (M + k + 1) :=
  ((AddMonoidHom.snd _ _).comp (intChartVan A d L M k).subtype).codRestrict
    (canFixed A d L (M + k + 2) (M + k + 1)).toAddSubgroup (intChartVan_canFixed A d L M k)

theorem intChartSnd_eq (M k : ℕ) (z : intChartVan A d L M k) :
    ∃ x : canFixed A d L (M + k + 2) (M + k + 1), x = intChartSnd A d L M k z ∧
      (∀ g : HG, (fieldChart A (originBox A) (p ^ (M + k + 2)) g.val).appTop.hom x.1 = x.1) ∧
      (∀ q, kerEval A d L (M + k) (canRing A d L (M + k + 2)) x q ∈ (intEmbed A d L M).range) ∧
      evalZero A (p := p) (M + k + 2) x.1 = 0 := by
  obtain ⟨x, e, hH, hv, h0⟩ := z.2
  exact ⟨x, Subtype.ext e, hH, hv, h0⟩

theorem intChart_mem_intKerImage (M k : ℕ) (z : intChartVan A d L M k) :
    kerEval A d L (M + k) (canRing A d L (M + k + 2)) (intChartSnd A d L M k z) ∈
      intKerImage A d L M k := by
  obtain ⟨x, e, hH, hv, -⟩ := intChartSnd_eq A d L M k z
  exact ⟨x, hH, fun q => e ▸ hv q, by rw [e]⟩

/-- Kernel evaluation of integral pairs, landing in `intKerImage M k`. -/
def intChartEval (M k : ℕ) : intChartVan A d L M k →+ intKerImage A d L M k :=
  ((kerEval A d L (M + k) (canRing A d L (M + k + 2))).toAddMonoidHom.comp
    (intChartSnd A d L M k)).codRestrict (intKerImage A d L M k).toAddSubgroup
    (intChart_mem_intKerImage A d L M k)

theorem intChartEval_aug (M k : ℕ) (z : intChartVan A d L M k) :
    intChartEval A d L M k z ∈ subringAugIdeal (kerEvalOne A d L (M + k)) (intKerImage A d L M k) := by
  obtain ⟨x, e, -, -, h0⟩ := intChartSnd_eq A d L M k z
  change kerEval A d L (M + k) (canRing A d L (M + k + 2)) (intChartSnd A d L M k z) 1 = 0
  rw [← e, kerEval_one]
  exact h0

/-- **Integral representatives to the augmentation ideal of `intKerImage M k`.** -/
def intRepToKer (M k : ℕ) :
    intRepIdeal A d L eq M k →+ subringAugIdeal (kerEvalOne A d L (M + k)) (intKerImage A d L M k) :=
  ((intChartEval A d L M k).codRestrict
      (subringAugIdeal (kerEvalOne A d L (M + k)) (intKerImage A d L M k)).toAddSubgroup
      (intChartEval_aug A d L M k)).comp
    (AddSubgroup.inclusion (intRepIdeal_le_intChartVan A d L eq M k))

theorem intRepToKer_val (M k : ℕ) (z : intRepIdeal A d L eq M k) (hz : z.1.2 ∈ canFixed A d L (M + k + 2) (M + k + 1)) :
    ((intRepToKer A d L eq M k z : intKerImage A d L M k) : stepDeckGroup A d L (M + k) → Closure) =
      kerEval A d L (M + k) (canRing A d L (M + k + 2)) ⟨z.1.2, hz⟩ := rfl

theorem intRepToKer_mul (M k : ℕ) {a b} (ha : a ∈ intRep A d L eq M k)
    (hb : b ∈ intRep A d L eq M k) :
    ((intRepToKer A d L eq M k
        ⟨a * b, AddSubgroup.subset_closure (Or.inr ⟨a, ha, b, hb, rfl⟩)⟩ : intKerImage A d L M k)) =
      (intRepToKer A d L eq M k ⟨a, AddSubgroup.subset_closure (Or.inl ha)⟩ : intKerImage A d L M k) *
        (intRepToKer A d L eq M k ⟨b, AddSubgroup.subset_closure (Or.inl hb)⟩ :
          intKerImage A d L M k) := by
  obtain ⟨hca, -, -⟩ := ha
  obtain ⟨hcb, -, -⟩ := hb
  apply Subtype.ext
  rw [intRepToKer_val _ _ _ _ _ _ _ ((canFixed A d L (M + k + 2) (M + k + 1)).mul_mem
      (canRep_snd A d L eq hca).1 (canRep_snd A d L eq hcb).1),
    Subring.coe_mul, intRepToKer_val _ _ _ _ _ _ _ (canRep_snd A d L eq hca).1,
    intRepToKer_val _ _ _ _ _ _ _ (canRep_snd A d L eq hcb).1]
  exact map_mul (kerEval A d L (M + k) (canRing A d L (M + k + 2)))
    ⟨a.2, (canRep_snd A d L eq hca).1⟩ ⟨b.2, (canRep_snd A d L eq hcb).1⟩

/-- **The integral representative cotangent maps to `intKerCot M k`.** -/
def intRepCotToInt (M k : ℕ) : intRepCot A d L eq M k →+ intKerCot A d L M k :=
  QuotientAddGroup.lift _ ((QuotientAddGroup.mk' _).comp (intRepToKer A d L eq M k)) (by
    have hle : intRepSq A d L eq M k ≤ (((Submodule.comap (subringAugIdeal (kerEvalOne A d L (M + k))
        (intKerImage A d L M k)).subtype
          (subringAugIdeal (kerEvalOne A d L (M + k)) (intKerImage A d L M k) ^ 2)).toAddSubgroup.comap
          (intRepToKer A d L eq M k)).map (intRepIdeal A d L eq M k).subtype) := by
      rw [intRepSq, AddSubgroup.closure_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      refine ⟨⟨a * b, AddSubgroup.subset_closure (Or.inr ⟨a, ha, b, hb, rfl⟩)⟩, ?_, rfl⟩
      change ((intRepToKer A d L eq M k
        ⟨a * b, AddSubgroup.subset_closure (Or.inr ⟨a, ha, b, hb, rfl⟩)⟩ : intKerImage A d L M k)) ∈
          subringAugIdeal (kerEvalOne A d L (M + k)) (intKerImage A d L M k) ^ 2
      rw [intRepToKer_mul A d L eq M k ha hb, pow_two]
      exact Ideal.mul_mem_mul (intRepToKer A d L eq M k _).2 (intRepToKer A d L eq M k _).2
    intro z hz
    obtain ⟨w, hw, hwz⟩ := hle hz
    have : w = z := Subtype.ext hwz
    subst this
    rw [AddMonoidHom.mem_ker]
    exact (QuotientAddGroup.eq_zero_iff (intRepToKer A d L eq M k w)).mpr hw)

theorem intRepCotToInt_mk (M k : ℕ) (z : intRepIdeal A d L eq M k) :
    intRepCotToInt A d L eq M k (QuotientAddGroup.mk z) =
      Submodule.Quotient.mk (intRepToKer A d L eq M k z) := rfl

/-- **Kernel of `intRepCotToInt`**: a class vanishes iff its kernel evaluation lies in the square
of the augmentation ideal of `intKerImage M k`. -/
theorem intRepCotToInt_mk_eq_zero_iff (M k : ℕ) (z : intRepIdeal A d L eq M k) :
    intRepCotToInt A d L eq M k (QuotientAddGroup.mk z) = 0 ↔
      ((intRepToKer A d L eq M k z : intKerImage A d L M k)) ∈
        subringAugIdeal (kerEvalOne A d L (M + k)) (intKerImage A d L M k) ^ 2 := by
  rw [intRepCotToInt_mk, Submodule.Quotient.mk_eq_zero]
  rfl

/-- **Sections vanishing identically on `G_{M+k}` lie in the kernel.** -/
theorem intRepCotToInt_vanish (M k : ℕ) (z : intRepIdeal A d L eq M k)
    (hz : ((intRepToKer A d L eq M k z : intKerImage A d L M k) :
      stepDeckGroup A d L (M + k) → Closure) = 0) :
    intRepCotToInt A d L eq M k (QuotientAddGroup.mk z) = 0 := by
  rw [intRepCotToInt_mk_eq_zero_iff]
  have h0 : (intRepToKer A d L eq M k z : intKerImage A d L M k) = 0 := Subtype.ext hz
  rw [h0]
  exact zero_mem _

/-- **The integral representative cotangent maps to the step-kernel cotangent `I_k/I_k²`.** -/
def intRepCotToKernel (M k : ℕ) (hb : Function.Bijective (iterDeckHom A d L M k)) :
    intRepCot A d L eq M k →+ kernelCotangent A d L M k :=
  (kernelCotIntEquiv A d L M k hb).symm.toAddMonoidHom.comp (intRepCotToInt A d L eq M k)

/-- **Commuting square**: `repCotToKer ∘ intRepCotToRepCot = intToKerCot ∘ intRepCotToInt`. -/
theorem intRepCot_square (M k : ℕ) (z : intRepCot A d L eq M k) :
    repCotToKer A d L eq (M + k) (intRepCotToRepCot A d L eq M k z) =
      intToKerCot A d L M k (intRepCotToInt A d L eq M k z) := by
  induction z using QuotientAddGroup.induction_on with
  | H z =>
    change repCotToKer A d L eq (M + k) (QuotientAddGroup.mk
        (AddSubgroup.inclusion (intRepIdeal_le A d L eq M k) z)) =
      intToKerCot A d L M k (Submodule.Quotient.mk (intRepToKer A d L eq M k z))
    rw [repCotToKer_mk, intToKerCot, subringCotMap_mk]
    exact congrArg (Submodule.Quotient.mk
      (M := subringAugIdeal (kerEvalOne A d L (M + k)) (kerImage A d L (M + k))))
      (Subtype.ext (Subtype.ext rfl))

end IntegralRep

section IntegralRepLDual
set_option backward.isDefEq.respectTransparency true
set_option backward.defeqAttrib.useBackward false
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
  [NumberField L] (eq : L.fixingSubgroup = principalFrame A d.basis)
attribute [local instance] tangentModule
attribute [local instance] tangentQ

/-- **The integral representative cotangent maps to `L_{M+k+1}^* ⧸ L_{M+k+2}^*`.** -/
def intRepCotToLDual (M k : ℕ) : intRepCot A d L eq M k →+ canLDual A d L eq (M + k + 1) ⧸
    (canLDual A d L eq (M + k + 1 + 1)).addSubgroupOf (canLDual A d L eq (M + k + 1)) :=
  (repCotToLDual A d L eq (M + k)).comp (intRepCotToRepCot A d L eq M k)

omit [NumberField L] in
/-- On a representative, `intRepCotToLDual` is the class of the `L`-linear differential of the
germ coordinate. -/
theorem intRepCotToLDual_mk (M k : ℕ) (z : intRepIdeal A d L eq M k) :
    intRepCotToLDual A d L eq M k (QuotientAddGroup.mk z) =
      QuotientAddGroup.mk ⟨ldiff A d L eq (M + k + 1) z.1.1,
        ldiff_vanIdeal A d L eq (M + k + 1)
          (repIdeal_fst A d L eq (M + k) (intRepIdeal_le A d L eq M k z.2))⟩ := rfl

end IntegralRepLDual

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
