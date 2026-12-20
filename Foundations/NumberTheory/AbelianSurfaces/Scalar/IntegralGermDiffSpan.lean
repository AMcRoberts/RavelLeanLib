/- Ravel Project, various models
**Stage C, Link 1: integral germ differentials exhaust `L_n^{germ,*}`.**

Generic (any set `D ⊆ Hom_L(T_0(D_0), L)` of forms):
* `oPredual D = {x | ∀ φ ∈ D, φ x ∈ 𝒪_L}` and `oSpan D = ⟨c • φ | c ∈ 𝒪_L, φ ∈ D⟩`.
* `oSpan_eq_oDualLattice`: if `oPredual D` is a finitely generated full-rank lattice, then
  `oSpan D = oDualLattice (oPredual D)` (trace duality + codifferent).

Instance on the germ tower (`D = ldiff '' intCanGerms n`, `oPredual D = L_n^{germ}`):
* `intGermDiffSpan_eq_intGermLDual`: `𝒪_L`-multiples of differentials of integral canonical germs
  generate `L_n^{germ,*}`.
* `intGermVanIdealO n`, its cotangent `intGermCotO n`, `intGermLcotMapO_surjective`
  (onto `L_n^{germ,*}`) and `intGermStepLMap_surjective` (onto `L_n^{germ,*} ⧸ L_{n+1}^{germ,*}`).
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralCanonicalSpan
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField
open scoped CategoryTheory.MonObj
noncomputable section

section GenericDiffSpan
set_option backward.isDefEq.respectTransparency true
set_option backward.defeqAttrib.useBackward false
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
  [NumberField L] (eq : L.fixingSubgroup = principalFrame A d.basis)

attribute [local instance] tangentModule
attribute [local instance] tangentQ

local notation "TT" => Additive (tangent (closedPoint L) (arithObject A d L 0))

/-- The `𝒪_L`-predual lattice of a set of forms. -/
def oPredual (D : Set (Module.Dual L TT)) : AddSubgroup TT where
  carrier := {x | ∀ φ ∈ D, φ x ∈ integralClosure ℤ L}
  zero_mem' := fun φ _ => by rw [map_zero]; exact (integralClosure ℤ L).zero_mem
  add_mem' := fun hx hy φ hφ => by rw [map_add]; exact (integralClosure ℤ L).add_mem (hx φ hφ) (hy φ hφ)
  neg_mem' := fun hx φ hφ => by rw [map_neg]; exact (integralClosure ℤ L).neg_mem (hx φ hφ)

/-- The `𝒪_L`-span of a set of forms. -/
def oSpan (D : Set (Module.Dual L TT)) : AddSubgroup (Module.Dual L TT) :=
  AddSubgroup.closure {ψ | ∃ c ∈ integralClosure ℤ L, ∃ φ ∈ D, ψ = c • φ}

omit [NumberField L] in
theorem oSpan_smul (D : Set (Module.Dual L TT)) {c : L} (hc : c ∈ integralClosure ℤ L) {φ}
    (hφ : φ ∈ oSpan A d L D) : c • φ ∈ oSpan A d L D := by
  have : oSpan A d L D ≤ (oSpan A d L D).comap (DistribSMul.toAddMonoidHom _ c) := by
    rw [oSpan, AddSubgroup.closure_le]
    rintro _ ⟨c', hc', φ, hφ, rfl⟩
    rw [SetLike.mem_coe, AddSubgroup.mem_comap]
    change c • c' • φ ∈ _
    rw [smul_smul]
    exact AddSubgroup.subset_closure ⟨c * c', (integralClosure ℤ L).mul_mem hc hc', φ, hφ, rfl⟩
  exact this hφ

omit [NumberField L] in
theorem subset_oSpan (D : Set (Module.Dual L TT)) {φ} (hφ : φ ∈ D) : φ ∈ oSpan A d L D := by
  have := AddSubgroup.subset_closure (k := {ψ | ∃ c ∈ integralClosure ℤ L, ∃ φ ∈ D, ψ = c • φ})
    ⟨1, (integralClosure ℤ L).one_mem, φ, hφ, (one_smul _ _).symm⟩
  exact this

omit [NumberField L] in
/-- **The predual of the span is the predual.** -/
theorem mem_oPredual_iff_oSpan (D : Set (Module.Dual L TT)) (x : TT) :
    x ∈ oPredual A d L D ↔ ∀ φ ∈ oSpan A d L D, φ x ∈ integralClosure ℤ L := by
  constructor
  · intro hx φ hφ
    let P : AddSubgroup (Module.Dual L TT) :=
      { carrier := {ψ | ψ x ∈ integralClosure ℤ L}
        zero_mem' := (integralClosure ℤ L).zero_mem
        add_mem' := fun h₁ h₂ => (integralClosure ℤ L).add_mem h₁ h₂
        neg_mem' := fun h => (integralClosure ℤ L).neg_mem h }
    have hle : oSpan A d L D ≤ P := by
      rw [oSpan, AddSubgroup.closure_le]
      rintro _ ⟨c, hc, ψ, hψ, rfl⟩
      change c * ψ x ∈ integralClosure ℤ L
      exact (integralClosure ℤ L).mul_mem hc (hx ψ hψ)
    exact hle hφ
  · intro h φ hφ
    exact h φ (subset_oSpan A d L D hφ)

omit [NumberField L] in
theorem oSpan_le (D : Set (Module.Dual L TT)) : oSpan A d L D ≤ oDualLattice (oPredual A d L D) :=
  fun _ hφ x hx => (mem_oPredual_iff_oSpan A d L D x).mp hx _ hφ

theorem oSpan_traceDual_finite (D : Set (Module.Dual L TT)) [Module.Finite ℤ (oPredual A d L D)]
    (hspan : ∀ v : TT, ∃ m : ℕ, m ≠ 0 ∧ m • v ∈ oPredual A d L D) :
    Module.Finite ℤ ((oSpan A d L D).map (traceDual A d L)) := by
  have hle : (oSpan A d L D).map (traceDual A d L) ≤ zDualLattice (oPredual A d L D) := by
    rintro _ ⟨φ, hφ, rfl⟩
    exact traceDual_mem A d L (oSpan_le A d L D hφ)
  have : Module.Finite ℤ (zDualLattice (oPredual A d L D)) :=
    (zDualLattice_fg_and_span _ hspan).1
  have : IsNoetherian ℤ (zDualLattice (oPredual A d L D)) :=
    isNoetherian_of_isNoetherianRing_of_finite ℤ _
  exact Module.Finite.of_injective (AddSubgroup.inclusion hle).toIntLinearMap
    (AddSubgroup.inclusion_injective hle)

include eq in
/-- **`τ(oSpan D)` has full rank in `Hom_ℚ(T_0(D_0), ℚ)`.** -/
theorem oSpan_traceDual_span (D : Set (Module.Dual L TT)) [Module.Finite ℤ (oPredual A d L D)]
    (hspan : ∀ v : TT, ∃ m : ℕ, m ≠ 0 ∧ m • v ∈ oPredual A d L D) (ψ : Module.Dual ℚ TT) :
    ∃ m : ℕ, m ≠ 0 ∧ m • ψ ∈ (oSpan A d L D).map (traceDual A d L) := by
  have := tangent_finiteQ A d L eq
  set M := (oSpan A d L D).map (traceDual A d L) with hMdef
  let W : Submodule ℚ (Module.Dual ℚ TT) :=
    { carrier := {ψ | ∃ m : ℕ, m ≠ 0 ∧ m • ψ ∈ M}
      add_mem' := by
        rintro a b ⟨m₁, h₁, ha⟩ ⟨m₂, h₂, hb⟩
        refine ⟨m₁ * m₂, mul_ne_zero h₁ h₂, ?_⟩
        have e : (m₁ * m₂) • (a + b) = m₂ • (m₁ • a) + m₁ • (m₂ • b) := by
          rw [smul_add, ← mul_smul, ← mul_smul, mul_comm m₂ m₁]
        rw [e]
        exact M.add_mem (M.nsmul_mem ha m₂) (M.nsmul_mem hb m₁)
      zero_mem' := ⟨1, one_ne_zero, by rw [smul_zero]; exact M.zero_mem⟩
      smul_mem' := by
        rintro q a ⟨m, hm, ha⟩
        refine ⟨q.den * m, mul_ne_zero q.den_nz hm, ?_⟩
        have e : (q.den * m) • (q • a) = q.num • (m • a) := by
          rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ m, ← Int.cast_smul_eq_zsmul ℚ,
            smul_smul, smul_smul]
          congr 1
          push_cast
          linear_combination (m : ℚ) * Rat.den_mul_eq_num q
        rw [e]
        exact M.zsmul_mem ha _ }
  have hW : W = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hfW⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne) inferInstance
    obtain ⟨x, hx⟩ := (Module.evalEquiv ℚ TT).surjective f
    have hfx : ∀ ψ, f ψ = ψ x := fun ψ => by rw [← hx]; rfl
    have hW0 : ∀ ψ ∈ W, ψ x = 0 := fun ψ hψ => by
      rw [← hfx]
      have := Submodule.mem_map_of_mem (f := f) hψ
      rw [hfW] at this
      exact (Submodule.mem_bot ℚ).mp this
    have hx0 : x ≠ 0 := fun h => hf0 (by rw [← hx, h, map_zero])
    have hφx : ∀ φ ∈ oSpan A d L D, φ x = 0 := by
      intro φ hφ
      refine eq_of_trace_mul L fun c => ?_
      obtain ⟨y, hy, hyc⟩ := exists_int_mul_integral L c
      have hmem : traceDual A d L (((y : L) * c) • φ) ∈ W :=
        ⟨1, one_ne_zero, by rw [one_smul]; exact ⟨_, oSpan_smul A d L D hyc hφ, rfl⟩⟩
      have h0 := hW0 _ hmem
      rw [traceDual_apply, LinearMap.smul_apply, smul_eq_mul,
        show (y : L) * c * φ x = (y : ℚ) • (φ x * c) by
          rw [Algebra.smul_def, map_intCast]; ring,
        LinearMap.map_smul, smul_eq_mul] at h0
      rw [zero_mul, map_zero]
      exact (mul_eq_zero.mp h0).resolve_left (Int.cast_ne_zero.mpr hy)
    have hq : ∀ q : ℚ, q • x ∈ oPredual A d L D := fun q =>
      (mem_oPredual_iff_oSpan A d L D _).mpr fun φ hφ => by
        rw [LinearMap.map_smul_of_tower, hφx φ hφ, smul_zero]
        exact (integralClosure ℤ L).zero_mem
    obtain ⟨g0, hg0⟩ : ∃ g0 : Module.Dual ℚ TT, g0 x ≠ 0 := by
      by_contra! h
      exact hx0 ((Module.forall_dual_apply_eq_zero_iff ℚ x).mp h)
    obtain ⟨m, hm, hmg⟩ := (zDualLattice_fg_and_span (oPredual A d L D) hspan).2 g0
    have hne : (m • g0) x ≠ 0 := by
      rw [LinearMap.smul_apply, nsmul_eq_mul]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hm) hg0
    obtain ⟨z, hz⟩ := hmg _ (hq (2 * (m • g0) x)⁻¹)
    rw [LinearMap.map_smul, smul_eq_mul,
      show (2 * (m • g0) x)⁻¹ * (m • g0) x = (2 : ℚ)⁻¹ by field_simp] at hz
    have h2 : (2 * z : ℤ) = 1 := by
      have : (2 : ℚ) * z = 1 := by rw [← hz]; norm_num
      exact_mod_cast this
    omega
  have : ψ ∈ W := hW ▸ Submodule.mem_top
  exact this

include eq in
/-- **Exhaustion:** for a finitely generated full-rank predual, the `𝒪_L`-span of the forms is the
whole `𝒪_L`-dual lattice. -/
theorem oSpan_eq_oDualLattice (D : Set (Module.Dual L TT)) [Module.Finite ℤ (oPredual A d L D)]
    (hspan : ∀ v : TT, ∃ m : ℕ, m ≠ 0 ∧ m • v ∈ oPredual A d L D) :
    oSpan A d L D = oDualLattice (oPredual A d L D) := by
  refine le_antisymm (oSpan_le A d L D) fun ω hω => ?_
  have := tangent_finiteQ A d L eq
  have := oSpan_traceDual_finite A d L D hspan
  have hmem : traceDual A d L ω ∈ (oSpan A d L D).map (traceDual A d L) :=
    mem_of_zDual_mem _ (oSpan_traceDual_span A d L eq D hspan) fun f hf => by
      obtain ⟨x, rfl⟩ := (Module.evalEquiv ℚ TT).surjective f
      have hP : ∀ φ ∈ oSpan A d L D, φ x ∈ codiff L := fun φ hφ a ha => by
        obtain ⟨z, hz⟩ := hf _ ⟨a • φ, oSpan_smul A d L D ha hφ, rfl⟩
        refine ⟨z, ?_⟩
        rw [Module.evalEquiv_apply, Module.Dual.eval_apply, traceDual_apply,
          LinearMap.smul_apply, smul_eq_mul, mul_comm] at hz
        exact hz
      have hωx : ω x ∈ codiff L := by
        have key := codiff_of_mul L
          (ω.toAddMonoidHom.comp (LinearMap.toSpanSingleton L TT x).toAddMonoidHom)
          (fun a b => by
            change ω ((a * b) • x) = a * ω (b • x)
            rw [mul_smul, LinearMap.map_smul, smul_eq_mul])
          (fun e he => by
            change ω (e • x) ∈ integralClosure ℤ L
            refine hω _ ((mem_oPredual_iff_oSpan A d L D _).mpr fun φ hφ => ?_)
            rw [LinearMap.map_smul, smul_eq_mul]
            exact he _ (hP φ hφ))
        change ω ((1 : L) • x) ∈ codiff L at key
        rwa [one_smul] at key
      obtain ⟨z, hz⟩ := hωx 1 (integralClosure ℤ L).one_mem
      exact ⟨z, by rw [Module.evalEquiv_apply, Module.Dual.eval_apply, traceDual_apply, ← hz,
        mul_one]⟩
  obtain ⟨φ, hφ, he⟩ := hmem
  rwa [traceDual_injective A d L he] at hφ

end GenericDiffSpan

section GermDiffSpan
set_option backward.isDefEq.respectTransparency true
set_option backward.defeqAttrib.useBackward false
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
  [NumberField L] (eq : L.fixingSubgroup = principalFrame A d.basis)

attribute [local instance] tangentModule
attribute [local instance] tangentQ

local notation "TT" => Additive (tangent (closedPoint L) (arithObject A d L 0))

omit [NumberField L] in
/-- `L_n^{germ}` is the `𝒪_L`-predual of the integral germ differentials. -/
theorem intGermTower_eq_oPredual (n : ℕ) :
    intGermTowerLattice A d L eq n = oPredual A d L (ldiff A d L eq n '' intCanGerms A d L n) := by
  ext x
  constructor
  · rintro hx _ ⟨s, hs, rfl⟩
    exact hx s hs
  · intro h s hs
    exact h _ ⟨s, hs, rfl⟩

/-- **Link 1 (exhaustion):** `𝒪_L`-multiples of differentials of integral canonical germs generate
`L_n^{germ,*}`. -/
theorem intGermDiffSpan_eq_intGermLDual (n : ℕ) :
    oSpan A d L (ldiff A d L eq n '' intCanGerms A d L n) = intGermLDual A d L eq n := by
  have hfg : Module.Finite ℤ (oPredual A d L (ldiff A d L eq n '' intCanGerms A d L n)) := by
    rw [← intGermTower_eq_oPredual]; exact intGermTower_fg A d L eq n
  have hspan : ∀ v : TT, ∃ m : ℕ, m ≠ 0 ∧
      m • v ∈ oPredual A d L (ldiff A d L eq n '' intCanGerms A d L n) := by
    rw [← intGermTower_eq_oPredual]; exact intGermTower_span A d L eq n
  rw [oSpan_eq_oDualLattice A d L eq _ hspan, ← intGermTower_eq_oPredual]

/-- **`𝒪_L`-multiples of centred integral canonical germs.** -/
def intGermVanishO (n : ℕ) : Set (identityStalk L (arithObject A d L n)) :=
  {z | ∃ c ∈ integralClosure ℤ L, ∃ s ∈ intCanGerms A d L n, z = stalkBaseMap L _ c * cenGerm L s}

def intGermVanishOProd (n : ℕ) : Set (identityStalk L (arithObject A d L n)) :=
  {z | ∃ a ∈ intGermVanishO A d L n, ∃ b ∈ intGermVanishO A d L n, z = a * b}

/-- The `𝒪_L`-closed vanishing ideal of the integral canonical germs (as an additive group). -/
def intGermVanIdealO (n : ℕ) : AddSubgroup (identityStalk L (arithObject A d L n)) :=
  AddSubgroup.closure (intGermVanishO A d L n ∪ intGermVanishOProd A d L n)

def intGermVanSqO (n : ℕ) : AddSubgroup (identityStalk L (arithObject A d L n)) :=
  AddSubgroup.closure (intGermVanishOProd A d L n)

omit [NumberField L] in
theorem intGermVanishO_eval {n : ℕ} {z} (hz : z ∈ intGermVanishO A d L n) :
    stalkEval L _ z = 0 := by
  obtain ⟨c, -, s, -, rfl⟩ := hz
  rw [map_mul, stalkEval_cenGerm, mul_zero]

omit [NumberField L] in
theorem intGermVanSqO_le (n : ℕ) : intGermVanSqO A d L n ≤ intGermVanIdealO A d L n :=
  AddSubgroup.closure_mono Set.subset_union_right

omit [NumberField L] in
/-- **`ldiff` maps the germ vanishing ideal onto the `𝒪_L`-span of germ differentials.** -/
theorem intGermVanIdealO_map_ldiff (n : ℕ) :
    (intGermVanIdealO A d L n).map (ldiff A d L eq n) =
      oSpan A d L (ldiff A d L eq n '' intCanGerms A d L n) := by
  apply le_antisymm
  · rw [AddSubgroup.map_le_iff_le_comap, intGermVanIdealO, AddSubgroup.closure_le]
    rintro z (⟨c, hc, s, hs, rfl⟩ | ⟨a, ha, b, hb, rfl⟩)
    · rw [SetLike.mem_coe, AddSubgroup.mem_comap, ldiff_canVanishO]
      exact AddSubgroup.subset_closure ⟨c, hc, _, ⟨s, hs, rfl⟩, rfl⟩
    · rw [SetLike.mem_coe, AddSubgroup.mem_comap,
        ldiff_mul_vanish A d L eq n (intGermVanishO_eval A d L ha) (intGermVanishO_eval A d L hb)]
      exact zero_mem _
  · rw [oSpan, AddSubgroup.closure_le]
    rintro _ ⟨c, hc, _, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨_, AddSubgroup.subset_closure (Or.inl ⟨c, hc, s, hs, rfl⟩),
      ldiff_canVanishO A d L eq n c s⟩

omit [NumberField L] in
theorem ldiff_intGermVanIdealO (n : ℕ) {z} (hz : z ∈ intGermVanIdealO A d L n) :
    ldiff A d L eq n z ∈ intGermLDual A d L eq n := by
  have h : ldiff A d L eq n z ∈ oSpan A d L (ldiff A d L eq n '' intCanGerms A d L n) :=
    intGermVanIdealO_map_ldiff A d L eq n ▸ ⟨z, hz, rfl⟩
  have := oSpan_le A d L _ h
  rwa [← intGermTower_eq_oPredual] at this

omit [NumberField L] in
theorem ldiff_intGermVanSqO (n : ℕ) {z} (hz : z ∈ intGermVanSqO A d L n) :
    ldiff A d L eq n z = 0 := by
  have : intGermVanSqO A d L n ≤ (ldiff A d L eq n).ker := by
    rw [intGermVanSqO, AddSubgroup.closure_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ldiff_mul_vanish A d L eq n (intGermVanishO_eval A d L ha) (intGermVanishO_eval A d L hb)
  exact this hz

/-- The `𝒪_L`-closed cotangent module of the integral canonical germs. -/
abbrev intGermCotO (n : ℕ) :=
  intGermVanIdealO A d L n ⧸ (intGermVanSqO A d L n).addSubgroupOf (intGermVanIdealO A d L n)

/-- **The differential on the germ cotangent module** into `L_n^{germ,*}`. -/
def intGermLcotMapO (n : ℕ) : intGermCotO A d L n →+ intGermLDual A d L eq n :=
  QuotientAddGroup.lift _
    (((ldiff A d L eq n).comp (intGermVanIdealO A d L n).subtype).codRestrict _
      fun z => ldiff_intGermVanIdealO A d L eq n z.2)
    (fun _ hz => Subtype.ext (ldiff_intGermVanSqO A d L eq n hz))

omit [NumberField L] in
theorem intGermLcotMapO_mk (n : ℕ) (z : intGermVanIdealO A d L n) :
    (intGermLcotMapO A d L eq n (QuotientAddGroup.mk z)).1 = ldiff A d L eq n z := rfl

/-- **`intGermLcotMapO n` is onto `L_n^{germ,*}`.** -/
theorem intGermLcotMapO_surjective (n : ℕ) : Function.Surjective (intGermLcotMapO A d L eq n) := by
  intro ω
  have h : ω.1 ∈ (intGermVanIdealO A d L n).map (ldiff A d L eq n) := by
    rw [intGermVanIdealO_map_ldiff, intGermDiffSpan_eq_intGermLDual]
    exact ω.2
  obtain ⟨z, hz, he⟩ := h
  exact ⟨QuotientAddGroup.mk ⟨z, hz⟩, Subtype.ext he⟩

/-- The germ cotangent onto the step quotient `L_n^{germ,*} ⧸ L_{n+1}^{germ,*}`. -/
def intGermStepLMap (n : ℕ) :
    intGermCotO A d L n →+ intGermLDual A d L eq n ⧸
      (intGermLDual A d L eq (n + 1)).addSubgroupOf (intGermLDual A d L eq n) :=
  (QuotientAddGroup.mk' _).comp (intGermLcotMapO A d L eq n)

/-- **Link 1 (step surjectivity):** the germ cotangent maps onto
`L_n^{germ,*} ⧸ L_{n+1}^{germ,*}`, a group of order `p ^ intGermStepExp n`. -/
theorem intGermStepLMap_surjective (n : ℕ) : Function.Surjective (intGermStepLMap A d L eq n) :=
  (QuotientAddGroup.mk'_surjective _).comp (intGermLcotMapO_surjective A d L eq n)

theorem intGermStepLMap_range_card (n : ℕ) :
    Nat.card (intGermStepLMap A d L eq n).range = p ^ intGermStepExp A d L eq n := by
  rw [AddMonoidHom.range_eq_top.mpr (intGermStepLMap_surjective A d L eq n), AddSubgroup.card_top,
    intGermLDual_step_card]

end GermDiffSpan

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
