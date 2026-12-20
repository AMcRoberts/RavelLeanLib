/- Ravel Project, various models
The `𝒪_L`-dual integral canonical tower `L_n^{int,*}`: the codifferent step index
`#(L_n^{int,*} ⧸ L_{n+1}^{int,*}) = p ^ intCanStepExp n` and the exhaustion
`intDiffSpan n = L_n^{int,*}` by `𝒪_L`-multiples of differentials of integral canonical germs.
The proofs are those of `CodifferentDualIndex` / `DiffSpanDescent` / `StepOriginSections`,
run on `intCanTowerLattice` (built from `intCanSet = intCanGerms ∩ canFilter`). -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralCanonicalSeparation
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField
open scoped CategoryTheory.MonObj
noncomputable section

section IntCanDual
set_option backward.isDefEq.respectTransparency true
set_option backward.defeqAttrib.useBackward false
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
  [NumberField L] (eq : L.fixingSubgroup = principalFrame A d.basis)

attribute [local instance] tangentModule
attribute [local instance] tangentQ

local notation "TT" => Additive (tangent (closedPoint L) (arithObject A d L 0))

/-- **The `𝒪_L`-dual integral canonical lattice** `L_n^{int,*}`. -/
abbrev intCanLDual (n : ℕ) : AddSubgroup (Module.Dual L TT) :=
  oDualLattice (intCanTowerLattice A d L eq n)

omit [NumberField L] in
theorem intCanLDual_anti (n : ℕ) : intCanLDual A d L eq (n + 1) ≤ intCanLDual A d L eq n :=
  oDualLattice_anti (intCanTower_mono A d L eq n)

omit [NumberField L] in
/-- **The integral canonical lattices are `𝒪_L`-stable.** -/
theorem intCanTower_smul_mem (n : ℕ) {c : L} (hc : c ∈ integralClosure ℤ L) {x : TT}
    (hx : x ∈ intCanTowerLattice A d L eq n) : c • x ∈ intCanTowerLattice A d L eq n := by
  intro s hs
  change stalkDeriv L _ (tangentLinearMap L (canMap A d L eq n) (c • x)) s ∈ _
  rw [LinearMap.map_smul, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
  exact (integralClosure ℤ L).mul_mem hc (hx s hs)

omit [NumberField L] in
theorem intCanTower_p_bound (n : ℕ) (x : TT) (hx : x ∈ intCanTowerLattice A d L eq (n + 1)) :
    p • x ∈ intCanTowerLattice A d L eq n :=
  intCanTower_p A d L eq n ((mem_smulSubgroup p _ _).mpr ⟨x, hx, rfl⟩)

/-- Every `intCanTowerLattice n` is finitely generated over `ℤ`. -/
theorem intCanTower_fg_all (n : ℕ) : Module.Finite ℤ (intCanTowerLattice A d L eq n) := by
  induction n with
  | zero => exact intCanTower_fg A d L eq
  | succ n ih =>
    have : Module.Finite ℤ (intCanTowerLattice A d L eq n) := ih
    let φ : intCanTowerLattice A d L eq (n + 1) →ₗ[ℤ] intCanTowerLattice A d L eq n :=
      { toFun := fun x => ⟨p • x.1, intCanTower_p_bound A d L eq n x.1 x.2⟩
        map_add' := fun x y => Subtype.ext (smul_add p x.1 y.1)
        map_smul' := fun c x => Subtype.ext (smul_comm p c x.1) }
    have hφ_inj : Function.Injective φ := fun x y h => by
      apply Subtype.ext
      have h1 : p • (x.1 - y.1) = 0 := by
        rw [smul_sub, sub_eq_zero]; exact congrArg Subtype.val h
      have h0 : (p : L) • (x.1 - y.1) = 0 := by rwa [Nat.cast_smul_eq_nsmul]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left
        (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
    have : IsNoetherian ℤ (intCanTowerLattice A d L eq n) :=
      isNoetherian_of_isNoetherianRing_of_finite ℤ _
    exact Module.Finite.of_injective φ hφ_inj

omit [NumberField L] in
theorem intLdiff_mem (n : ℕ) {s : identityStalk L (arithObject A d L n)}
    (hs : s ∈ intCanSet A d L eq n) : ldiff A d L eq n s ∈ intCanLDual A d L eq n :=
  fun _ hx => hx s hs


/-- **`𝒪_L`-multiples of centred canonical germs.** -/
def intCanVanishO (n : ℕ) : Set (identityStalk L (arithObject A d L n)) :=
  {z | ∃ c ∈ integralClosure ℤ L, ∃ s ∈ intCanSet A d L eq n,
    z = stalkBaseMap L _ c * cenGerm L s}

def intCanVanishOProd (n : ℕ) : Set (identityStalk L (arithObject A d L n)) :=
  {z | ∃ a ∈ intCanVanishO A d L eq n, ∃ b ∈ intCanVanishO A d L eq n, z = a * b}

def intVanIdealO (n : ℕ) : AddSubgroup (identityStalk L (arithObject A d L n)) :=
  AddSubgroup.closure (intCanVanishO A d L eq n ∪ intCanVanishOProd A d L eq n)

def intVanSqO (n : ℕ) : AddSubgroup (identityStalk L (arithObject A d L n)) :=
  AddSubgroup.closure (intCanVanishOProd A d L eq n)

omit [NumberField L] in
theorem intCanVanishO_eval {n : ℕ} {z} (hz : z ∈ intCanVanishO A d L eq n) :
    stalkEval L _ z = 0 := by
  obtain ⟨c, -, s, -, rfl⟩ := hz
  rw [map_mul, stalkEval_cenGerm, mul_zero]

omit [NumberField L] in
theorem intVanSqO_le (n : ℕ) : intVanSqO A d L eq n ≤ intVanIdealO A d L eq n :=
  AddSubgroup.closure_mono Set.subset_union_right

/-- **The `𝒪_L`-closed differential span** `⟨c • ldiff s | c ∈ 𝒪_L, s ∈ intCanSet n⟩`. -/
def intDiffSpan (n : ℕ) :
    AddSubgroup (Module.Dual L (Additive (tangent (closedPoint L) (arithObject A d L 0)))) :=
  AddSubgroup.closure {φ | ∃ c ∈ integralClosure ℤ L, ∃ s ∈ intCanSet A d L eq n,
    φ = c • ldiff A d L eq n s}

omit [NumberField L] in
/-- **The differential span is an `𝒪_L`-submodule.** -/
theorem intDiffSpan_smul (n : ℕ) {c : L} (hc : c ∈ integralClosure ℤ L) {φ}
    (hφ : φ ∈ intDiffSpan A d L eq n) : c • φ ∈ intDiffSpan A d L eq n := by
  have : intDiffSpan A d L eq n ≤ (intDiffSpan A d L eq n).comap
      (DistribSMul.toAddMonoidHom _ c) := by
    rw [intDiffSpan, AddSubgroup.closure_le]
    rintro _ ⟨c', hc', s, hs, rfl⟩
    rw [SetLike.mem_coe, AddSubgroup.mem_comap]
    change c • c' • ldiff A d L eq n s ∈ _
    rw [smul_smul]
    exact AddSubgroup.subset_closure ⟨c * c', (integralClosure ℤ L).mul_mem hc hc', s, hs, rfl⟩
  exact this hφ

omit [NumberField L] in
/-- **`L_n` is the `𝒪_L`-predual of the differential span.** -/
theorem mem_intCanTower_iff_diffSpan (n : ℕ)
    (x : Additive (tangent (closedPoint L) (arithObject A d L 0))) :
    x ∈ intCanTowerLattice A d L eq n ↔ ∀ φ ∈ intDiffSpan A d L eq n, φ x ∈ integralClosure ℤ L := by
  constructor
  · intro hx φ hφ
    let P : AddSubgroup (Module.Dual L (Additive (tangent (closedPoint L) (arithObject A d L 0)))) :=
      { carrier := {ψ | ψ x ∈ integralClosure ℤ L}
        zero_mem' := (integralClosure ℤ L).zero_mem
        add_mem' := fun h₁ h₂ => (integralClosure ℤ L).add_mem h₁ h₂
        neg_mem' := fun h => (integralClosure ℤ L).neg_mem h }
    have hle : intDiffSpan A d L eq n ≤ P := by
      rw [intDiffSpan, AddSubgroup.closure_le]
      rintro _ ⟨c, hc, s, hs, rfl⟩
      change c * ldiff A d L eq n s x ∈ integralClosure ℤ L
      exact (integralClosure ℤ L).mul_mem hc (intLdiff_mem A d L eq n hs x hx)
    exact hle hφ
  · intro h s hs
    have h1 := h _ (AddSubgroup.subset_closure ⟨1, (integralClosure ℤ L).one_mem, s, hs, rfl⟩)
    rw [one_smul] at h1
    exact h1

omit [NumberField L] in
/-- **`ldiff` maps the `𝒪_L`-closed vanishing ideal onto the differential span.** -/
theorem intVanIdealO_map_ldiff (n : ℕ) :
    (intVanIdealO A d L eq n).map (ldiff A d L eq n) = intDiffSpan A d L eq n := by
  apply le_antisymm
  · rw [AddSubgroup.map_le_iff_le_comap, intVanIdealO, AddSubgroup.closure_le]
    rintro z (⟨c, hc, s, hs, rfl⟩ | ⟨a, ha, b, hb, rfl⟩)
    · rw [SetLike.mem_coe, AddSubgroup.mem_comap, ldiff_canVanishO]
      exact AddSubgroup.subset_closure ⟨c, hc, s, hs, rfl⟩
    · rw [SetLike.mem_coe, AddSubgroup.mem_comap,
        ldiff_mul_vanish A d L eq n (intCanVanishO_eval A d L eq ha) (intCanVanishO_eval A d L eq hb)]
      exact zero_mem _
  · rw [intDiffSpan, AddSubgroup.closure_le]
    rintro _ ⟨c, hc, s, hs, rfl⟩
    exact ⟨_, AddSubgroup.subset_closure (Or.inl ⟨c, hc, s, hs, rfl⟩),
      ldiff_canVanishO A d L eq n c s⟩

omit [NumberField L] in
theorem intDiffSpan_le (n : ℕ) : intDiffSpan A d L eq n ≤ intCanLDual A d L eq n := by
  rw [intDiffSpan, AddSubgroup.closure_le]
  rintro _ ⟨c, hc, s, hs, rfl⟩ x hx
  change c * ldiff A d L eq n s x ∈ integralClosure ℤ L
  exact (integralClosure ℤ L).mul_mem hc (intLdiff_mem A d L eq n hs x hx)

omit [NumberField L] in
theorem ldiff_intVanIdealO (n : ℕ) {z} (hz : z ∈ intVanIdealO A d L eq n) :
    ldiff A d L eq n z ∈ intCanLDual A d L eq n :=
  intDiffSpan_le A d L eq n (intVanIdealO_map_ldiff A d L eq n ▸ ⟨z, hz, rfl⟩)

omit [NumberField L] in
theorem ldiff_intVanSqO (n : ℕ) {z} (hz : z ∈ intVanSqO A d L eq n) : ldiff A d L eq n z = 0 := by
  have : intVanSqO A d L eq n ≤ (ldiff A d L eq n).ker := by
    rw [intVanSqO, AddSubgroup.closure_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ldiff_mul_vanish A d L eq n (intCanVanishO_eval A d L eq ha) (intCanVanishO_eval A d L eq hb)
  exact this hz

/-- The `𝒪_L`-closed cotangent module. -/
abbrev intCanCotO (n : ℕ) :=
  intVanIdealO A d L eq n ⧸ (intVanSqO A d L eq n).addSubgroupOf (intVanIdealO A d L eq n)

/-- **The `𝒪_L`-closed differential on the cotangent module**, onto `intDiffSpan n ⊆ L_n^*`. -/
def intLcotMapO (n : ℕ) : intCanCotO A d L eq n →+ intCanLDual A d L eq n :=
  QuotientAddGroup.lift _
    (((ldiff A d L eq n).comp (intVanIdealO A d L eq n).subtype).codRestrict _
      fun z => ldiff_intVanIdealO A d L eq n z.2)
    (fun _ hz => Subtype.ext (ldiff_intVanSqO A d L eq n hz))

omit [NumberField L] in
theorem intLcotMapO_mk (n : ℕ) (z : intVanIdealO A d L eq n) :
    (intLcotMapO A d L eq n (QuotientAddGroup.mk z)).1 = ldiff A d L eq n z := rfl

omit [NumberField L] in
/-- **The image of `intLcotMapO` is the `𝒪_L`-closed differential span.** -/
theorem intLcotMapO_range (n : ℕ) :
    (intLcotMapO A d L eq n).range.map (intCanLDual A d L eq n).subtype = intDiffSpan A d L eq n := by
  rw [← intVanIdealO_map_ldiff]
  ext φ
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    induction z using QuotientAddGroup.induction_on with
    | H z => exact ⟨z.1, z.2, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, ⟨QuotientAddGroup.mk ⟨z, hz⟩, rfl⟩, rfl⟩

omit [NumberField L] in
theorem step_intCanVanishO (n : ℕ) {z : identityStalk L (arithObject A d L (n + 1))}
    (hz : z ∈ intCanVanishO A d L eq (n + 1)) :
    (identityStalkMap L (stepIsogeny A d L n)).hom z ∈ intCanVanishO A d L eq n := by
  obtain ⟨c, hc, s, hs, rfl⟩ := hz
  refine ⟨c, hc, _, ⟨intCanGerms_step A d L n hs.1, canFilter_step A d L eq n hs.2⟩, ?_⟩
  rw [map_mul, identityStalkMap_baseScalar, cenGerm, cenGerm, map_sub, identityStalkMap_baseScalar,
    stalkEval_map]

omit [NumberField L] in
theorem step_intVanIdealO (n : ℕ) :
    intVanIdealO A d L eq (n + 1) ≤
      (intVanIdealO A d L eq n).comap (identityStalkMap L (stepIsogeny A d L n)).hom.toAddMonoidHom := by
  rw [intVanIdealO, AddSubgroup.closure_le]
  rintro z (hz | ⟨a, ha, b, hb, rfl⟩)
  · exact AddSubgroup.subset_closure (Or.inl (step_intCanVanishO A d L eq n hz))
  · rw [SetLike.mem_coe, AddSubgroup.mem_comap]
    change (identityStalkMap L (stepIsogeny A d L n)).hom (a * b) ∈ intVanIdealO A d L eq n
    rw [map_mul]
    exact AddSubgroup.subset_closure (Or.inr ⟨_, step_intCanVanishO A d L eq n ha, _,
      step_intCanVanishO A d L eq n hb, rfl⟩)

omit [NumberField L] in
theorem step_intVanSqO (n : ℕ) :
    intVanSqO A d L eq (n + 1) ≤
      (intVanSqO A d L eq n).comap (identityStalkMap L (stepIsogeny A d L n)).hom.toAddMonoidHom := by
  rw [intVanSqO, AddSubgroup.closure_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  rw [SetLike.mem_coe, AddSubgroup.mem_comap]
  change (identityStalkMap L (stepIsogeny A d L n)).hom (a * b) ∈ intVanSqO A d L eq n
  rw [map_mul]
  exact AddSubgroup.subset_closure ⟨_, step_intCanVanishO A d L eq n ha, _,
    step_intCanVanishO A d L eq n hb, rfl⟩

/-- `stepIsogeny^*` on the `𝒪_L`-closed cotangent modules. -/
def intCotStepO (n : ℕ) : intCanCotO A d L eq (n + 1) →+ intCanCotO A d L eq n :=
  QuotientAddGroup.map _ _
    (((identityStalkMap L (stepIsogeny A d L n)).hom.toAddMonoidHom.comp
      (intVanIdealO A d L eq (n + 1)).subtype).codRestrict _ fun z => step_intVanIdealO A d L eq n z.2)
    (fun _ hz => step_intVanSqO A d L eq n hz)

omit [NumberField L] in
theorem intLcotMapO_cotStepO_mem (n : ℕ) (z : intCanCotO A d L eq (n + 1)) :
    (intLcotMapO A d L eq n (intCotStepO A d L eq n z)).1 ∈ intCanLDual A d L eq (n + 1) := by
  induction z using QuotientAddGroup.induction_on with
  | H z =>
    change ldiff A d L eq n ((identityStalkMap L (stepIsogeny A d L n)).hom z.1) ∈ _
    rw [ldiff_step]
    exact ldiff_intVanIdealO A d L eq (n + 1) z.2

/-- The `𝒪_L`-closed step-cotangent module. -/
abbrev intStepCotO (n : ℕ) := intCanCotO A d L eq n ⧸ (intCotStepO A d L eq n).range

/-- **The `𝒪_L`-closed step-cotangent module maps to `L_n^* ⧸ L_{n+1}^*`**, a group of order
`p ^ intCanStepExp n` (`intCanLDual_step_card`). -/
def intStepLCotMapO (n : ℕ) :
    intStepCotO A d L eq n →+ intCanLDual A d L eq n ⧸
      (intCanLDual A d L eq (n + 1)).addSubgroupOf (intCanLDual A d L eq n) :=
  QuotientAddGroup.lift _ ((QuotientAddGroup.mk' _).comp (intLcotMapO A d L eq n)) (by
    rintro _ ⟨z, rfl⟩
    exact (QuotientAddGroup.eq_zero_iff _).mpr (intLcotMapO_cotStepO_mem A d L eq n z))


/-- **The `ℤ`-dual step index on the integral canonical tower:**
`#(L_n^{int,∨} ⧸ L_{n+1}^{int,∨}) = p ^ intCanStepExp n`. -/
theorem intCanZDual_step_card (n : ℕ) :
    Nat.card (zDualLattice (intCanTowerLattice A d L eq n) ⧸
      (zDualLattice (intCanTowerLattice A d L eq (n + 1))).addSubgroupOf
        (zDualLattice (intCanTowerLattice A d L eq n))) = p ^ intCanStepExp A d L eq n := by
  have : Module.Finite ℚ TT := tangent_finiteQ A d L eq
  have : Module.Finite ℤ (intCanTowerLattice A d L eq n) := intCanTower_fg_all A d L eq n
  have : Module.Finite ℤ (intCanTowerLattice A d L eq (n + 1)) :=
    intCanTower_fg_all A d L eq (n + 1)
  rw [zDual_quotient_card (intCanTowerLattice A d L eq n) (intCanTowerLattice A d L eq (n + 1))
    (intCanTower_span A d L eq n) (intCanTower_mono A d L eq n) (intCanTower_p A d L eq n)]
  exact (intCanTower_exponent_spec A d L eq n).1

/-- **The step index of the `𝒪_L`-dual integral canonical tower:**
`#(L_n^{int,*} ⧸ L_{n+1}^{int,*}) = p ^ intCanStepExp n`. -/
theorem intCanLDual_step_card (n : ℕ) :
    Nat.card (intCanLDual A d L eq n ⧸
      (intCanLDual A d L eq (n + 1)).addSubgroupOf (intCanLDual A d L eq n)) =
      p ^ intCanStepExp A d L eq n := by
  obtain ⟨α, hα, δ, hδ, b, hb, hab⟩ := exists_codiff_coprime L p (Fact.out : p.Prime).ne_zero
  have e₁ := Nat.card_congr (Equiv.ofBijective _
    (alphaStep_bijective A d L hα hδ hb hab (intCanTower_p A d L eq n)))
  have e₂ := Nat.card_congr (Equiv.ofBijective _
    (traceDinvStep_bijective A d L (fun c hc x hx => intCanTower_smul_mem A d L eq n hc hx)
      (fun c hc x hx => intCanTower_smul_mem A d L eq (n + 1) hc hx)))
  rw [← e₁, e₂]
  exact intCanZDual_step_card A d L eq n

/-- `τ(intDiffSpan n)` is finitely generated: it lies in the `ℤ`-dual lattice `L_n^∨`. -/
theorem intDiffSpan_traceDual_finite (n : ℕ) :
    Module.Finite ℤ ((intDiffSpan A d L eq n).map (traceDual A d L)) := by
  have := intCanTower_fg_all A d L eq n
  have hle : (intDiffSpan A d L eq n).map (traceDual A d L) ≤
      zDualLattice (intCanTowerLattice A d L eq n) := by
    rintro _ ⟨φ, hφ, rfl⟩
    exact traceDual_mem A d L (intDiffSpan_le A d L eq n hφ)
  have : Module.Finite ℤ (zDualLattice (intCanTowerLattice A d L eq n)) :=
    (zDualLattice_fg_and_span _ (intCanTower_span A d L eq n)).1
  have : IsNoetherian ℤ (zDualLattice (intCanTowerLattice A d L eq n)) :=
    isNoetherian_of_isNoetherianRing_of_finite ℤ _
  exact Module.Finite.of_injective (AddSubgroup.inclusion hle).toIntLinearMap
    (AddSubgroup.inclusion_injective hle)

/-- **`τ(intDiffSpan n)` has full rank in `Hom_ℚ(T_0(D_0), ℚ)`.** -/
theorem intDiffSpan_traceDual_span (n : ℕ) (ψ : Module.Dual ℚ TT) :
    ∃ m : ℕ, m ≠ 0 ∧ m • ψ ∈ (intDiffSpan A d L eq n).map (traceDual A d L) := by
  have := tangent_finiteQ A d L eq
  have := intCanTower_fg_all A d L eq n
  set M := (intDiffSpan A d L eq n).map (traceDual A d L) with hMdef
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
    have hφx : ∀ φ ∈ intDiffSpan A d L eq n, φ x = 0 := by
      intro φ hφ
      refine eq_of_trace_mul L fun c => ?_
      obtain ⟨y, hy, hyc⟩ := exists_int_mul_integral L c
      have hmem : traceDual A d L (((y : L) * c) • φ) ∈ W :=
        ⟨1, one_ne_zero, by rw [one_smul]; exact ⟨_, intDiffSpan_smul A d L eq n hyc hφ, rfl⟩⟩
      have h0 := hW0 _ hmem
      rw [traceDual_apply, LinearMap.smul_apply, smul_eq_mul,
        show (y : L) * c * φ x = (y : ℚ) • (φ x * c) by
          rw [Algebra.smul_def, map_intCast]; ring,
        LinearMap.map_smul, smul_eq_mul] at h0
      rw [zero_mul, map_zero]
      exact (mul_eq_zero.mp h0).resolve_left (Int.cast_ne_zero.mpr hy)
    have hq : ∀ q : ℚ, q • x ∈ intCanTowerLattice A d L eq n := fun q =>
      (mem_intCanTower_iff_diffSpan A d L eq n _).mpr fun φ hφ => by
        rw [LinearMap.map_smul_of_tower, hφx φ hφ, smul_zero]
        exact (integralClosure ℤ L).zero_mem
    obtain ⟨g0, hg0⟩ : ∃ g0 : Module.Dual ℚ TT, g0 x ≠ 0 := by
      by_contra! h
      exact hx0 ((Module.forall_dual_apply_eq_zero_iff ℚ x).mp h)
    obtain ⟨m, hm, hmg⟩ :=
      (zDualLattice_fg_and_span (intCanTowerLattice A d L eq n) (intCanTower_span A d L eq n)).2 g0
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

/-- **The `𝒪_L`-closed differentials exhaust `L_n^*`.** -/
theorem intDiffSpan_eq_intCanLDual (n : ℕ) : intDiffSpan A d L eq n = intCanLDual A d L eq n := by
  refine le_antisymm (intDiffSpan_le A d L eq n) fun ω hω => ?_
  have := tangent_finiteQ A d L eq
  have := intDiffSpan_traceDual_finite A d L eq n
  have hmem : traceDual A d L ω ∈ (intDiffSpan A d L eq n).map (traceDual A d L) :=
    mem_of_zDual_mem _ (intDiffSpan_traceDual_span A d L eq n) fun f hf => by
      obtain ⟨x, rfl⟩ := (Module.evalEquiv ℚ TT).surjective f
      have hP : ∀ φ ∈ intDiffSpan A d L eq n, φ x ∈ codiff L := fun φ hφ a ha => by
        obtain ⟨z, hz⟩ := hf _ ⟨a • φ, intDiffSpan_smul A d L eq n ha hφ, rfl⟩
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
            refine hω _ ((mem_intCanTower_iff_diffSpan A d L eq n _).mpr fun φ hφ => ?_)
            rw [LinearMap.map_smul, smul_eq_mul]
            exact he _ (hP φ hφ))
        change ω ((1 : L) • x) ∈ codiff L at key
        rwa [one_smul] at key
      obtain ⟨z, hz⟩ := hωx 1 (integralClosure ℤ L).one_mem
      exact ⟨z, by rw [Module.evalEquiv_apply, Module.Dual.eval_apply, traceDual_apply, ← hz,
        mul_one]⟩
  obtain ⟨φ, hφ, he⟩ := hmem
  rwa [traceDual_injective A d L he] at hφ

/-- **`intLcotMapO n` is onto `L_n^*`.** -/
theorem intLcotMapO_surjective (n : ℕ) : Function.Surjective (intLcotMapO A d L eq n) := by
  intro ω
  have h : ω.1 ∈ (intLcotMapO A d L eq n).range.map (intCanLDual A d L eq n).subtype := by
    rw [intLcotMapO_range, intDiffSpan_eq_intCanLDual]
    exact ω.2
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := h
  exact ⟨z, Subtype.ext hz⟩

/-- **`intStepLCotMapO n` is onto `L_n^* ⧸ L_{n+1}^*`.** -/
theorem intStepLCotMapO_surjective (n : ℕ) : Function.Surjective (intStepLCotMapO A d L eq n) := by
  intro w
  induction w using QuotientAddGroup.induction_on with
  | H ω =>
    obtain ⟨z, rfl⟩ := intLcotMapO_surjective A d L eq n ω
    exact ⟨QuotientAddGroup.mk z, rfl⟩

/-- **The image of the `𝒪_L`-closed step cotangent has order `p ^ intCanStepExp n`.** -/
theorem intStepLCotMapO_range_card (n : ℕ) :
    Nat.card (intStepLCotMapO A d L eq n).range = p ^ intCanStepExp A d L eq n := by
  rw [AddMonoidHom.range_eq_top.mpr (intStepLCotMapO_surjective A d L eq n), AddSubgroup.card_top,
    intCanLDual_step_card]


end IntCanDual

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
