/- Ravel Project, various models
**The `𝒪_L`-closed differentials exhaust `L_n^*`.**

Part 1 (`diffSpan_eq_canLDual`). `diffSpan n ⊆ L_n^*` is all of `L_n^*`:
* `T_0(D_0)` is finite-dimensional over `ℚ` (`tangent_finiteQ`), and `τ = Tr ∘ -` is injective;
* `τ(diffSpan n)` is a finitely generated (`diffSpan_traceDual_finite`, inside `L_n^∨`) full-rank
  (`diffSpan_traceDual_span`) lattice: otherwise some `x ≠ 0` is killed by `diffSpan n`, so
  `ℚ · x ⊆ L_n` by `mem_canTower_iff_diffSpan`, impossible in a finitely generated lattice;
* the codifferent is invertible (`codiff_partition`: `1 = Σ cᵢ dᵢ`, `cᵢ ∈ 𝔇⁻¹`, `dᵢ 𝔇⁻¹ ⊆ 𝒪_L`), so
  if `φ x ∈ 𝔇⁻¹` for all `φ ∈ diffSpan n` then `ω x ∈ 𝔇⁻¹` for all `ω ∈ L_n^*` (`codiff_of_mul`);
* `ℤ`-double duality (`mem_of_zDual_mem`) then gives `τ ω ∈ τ(diffSpan n)`.
Hence `lcotMapO n` is onto `L_n^*` and `stepLCotMapO n` is onto `L_n^* ⧸ L_{n+1}^*`, of order
`p ^ canStepExp n`.

The descended-representative cotangent lives in `IntegralCanonicalRing` (`intDescRep`), over the
integral canonical ring: over `canRing` itself the kernel-evaluation cotangents are trivial
(`intKerCot_subsingleton`).
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.StepOriginSections
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField
open scoped BigOperators CategoryTheory.MonObj nonZeroDivisors
open MonoidalCategory CartesianMonoidalCategory
noncomputable section

section CodifferentInverse
variable (L : IntermediateField ℚ Closure) [NumberField L]

/-- Every element of `L` has a nonzero integer multiple in `𝒪_L`. -/
theorem exists_int_mul_integral (c : L) :
    ∃ y : ℤ, y ≠ 0 ∧ (y : L) * c ∈ integralClosure ℤ L := by
  obtain ⟨y, hy, hi⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ L).mpr
    (IsAlgebraic.of_finite ℚ c)).exists_integral_multiple
  refine ⟨y, hy, ?_⟩
  rw [Algebra.smul_def, eq_intCast] at hi
  exact hi

/-- **The codifferent is invertible:** `1 = Σ cᵢ dᵢ` with `cᵢ ∈ 𝔇⁻¹` and `dᵢ 𝔇⁻¹ ⊆ 𝒪_L`. -/
theorem codiff_partition :
    ∃ l : List (L × L), (∀ q ∈ l, q.1 ∈ codiff L ∧
      ∀ c ∈ codiff L, q.2 * c ∈ integralClosure ℤ L) ∧ (l.map fun q => q.1 * q.2).sum = 1 := by
  classical
  set F : FractionalIdeal (NumberField.RingOfIntegers L)⁰ L :=
    FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (NumberField.RingOfIntegers L)⁰ L) with hFdef
  have h1ne : (1 : FractionalIdeal (NumberField.RingOfIntegers L)⁰ L) ≠ 0 := one_ne_zero
  have hF : F ≠ 0 := FractionalIdeal.dual_ne_zero ℤ ℚ h1ne
  have mem_F : ∀ c ∈ codiff L, c ∈ F := fun c hc => by
    rw [hFdef, FractionalIdeal.mem_dual h1ne]
    intro a ha
    obtain ⟨a', rfl⟩ := (FractionalIdeal.mem_one_iff _).mp ha
    obtain ⟨z, hz⟩ := hc _ (NumberField.RingOfIntegers.isIntegral_coe a')
    exact ⟨z, by rw [Algebra.traceForm_apply, eq_intCast, ← hz]⟩
  have F_mem : ∀ c ∈ F, c ∈ codiff L := fun c hc a ha => by
    rw [hFdef, FractionalIdeal.mem_dual h1ne] at hc
    obtain ⟨z, hz⟩ := hc a ((FractionalIdeal.mem_one_iff _).mpr ⟨⟨a, ha⟩, rfl⟩)
    exact ⟨z, by rw [← Algebra.traceForm_apply, ← hz, eq_intCast]⟩
  have h1 : (1 : L) ∈ F * F⁻¹ := by
    rw [mul_inv_cancel₀ hF]
    exact (FractionalIdeal.mem_one_iff _).mpr ⟨1, map_one _⟩
  refine FractionalIdeal.mul_induction_on (C := fun y => ∃ l : List (L × L), (∀ q ∈ l,
      q.1 ∈ codiff L ∧ ∀ c ∈ codiff L, q.2 * c ∈ integralClosure ℤ L) ∧
      (l.map fun q => q.1 * q.2).sum = y) h1 (fun i hi j hj => ⟨[(i, j)], ?_, by simp⟩) ?_
  · intro q hq
    rw [List.mem_singleton] at hq
    subst hq
    refine ⟨F_mem i hi, fun c hc => ?_⟩
    have h := FractionalIdeal.mul_mem_mul hj (mem_F c hc)
    rw [inv_mul_cancel₀ hF, FractionalIdeal.mem_one_iff] at h
    obtain ⟨b, hb⟩ := h
    rw [← hb]
    exact NumberField.RingOfIntegers.isIntegral_coe b
  · rintro x y ⟨l₁, h₁, s₁⟩ ⟨l₂, h₂, s₂⟩
    refine ⟨l₁ ++ l₂, fun q hq => ?_, by rw [List.map_append, List.sum_append, s₁, s₂]⟩
    rcases List.mem_append.mp hq with hq | hq
    exacts [h₁ q hq, h₂ q hq]

/-- **Codifferent test by invertibility.** If `g : L →+ L` is `L`-semilinear in the sense
`g (a b) = a g(b)` and sends every `e` with `e 𝔇⁻¹ ⊆ 𝒪_L` into `𝒪_L`, then `g 1 ∈ 𝔇⁻¹`. -/
theorem codiff_of_mul (g : L →+ L) (hmul : ∀ a b, g (a * b) = a * g b)
    (h : ∀ e : L, (∀ c ∈ codiff L, e * c ∈ integralClosure ℤ L) → g e ∈ integralClosure ℤ L) :
    g 1 ∈ codiff L := by
  obtain ⟨l, hl, hs⟩ := codiff_partition L
  rw [← hs]
  clear hs
  induction l with
  | nil => rw [List.map_nil, List.sum_nil, map_zero]; exact zero_mem _
  | cons q l ih =>
    rw [List.map_cons, List.sum_cons, map_add, hmul]
    exact (codiff L).add_mem
      (codiff_mul L (hl q List.mem_cons_self).1 (h _ (hl q List.mem_cons_self).2))
      (ih fun q' hq' => hl q' (List.mem_cons_of_mem _ hq'))

end CodifferentInverse

section DiffSpanDuality
set_option backward.isDefEq.respectTransparency true
set_option backward.defeqAttrib.useBackward false
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
  [NumberField L] (eq : L.fixingSubgroup = principalFrame A d.basis)

attribute [local instance] tangentModule
attribute [local instance] tangentQ

local notation "TT" => Additive (tangent (closedPoint L) (arithObject A d L 0))

include eq in
/-- **`T_0(D_0)` is finite-dimensional over `ℚ`**: it is spanned by the lattice `L_0`. -/
theorem tangent_finiteQ : Module.Finite ℚ TT := by
  classical
  have hfin : Module.Finite ℤ (canTowerLattice A d L eq 0) := canTower_fg A d L eq
  obtain ⟨S, hS⟩ := hfin.fg_top
  refine ⟨⟨S.image Subtype.val, eq_top_iff.mpr fun v _ => ?_⟩⟩
  obtain ⟨m, hm, hmv⟩ := canTower_span A d L eq 0 v
  have h1 : (⟨m • v, hmv⟩ : canTowerLattice A d L eq 0) ∈
      Submodule.span ℤ (S : Set (canTowerLattice A d L eq 0)) := hS ▸ Submodule.mem_top
  have h2 : m • v ∈ Submodule.span ℤ ((S.image Subtype.val : Finset TT) : Set TT) := by
    have := Submodule.mem_map_of_mem (f := (canTowerLattice A d L eq 0).subtype.toIntLinearMap) h1
    rw [Submodule.map_span] at this
    rw [Finset.coe_image]
    exact this
  have h3 : m • v ∈ Submodule.span ℚ ((S.image Subtype.val : Finset TT) : Set TT) :=
    Submodule.span_le_restrictScalars ℤ ℚ _ h2
  have hv : v = ((m : ℚ)⁻¹) • (m • v) := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm), one_smul]
  rw [hv]
  exact Submodule.smul_mem _ _ h3

/-- **`τ` is injective.** -/
theorem traceDual_injective : Function.Injective (traceDual A d L) := by
  intro φ ω h
  refine LinearMap.ext fun x => eq_of_trace_mul L fun c => ?_
  have e := LinearMap.congr_fun h (c • x)
  rw [traceDual_apply, traceDual_apply, LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul,
    smul_eq_mul, mul_comm c, mul_comm c] at e
  exact e

/-- `τ(diffSpan n)` is finitely generated: it lies in the `ℤ`-dual lattice `L_n^∨`. -/
theorem diffSpan_traceDual_finite (n : ℕ) :
    Module.Finite ℤ ((diffSpan A d L eq n).map (traceDual A d L)) := by
  have := canTower_fg_all A d L eq n
  have hle : (diffSpan A d L eq n).map (traceDual A d L) ≤
      zDualLattice (canTowerLattice A d L eq n) := by
    rintro _ ⟨φ, hφ, rfl⟩
    exact traceDual_mem A d L (diffSpan_le A d L eq n hφ)
  have : Module.Finite ℤ (zDualLattice (canTowerLattice A d L eq n)) :=
    (zDualLattice_fg_and_span _ (canTower_span A d L eq n)).1
  have : IsNoetherian ℤ (zDualLattice (canTowerLattice A d L eq n)) :=
    isNoetherian_of_isNoetherianRing_of_finite ℤ _
  exact Module.Finite.of_injective (AddSubgroup.inclusion hle).toIntLinearMap
    (AddSubgroup.inclusion_injective hle)

/-- **`τ(diffSpan n)` has full rank in `Hom_ℚ(T_0(D_0), ℚ)`.** -/
theorem diffSpan_traceDual_span (n : ℕ) (ψ : Module.Dual ℚ TT) :
    ∃ m : ℕ, m ≠ 0 ∧ m • ψ ∈ (diffSpan A d L eq n).map (traceDual A d L) := by
  have := tangent_finiteQ A d L eq
  have := canTower_fg_all A d L eq n
  set M := (diffSpan A d L eq n).map (traceDual A d L) with hMdef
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
    have hφx : ∀ φ ∈ diffSpan A d L eq n, φ x = 0 := by
      intro φ hφ
      refine eq_of_trace_mul L fun c => ?_
      obtain ⟨y, hy, hyc⟩ := exists_int_mul_integral L c
      have hmem : traceDual A d L (((y : L) * c) • φ) ∈ W :=
        ⟨1, one_ne_zero, by rw [one_smul]; exact ⟨_, diffSpan_smul A d L eq n hyc hφ, rfl⟩⟩
      have h0 := hW0 _ hmem
      rw [traceDual_apply, LinearMap.smul_apply, smul_eq_mul,
        show (y : L) * c * φ x = (y : ℚ) • (φ x * c) by
          rw [Algebra.smul_def, map_intCast]; ring,
        LinearMap.map_smul, smul_eq_mul] at h0
      rw [zero_mul, map_zero]
      exact (mul_eq_zero.mp h0).resolve_left (Int.cast_ne_zero.mpr hy)
    have hq : ∀ q : ℚ, q • x ∈ canTowerLattice A d L eq n := fun q =>
      (mem_canTower_iff_diffSpan A d L eq n _).mpr fun φ hφ => by
        rw [LinearMap.map_smul_of_tower, hφx φ hφ, smul_zero]
        exact (integralClosure ℤ L).zero_mem
    obtain ⟨g0, hg0⟩ : ∃ g0 : Module.Dual ℚ TT, g0 x ≠ 0 := by
      by_contra! h
      exact hx0 ((Module.forall_dual_apply_eq_zero_iff ℚ x).mp h)
    obtain ⟨m, hm, hmg⟩ :=
      (zDualLattice_fg_and_span (canTowerLattice A d L eq n) (canTower_span A d L eq n)).2 g0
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
theorem diffSpan_eq_canLDual (n : ℕ) : diffSpan A d L eq n = canLDual A d L eq n := by
  refine le_antisymm (diffSpan_le A d L eq n) fun ω hω => ?_
  have := tangent_finiteQ A d L eq
  have := diffSpan_traceDual_finite A d L eq n
  have hmem : traceDual A d L ω ∈ (diffSpan A d L eq n).map (traceDual A d L) :=
    mem_of_zDual_mem _ (diffSpan_traceDual_span A d L eq n) fun f hf => by
      obtain ⟨x, rfl⟩ := (Module.evalEquiv ℚ TT).surjective f
      have hP : ∀ φ ∈ diffSpan A d L eq n, φ x ∈ codiff L := fun φ hφ a ha => by
        obtain ⟨z, hz⟩ := hf _ ⟨a • φ, diffSpan_smul A d L eq n ha hφ, rfl⟩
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
            refine hω _ ((mem_canTower_iff_diffSpan A d L eq n _).mpr fun φ hφ => ?_)
            rw [LinearMap.map_smul, smul_eq_mul]
            exact he _ (hP φ hφ))
        change ω ((1 : L) • x) ∈ codiff L at key
        rwa [one_smul] at key
      obtain ⟨z, hz⟩ := hωx 1 (integralClosure ℤ L).one_mem
      exact ⟨z, by rw [Module.evalEquiv_apply, Module.Dual.eval_apply, traceDual_apply, ← hz,
        mul_one]⟩
  obtain ⟨φ, hφ, he⟩ := hmem
  rwa [traceDual_injective A d L he] at hφ

/-- **`lcotMapO n` is onto `L_n^*`.** -/
theorem lcotMapO_surjective (n : ℕ) : Function.Surjective (lcotMapO A d L eq n) := by
  intro ω
  have h : ω.1 ∈ (lcotMapO A d L eq n).range.map (canLDual A d L eq n).subtype := by
    rw [lcotMapO_range, diffSpan_eq_canLDual]
    exact ω.2
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := h
  exact ⟨z, Subtype.ext hz⟩

/-- **`stepLCotMapO n` is onto `L_n^* ⧸ L_{n+1}^*`.** -/
theorem stepLCotMapO_surjective (n : ℕ) : Function.Surjective (stepLCotMapO A d L eq n) := by
  intro w
  induction w using QuotientAddGroup.induction_on with
  | H ω =>
    obtain ⟨z, rfl⟩ := lcotMapO_surjective A d L eq n ω
    exact ⟨QuotientAddGroup.mk z, rfl⟩

/-- **The image of the `𝒪_L`-closed step cotangent has order `p ^ canStepExp n`.** -/
theorem stepLCotMapO_range_card (n : ℕ) :
    Nat.card (stepLCotMapO A d L eq n).range = p ^ canStepExp A d L eq n := by
  rw [AddMonoidHom.range_eq_top.mpr (stepLCotMapO_surjective A d L eq n), AddSubgroup.card_top,
    canLDual_step_card]

end DiffSpanDuality

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
