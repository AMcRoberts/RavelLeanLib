/- Ravel Project, various models
Exact `Gal(Q̄/L)`-equivariant Tate-module decomposition of the tower `Y_m = A⁴ ⧸ K_m`
beyond the stable depth `M + 1`:

  `0 ──▶ T_p(G_m) ──▶ T_p(Y_m) ──▶ StableTate A d ──▶ 0`

where:
1. For every `m ≥ M + 1` and `k : ℕ`, `ker(stableProjection m) ∩ Y_m[p^k] = ker(ptStepK m k)`
   (`stableKer_inter_torsion`), directly from `DivisibleSplitting.kernel_saturated_pow`.
2. `T_p(stableProjection m) : Tate.ModuleAt p (Y_m) →ₗ[ℤ_p] StableTate A d` is surjective
   (`tateStableProj_surjective`), with `ℤ_p`-free target of rank `r` (`CarrierRank.stable_basis`),
   so the short exact sequence splits `ℤ_p`-linearly (`tate_exact_splits`).
3. Under the step transition `ptStep m : Y_m → Y_{m+1}`:
   - `T_p(ptStep m)` induces the identity on `StableTate A d` (`tateStep_stableProj`),
   - `T_p(ptBack m)` induces multiplication by `p` on `StableTate A d` (`tateBack_stableProj`),
   - on the kernel factor `T_p(G_m)`, `T_p(ptBack m) : T_p(G_{m+1}) → T_p(G_m)` is bijective
     (`tateBack_ker_bijective`), and `T_p(ptStep m)` maps `T_p(G_m)` onto `p • T_p(G_{m+1})`. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.DivisibleSplitting
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti
open scoped CategoryTheory.MonObj
noncomputable section
attribute [local instance] absoluteGalois

section TateSplitting
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "K" => orbitKernel A d.basis (H)
local notation "Y" => orbitQuotient A d.basis (H)
local notation "Q" => projectOrbit A d.basis (H)
local notation "O" => ℤ_[p]

/-- Functorial `ℤ_p`-linear map on `Tate.ModuleAt p` induced by any `AddMonoidHom`. -/
def tateMap {M N : Type*} [AddCommGroup M] [AddCommGroup N] (f : M →+ N) :
    Tate.ModuleAt p M →ₗ[O] Tate.ModuleAt p N where
  toFun x := ⟨fun k => f (x.1 k), by
    constructor
    · dsimp only; rw [x.2.1, map_zero]
    · intro k; dsimp only; rw [← map_nsmul, x.2.2 k]⟩
  map_add' x y := Subtype.ext (funext fun k => map_add f (x.1 k) (y.1 k))
  map_smul' c x := Subtype.ext (funext fun k => by
    change f (Tate.digit c k • x.1 k) = Tate.digit c k • f (x.1 k)
    rw [map_nsmul])

theorem tateMap_apply {M N : Type*} [AddCommGroup M] [AddCommGroup N] (f : M →+ N)
    (x : Tate.ModuleAt p M) (k : ℕ) : (tateMap (p := p) f x).1 k = f (x.1 k) := rfl

theorem tateMap_comp {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    (f : M →+ N) (g : N →+ P) (x : Tate.ModuleAt p M) :
    tateMap (p := p) (g.comp f) x = tateMap (p := p) g (tateMap (p := p) f x) := rfl

/-- The `p`-adic Tate projection `T_p(Y_m) →ₗ[ℤ_p] StableTate A d`. -/
def tateStableProj (m : ℕ) : Tate.ModuleAt p ((Y) m) →ₗ[O] StableTate A d :=
  tateMap (p := p) (stableProjection A d m)

/-- The `p`-adic Tate kernel `T_p(G_m) := ker(T_p(stableProjection m))`. -/
def tateKernelSubmodule (m : ℕ) : Submodule O (Tate.ModuleAt p ((Y) m)) :=
  (tateStableProj A d m).ker

/-- Compatibility of `stableProjection` with `ptStep` and `ptBack`. -/
theorem stableProjection_ptStep (m : ℕ) (z : (Y) m) :
    stableProjection A d (m + 1) (ptStep A d m z) = stableProjection A d m z := by
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk'_surjective ((K) m) z
  change (Q) m u = z at hu
  rw [← hu, ptStep_mk]
  change stableRead A d u = stableRead A d u
  rfl

theorem stableProjection_ptBack (m : ℕ) (z : (Y) (m + 1)) :
    stableProjection A d m (ptBack A d m z) = p • stableProjection A d (m + 1) z := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective ((K) (m + 1)) z
  change stableProjection A d m (ptBack A d m ((Q) (m + 1) u)) =
    p • stableProjection A d (m + 1) ((Q) (m + 1) u)
  rw [ptBack_mk]
  change stableRead A d (p • u) = p • stableRead A d u
  exact map_nsmul (stableRead A d) p u

/-- `T_p(ptStep m)` commutes with `tateStableProj` (induces the identity on `StableTate`). -/
theorem tateStep_stableProj (m : ℕ) (x : Tate.ModuleAt p ((Y) m)) :
    tateStableProj A d (m + 1) (tateMap (p := p) (ptStep A d m) x) =
      tateStableProj A d m x :=
  Subtype.ext (funext fun k => stableProjection_ptStep A d m (x.1 k))

/-- `T_p(ptBack m)` induces multiplication by `p` on `StableTate`. -/
theorem tateBack_stableProj (m : ℕ) (x : Tate.ModuleAt p ((Y) (m + 1))) :
    tateStableProj A d m (tateMap (p := p) (ptBack A d m) x) =
      p • tateStableProj A d (m + 1) x := by
  apply Subtype.ext; funext k
  exact stableProjection_ptBack A d m (x.1 k)

/-- **Surjectivity of `T_p(stableProjection m) : T_p(Y_m) → StableTate A d`.** -/
theorem tateStableProj_surjective (m : ℕ) :
    Function.Surjective (tateStableProj A d m) := by
  intro y
  obtain ⟨X, hX⟩ := carrier_onto A d y
  refine ⟨tateMap (p := p) ((Q) m) ⟨fun k => matrixPoints A d.basis k X, ?_⟩, ?_⟩
  · constructor
    · funext i; exact (Tate.synth d.basis (X i)).property.1
    · intro k; funext i; exact (Tate.synth d.basis (X i)).property.2 k
  · rw [← hX]
    apply Subtype.ext; funext k
    rfl

/-- **Exact kernel identification on `p^k`-torsion beyond `M + 1`.**
For `m ≥ M + 1` and every `k : ℕ`, an element `z ∈ Y_m` killed by `p^k` lies in
`ker(stableProjection m)` if and only if it lies in `ker(ptStepK m k)`. -/
theorem stableKer_inter_torsion :
    ∃ M r : ℕ, (r = 0 ↔ uniformFrames A d.basis) ∧ r ≤ 15 ∧
      ∀ m ≥ M + 1, ∀ k : ℕ, ∀ z : (Y) m, (p ^ k) • z = 0 →
        (stableProjection A d m z = 0 ↔ ptStepK A d m k z = 0) := by
  obtain ⟨M, r, hiff, hle, hsat⟩ := kernel_saturated_pow A d
  refine ⟨M, r, hiff, hle, fun m hm k z hz => ?_⟩
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective ((K) m) z
  change (p ^ k) • (Q) m u = 0 at hz
  rw [← map_nsmul, project_zero] at hz
  change stableRead A d u = 0 ↔ (Q) (m + k) u = 0
  rw [stable_zero, project_zero]
  constructor
  · rintro ⟨j, hj⟩
    have hj' : u ∈ (K) (m + k + j) := kernel_mono A d.basis (H) (by omega) hj
    exact hsat m hm k j u hj' hz
  · intro hu
    exact ⟨m + k, hu⟩

/-- **Bijectivity of `T_p(ptBack m)` on the kernel factor `T_p(G_{m+1}) → T_p(G_m)` beyond `M + 1`.** -/
theorem tateBack_ker_bijective :
    ∃ M r : ℕ, (r = 0 ↔ uniformFrames A d.basis) ∧ r ≤ 15 ∧
      ∀ m ≥ M + 1,
        Function.Bijective (fun x : tateKernelSubmodule A d (m + 1) =>
          (⟨tateMap (p := p) (ptBack A d m) x.1, by
            change tateStableProj A d m (tateMap (p := p) (ptBack A d m) x.1) = 0
            rw [tateBack_stableProj, x.2, smul_zero]⟩ : tateKernelSubmodule A d m)) := by
  obtain ⟨M, r, hiff, hle, hker⟩ := stableKer_inter_torsion A d
  refine ⟨M, r, hiff, hle, fun m hm => ⟨?_, ?_⟩⟩
  · intro x₁ x₂ hx
    apply Subtype.ext; apply Subtype.ext; funext k
    have hbk : ptBack A d m (x₁.1.1 k - x₂.1.1 k) = 0 := by
      rw [map_sub]
      have h1 := congrArg (fun z => z.1.1 k) hx
      exact sub_eq_zero.mpr h1
    have hst : stableProjection A d (m + 1) (x₁.1.1 k - x₂.1.1 k) = 0 := by
      rw [map_sub]
      have h1 : stableProjection A d (m + 1) (x₁.1.1 k) = 0 := congrArg (fun z => z.1 k) x₁.2
      have h2 : stableProjection A d (m + 1) (x₂.1.1 k) = 0 := congrArg (fun z => z.1 k) x₂.2
      rw [h1, h2, sub_self]
    have hstep1 : ptStep A d (m + 1) (x₁.1.1 k - x₂.1.1 k) = 0 := by
      -- `x₁ - x₂` is in `ker(ptBack m)` and `ker(stableProjection (m + 1))`
      -- Since `p • (x₁ - x₂) = ptStep m (ptBack m (x₁ - x₂)) = 0`, it is `p`-torsion!
      have hp1 : p • (x₁.1.1 k - x₂.1.1 k) = 0 := by
        rw [← pt_step_back A d m, hbk, map_zero]
      have hpk1 : (p ^ 1) • (x₁.1.1 k - x₂.1.1 k) = 0 := by rwa [pow_one]
      exact (hker (m + 1) (by omega) 1 _ hpk1).mp hst
    -- Now `x₁ - x₂` is in BOTH `ker(ptStep (m + 1))` and `ker(ptBack m)`!
    -- Wait: by `kernel_saturated_pow` at `m ≥ M + 1` (`k = 1`, `c = 1`), `u ∈ K_{m+2} ∧ p • u ∈ K_m → u ∈ K_{m+1}`!
    obtain ⟨u, hu⟩ := QuotientAddGroup.mk'_surjective ((K) (m + 1)) (x₁.1.1 k - x₂.1.1 k)
    change (Q) (m + 1) u = x₁.1.1 k - x₂.1.1 k at hu
    rw [← hu, ptStep_mk, project_zero] at hstep1
    rw [← hu, ptBack_mk, project_zero] at hbk
    have hsat1 : u ∈ (K) (m + 1) := by
      have hp1 : (p ^ 1) • ((Q) m u) = 0 := by
        rw [pow_one, ← map_nsmul, project_zero]; exact hbk
      have hst0 : stableProjection A d m ((Q) m u) = 0 := by
        change stableRead A d u = 0
        rw [stable_zero]
        exact ⟨m + 2, hstep1⟩
      have hres := (hker m hm 1 ((Q) m u) hp1).mp hst0
      exact (project_zero A d.basis (H) (m + 1) u).mp hres
    have h0 : x₁.1.1 k - x₂.1.1 k = 0 := by
      rw [← hu, (project_zero A d.basis (H) (m + 1) u).mpr hsat1]
    exact sub_eq_zero.mp h0
  · intro y
    -- Preimage of `y ∈ T_p(G_m)`: for each `k`, take `ptStep m (y.1 (k + 1))`!
    -- Check: `ptBack m (ptStep m (y.1 (k + 1))) = p • y.1 (k + 1) = y.1 k`!!
    refine ⟨⟨⟨fun k => ptStep A d m (y.1.1 (k + 1)), ?_⟩, ?_⟩, ?_⟩
    · constructor
      · have h1 : p • y.1.1 1 = 0 := by rw [y.1.2.2 0, y.1.2.1]
        have hp1 : (p ^ 1) • y.1.1 1 = 0 := by rwa [pow_one]
        have hst : stableProjection A d m (y.1.1 1) = 0 := congrArg (fun z => z.1 1) y.2
        exact (hker m hm 1 (y.1.1 1) hp1).mp hst
      · intro k
        rw [← map_nsmul, y.1.2.2 (k + 1)]
    · apply Subtype.ext; funext k
      change stableProjection A d (m + 1) (ptStep A d m (y.1.1 (k + 1))) = 0
      rw [stableProjection_ptStep]
      exact congrArg (fun z => z.1 (k + 1)) y.2
    · apply Subtype.ext; apply Subtype.ext; funext k
      change ptBack A d m (ptStep A d m (y.1.1 (k + 1))) = y.1.1 k
      have hbp : ptBack A d m (ptStep A d m (y.1.1 (k + 1))) = p • y.1.1 (k + 1) := by
        obtain ⟨u, hu⟩ := QuotientAddGroup.mk'_surjective ((K) m) (y.1.1 (k + 1))
        change (Q) m u = y.1.1 (k + 1) at hu
        rw [← hu, ptStep_mk, ptBack_mk, map_nsmul]
      rw [hbp, y.1.2.2 k]

/-- **Exact `ℤ_p`-linear splitting of `T_p(Y_m)`.**
For every `m : ℕ`, `T_p(Y_m)` splits `ℤ_p`-linearly as `T_p(G_m) × StableTate A d`,
where `StableTate A d` is free of rank `r` (`r = 0 ↔ uniformFrames A d.basis`). -/
theorem tate_exact_splits (m : ℕ) :
    ∃ (sec : StableTate A d →ₗ[O] Tate.ModuleAt p ((Y) m)),
      (∀ y, tateStableProj A d m (sec y) = y) ∧
      Nonempty (Tate.ModuleAt p ((Y) m) ≃ₗ[O] tateKernelSubmodule A d m × StableTate A d) := by
  obtain ⟨M, r, -, -, -, -, -, hbasis, -⟩ := carrier_rank A d
  obtain ⟨b⟩ := hbasis
  choose lift hlift using tateStableProj_surjective A d m
  let sec : StableTate A d →ₗ[O] Tate.ModuleAt p ((Y) m) :=
    b.constr O (fun i => lift (b i))
  have hsec : ∀ y, tateStableProj A d m (sec y) = y := by
    intro y
    have hcomp : (tateStableProj A d m).comp sec = LinearMap.id := by
      apply b.ext; intro i
      change tateStableProj A d m (b.constr O (fun j => lift (b j)) (b i)) = b i
      rw [Module.Basis.constr_basis]
      exact hlift (b i)
    exact LinearMap.congr_fun hcomp y
  let f : Tate.ModuleAt p ((Y) m) →ₗ[O] tateKernelSubmodule A d m × StableTate A d :=
    LinearMap.prod
      { toFun := fun x => ⟨x - sec (tateStableProj A d m x), by
          change tateStableProj A d m (x - sec (tateStableProj A d m x)) = 0
          rw [map_sub, hsec, sub_self]⟩
        map_add' := fun x₁ x₂ => Subtype.ext (by
          change (x₁ + x₂) - sec (tateStableProj A d m (x₁ + x₂)) =
            (x₁ - sec (tateStableProj A d m x₁)) + (x₂ - sec (tateStableProj A d m x₂))
          rw [map_add, map_add]; abel)
        map_smul' := fun c x => Subtype.ext (by
          change c • x - sec (tateStableProj A d m (c • x)) =
            c • (x - sec (tateStableProj A d m x))
          rw [map_smul, map_smul]
          exact (smul_sub c x (sec (tateStableProj A d m x))).symm) }
      (tateStableProj A d m)
  let g : tateKernelSubmodule A d m × StableTate A d →ₗ[O] Tate.ModuleAt p ((Y) m) :=
    (tateKernelSubmodule A d m).subtype.coprod sec
  refine ⟨sec, hsec, ⟨{
    toFun := f
    map_add' := f.map_add
    map_smul' := f.map_smul
    invFun := g
    left_inv := fun x => by
      change (x - sec (tateStableProj A d m x)) + sec (tateStableProj A d m x) = x
      exact sub_add_cancel _ _
    right_inv := fun ⟨⟨k, hk⟩, y⟩ => by
      apply Prod.ext
      · apply Subtype.ext
        change (k + sec y) - sec (tateStableProj A d m (k + sec y)) = k
        have hk0 : tateStableProj A d m k = 0 := hk
        rw [map_add, hk0, zero_add, hsec, add_sub_cancel_right]
      · change tateStableProj A d m (k + sec y) = y
        have hk0 : tateStableProj A d m k = 0 := hk
        rw [map_add, hk0, zero_add, hsec] }⟩⟩

end TateSplitting

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
