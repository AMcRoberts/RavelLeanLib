import Foundations.NumberTheory.AbelianSurfaces.Scalar.CanonicalTraceLattice

/-!
# The common-space canonical lattice tower

* `setTower` (generic): the tangent lattice in `T_0(D_0)` cut out by a family of germ sets
  `S_n ⊆ 𝒪_{D_n,0}` through `df_n`. It is increasing if `step^* S_{n+1} ⊆ S_n`
  (`setTower_mono`), and `p • M_{n+1} ≤ M_n` holds if `v_n^* S_n ⊆ S_{n+1}` (`setTower_p`).
* `canGerms n`: germs at `0 ∈ D_n` of sections whose level-`N` origin-chart function lies in
  `R_can(N, n)` for some `N`. `canGerms_step` (via `chartPull_step` and
  `R_can(N,n+1) ⊆ R_can(N,n)`) and `canGerms_back` (via `pChart_pull` and `pChart_canFixed`)
  give the two stabilities.
* `canFilter n`: germs integral up to an `L`-constant on the origin generator ring, pulled back
  along `canMap n = (arithIsogeny 0)⁻¹ ≫ arithIsogeny n`. It is step- and back-stable.
* `canTowerLattice n = L_n ⊆ T_0(D_0)`, built from `canGerms n ∩ canFilter n`:
  `canTower_mono : L_n ≤ L_{n+1}`, `canTower_p : p L_{n+1} ≤ L_n`,
  `canTower_zero : L_0 = chartLattice originGens` (`= M_0`), finite generation, full rank, and
  `canTower_exponent_spec : canStepExp n + canDualExp n = dim_ℚ T_0(D_0)`.
* `canTower_stepMulP_spec`: `stepMulP` on `L_•` is injective iff `L_{n+2} ∩ p⁻¹L_n = L_{n+1}`,
  with the resulting exponent inequalities.
* `canonical_step_trace`: `relTrace ∘ step^* = p^{16-r}` on the chart functions of canonical
  sections. `canonical_back_trace`: `[p]^* ∘ relTrace = relTrace ∘ v^*` on them
  (`kernel_saturated`).
-/
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section

section GenericSetTower
variable (L : IntermediateField ℚ Closure) (p : ℕ)
  (D : ℕ → FieldVariety L) [∀ n, GrpObj (D n)] [∀ n, IsCommMonObj (D n)]
  (f : ∀ n, D 0 ⟶ D n) [∀ n, IsMonHom (f n)]
  (S : ∀ n, Set (identityStalk L (D n)))

/-- The tangent lattice of a family of germ sets, read in `T_0(D_0)` along `df_n`. -/
def setTower (n : ℕ) : AddSubgroup (Additive (tangent (closedPoint L) (D 0))) :=
  (stalkLattice L (D n) (S n)).comap (tangentLinearMap L (f n)).toAddMonoidHom

theorem mem_setTower (n : ℕ) (x : Additive (tangent (closedPoint L) (D 0))) :
    x ∈ setTower L D f S n ↔ ∀ s ∈ S n,
      stalkDeriv L (D n) (tangentLinearMap L (f n) x) s ∈ integralClosure ℤ L := Iff.rfl

/-- **Monotonicity** from stability of the germ sets under the step pullbacks. -/
theorem setTower_mono (step : ∀ n, D n ⟶ D (n + 1)) [∀ n, IsMonHom (step n)]
    (hfac : ∀ n, f n ≫ step n = f (n + 1))
    (hS : ∀ n, ∀ s ∈ S (n + 1), (identityStalkMap L (step n)).hom s ∈ S n) (n : ℕ) :
    setTower L D f S n ≤ setTower L D f S (n + 1) := by
  intro x hx s hs
  have hmem := hx _ (hS n s hs)
  change stalkDeriv L (D n) (tangentLinearMap L (f n) x)
    ((identityStalkMap L (step n)).hom s) ∈ integralClosure ℤ L at hmem
  rw [stalkDeriv_map] at hmem
  have hcomp : tangentLinearMap L (step n) (tangentLinearMap L (f n) x) =
      tangentLinearMap L (f (n + 1)) x := by
    apply Additive.toMul.injective
    change ((tangentMap (closedPoint L) (step n)).comp (tangentMap (closedPoint L) (f n))) x.toMul =
      tangentMap (closedPoint L) (f (n + 1)) x.toMul
    rw [← tangent_comp, tangentMap_congr L (hfac n)]
  rwa [hcomp] at hmem

/-- **The `p`-bound** `p • M_{n+1} ≤ M_n` from stability under back maps `v_n`
(`step n ≫ v_n = [p]`). -/
theorem setTower_p (step : ∀ n, D n ⟶ D (n + 1)) [∀ n, IsMonHom (step n)]
    (hfac : ∀ n, f n ≫ step n = f (n + 1))
    (v : ∀ n, D (n + 1) ⟶ D n) [∀ n, IsMonHom (v n)]
    (hv : ∀ n, step n ≫ v n = (𝟙 (D n)) ^ p)
    (hS : ∀ n, ∀ s ∈ S n, (identityStalkMap L (v n)).hom s ∈ S (n + 1)) (n : ℕ) :
    smulSubgroup p (setTower L D f S (n + 1)) ≤ setTower L D f S n := by
  intro y hy s hs
  obtain ⟨x, hx, rfl⟩ := hy
  have hcomm : f (n + 1) ≫ v n = ((𝟙 (D 0)) ^ p) ≫ f n := by
    rw [← hfac n, Category.assoc, hv, MonObj.comp_pow, MonObj.pow_comp,
      Category.comp_id, Category.id_comp]
  have hmem := hx _ (hS n s hs)
  change stalkDeriv L (D (n + 1)) (tangentLinearMap L (f (n + 1)) x)
    ((identityStalkMap L (v n)).hom s) ∈ integralClosure ℤ L at hmem
  rw [stalkDeriv_map] at hmem
  have hcomp : tangentLinearMap L (v n) (tangentLinearMap L (f (n + 1)) x) =
      tangentLinearMap L (f n) (p • x) := by
    rw [map_nsmul]
    apply Additive.toMul.injective
    change ((tangentMap (closedPoint L) (v n)).comp (tangentMap (closedPoint L) (f (n + 1)))) x.toMul =
      (tangentMap (closedPoint L) (f n) x.toMul) ^ p
    rw [← tangent_comp, tangentMap_congr L hcomm, tangent_comp]
    change tangentMap (closedPoint L) (f n) (tangentMap (closedPoint L) ((𝟙 (D 0)) ^ p) x.toMul) = _
    rw [tangentMap_id_pow L p x.toMul, map_pow]
  change stalkDeriv L (D n) (tangentLinearMap L (f n) (p • x)) s ∈ integralClosure ℤ L
  rwa [hcomp] at hmem

end GenericSetTower

section Germs
variable (L : IntermediateField ℚ Closure)

theorem identity_mem_preimage {G H : FieldVariety L} [GrpObj G] [GrpObj H] (f : G ⟶ H)
    [IsMonHom f] {W : H.left.Opens} (he : identityPoint L H ∈ W) :
    identityPoint L G ∈ f.left ⁻¹ᵁ W := by
  change f.left.base (identityPoint L G) ∈ W
  rw [identityPoint_map]; exact he

/-- The identity-stalk map sends the germ of `t` to the germ of `f^* t`. -/
theorem identityStalkMap_germ {G H : FieldVariety L} [GrpObj G] [GrpObj H] (f : G ⟶ H)
    [IsMonHom f] (W : H.left.Opens) (he : identityPoint L H ∈ W) (t : Γ(H.left, W)) :
    (identityStalkMap L f).hom ((H.left.presheaf.germ W (identityPoint L H) he).hom t) =
      (G.left.presheaf.germ (f.left ⁻¹ᵁ W) (identityPoint L G)
        (identity_mem_preimage L f he)).hom ((f.left.app W).hom t) := by
  unfold identityStalkMap
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Category.assoc,
    germ_stalkCongr_hom (X := H.left) _ W he (identity_mem_preimage L f he),
    ]
  exact congrArg (fun φ => φ.hom t)
    (Scheme.Hom.germ_stalkMap f.left W (identityPoint L G) (identity_mem_preimage L f he))

end Germs

section CanonicalGerms
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)

local notation "H" => L.fixingSubgroup

attribute [local instance] levelAction

/-- **The canonical germs at depth `n`**: germs at `0 ∈ D_n` of sections `t` whose pullback to
some level-`N` origin chart lies in the canonical fixed ring `R_can(N, n)`. -/
def canGerms (n : ℕ) : Set (identityStalk L (arithObject A d L n)) :=
  {g | ∃ (N : ℕ) (W : (arithObject A d L n).left.Opens)
    (he : identityPoint L (arithObject A d L n) ∈ W)
    (hW : (⊤ : (rationalSpace A (originBox A) (p ^ N)).Opens) ≤
      chartMap A d L (originBox A) N n ⁻¹ᵁ W)
    (t : Γ((arithObject A d L n).left, W)),
      ((chartMap A d L (originBox A) N n).appLE W ⊤ hW).hom t ∈ canFixed A d L N n ∧
      g = ((arithObject A d L n).left.presheaf.germ W _ he).hom t}

/-- The germs of the origin generators of `D_0` are canonical. -/
theorem originGens_germ_mem (r : Γ((arithObject A d L 0).left, originOpen A d L 0))
    (hr : r ∈ originGens A d L) :
    ((arithObject A d L 0).left.presheaf.germ (originOpen A d L 0) _
      (identity_mem_originOpen A d L 0)).hom r ∈ canGerms A d L 0 :=
  ⟨0, originOpen A d L 0, identity_mem_originOpen A d L 0, chartMap_le A d L 0, r,
    (originToLevel_eq_appLE A d L 0 r) ▸ originGens_mem_canFixed A d L r hr, rfl⟩

/-- **Step stability**: `stepIsogeny^*` carries canonical germs of `D_{n+1}` to canonical germs
of `D_n` (`chartPull_step` and `R_can(N, n+1) ⊆ R_can(N, n)`). -/
theorem canGerms_step (n : ℕ) {g : identityStalk L (arithObject A d L (n + 1))}
    (hg : g ∈ canGerms A d L (n + 1)) :
    (identityStalkMap L (stepIsogeny A d L n)).hom g ∈ canGerms A d L n := by
  obtain ⟨N, W, he, hW, t, ht, rfl⟩ := hg
  refine ⟨N, _, identity_mem_preimage L (stepIsogeny A d L n) he,
    chartMap_step_le A d L (originBox A) N n W hW, _, ?_,
    identityStalkMap_germ L (stepIsogeny A d L n) W he t⟩
  rw [← chartPull_step A d L (originBox A) N n W hW]
  exact towerFixedRing_anti A (originBox A) d.basis (H) N (canRing A d L N) (Nat.le_succ n) ht

theorem chartMap_back_le' (N n : ℕ) (v : arithObject A d L (n + 1) ⟶ arithObject A d L n)
    (hv : stepIsogeny A d L n ≫ v = (𝟙 (arithObject A d L n)) ^ p)
    (W : (arithObject A d L n).left.Opens)
    (hW : (⊤ : (rationalSpace A (originBox A) (p ^ N)).Opens) ≤
      chartMap A d L (originBox A) N n ⁻¹ᵁ W) :
    (⊤ : (rationalSpace A (originBox A) (p ^ (N + 1))).Opens) ≤
      chartMap A d L (originBox A) (N + 1) (n + 1) ⁻¹ᵁ (v.left ⁻¹ᵁ W) :=
  fun x _ => by
    change (chartMap A d L (originBox A) (N + 1) (n + 1) ≫ v.left) x ∈ W
    rw [chartMap_back A d L (originBox A) N n v hv, Scheme.Hom.comp_apply]
    exact hW (show pChart A (originBox A) N x ∈ ⊤ from trivial)

/-- **Back stability**: a back map `v_n` (`stepIsogeny n ≫ v_n = [p]`) carries canonical germs of
`D_n` to canonical germs of `D_{n+1}`, one level up (`pChart_pull`, `pChart_canFixed`). -/
theorem canGerms_back (n : ℕ) (v : arithObject A d L (n + 1) ⟶ arithObject A d L n) [IsMonHom v]
    (hv : stepIsogeny A d L n ≫ v = (𝟙 (arithObject A d L n)) ^ p)
    {g : identityStalk L (arithObject A d L n)} (hg : g ∈ canGerms A d L n) :
    (identityStalkMap L v).hom g ∈ canGerms A d L (n + 1) := by
  obtain ⟨N, W, he, hW, t, ht, rfl⟩ := hg
  refine ⟨N + 1, _, identity_mem_preimage L v he, chartMap_back_le' A d L N n v hv W hW, _, ?_,
    identityStalkMap_germ L v W he t⟩
  rw [← (pChart_pull A d L (originBox A) N n v hv W hW (chartMap_back_le' A d L N n v hv W hW) t).1]
  exact pChart_canFixed A d L N n ht

end CanonicalGerms

section CanonicalTower
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
  (eq : L.fixingSubgroup = principalFrame A d.basis)

/-- The inverse of `arithIsogeny 0` (`D_0 → D_0`). -/
def zeroInv : arithObject A d L 0 ⟶ arithObject A d L 0 :=
  (arithIsogeny_back_pair A d L 0 eq).choose

instance zeroInv_hom : IsMonHom (zeroInv A d L eq) :=
  (arithIsogeny_back_pair A d L 0 eq).choose_spec.1

/-- The normalized tower isogenies `D_0 → D_n`, with `canMap 0 = 𝟙`. -/
def canMap (n : ℕ) : arithObject A d L 0 ⟶ arithObject A d L n :=
  zeroInv A d L eq ≫ arithIsogeny A d L n

instance canMap_hom (n : ℕ) : IsMonHom (canMap A d L eq n) := by
  unfold canMap; infer_instance

theorem canMap_zero : canMap A d L eq 0 = 𝟙 (arithObject A d L 0) := by
  have h : zeroInv A d L eq ≫ arithIsogeny A d L 0 = (𝟙 (arithObject A d L 0)) ^ (p ^ 0) :=
    (arithIsogeny_back_pair A d L 0 eq).choose_spec.2.2
  rw [pow_zero, pow_one] at h
  exact h

theorem canMap_step (n : ℕ) : canMap A d L eq n ≫ stepIsogeny A d L n = canMap A d L eq (n + 1) := by
  rw [canMap, canMap, Category.assoc, arithIsogeny_step]

/-- The chosen back maps `v_n : D_{n+1} → D_n`, `stepIsogeny n ≫ v_n = [p]`. -/
def backMap (n : ℕ) : arithObject A d L (n + 1) ⟶ arithObject A d L n :=
  (step_back_pair A d L n eq).choose

instance backMap_hom (n : ℕ) : IsMonHom (backMap A d L eq n) :=
  (step_back_pair A d L n eq).choose_spec.1

theorem step_backMap (n : ℕ) :
    stepIsogeny A d L n ≫ backMap A d L eq n = (𝟙 (arithObject A d L n)) ^ p :=
  (step_back_pair A d L n eq).choose_spec.2.1

/-- The integral generator ring at `0 ∈ D_0` (normalized origin generators and their
`[p^k]`-pullbacks). -/
abbrev canIntegral : Subring (identityStalk L (arithObject A d L 0)) :=
  integralStalkSubring L p (identity_mem_originOpen A d L 0) (originGens A d L)

/-- **The integrality filter**: germs of `D_n` that are integral up to an `L`-constant on the
origin generator ring, pulled back along `canMap n`. -/
def canFilter (n : ℕ) : Set (identityStalk L (arithObject A d L n)) :=
  {g | ∃ c : L, (identityStalkMap L (canMap A d L eq n)).hom
    (g - stalkBaseMap L (arithObject A d L n) c) ∈ canIntegral A d L}

theorem canFilter_step (n : ℕ) {g : identityStalk L (arithObject A d L (n + 1))}
    (hg : g ∈ canFilter A d L eq (n + 1)) :
    (identityStalkMap L (stepIsogeny A d L n)).hom g ∈ canFilter A d L eq n := by
  obtain ⟨c, hc⟩ := hg
  refine ⟨c, ?_⟩
  rw [← identityStalkMap_baseScalar L (stepIsogeny A d L n) c, ← map_sub,
    ← CommRingCat.comp_apply, ← identityStalkMap_comp, identityStalkMap_congr L (canMap_step A d L eq n)]
  exact hc

theorem canFilter_back (n : ℕ) {g : identityStalk L (arithObject A d L n)}
    (hg : g ∈ canFilter A d L eq n) :
    (identityStalkMap L (backMap A d L eq n)).hom g ∈ canFilter A d L eq (n + 1) := by
  obtain ⟨c, hc⟩ := hg
  refine ⟨c, ?_⟩
  have hcomm : canMap A d L eq (n + 1) ≫ backMap A d L eq n =
      ((𝟙 (arithObject A d L 0)) ^ p) ≫ canMap A d L eq n := by
    rw [← canMap_step, Category.assoc, step_backMap, MonObj.comp_pow, MonObj.pow_comp,
      Category.comp_id, Category.id_comp]
  rw [← identityStalkMap_baseScalar L (backMap A d L eq n) c, ← map_sub,
    ← CommRingCat.comp_apply, ← identityStalkMap_comp, identityStalkMap_congr L hcomm,
    identityStalkMap_comp, CommRingCat.comp_apply]
  exact integralStalkSubring_p_stable L p _ _ hc

/-- The canonical germ sets with the integrality filter. -/
def canSet (n : ℕ) : Set (identityStalk L (arithObject A d L n)) :=
  canGerms A d L n ∩ canFilter A d L eq n

/-- **The common-space canonical lattice tower** `L_n ⊆ T_0(D_0)`. -/
def canTowerLattice (n : ℕ) : AddSubgroup (Additive (tangent (closedPoint L) (arithObject A d L 0))) :=
  setTower L (arithObject A d L) (canMap A d L eq) (canSet A d L eq) n

/-- **`L_n ≤ L_{n+1}` in `T_0(D_0)`.** -/
theorem canTower_mono (n : ℕ) : canTowerLattice A d L eq n ≤ canTowerLattice A d L eq (n + 1) :=
  setTower_mono L _ _ (canSet A d L eq) (stepIsogeny A d L) (canMap_step A d L eq)
    (fun n _ hs => ⟨canGerms_step A d L n hs.1, canFilter_step A d L eq n hs.2⟩) n

/-- **`p • L_{n+1} ≤ L_n` in `T_0(D_0)`.** -/
theorem canTower_p (n : ℕ) :
    smulSubgroup p (canTowerLattice A d L eq (n + 1)) ≤ canTowerLattice A d L eq n :=
  setTower_p L p _ _ (canSet A d L eq) (stepIsogeny A d L) (canMap_step A d L eq) (backMap A d L eq)
    (step_backMap A d L eq)
    (fun n _ hs => ⟨canGerms_back A d L n _ (step_backMap A d L eq n) hs.1,
      canFilter_back A d L eq n hs.2⟩) n


theorem canMap_zero_stalk (g : identityStalk L (arithObject A d L 0)) :
    (identityStalkMap L (canMap A d L eq 0)).hom g = g := by
  rw [identityStalkMap_congr L (canMap_zero A d L eq), identityStalkMap_id]
  rfl

/-- **The base of the canonical tower is the chart lattice of the origin generators.** -/
theorem canTower_zero :
    canTowerLattice A d L eq 0 =
      chartLattice L (originOpen_affine A d L 0) (identity_mem_originOpen A d L 0)
        (originGens A d L : Set Γ((arithObject A d L 0).left, originOpen A d L 0)) := by
  ext x
  rw [canTowerLattice, mem_setTower]
  simp_rw [← stalkDeriv_map, canMap_zero_stalk]
  constructor
  · intro h r hr
    let g0 := ((arithObject A d L 0).left.presheaf.germ (originOpen A d L 0) _
      (identity_mem_originOpen A d L 0)).hom r
    have hp0 : (𝟙 (arithObject A d L 0)) ^ (p ^ 0) = 𝟙 (arithObject A d L 0) := by
      rw [pow_zero, pow_one]
    have hf : g0 ∈ canFilter A d L eq 0 := by
      refine ⟨stalkEval L _ g0, ?_⟩
      rw [canMap_zero_stalk]
      refine Subring.subset_closure (Or.inr ⟨0, r, hr, ?_⟩)
      change g0 - stalkBaseMap L _ (stalkEval L _ g0) =
        (identityStalkMap L ((𝟙 (arithObject A d L 0)) ^ (p ^ 0))).hom
          (g0 - stalkBaseMap L _ (stalkEval L _ g0))
      rw [identityStalkMap_congr L hp0, identityStalkMap_id]
      rfl
    have := h g0 ⟨originGens_germ_mem A d L r hr, hf⟩
    rw [stalkDeriv_germ L (originOpen_affine A d L 0) (identity_mem_originOpen A d L 0)] at this
    exact this
  · intro h s hs
    obtain ⟨c, hc⟩ := hs.2
    rw [canMap_zero_stalk] at hc
    have h2 : x ∈ stalkLattice L (arithObject A d L 0)
        (canIntegral A d L : Set (identityStalk L (arithObject A d L 0))) := by
      rw [integralStalkSubring_lattice_eq L p (originOpen_affine A d L 0)]
      exact h
    have := h2 _ hc
    have hsub : stalkDeriv L (arithObject A d L 0) x (s - stalkBaseMap L _ c) =
        stalkDeriv L (arithObject A d L 0) x s -
          stalkDeriv L (arithObject A d L 0) x (stalkBaseMap L _ c) := by
      change (stalkRingHom L x.toMul (s - _)).snd =
        (stalkRingHom L x.toMul s).snd - (stalkRingHom L x.toMul _).snd
      rw [map_sub, TrivSqZeroExt.snd_sub]
    rwa [hsub, stalkDeriv_baseScalar, sub_zero] at this

end CanonicalTower

section CanonicalBalance
set_option backward.isDefEq.respectTransparency true
set_option backward.defeqAttrib.useBackward false
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure) [NumberField L]
  (eq : L.fixingSubgroup = principalFrame A d.basis)

attribute [local instance] tangentModule

omit [NumberField L] in
/-- The canonical tower starts at the canonical origin tower: `L_0 = M_0`. -/
theorem canTower_zero_eq_origin : canTowerLattice A d L eq 0 = originTowerLattice A d L 0 := by
  rw [canTower_zero, originTowerLattice_zero A d L eq]

/-- **Full rank**: every tangent vector has a nonzero multiple in every `L_n`. -/
theorem canTower_span (n : ℕ) (v : Additive (tangent (closedPoint L) (arithObject A d L 0))) :
    ∃ m : ℕ, m ≠ 0 ∧ m • v ∈ canTowerLattice A d L eq n := by
  obtain ⟨m, hm, hmv⟩ := exists_nat_smul_mem_chartLattice L (originOpen_affine A d L 0)
    (identity_mem_originOpen A d L 0) (originGens A d L) v
  rw [← canTower_zero A d L eq] at hmv
  have h0n : canTowerLattice A d L eq 0 ≤ canTowerLattice A d L eq n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact ih.trans (canTower_mono A d L eq n)
  exact ⟨m, hm, h0n hmv⟩

/-- **`L_0` is finitely generated.** -/
theorem canTower_fg : Module.Finite ℤ (canTowerLattice A d L eq 0) := by
  rw [canTower_zero]
  exact chartLattice_fg L (originOpen_affine A d L 0) (identity_mem_originOpen A d L 0)
    (originGens A d L) (originGens_adjoin_top A d L) _ subset_rfl

/-- **Exact step exponents on the common-space canonical tower.**
`[L_{n+1} : L_n] = p^{d_n}`, `[L_n : p L_{n+1}] = p^{d_n^∨}`, `d_n + d_n^∨ = dim_ℚ T_0(D_0)`. -/
theorem canTower_balance (n : ℕ) :
    Finite (canTowerLattice A d L eq (n + 1) ⧸
      (canTowerLattice A d L eq n).addSubgroupOf (canTowerLattice A d L eq (n + 1))) ∧
    Finite (canTowerLattice A d L eq n ⧸
      (smulSubgroup p (canTowerLattice A d L eq (n + 1))).addSubgroupOf
        (canTowerLattice A d L eq n)) ∧
    ∃ d_n d_nDual : ℕ,
      Nat.card (canTowerLattice A d L eq (n + 1) ⧸
        (canTowerLattice A d L eq n).addSubgroupOf (canTowerLattice A d L eq (n + 1))) = p ^ d_n ∧
      Nat.card (canTowerLattice A d L eq n ⧸
        (smulSubgroup p (canTowerLattice A d L eq (n + 1))).addSubgroupOf
          (canTowerLattice A d L eq n)) = p ^ d_nDual ∧
      d_n + d_nDual =
        Module.finrank L (Additive (tangent (closedPoint L) (arithObject A d L 0))) *
          Module.finrank ℚ L := by
  have : Module.Finite L (Additive (tangent (closedPoint L) (arithObject A d L 0))) :=
    isogenyTangent_finite A d L 0
  have := canTower_fg A d L eq
  let : Module ℚ (Additive (tangent (closedPoint L) (arithObject A d L 0))) :=
    Module.compHom (Additive (tangent (closedPoint L) (arithObject A d L 0))) (algebraMap ℚ L)
  have : IsScalarTower ℚ L (Additive (tangent (closedPoint L) (arithObject A d L 0))) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite ℚ (Additive (tangent (closedPoint L) (arithObject A d L 0))) :=
    Module.Finite.trans L (Additive (tangent (closedPoint L) (arithObject A d L 0)))
  obtain ⟨hfin0, hcard0⟩ := fullRank_lattice_mod_p_card (p := p) (canTowerLattice A d L eq 0)
    (canTower_span A d L eq 0)
  have hfinrank : Module.finrank ℚ (Additive (tangent (closedPoint L) (arithObject A d L 0))) =
      Module.finrank L (Additive (tangent (closedPoint L) (arithObject A d L 0))) *
        Module.finrank ℚ L := by
    rw [mul_comm]
    exact (Module.finrank_mul_finrank ℚ L _).symm
  rw [hfinrank] at hcard0
  have htf : ∀ x : Additive (tangent (closedPoint L) (arithObject A d L 0)), p • x = 0 → x = 0 := by
    intro x hx
    have h0 : (p : L) • x = 0 := by rwa [Nat.cast_smul_eq_nsmul]
    exact (smul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  exact chain_step_exp_balance htf (canTowerLattice A d L eq) (canTower_mono A d L eq)
    (canTower_p A d L eq) _ hcard0 n


/-- The canonical step exponent `log_p [L_{n+1} : L_n]`. -/
def canStepExp (n : ℕ) : ℕ :=
  Nat.log p (Nat.card (canTowerLattice A d L eq (n + 1) ⧸
    (canTowerLattice A d L eq n).addSubgroupOf (canTowerLattice A d L eq (n + 1))))

/-- The canonical dual exponent `log_p [L_n : p L_{n+1}]`. -/
def canDualExp (n : ℕ) : ℕ :=
  Nat.log p (Nat.card (canTowerLattice A d L eq n ⧸
    (smulSubgroup p (canTowerLattice A d L eq (n + 1))).addSubgroupOf (canTowerLattice A d L eq n)))

/-- **`canStepExp n + canDualExp n = dim_ℚ T_0(D_0)`**, with exact indices. -/
theorem canTower_exponent_spec (n : ℕ) :
    Nat.card (canTowerLattice A d L eq (n + 1) ⧸
        (canTowerLattice A d L eq n).addSubgroupOf (canTowerLattice A d L eq (n + 1))) =
      p ^ canStepExp A d L eq n ∧
    Nat.card (canTowerLattice A d L eq n ⧸
        (smulSubgroup p (canTowerLattice A d L eq (n + 1))).addSubgroupOf
          (canTowerLattice A d L eq n)) = p ^ canDualExp A d L eq n ∧
    canStepExp A d L eq n + canDualExp A d L eq n =
      Module.finrank L (Additive (tangent (closedPoint L) (arithObject A d L 0))) *
        Module.finrank ℚ L := by
  obtain ⟨-, -, a, b, ha, hb, hab⟩ := canTower_balance A d L eq n
  have one : 1 < p := (Fact.out : p.Prime).one_lt
  have ea : canStepExp A d L eq n = a := by unfold canStepExp; rw [ha, Nat.log_pow one]
  have eb : canDualExp A d L eq n = b := by unfold canDualExp; rw [hb, Nat.log_pow one]
  rw [ea, eb]
  exact ⟨ha, hb, hab⟩

omit [NumberField L] in
theorem canTower_p_bound :
    ∀ n, ∀ x ∈ canTowerLattice A d L eq (n + 1), p • x ∈ canTowerLattice A d L eq n :=
  fun n x hx => canTower_p A d L eq n ((mem_smulSubgroup p _ _).mpr ⟨x, hx, rfl⟩)

/-- **`stepMulP` on the canonical tower.** `stepMulP : L_{n+2}/L_{n+1} → L_{n+1}/L_n` is injective
exactly when `L_{n+2} ∩ p⁻¹ L_n = L_{n+1}`; injectivity forces `d_{n+1} ≤ d_n`, surjectivity
forces `d_n ≤ d_{n+1}`. -/
theorem canTower_stepMulP_spec (n : ℕ) :
    (Function.Injective (stepMulP p (canTowerLattice A d L eq) (canTower_p_bound A d L eq) n) ↔
        ∀ x ∈ canTowerLattice A d L eq (n + 2), p • x ∈ canTowerLattice A d L eq n →
          x ∈ canTowerLattice A d L eq (n + 1)) ∧
      (Function.Injective (stepMulP p (canTowerLattice A d L eq) (canTower_p_bound A d L eq) n) →
        canStepExp A d L eq (n + 1) ≤ canStepExp A d L eq n) ∧
      (Function.Surjective (stepMulP p (canTowerLattice A d L eq) (canTower_p_bound A d L eq) n) →
        canStepExp A d L eq n ≤ canStepExp A d L eq (n + 1)) := by
  obtain ⟨h1, -, -⟩ := canTower_exponent_spec A d L eq n
  obtain ⟨h2, -, -⟩ := canTower_exponent_spec A d L eq (n + 1)
  have hf1 := (canTower_balance A d L eq n).1
  have hf2 := (canTower_balance A d L eq (n + 1)).1
  rw [show n + 1 + 1 = n + 2 from rfl] at h2 hf2
  refine ⟨stepMulP_injective_iff p _ _ n, fun hinj => ?_, fun hsurj => ?_⟩
  · exact step_exp_le_of_injective p (canTowerLattice A d L eq) (canTower_p_bound A d L eq) n
      (canStepExp A d L eq n) (canStepExp A d L eq (n + 1)) h1 h2 hf1 hinj
  · exact step_exp_le_of_surjective p (canTowerLattice A d L eq) (canTower_p_bound A d L eq) n
      (canStepExp A d L eq n) (canStepExp A d L eq (n + 1)) h1 h2 hf2 hsurj

end CanonicalBalance

section CanonicalSectionTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
  (eq : L.fixingSubgroup = principalFrame A d.basis)

local notation "H" => L.fixingSubgroup

attribute [local instance] levelAction

theorem relTrace_congr {T B : Type*} [Group T] [CommRing B] [MulSemiringAction T B]
    {K' K : Subgroup T} [Finite (K ⧸ K'.subgroupOf K)] (hle : K' ≤ K) {x y : B} (h : x = y)
    (hx : ∀ k ∈ K', k • x = x) (hy : ∀ k ∈ K', k • y = y) :
    relTrace hle x hx = relTrace hle y hy := by
  subst h; rfl

include eq in
/-- **Trace of a step pullback on canonical sections** (`step_* ∘ step^* = deg`, chart form).
Beyond the stable depth, for a section `t` of `D_{n+2}` whose level-`N` chart function lies in
`R_can(N, n+2)`, the relative trace over `K_{n+2}/K_{n+1}` of the chart function of
`stepIsogeny^* t` (a canonical depth-`n+1` section) is `p^{16-r}` times the chart function
of `t`. -/
theorem canonical_step_trace :
    ∃ M r : ℕ, (r = 0 ↔ uniformFrames A d.basis) ∧ r ≤ 15 ∧ ∀ n ≥ M, ∀ N, n + 2 ≤ N →
      ∀ (W : (arithObject A d L (n + 2)).left.Opens)
        (hW : (⊤ : (rationalSpace A (originBox A) (p ^ N)).Opens) ≤
          chartMap A d L (originBox A) N (n + 2) ⁻¹ᵁ W)
        (t : Γ((arithObject A d L (n + 2)).left, W)),
        ((chartMap A d L (originBox A) N (n + 2)).appLE W ⊤ hW).hom t ∈ canFixed A d L N (n + 2) →
        relTrace (levelSubgroup_mono A d.basis (H) N (Nat.le_succ (n + 1)))
            (((chartMap A d L (originBox A) N (n + 1)).appLE
              ((stepIsogeny A d L (n + 1)).left ⁻¹ᵁ W) ⊤
              (chartMap_step_le A d L (originBox A) N (n + 1) W hW)).hom
              (((stepIsogeny A d L (n + 1)).left.app W).hom t))
            (chartPull_fixed A d L (originBox A) N (n + 1) _ _ _).2 =
          p ^ (16 - r) • ((chartMap A d L (originBox A) N (n + 2)).appLE W ⊤ hW).hom t := by
  obtain ⟨M, r, hiff, hle, h⟩ := canonical_trace_spec A d L eq
  refine ⟨M, r, hiff, hle, fun n hn N hN W hW t ht => ?_⟩
  have e := chartPull_step A d L (originBox A) N (n + 1) W hW t
  rw [relTrace_congr _ e.symm _ (fun k hk => ht.2 k
    (levelSubgroup_mono A d.basis (H) N (Nat.le_succ (n + 1)) hk))]
  exact (h n hn N hN).2.1 _ ht

/-- **`[p]^*` and the trace on canonical sections.** Beyond the stable depth, for a section `t`
of `D_{n+1}` whose level-`N` chart function `x` lies in `R_can(N, n+1)`: the `[p]`-pullback of
`relTrace x` is the relative trace (over `K_{n+3}/K_{n+2}`, level `N+1`) of the chart function of
`v_{n+1}^* t`. -/
theorem canonical_back_trace :
    ∃ M : ℕ, ∀ n ≥ M, ∀ N, n + 2 ≤ N →
      ∀ (W : (arithObject A d L (n + 1)).left.Opens)
        (hW : (⊤ : (rationalSpace A (originBox A) (p ^ N)).Opens) ≤
          chartMap A d L (originBox A) N (n + 1) ⁻¹ᵁ W)
        (t : Γ((arithObject A d L (n + 1)).left, W))
        (ht : ((chartMap A d L (originBox A) N (n + 1)).appLE W ⊤ hW).hom t ∈
          canFixed A d L N (n + 1)),
        pChartHom A (originBox A) N
            (relTrace (levelSubgroup_mono A d.basis (H) N (Nat.le_succ (n + 1))) _ ht.2) =
          relTrace (levelSubgroup_mono A d.basis (H) (N + 1) (Nat.le_succ (n + 2)))
            (((chartMap A d L (originBox A) (N + 1) (n + 2)).appLE
              ((backMap A d L eq (n + 1)).left ⁻¹ᵁ W) ⊤
              (chartMap_back_le' A d L N (n + 1) _ (step_backMap A d L eq (n + 1)) W hW)).hom
              (((backMap A d L eq (n + 1)).left.app W).hom t))
            (chartPull_fixed A d L (originBox A) (N + 1) (n + 2) _ _ _).2 := by
  obtain ⟨M, _r, -, -, h⟩ := canonical_trace_spec A d L eq
  refine ⟨M, fun n hn N hN W hW t ht => ?_⟩
  refine ((h n hn N hN).2.2.1 _ ht).trans ?_
  exact relTrace_congr _ (pChart_pull A d L (originBox A) N (n + 1) _
    (step_backMap A d L eq (n + 1)) W hW _ t).1 _ _

end CanonicalSectionTrace
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
