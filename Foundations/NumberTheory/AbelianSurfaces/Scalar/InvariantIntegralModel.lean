/- Ravel Project, various models
Step-by-step transition isogenies `D_n ⟶ D_{n+1}` over `L` and the true
`K_n`-invariant integral subring chain `R_n := (arithIsogeny n^♯)⁻¹(R_0)`.

Using `descend_over` and `descend_back`, the kernel inclusions `K_n ≤ K_{n+1}`
descend to `L`-rational group isogenies `stepIsogeny : D_n ⟶ D_{n+1}` satisfying:
- `arithIsogeny n ≫ stepIsogeny n = arithIsogeny (n + 1)` (`arithIsogeny_step`),
- `stepIsogeny n ≫ v = [p]` and `v ≫ stepIsogeny n = [p]` for the descended
  step back map `v : D_{n+1} ⟶ D_n` (`step_back_pair`).

Pulling back a `[p]`-stable integral subring `R_0 ⊆ Γ(D_0, U_0)` along
`arithIsogeny n` defines the true `K_n`-invariant integral coordinates
`invariantCoords` on `D_n`. Their canonical chart lattices `M_n ⊂ T_0(D_0)`
form a genuine increasing chain `M_0 ≤ M_1 ≤ M_2 ≤ …` with exact 1-step
`p`-bound `p • M_{n+1} ≤ M_n` (`invariant_step_mono`, `invariant_step_p_bound`),
so each step quotient `M_{n+1} ⧸ M_n` is an elementary abelian `p`-group
(`invariant_step_card_pow_p`). -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CanonicalTowerLattice
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti MonoidalCategory
open CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section

section StepIsogeny
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
local notation "H" => L.fixingSubgroup
local notation "K" => orbitKernel A d.basis (H)
local notation "q" => forwardOver A d (H)
local notation "Y" => closedOrbit A d (H)
local notation "D" => arithObject A d L

theorem exists_stepGeo (n : ℕ) :
    ∃ f : (Y) n ⟶ (Y) (n + 1), IsMonHom f ∧ (q) n ≫ f = (q) (n + 1) := by
  have hex : ∃ f : (Y) n ⟶ (Y) (n + 1), (q) n ≫ f = (q) (n + 1) := by
    apply descend_over
    intro S x y e
    apply test_shift A d (H) n x y e
    intro U z g h
    let g' : (K) (n + 1) :=
      ⟨g.val, kernel_mono A d.basis (H) (Nat.le_succ n) g.property⟩
    have hsh : (z ≫ y) ≫ shiftOver A d (H) n g = (z ≫ y) ≫ shiftOver A d (H) (n + 1) g' := by
      apply (sourceCoords A U).injective
      rw [read_shift, read_shift]
    rw [← Category.assoc, ← Category.assoc, h, hsh, shift_cancel]
  obtain ⟨f, hf⟩ := hex
  refine ⟨f, ?_, hf⟩
  apply group_map_test
  have h1 : Flat ((q) n).left := global_flat A d (H) n
  have h2 : IsFinite ((q) n).left := global_finite A d (H) n
  have h3 : Surjective ((q) n).left := ⟨global_onto A d (H) n⟩
  obtain ⟨f1, f2, f3⟩ := tensor_cover ((q) n) ((q) n) h1 h1 h2 h2 h3 h3
  have : EffectiveEpi (((q) n) ⊗ₘ ((q) n)).left := inferInstance
  have : Epi (((q) n) ⊗ₘ ((q) n)) := Over.epi_of_epi_left _
  apply (cancel_epi (((q) n) ⊗ₘ ((q) n))).mp
  calc (((q) n) ⊗ₘ ((q) n)) ≫ μ[(Y) n] ≫ f
      = (μ[totalObject A] ≫ (q) n) ≫ f := by
        rw [IsMonHom.mul_hom ((q) n), Category.assoc]
    _ = μ[totalObject A] ≫ (q) (n + 1) := by rw [Category.assoc, hf]
    _ = (((q) (n + 1)) ⊗ₘ ((q) (n + 1))) ≫ μ[(Y) (n + 1)] := IsMonHom.mul_hom ((q) (n + 1))
    _ = (((q) n) ⊗ₘ ((q) n)) ≫ (f ⊗ₘ f) ≫ μ[(Y) (n + 1)] := by
        rw [← Category.assoc, tensorHom_comp_tensorHom, hf]

theorem exists_stepIsogeny (n : ℕ) :
    ∃ f : (D) n ⟶ (D) (n + 1), IsMonHom f ∧
      (q) n ≫ compareMap A d L f = (q) (n + 1) := by
  obtain ⟨u, hu, hqu⟩ := exists_stepGeo A d L n
  have := hu
  obtain ⟨f, hf, hcf⟩ := descend_back A d L u 1 (by rw [pow_one]; exact hqu)
  exact ⟨f, hf, by rw [hcf, hqu]⟩

/-- The canonical `L`-rational transition isogeny `D_n ⟶ D_{n+1}`. -/
def stepIsogeny (n : ℕ) : (D) n ⟶ (D) (n + 1) := (exists_stepIsogeny A d L n).choose

instance stepIsogeny_hom (n : ℕ) : IsMonHom (stepIsogeny A d L n) :=
  (exists_stepIsogeny A d L n).choose_spec.1

theorem stepIsogeny_eval (n : ℕ) :
    (q) n ≫ compareMap A d L (stepIsogeny A d L n) = (q) (n + 1) := by
  dsimp only [stepIsogeny]
  exact (exists_stepIsogeny A d L n).choose_spec.2

/-- Compatibility of `stepIsogeny` with `arithIsogeny`: `D_0 → D_n → D_{n+1}` equals
`D_0 → D_{n+1}`. -/
theorem arithIsogeny_step (n : ℕ) :
    arithIsogeny A d L n ≫ stepIsogeny A d L n = arithIsogeny A d L (n + 1) := by
  apply compareMap_injective A d L
  rw [compareMap_comp, compareMap_arithIsogeny, compareMap_arithIsogeny]
  have : EffectiveEpi ((q) 0).left := quotient_effective A d (H) 0
  have : Epi ((q) 0) := Over.epi_of_epi_left _
  apply (cancel_epi ((q) 0)).mp
  have h0 : (q) 0 ≫ geoIsogeny A d (H) n = (q) n :=
    Over.OverMorphism.ext (geo_factor A d (H) n)
  have h1 : (q) 0 ≫ geoIsogeny A d (H) (n + 1) = (q) (n + 1) :=
    Over.OverMorphism.ext (geo_factor A d (H) (n + 1))
  rw [← Category.assoc, h0, stepIsogeny_eval, h1]

/-- **Step-by-step dual isogeny pair.** For every `n`, `stepIsogeny n : D_n ⟶ D_{n+1}`
admits an `L`-rational back map `v : D_{n+1} ⟶ D_n` inverting it up to `p` on both sides. -/
theorem step_back_pair (n : ℕ) (eq : H = principalFrame A d.basis) :
    ∃ (v : (D) (n + 1) ⟶ (D) n), IsMonHom v ∧
      stepIsogeny A d L n ≫ v = (𝟙 ((D) n)) ^ p ∧
      v ≫ stepIsogeny A d L n = (𝟙 ((D) (n + 1))) ^ p := by
  obtain ⟨v, hv, hqv⟩ := arithmetic_back A d L n 1 eq
  rw [pow_one] at hqv
  have := hv
  have : EffectiveEpi ((q) n).left := quotient_effective A d (H) n
  have : EffectiveEpi ((q) (n + 1)).left := quotient_effective A d (H) (n + 1)
  have : Epi ((q) n) := Over.epi_of_epi_left _
  have : Epi ((q) (n + 1)) := Over.epi_of_epi_left _
  refine ⟨v, hv, ?_, ?_⟩
  · apply compareMap_injective A d L
    rw [compareMap_comp, compareMap_pow]
    apply (cancel_epi ((q) n)).mp
    rw [← Category.assoc, stepIsogeny_eval, hqv, MonObj.comp_pow, Category.comp_id]
  · apply compareMap_injective A d L
    rw [compareMap_comp, compareMap_pow]
    apply (cancel_epi ((q) (n + 1))).mp
    rw [← Category.assoc, hqv, MonObj.pow_comp, stepIsogeny_eval, MonObj.comp_pow, Category.comp_id]

end StepIsogeny

section GenericInvariantLattice
variable (L : IntermediateField ℚ Closure)

private theorem appLE_comp_apply {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {U : Z.Opens} {V : Y.Opens} {W : X.Opens}
    (h1 : V ≤ g ⁻¹ᵁ U) (h2 : W ≤ f ⁻¹ᵁ V) (r : Γ(Z, U)) :
    ((f ≫ g).appLE U W (le_trans h2 (Scheme.Hom.preimage_mono f h1))).hom r =
      (f.appLE V W h2).hom ((g.appLE U V h1).hom r) := by
  have h : (f ≫ g).appLE U W (le_trans h2 (Scheme.Hom.preimage_mono f h1)) =
      g.appLE U V h1 ≫ f.appLE V W h2 := by
    rw [Scheme.Hom.appLE_comp_appLE]
  exact congrArg (fun k => k.hom r) h

private theorem appLE_congr {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g)
    {U : Y.Opens} {V : X.Opens} (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) (r : Γ(Y, U)) :
    (f.appLE U V hf).hom r = (g.appLE U V hg).hom r := by
  subst h; rfl

theorem identityPoint_pow {G : FieldVariety L} [GrpObj G] (m : ℕ) :
    ((𝟙 G) ^ m).left.base (identityPoint L G) = identityPoint L G := by
  have h : (1 : pointTest L ⟶ G) ≫ (𝟙 G) ^ m = (1 : pointTest L ⟶ G) := by
    rw [tangent_power, one_pow]
  exact congrArg (fun k => k.left.base (pointBase L)) h

/-- Generic invariant integral coordinates on `Gn` pulled back from `S0 ⊆ Γ(G0, U0)`
along `fn : G0 ⟶ Gn`. -/
def genericInvariantCoords {G0 Gn : FieldVariety L} [GrpObj G0] [GrpObj Gn]
    (fn : G0 ⟶ Gn) {U0 : G0.left.Opens} {Vn : Gn.left.Opens}
    (S0 : Set Γ(G0.left, U0)) : Set Γ(Gn.left, Vn) :=
  {r | ∃ (W : G0.left.Opens) (_ : identityPoint L G0 ∈ W)
      (hWU : W ≤ U0) (hWV : W ≤ fn.left ⁻¹ᵁ Vn) (s : Γ(G0.left, U0)),
      s ∈ S0 ∧ (fn.left.appLE Vn W hWV).hom r = (G0.left.presheaf.map (homOfLE hWU).op).hom s}

/-- **Generic monotonicity of invariant chart lattices.** -/
theorem generic_invariant_step_mono {G0 Gn Gn1 : FieldVariety L}
    [GrpObj G0] [IsCommMonObj G0] [GrpObj Gn] [IsCommMonObj Gn] [GrpObj Gn1] [IsCommMonObj Gn1]
    (fn : G0 ⟶ Gn) (fn1 : G0 ⟶ Gn1) (step : Gn ⟶ Gn1)
    [IsMonHom fn] [IsMonHom fn1] [IsMonHom step]
    (hcomp : fn ≫ step = fn1)
    {U0 : G0.left.Opens} {Vn : Gn.left.Opens} {Vn1 : Gn1.left.Opens}
    (hVn : IsAffineOpen Vn) (hVn1 : IsAffineOpen Vn1)
    (hen : identityPoint L Gn ∈ Vn) (hen1 : identityPoint L Gn1 ∈ Vn1)
    (hstep : Vn ≤ step.left ⁻¹ᵁ Vn1) (S0 : Set Γ(G0.left, U0)) :
    (chartLattice L hVn hen (genericInvariantCoords L fn S0)).comap
        (tangentLinearMap L fn).toAddMonoidHom ≤
      (chartLattice L hVn1 hen1 (genericInvariantCoords L fn1 S0)).comap
        (tangentLinearMap L fn1).toAddMonoidHom := by
  intro x hx r hr
  rcases hr with ⟨W1, heW1, hW1U, hW1V, s, hs, hrs⟩
  let r' : Γ(Gn.left, Vn) := (step.left.appLE Vn1 Vn hstep).hom r
  have hr' : r' ∈ genericInvariantCoords L fn S0 := by
    let W := W1 ⊓ fn.left ⁻¹ᵁ Vn
    have heW : identityPoint L G0 ∈ W := by
      refine ⟨heW1, ?_⟩
      change fn.left.base (identityPoint L G0) ∈ Vn
      rw [identityPoint_map L fn]; exact hen
    refine ⟨W, heW, inf_le_left.trans hW1U, inf_le_right, s, hs, ?_⟩
    have h1 := appLE_comp_apply (W := W) fn.left step.left hstep inf_le_right r
    rw [← h1]
    have heq : fn.left ≫ step.left = fn1.left := congrArg (fun m => m.left) hcomp
    have hW_le : W ≤ fn1.left ⁻¹ᵁ Vn1 := inf_le_left.trans hW1V
    rw [appLE_congr heq _ hW_le r]
    have hres : (fn1.left.appLE Vn1 W hW_le).hom r =
        (G0.left.presheaf.map (homOfLE (inf_le_left : W ≤ W1)).op).hom
          ((fn1.left.appLE Vn1 W1 hW1V).hom r) :=
      congrArg (fun k => k.hom r)
        (Scheme.Hom.appLE_map fn1.left hW1V (homOfLE (inf_le_left : W ≤ W1)).op).symm
    rw [hres, hrs]
    exact congrArg (fun k => k.hom s)
      (G0.left.presheaf.map_comp (homOfLE hW1U).op (homOfLE (inf_le_left : W ≤ W1)).op).symm
  have hmem := hx r' hr'
  have hdiff : tangentMap (closedPoint L) step (tangentMap (closedPoint L) fn x.toMul) =
      tangentMap (closedPoint L) fn1 x.toMul := by
    apply Subtype.ext
    change (x.toMul.1 ≫ fn) ≫ step = x.toMul.1 ≫ fn1
    rw [Category.assoc, hcomp]
  change tangentDerivFun L hVn1 hen1 (tangentMap (closedPoint L) fn1 x.toMul) r ∈
    integralClosure ℤ L
  rw [← hdiff, tangentDeriv_map L step hVn hVn1 hen hen1 hstep]
  exact hmem

/-- **Generic 1-step `m`-bound on invariant chart lattices.** -/
theorem generic_invariant_step_bound {G0 Gn Gn1 : FieldVariety L}
    [GrpObj G0] [IsCommMonObj G0] [GrpObj Gn] [IsCommMonObj Gn] [GrpObj Gn1] [IsCommMonObj Gn1]
    (fn : G0 ⟶ Gn) (fn1 : G0 ⟶ Gn1) (step : Gn ⟶ Gn1) (v : Gn1 ⟶ Gn)
    [IsMonHom fn] [IsMonHom fn1] [IsMonHom step] [IsMonHom v] (m : ℕ)
    (hcomp : fn ≫ step = fn1) (hstep_v : step ≫ v = (𝟙 Gn) ^ m)
    {U0 : G0.left.Opens} {Vn : Gn.left.Opens} {Vn1 : Gn1.left.Opens}
    (hVn : IsAffineOpen Vn) (hVn1 : IsAffineOpen Vn1)
    (hen : identityPoint L Gn ∈ Vn) (hen1 : identityPoint L Gn1 ∈ Vn1)
    (hv_le : Vn1 ≤ v.left ⁻¹ᵁ Vn) (S0 : Set Γ(G0.left, U0))
    (hm_stable : ∀ s ∈ S0, ∃ (Wm : G0.left.Opens) (_ : identityPoint L G0 ∈ Wm)
      (hWmU : Wm ≤ U0) (hWmm : Wm ≤ ((𝟙 G0) ^ m).left ⁻¹ᵁ U0) (s' : Γ(G0.left, U0)),
      s' ∈ S0 ∧ (((𝟙 G0) ^ m).left.appLE U0 Wm hWmm).hom s =
        (G0.left.presheaf.map (homOfLE hWmU).op).hom s') :
    ∀ x ∈ (chartLattice L hVn1 hen1 (genericInvariantCoords L fn1 S0)).comap
        (tangentLinearMap L fn1).toAddMonoidHom,
      m • x ∈ (chartLattice L hVn hen (genericInvariantCoords L fn S0)).comap
        (tangentLinearMap L fn).toAddMonoidHom := by
  intro x hx r hr
  rcases hr with ⟨W0, heW0, hW0U, hW0V, s, hs, hrs⟩
  obtain ⟨Wm, heWm, hWmU, hWmm, s', hs', hss'⟩ := hm_stable s hs
  let rb : Γ(Gn1.left, Vn1) := (v.left.appLE Vn Vn1 hv_le).hom r
  have hrb : rb ∈ genericInvariantCoords L fn1 S0 := by
    have hcomm : fn1 ≫ v = ((𝟙 G0) ^ m) ≫ fn := by
      rw [← hcomp, Category.assoc, hstep_v, MonObj.comp_pow, Category.comp_id,
        MonObj.pow_comp, Category.id_comp]
    let W := Wm ⊓ ((𝟙 G0) ^ m).left ⁻¹ᵁ W0 ⊓ fn1.left ⁻¹ᵁ Vn1
    have heW : identityPoint L G0 ∈ W := by
      refine ⟨⟨heWm, ?_⟩, ?_⟩
      · change ((𝟙 G0) ^ m).left.base (identityPoint L G0) ∈ W0
        rw [identityPoint_pow L m]; exact heW0
      · change fn1.left.base (identityPoint L G0) ∈ Vn1
        rw [identityPoint_map L fn1]; exact hen1
    refine ⟨W, heW, (inf_le_left.trans inf_le_left).trans hWmU, inf_le_right, s', hs', ?_⟩
    have h1 := appLE_comp_apply (W := W) fn1.left v.left hv_le inf_le_right r
    have h2 := appLE_comp_apply (W := W) ((𝟙 G0) ^ m).left fn.left hW0V
      (inf_le_left.trans inf_le_right) r
    have heq : fn1.left ≫ v.left = ((𝟙 G0) ^ m).left ≫ fn.left := congrArg (fun k => k.left) hcomm
    have hW_r : W ≤ (((𝟙 G0) ^ m).left ≫ fn.left) ⁻¹ᵁ Vn :=
      le_trans (inf_le_left.trans inf_le_right) (Scheme.Hom.preimage_mono _ hW0V)
    rw [← h1, appLE_congr heq _ hW_r r, h2, hrs]
    have hW_U : W ≤ ((𝟙 G0) ^ m).left ⁻¹ᵁ U0 := (inf_le_left.trans inf_le_left).trans hWmm
    have hnat : (((𝟙 G0) ^ m).left.appLE U0 W hW_U).hom s =
        (G0.left.presheaf.map (homOfLE (inf_le_left.trans inf_le_left : W ≤ Wm)).op).hom
          ((((𝟙 G0) ^ m).left.appLE U0 Wm hWmm).hom s) :=
      congrArg (fun k => k.hom s)
        (Scheme.Hom.appLE_map ((𝟙 G0) ^ m).left hWmm
          (homOfLE (inf_le_left.trans inf_le_left : W ≤ Wm)).op).symm
    have hnat2 : (((𝟙 G0) ^ m).left.appLE W0 W (inf_le_left.trans inf_le_right)).hom
        ((G0.left.presheaf.map (homOfLE hW0U).op).hom s) =
        (((𝟙 G0) ^ m).left.appLE U0 W hW_U).hom s :=
      congrArg (fun k => k.hom s)
        (Scheme.Hom.map_appLE ((𝟙 G0) ^ m).left (V := W) (inf_le_left.trans inf_le_right)
          (homOfLE hW0U).op)
    rw [hnat2, hnat, hss']
    exact congrArg (fun k => k.hom s')
      (G0.left.presheaf.map_comp (homOfLE hWmU).op
        (homOfLE (inf_le_left.trans inf_le_left : W ≤ Wm)).op).symm
  have hmem := hx rb hrb
  have hdiff : tangentMap (closedPoint L) v (tangentMap (closedPoint L) fn1 x.toMul) =
      tangentMap (closedPoint L) fn (m • x).toMul := by
    apply Subtype.ext
    change (x.toMul.1 ≫ fn1) ≫ v = (x.toMul.1 ^ m) ≫ fn
    rw [Category.assoc, ← hcomp, Category.assoc, hstep_v, tangent_power, MonObj.pow_comp,
      ← MonObj.comp_pow]
  change tangentDerivFun L hVn hen (tangentMap (closedPoint L) fn (m • x).toMul) r ∈
    integralClosure ℤ L
  rw [← hdiff, tangentDeriv_map L v hVn1 hVn hen1 hen hv_le]
  exact hmem

end GenericInvariantLattice

section TowerInvariantLattice
variable (L : IntermediateField ℚ Closure)
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p)

/-- The canonical `K_n`-invariant integral coordinates on `D_n`. -/
abbrev invariantCoords (n : ℕ) {U0 : (arithObject A d L 0).left.Opens}
    {Vn : (arithObject A d L n).left.Opens}
    (S0 : Set Γ((arithObject A d L 0).left, U0)) : Set Γ((arithObject A d L n).left, Vn) :=
  genericInvariantCoords L (arithIsogeny A d L n) S0

/-- **True monotonicity along `D_n ⟶ D_{n+1}`**: `M_n ≤ M_{n+1}` inside `T_0(D_0)`. -/
theorem invariant_step_mono (n : ℕ) (eq : L.fixingSubgroup = principalFrame A d.basis)
    {U0 : (arithObject A d L 0).left.Opens}
    {Vn : (arithObject A d L n).left.Opens}
    {Vn1 : (arithObject A d L (n + 1)).left.Opens}
    (hVn : IsAffineOpen Vn) (hVn1 : IsAffineOpen Vn1)
    (hen : identityPoint L (arithObject A d L n) ∈ Vn)
    (hen1 : identityPoint L (arithObject A d L (n + 1)) ∈ Vn1)
    (hstep : Vn ≤ (stepIsogeny A d L n).left ⁻¹ᵁ Vn1)
    (S0 : Set Γ((arithObject A d L 0).left, U0)) :
    pulledLattice A d L n eq (chartLattice L hVn hen (invariantCoords L A d n S0)) ≤
      pulledLattice A d L (n + 1) eq (chartLattice L hVn1 hen1 (invariantCoords L A d (n + 1) S0)) :=
  generic_invariant_step_mono L (arithIsogeny A d L n) (arithIsogeny A d L (n + 1))
    (stepIsogeny A d L n) (arithIsogeny_step A d L n) hVn hVn1 hen hen1 hstep S0

/-- **Exact 1-step `p`-bound along `D_n ⟶ D_{n+1}`**: `p • M_{n+1} ≤ M_n` inside `T_0(D_0)`. -/
theorem invariant_step_p_bound (n : ℕ) (eq : L.fixingSubgroup = principalFrame A d.basis)
    {U0 : (arithObject A d L 0).left.Opens}
    {Vn : (arithObject A d L n).left.Opens}
    {Vn1 : (arithObject A d L (n + 1)).left.Opens}
    (hVn : IsAffineOpen Vn) (hVn1 : IsAffineOpen Vn1)
    (hen : identityPoint L (arithObject A d L n) ∈ Vn)
    (hen1 : identityPoint L (arithObject A d L (n + 1)) ∈ Vn1)
    (v : arithObject A d L (n + 1) ⟶ arithObject A d L n) [IsMonHom v]
    (hstep_v : stepIsogeny A d L n ≫ v = (𝟙 (arithObject A d L n)) ^ p)
    (hv_le : Vn1 ≤ v.left ⁻¹ᵁ Vn) (S0 : Set Γ((arithObject A d L 0).left, U0))
    (hp_stable : ∀ s ∈ S0, ∃ (Wp : (arithObject A d L 0).left.Opens)
      (_ : identityPoint L (arithObject A d L 0) ∈ Wp)
      (hWpU : Wp ≤ U0) (hWpp : Wp ≤ ((𝟙 (arithObject A d L 0)) ^ p).left ⁻¹ᵁ U0)
      (s' : Γ((arithObject A d L 0).left, U0)), s' ∈ S0 ∧
        (((𝟙 (arithObject A d L 0)) ^ p).left.appLE U0 Wp hWpp).hom s =
          ((arithObject A d L 0).left.presheaf.map (homOfLE hWpU).op).hom s') :
    ∀ x ∈ pulledLattice A d L (n + 1) eq
        (chartLattice L hVn1 hen1 (invariantCoords L A d (n + 1) S0)),
      p • x ∈ pulledLattice A d L n eq
        (chartLattice L hVn hen (invariantCoords L A d n S0)) :=
  generic_invariant_step_bound L (arithIsogeny A d L n) (arithIsogeny A d L (n + 1))
    (stepIsogeny A d L n) v p (arithIsogeny_step A d L n) hstep_v
    hVn hVn1 hen hen1 hv_le S0 hp_stable

/-- **Elementary `p`-group step quotient.** Every finite step quotient `M_{n+1} ⧸ M_n`
has cardinality `p ^ d_n`. -/
theorem invariant_step_card_pow_p {G : Type*} [AddCommGroup G] {p : ℕ} [Fact p.Prime]
    (Mn Mn1 : AddSubgroup G) (hle : Mn ≤ Mn1) (hp : ∀ x ∈ Mn1, p • x ∈ Mn)
    (hfin : Finite (Mn1 ⧸ Mn.addSubgroupOf Mn1)) :
    ∃ d_n : ℕ, Nat.card (Mn1 ⧸ Mn.addSubgroupOf Mn1) = p ^ d_n :=
  quotient_card_pow_p (p := p) Mn Mn1 hle 1 (by simpa only [pow_one] using hp) hfin

end TowerInvariantLattice

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
