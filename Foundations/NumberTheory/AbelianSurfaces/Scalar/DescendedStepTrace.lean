/- Ravel Project, various models
Descent of the canonical relative trace `relTrace` to a genuine `L`-rational trace map
on origin-chart sections of the isogeny tower:

  `descendedStepTrace n : Γ(D_{n+1}, step⁻¹(U_{n+2})) →+ Γ(D_{n+2}, U_{n+2})`

where `U_m := originOpen A d L m ⊆ D_m` is the canonical affine origin open.

Key results:
1. `chartMap_galois`: `fieldChart g ≫ chartMap N n = chartMap N n`, so every section
   pulled back along `chartMap N n` is `Gal(Q̄/L)`-fixed (`chartPull_galois_fixed`).
2. `galois_relTrace`: `Gal(Q̄/L)` commutes with `relTrace` on `levelRing N` (via
   `chart_conjugacy`, `orbit_stable`, and `relTrace_transport`). Hence the relative trace
   of any `K_{n+1}`-fixed, `H`-fixed element of `levelRing (n+2)` lies in
   `arithRing A d L (n+2) (originBox A)` and descends via `originSections` to a genuine
   section of `D_{n+2}` on `originOpen (n+2)`.
3. `descendedStepTrace`: genuine additive trace map from sections of `D_{n+1}` on
   `stepIsogeny (n+1)⁻¹(originOpen (n+2))` to sections of `D_{n+2}` on `originOpen (n+2)`.
4. `descendedStepTrace_comp_step`: beyond the stable depth `M`,
   `descendedStepTrace n (stepIsogeny (n+1)^♯ t) = p^{16 - r} • t` for every
   `t ∈ Γ(D_{n+2}, originOpen (n+2))`.
5. `descendedStepTrace_canFixed`: `descendedStepTrace n` preserves the canonical
   translation-closed integral subrings `canFixed (n+2) (n+1) → canFixed (n+2) (n+2)`.
6. `descendedStepTrace_deriv_comp_step`: on tangent derivations at `0` in `T_0(D_0)`,
   `tangentDeriv (descendedStepTrace n (step^♯ t)) = p^{16 - r} • tangentDeriv t`. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CanonicalLatticeTower
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField
open scoped CategoryTheory.MonObj
noncomputable section

section GaloisTraceDescent
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
local notation "H" => L.fixingSubgroup

/-- The canonical chart map `chartMap N n` is invariant under `fieldChart g` for `g : H`. -/
theorem chartMap_galois (U : QBox A) (N n : ℕ) (g : H) :
    fieldChart A U (p ^ N) g.val ≫ chartMap A d L U N n = chartMap A d L U N n := by
  unfold chartMap
  rw [← Category.assoc, field_enter, Category.assoc, ← Category.assoc (sourceMotion A g.val),
    ← motion_square, Category.assoc, field_invariant]

/-- Any section of `D_n` pulled back along `chartMap N n` is fixed by `fieldOnRing` (`g : H`). -/
theorem chartPull_galois_fixed (U : QBox A) (N n : ℕ)
    (W : (arithObject A d L n).left.Opens)
    (e : (⊤ : (rationalSpace A U (p ^ N)).Opens) ≤ chartMap A d L U N n ⁻¹ᵁ W)
    (s : Γ((arithObject A d L n).left, W)) (g : H) :
    letI := fieldOnRing A L U (p ^ N)
    g • ((chartMap A d L U N n).appLE W ⊤ e).hom s =
      ((chartMap A d L U N n).appLE W ⊤ e).hom s := by
  let := fieldOnRing A L U (p ^ N)
  change (fieldChart A U (p ^ N) g.val).appTop.hom
    (((chartMap A d L U N n).appLE W ⊤ e).hom s) = _
  exact appLE_fixed_apply (fieldChart A U (p ^ N) g.val) (chartMap A d L U N n)
    (chartMap_galois A d L U N n g) W e s

/-- The `H`-conjugation automorphism on `deckGroup A d.basis H N`. -/
def deckConj (N : ℕ) (g : H) :
    deckGroup A d.basis (H) N →* deckGroup A d.basis (H) N where
  toFun k := Multiplicative.ofAdd (shiftConjugate A d (H) N g k.toAdd)
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change diagonalAction A g.val 0 = 0
    exact map_zero _
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change diagonalAction A g.val (a.toAdd.val + b.toAdd.val) =
      diagonalAction A g.val a.toAdd.val + diagonalAction A g.val b.toAdd.val
    exact map_add _ _ _

theorem deckConj_val (N : ℕ) (g : H) (k : deckGroup A d.basis (H) N) :
    (deckConj A d L N g k).toAdd.val = diagonalAction A g.val k.toAdd.val := rfl

theorem deckConj_bijective (N : ℕ) (g : H) :
    Function.Bijective (deckConj A d L N g) := by
  have : Finite (orbitKernel A d.basis (H) N) := kernel_finite A d.basis (H) N
  have hsurj : Function.Surjective (deckConj A d L N g) := by
    intro y
    obtain ⟨x, hx⟩ := shift_onto A d (H) N g y.toAdd
    exact ⟨Multiplicative.ofAdd x, Multiplicative.toAdd.injective hx⟩
  exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

theorem deckConj_mem_levelSubgroup (N n : ℕ) (g : H) {k : deckGroup A d.basis (H) N}
    (hk : k ∈ levelSubgroup A d.basis (H) N n) :
    deckConj A d L N g k ∈ levelSubgroup A d.basis (H) N n := by
  change diagonalAction A g.val k.toAdd.val ∈ orbitKernel A d.basis (H) n
  exact orbit_stable A d.basis (H) n g k.toAdd.val hk

theorem deckConj_mem_levelSubgroup_iff (N n : ℕ) (g : H) (k : deckGroup A d.basis (H) N) :
    deckConj A d L N g k ∈ levelSubgroup A d.basis (H) N n ↔
      k ∈ levelSubgroup A d.basis (H) N n := by
  constructor
  · intro h
    have hinv := orbit_stable A d.basis (H) n g⁻¹ (diagonalAction A g.val k.toAdd.val) h
    have heq : diagonalAction A g⁻¹.val (diagonalAction A g.val k.toAdd.val) = k.toAdd.val := by
      funext i
      have hm := congrArg (fun f : Points A →+ Points A => f (k.toAdd.val i))
        ((action A).map_mul g.val⁻¹ g.val)
      rw [inv_mul_cancel, map_one] at hm
      exact hm.symm
    rwa [heq] at hinv
  · exact deckConj_mem_levelSubgroup A d L N n g

theorem deckConj_inv_cancel (N : ℕ) (g : H) (k : deckGroup A d.basis (H) N) :
    deckConj A d L N g (deckConj A d L N g⁻¹ k) = k := by
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  funext i
  change diagonalAction A g.val (diagonalAction A g⁻¹.val k.toAdd.val) i = k.toAdd.val i
  have hm := congrArg (fun f : Points A →+ Points A => f (k.toAdd.val i))
    ((action A).map_mul g.val g.val⁻¹)
  rw [mul_inv_cancel, map_one] at hm
  exact hm.symm

/-- **Galois equivariance of `relTrace` on `levelRing N`.**
For any `g : H`, `g • relTrace(x) = relTrace(g • x)` for any `K_m`-fixed `x` (`m ≤ k ≤ N`). -/
theorem galois_relTrace (U : QBox A) (N m k : ℕ) (hmk : m ≤ k) (g : H)
    (x : levelRing A U (p := p) N)
    (hx : ∀ t ∈ levelSubgroup A d.basis (H) N m,
      (chartDeck A d L N U t.toAdd).appTop.hom x = x) :
    letI := levelAction A U d.basis (H) N
    letI := fieldOnRing A L U (p ^ N)
    letI : Finite (levelSubgroup A d.basis (H) N k ⧸
      (levelSubgroup A d.basis (H) N m).subgroupOf (levelSubgroup A d.basis (H) N k)) :=
      inferInstance
    g • relTrace (levelSubgroup_mono A d.basis (H) N hmk) x hx =
      relTrace (levelSubgroup_mono A d.basis (H) N hmk) (g • x) (fun t ht => by
        let t' := deckConj A d L N g⁻¹ t
        have hc := congrArg (fun u => u.appTop.hom x) (chart_conjugacy A d L N U g t'.toAdd)
        rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at hc
        have ht'_eq : shiftConjugate A d (H) N g t'.toAdd = t.toAdd :=
          congrArg Multiplicative.toAdd (deckConj_inv_cancel A d L N g t)
        have hmem : t' ∈ levelSubgroup A d.basis (H) N m :=
          deckConj_mem_levelSubgroup A d L N m g⁻¹ ht
        have hfix := hx t' hmem
        change (chartDeck A d L N U t.toAdd).appTop.hom ((fieldChart A U (p ^ N) g.val).appTop.hom x) =
          (fieldChart A U (p ^ N) g.val).appTop.hom x
        change (fieldChart A U (p ^ N) g.val).appTop.hom ((chartDeck A d L N U t'.toAdd).appTop.hom x) =
          (chartDeck A d L N U (shiftConjugate A d (H) N g t'.toAdd)).appTop.hom
            ((fieldChart A U (p ^ N) g.val).appTop.hom x) at hc
        rw [ht'_eq] at hc
        rw [← hc, hfix]) := by
  let := levelAction A U d.basis (H) N
  let := fieldOnRing A L U (p ^ N)
  have : Finite (orbitKernel A d.basis (H) N) := kernel_finite A d.basis (H) N
  have : Finite (deckGroup A d.basis (H) N) := inferInstance
  let f : levelRing A U (p := p) N →+ levelRing A U (p := p) N :=
    (fieldChart A U (p ^ N) g.val).appTop.hom.toAddMonoidHom
  have hf : ∀ t y, f (deckConj A d L N g⁻¹ t • y) = t • f y := by
    intro t y
    let t' := deckConj A d L N g⁻¹ t
    have hc := congrArg (fun u => u.appTop.hom y) (chart_conjugacy A d L N U g t'.toAdd)
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at hc
    have ht'_eq : shiftConjugate A d (H) N g t'.toAdd = t.toAdd :=
      congrArg Multiplicative.toAdd (deckConj_inv_cancel A d L N g t)
    change (fieldChart A U (p ^ N) g.val).appTop.hom ((chartDeck A d L N U t'.toAdd).appTop.hom y) =
      (chartDeck A d L N U (shiftConjugate A d (H) N g t'.toAdd)).appTop.hom
        ((fieldChart A U (p ^ N) g.val).appTop.hom y) at hc
    rw [ht'_eq] at hc
    exact hc
  exact relTrace_transport f (deckConj A d L N g⁻¹) hf
    (levelSubgroup_mono A d.basis (H) N hmk)
    (levelSubgroup_mono A d.basis (H) N hmk)
    (fun a ha => deckConj_mem_levelSubgroup A d L N k g⁻¹ ha)
    (fun a ha => deckConj_mem_levelSubgroup A d L N m g⁻¹ ha)
    (fun a _ b _ hab => (deckConj_mem_levelSubgroup_iff A d L N m g⁻¹ (a⁻¹ * b)).mp hab)
    (fun c hc => by
      obtain ⟨a, ha⟩ := (deckConj_bijective A d L N g⁻¹).2 c
      refine ⟨a, ?_, ha⟩
      exact (deckConj_mem_levelSubgroup_iff A d L N k g⁻¹ a).mp (ha.symm ▸ hc))
    x hx

/-- **Descent of `relTrace` to `arithRing A d L (n + 2) (originBox A)`.** -/
def descendedTraceArith (n : ℕ) (x : levelRing A (originBox A) (p := p) (n + 2))
    (hK : ∀ t ∈ levelSubgroup A d.basis (H) (n + 2) (n + 1),
      (chartDeck A d L (n + 2) (originBox A) t.toAdd).appTop.hom x = x)
    (hH : ∀ g : H, (fieldChart A (originBox A) (p ^ (n + 2)) g.val).appTop.hom x = x) :
    arithRing A d L (n + 2) (originBox A) := by
  letI := levelAction A (originBox A) d.basis (H) (n + 2)
  letI := fieldOnRing A L (originBox A) (p ^ (n + 2))
  haveI : Finite (orbitKernel A d.basis (H) (n + 2)) := kernel_finite A d.basis (H) (n + 2)
  haveI : Finite (deckGroup A d.basis (H) (n + 2)) := inferInstance
  let y : levelRing A (originBox A) (p := p) (n + 2) :=
    relTrace (levelSubgroup_mono A d.basis (H) (n + 2) (Nat.le_succ (n + 1))) x hK
  have hyK : y ∈ geoRing A d L (n + 2) (originBox A) := by
    intro t
    have ht : t ∈ levelSubgroup A d.basis (H) (n + 2) (n + 2) := t.toAdd.property
    exact relTrace_smul (levelSubgroup_mono A d.basis (H) (n + 2) (Nat.le_succ (n + 1))) x hK ⟨t, ht⟩
  refine ⟨⟨y, hyK⟩, fun g => ?_⟩
  apply Subtype.ext
  change g • y = y
  have htr := galois_relTrace A d L (originBox A) (n + 2) (n + 1) (n + 2) (Nat.le_succ (n + 1)) g x hK
  rw [htr]
  have hgx : g • x = x := hH g
  simp_rw [hgx]
  rfl

/-- The open neighborhood `(stepIsogeny (n + 1))⁻¹(originOpen (n + 2))` of `0` in `D_{n+1}`. -/
def stepOriginPreimage (n : ℕ) : (arithObject A d L (n + 1)).left.Opens :=
  (stepIsogeny A d L (n + 1)).left ⁻¹ᵁ originOpen A d L (n + 2)

/-- **The descended step trace on origin-chart sections of `D_n`:**
`descendedStepTrace n : Γ(D_{n+1}, step⁻¹(U_{n+2})) →+ Γ(D_{n+2}, U_{n+2})`. -/
def descendedStepTrace (n : ℕ) :
    Γ((arithObject A d L (n + 1)).left, stepOriginPreimage A d L n) →+
      Γ((arithObject A d L (n + 2)).left, originOpen A d L (n + 2)) := by
  have he : (⊤ : (rationalSpace A (originBox A) (p ^ (n + 2))).Opens) ≤
      chartMap A d L (originBox A) (n + 2) (n + 1) ⁻¹ᵁ stepOriginPreimage A d L n :=
    chartMap_step_le A d L (originBox A) (n + 2) (n + 1) (originOpen A d L (n + 2))
      (chartMap_le A d L (n + 2))
  let toSec (s : Γ((arithObject A d L (n + 1)).left, stepOriginPreimage A d L n)) :
      Γ((arithObject A d L (n + 2)).left, originOpen A d L (n + 2)) :=
    (originSections A d L (n + 2)).inv.hom
      (descendedTraceArith A d L n
        (((chartMap A d L (originBox A) (n + 2) (n + 1)).appLE
          (stepOriginPreimage A d L n) ⊤ he).hom s)
        (fun t ht => (chartPull_fixed A d L (originBox A) (n + 2) (n + 1)
          (stepOriginPreimage A d L n) he s).2 t ht)
        (fun g => chartPull_galois_fixed A d L (originBox A) (n + 2) (n + 1)
          (stepOriginPreimage A d L n) he s g))
  have heval (s : Γ((arithObject A d L (n + 1)).left, stepOriginPreimage A d L n)) :
      letI := levelAction A (originBox A) d.basis (H) (n + 2)
      haveI : Finite (orbitKernel A d.basis (H) (n + 2)) := kernel_finite A d.basis (H) (n + 2)
      haveI : Finite (deckGroup A d.basis (H) (n + 2)) := inferInstance
      originToLevel A d L (n + 2) (toSec s) =
        relTrace (levelSubgroup_mono A d.basis (H) (n + 2) (Nat.le_succ (n + 1)))
          (((chartMap A d L (originBox A) (n + 2) (n + 1)).appLE
            (stepOriginPreimage A d L n) ⊤ he).hom s)
          (fun t ht => (chartPull_fixed A d L (originBox A) (n + 2) (n + 1)
            (stepOriginPreimage A d L n) he s).2 t ht) := by
    unfold originToLevel toSec
    change ((geoRing A d L (n + 2) (originBox A)).subtype
      ((arithRing A d L (n + 2) (originBox A)).subtype
        (((originSections A d L (n + 2)).inv ≫ (originSections A d L (n + 2)).hom).hom _))) = _
    rw [Iso.inv_hom_id]; rfl
  refine
    { toFun := toSec
      map_zero' := by
        apply originToLevel_injective A d L (n + 2)
        rw [heval 0, (originToLevel A d L (n + 2)).map_zero]
        let := levelAction A (originBox A) d.basis (H) (n + 2)
        have : Finite (orbitKernel A d.basis (H) (n + 2)) := kernel_finite A d.basis (H) (n + 2)
        have : Finite (deckGroup A d.basis (H) (n + 2)) := inferInstance
        let := Fintype.ofFinite (levelSubgroup A d.basis (H) (n + 2) (n + 2) ⧸
          (levelSubgroup A d.basis (H) (n + 2) (n + 1)).subgroupOf
            (levelSubgroup A d.basis (H) (n + 2) (n + 2)))
        rw [relTrace_eq]
        refine Finset.sum_eq_zero fun q _ => ?_
        refine Quotient.inductionOn' q fun k => ?_
        change k.1 • (((chartMap A d L (originBox A) (n + 2) (n + 1)).appLE _ ⊤ he).hom 0) = 0
        rw [map_zero, smul_zero]
      map_add' := fun s₁ s₂ => by
        apply originToLevel_injective A d L (n + 2)
        rw [map_add, heval, heval, heval]
        let := levelAction A (originBox A) d.basis (H) (n + 2)
        have : Finite (orbitKernel A d.basis (H) (n + 2)) := kernel_finite A d.basis (H) (n + 2)
        have : Finite (deckGroup A d.basis (H) (n + 2)) := inferInstance
        let := Fintype.ofFinite (levelSubgroup A d.basis (H) (n + 2) (n + 2) ⧸
          (levelSubgroup A d.basis (H) (n + 2) (n + 1)).subgroupOf
            (levelSubgroup A d.basis (H) (n + 2) (n + 2)))
        rw [relTrace_eq, relTrace_eq, relTrace_eq, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        refine Quotient.inductionOn' q fun k => ?_
        change k.1 • (((chartMap A d L (originBox A) (n + 2) (n + 1)).appLE _ ⊤ he).hom (s₁ + s₂)) =
          k.1 • _ + k.1 • _
        rw [map_add, smul_add] }

/-- Reading `descendedStepTrace n s` on the level-`(n+2)` chart recovers `relTrace`. -/
theorem originToLevel_descendedStepTrace (n : ℕ)
    (s : Γ((arithObject A d L (n + 1)).left, stepOriginPreimage A d L n)) :
    letI := levelAction A (originBox A) d.basis (H) (n + 2)
    haveI : Finite (orbitKernel A d.basis (H) (n + 2)) := kernel_finite A d.basis (H) (n + 2)
    haveI : Finite (deckGroup A d.basis (H) (n + 2)) := inferInstance
    let he := chartMap_step_le A d L (originBox A) (n + 2) (n + 1) (originOpen A d L (n + 2))
      (chartMap_le A d L (n + 2))
    originToLevel A d L (n + 2) (descendedStepTrace A d L n s) =
      relTrace (levelSubgroup_mono A d.basis (H) (n + 2) (Nat.le_succ (n + 1)))
        (((chartMap A d L (originBox A) (n + 2) (n + 1)).appLE
          (stepOriginPreimage A d L n) ⊤ he).hom s)
        (fun t ht => (chartPull_fixed A d L (originBox A) (n + 2) (n + 1)
          (stepOriginPreimage A d L n) he s).2 t ht) := by
  unfold originToLevel descendedStepTrace
  change ((geoRing A d L (n + 2) (originBox A)).subtype
    ((arithRing A d L (n + 2) (originBox A)).subtype
      (((originSections A d L (n + 2)).inv ≫ (originSections A d L (n + 2)).hom).hom _))) = _
  rw [Iso.inv_hom_id]
  rfl

/-- **Exact degree law of `descendedStepTrace` on `D_n`-sections.**
Beyond the stable depth `M`, `descendedStepTrace n (stepIsogeny (n+1)^♯ t) = p^{16 - r} • t`
for every section `t ∈ Γ(D_{n+2}, originOpen (n+2))`. -/
theorem descendedStepTrace_comp_step (eq : L.fixingSubgroup = principalFrame A d.basis) :
    ∃ M r : ℕ, (r = 0 ↔ uniformFrames A d.basis) ∧ r ≤ 15 ∧
      ∀ n ≥ M, ∀ t : Γ((arithObject A d L (n + 2)).left, originOpen A d L (n + 2)),
        descendedStepTrace A d L n
          (((stepIsogeny A d L (n + 1)).left.app (originOpen A d L (n + 2))).hom t) =
          (p ^ (16 - r)) • t := by
  obtain ⟨M, r, hiff, hle, htr⟩ := tower_relTrace_index_of A d L.fixingSubgroup eq (originBox A)
  refine ⟨M, r, hiff, hle, fun n hn t => ?_⟩
  apply originToLevel_injective A d L (n + 2)
  rw [originToLevel_descendedStepTrace, map_nsmul]
  let := levelAction A (originBox A) d.basis (H) (n + 2)
  have : Finite (orbitKernel A d.basis (H) (n + 2)) := kernel_finite A d.basis (H) (n + 2)
  have : Finite (deckGroup A d.basis (H) (n + 2)) := inferInstance
  have hpull :
      ((chartMap A d L (originBox A) (n + 2) (n + 1)).appLE
        (stepOriginPreimage A d L n) ⊤
        (chartMap_step_le A d L (originBox A) (n + 2) (n + 1) (originOpen A d L (n + 2))
          (chartMap_le A d L (n + 2)))).hom
        (((stepIsogeny A d L (n + 1)).left.app (originOpen A d L (n + 2))).hom t) =
      originToLevel A d L (n + 2) t := by
    rw [originToLevel_eq_appLE]
    exact (chartPull_step A d L (originBox A) (n + 2) (n + 1) (originOpen A d L (n + 2))
      (chartMap_le A d L (n + 2)) t).symm
  have hmem : originToLevel A d L (n + 2) t ∈
      towerFixedRing A (originBox A) d.basis (H) (n + 2) (n + 2) ⊤ :=
    originToLevel_mem A d L (n + 2) t
  have hres := (htr n hn (n + 2) le_rfl
    (⊤ : Subring (levelRing A (originBox A) (p := p) (n + 2)))
    (fun _ _ _ => trivial)).2 (originToLevel A d L (n + 2) t) hmem
  convert hres using 1
  simp_rw [hpull]

/-- **`descendedStepTrace` preserves the canonical `K_n`-translation-closed integral rings.** -/
theorem descendedStepTrace_canFixed (n : ℕ)
    (s : Γ((arithObject A d L (n + 1)).left, stepOriginPreimage A d L n))
    (hs : ((chartMap A d L (originBox A) (n + 2) (n + 1)).appLE
        (stepOriginPreimage A d L n) ⊤
        (chartMap_step_le A d L (originBox A) (n + 2) (n + 1) (originOpen A d L (n + 2))
          (chartMap_le A d L (n + 2)))).hom s ∈ canFixed A d L (n + 2) (n + 1)) :
    originToLevel A d L (n + 2) (descendedStepTrace A d L n s) ∈ canFixed A d L (n + 2) (n + 2) := by
  rw [originToLevel_descendedStepTrace]
  let := levelAction A (originBox A) d.basis (H) (n + 2)
  have : Finite (orbitKernel A d.basis (H) (n + 2)) := kernel_finite A d.basis (H) (n + 2)
  have : Finite (deckGroup A d.basis (H) (n + 2)) := inferInstance
  exact relTrace_mem (fun g x hx => canRing_smul A d L (n + 2) g hx)
    (levelSubgroup_mono A d.basis (H) (n + 2) (Nat.le_succ (n + 1))) hs.1 _

end GaloisTraceDescent

section DescendedTraceDeriv
attribute [local instance] tangentModule
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)

/-- **Tangent-derivation trace law on `T_0(D_0)`.**
Beyond the stable depth `M`, evaluating `tangentDeriv` at `0 ∈ D_{n+2}` on
`descendedStepTrace n (stepIsogeny (n+1)^♯ t)` multiplies the derivation by `p^{16 - r}`. -/
theorem descendedStepTrace_deriv_comp_step
    (eq : L.fixingSubgroup = principalFrame A d.basis) :
    ∃ M r : ℕ, (r = 0 ↔ uniformFrames A d.basis) ∧ r ≤ 15 ∧
      ∀ n ≥ M, ∀ (x : Additive (isogenyTangent L A d 0))
        (t : Γ((arithObject A d L (n + 2)).left, originOpen A d L (n + 2))),
        tangentDeriv L (originOpen_affine A d L (n + 2)) (identity_mem_originOpen A d L (n + 2))
          (tangentLinearMap L (arithIsogeny A d L (n + 2)) x)
          (descendedStepTrace A d L n
            (((stepIsogeny A d L (n + 1)).left.app (originOpen A d L (n + 2))).hom t)) =
          (p ^ (16 - r)) •
            tangentDeriv L (originOpen_affine A d L (n + 2)) (identity_mem_originOpen A d L (n + 2))
              (tangentLinearMap L (arithIsogeny A d L (n + 2)) x) t := by
  obtain ⟨M, r, hiff, hle, hcomp⟩ := descendedStepTrace_comp_step A d L eq
  refine ⟨M, r, hiff, hle, fun n hn x t => ?_⟩
  rw [hcomp n hn t]
  change (tangentRingHom L (originOpen_affine A d L (n + 2)) (identity_mem_originOpen A d L (n + 2))
    (tangentLinearMap L (arithIsogeny A d L (n + 2)) x).toMul ((p ^ (16 - r)) • t)).snd = _
  rw [map_nsmul]
  rfl

end DescendedTraceDeriv

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
