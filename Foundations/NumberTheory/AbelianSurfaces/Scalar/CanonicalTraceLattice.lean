import Foundations.NumberTheory.AbelianSurfaces.Scalar.CanonicalChartStep

/-!
# The canonical trace tower and its lattices

* `kernelP`, `deckP`: multiplication by `p`, `K_{n+1} → K_n` on kernels and deck groups.
* `shift_power`, `deck_pChart`, `pChartHom_smul`: translating by `k` and then applying `[p]`
  equals applying `[p]` and then translating by `p k`, on `A⁴` and on the level charts. Hence
  `pChartHom_fixed`: `[p]^*` takes `K_n`-fixed functions at level `N` to `K_{n+1}`-fixed ones at
  level `N+1`.
* `relTrace_transport` (generic) and `pChartHom_relTrace_of`: once the kernel is saturated,
  `relTrace` commutes with `[p]^*`. `[p] : K_{n+3}/K_{n+2} → K_{n+2}/K_{n+1}` is onto by
  `kernel_descends` and one-to-one by saturation.
* `canRing N`: the canonical integral rings on the origin chart. At level 0 it is the translation
  hull of the origin generators of `D_0`; at level `N+1` it is the translation hull of the
  `[p]`-pullback of `canRing N`. `canFixed N n` is its `K_n`-fixed part.
  `pChart_canFixed : R_can(N,n) → R_can(N+1,n+1)`.
* `canonical_trace_spec` (from `tower_relTrace_index` and `kernel_saturated`): beyond the stable
  depth, `relTrace : R_can(N,n+1) → R_can(N,n+2)`, `relTrace = p^{16-r}` on `R_can(N,n+2)`,
  `relTrace` commutes with `[p]^*`, and `p^{16-r} R_can(N,n+2) ⊆ relTrace R_can(N,n+1)`.
* `pChart_origin`: `[p]^*` of a canonical origin section of `D_n` is the chart pullback of `v^* t`,
  and it lies in `R_can(n+1,n+1)`.
* `canLattice n`: the tangent lattice read from `R_can(n,n)` (a stalk lattice). Also
  `canLattice_zero_le : L_0 ≤ M_0` (the base of the canonical origin tower), and
  `origin_stepMulP_spec`: `stepMulP` on the origin tower is injective iff the tower is saturated
  at that step. Injectivity gives `d_{n+1} ≤ d_n`; surjectivity gives `d_n ≤ d_{n+1}`.
-/
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section KernelP
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (b : Module.Basis Betti.Index ℤ_[p] (Integral A p)) (H : Subgroup Galois)

theorem kernel_p_mem {n : ℕ} {x : Quad A} (hx : x ∈ orbitKernel A b H (n + 1)) :
    p • x ∈ orbitKernel A b H n := by
  have h := kernel_descends A b H n
  have hm : mulP (p := p) A x ∈ (orbitKernel A b H (n + 1)).map (mulP (p := p) A) := ⟨x, hx, rfl⟩
  rw [h, mulP_apply, pow_one] at hm
  exact hm

/-- Multiplication by `p`, `K_{n+1} → K_n`. -/
def kernelP (n : ℕ) : orbitKernel A b H (n + 1) →+ orbitKernel A b H n where
  toFun x := ⟨p • x.1, kernel_p_mem A b H x.2⟩
  map_zero' := Subtype.ext (smul_zero p)
  map_add' x y := Subtype.ext (smul_add p x.1 y.1)

/-- Multiplication by `p` on the deck groups, `K_{N+1} → K_N`. -/
def deckP (N : ℕ) : deckGroup A b H (N + 1) →* deckGroup A b H N :=
  AddMonoidHom.toMultiplicative (kernelP A b H N)

theorem deckP_val (N : ℕ) (k : deckGroup A b H (N + 1)) :
    (Multiplicative.toAdd (deckP A b H N k)).val = p • (Multiplicative.toAdd k).val := rfl

/-- `p` carries the depth-`n+1` level subgroup at level `N+1` into the depth-`n` one at
level `N`. -/
theorem deckP_level (N n : ℕ) {k : deckGroup A b H (N + 1)}
    (hk : k ∈ levelSubgroup A b H (N + 1) (n + 1)) :
    deckP A b H N k ∈ levelSubgroup A b H N n :=
  kernel_p_mem A b H hk

end KernelP

section Intertwine
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (H : Subgroup Galois)

/-- **Translation and multiplication by `p` on `A⁴`.** `(x + k) · p = x · p + p k`. -/
theorem shift_power (N : ℕ) (k : orbitKernel A d.basis H (N + 1)) :
    shiftOver A d H (N + 1) k ≫ (𝟙 (totalObject A)) ^ p =
      ((𝟙 (totalObject A)) ^ p) ≫ shiftOver A d H N (kernelP A d.basis H N k) := by
  apply (sourceCoords A (totalObject A)).injective
  rw [MonObj.comp_pow, Category.comp_id, coords_power,
    ← Category.id_comp (shiftOver A d H (N + 1) k), read_shift, read_shift, coords_power]
  change p • (sourceCoords A (totalObject A) (𝟙 _) + restrictFour A (testBase _) k.val) =
    p • sourceCoords A (totalObject A) (𝟙 _) + restrictFour A (testBase _) (p • k.val)
  rw [smul_add, map_nsmul]

theorem totalMove_power (N : ℕ) (k : orbitKernel A d.basis H (N + 1)) :
    totalMove A d.basis H (N + 1) k ≫ ((𝟙 (totalObject A)) ^ p).left =
      ((𝟙 (totalObject A)) ^ p).left ≫ totalMove A d.basis H N (kernelP A d.basis H N k) :=
  congrArg (fun f => f.left) (shift_power A d H N k)

end Intertwine

section TraceTransport
variable {T T' B B' : Type*} [Group T] [Group T'] [CommRing B] [CommRing B']
  [MulSemiringAction T B] [MulSemiringAction T' B']

/-- **Transport of relative traces.** Let `f : B → B'` intertwine `π : T' → T`
(`f (π g • x) = g • f x`), with `π K₁ ⊆ K`, `π K₁' ⊆ K'`, and suppose `π` induces a
bijection `K₁ ⧸ K₁' ≃ K ⧸ K'`. Then `f` carries the relative trace for `K' ≤ K` to the
relative trace for `K₁' ≤ K₁`. -/
theorem relTrace_transport {K' K : Subgroup T} {K₁' K₁ : Subgroup T'}
    [Finite (K ⧸ K'.subgroupOf K)] [Finite (K₁ ⧸ K₁'.subgroupOf K₁)]
    (f : B →+ B') (π : T' →* T) (hf : ∀ g x, f (π g • x) = g • f x)
    (hle : K' ≤ K) (hle₁ : K₁' ≤ K₁) (hK : ∀ g ∈ K₁, π g ∈ K) (hK' : ∀ g ∈ K₁', π g ∈ K')
    (hinj : ∀ a ∈ K₁, ∀ b ∈ K₁, π (a⁻¹ * b) ∈ K' → a⁻¹ * b ∈ K₁')
    (hsurj : ∀ c ∈ K, ∃ a ∈ K₁, π a = c)
    (x : B) (hx : ∀ k ∈ K', k • x = x) :
    f (relTrace hle x hx) =
      relTrace hle₁ (f x) (fun k hk => by rw [← hf, hx _ (hK' k hk)]) := by
  classical
  let := Fintype.ofFinite (K ⧸ K'.subgroupOf K)
  let := Fintype.ofFinite (K₁ ⧸ K₁'.subgroupOf K₁)
  rw [relTrace_eq, relTrace_eq, map_sum]
  let φ : K₁ →* K := (π.comp K₁.subtype).codRestrict K (fun a => hK a a.2)
  let Φ : K₁ ⧸ K₁'.subgroupOf K₁ → K ⧸ K'.subgroupOf K :=
    Quotient.map' φ (fun a b hab => by
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      have h := hK' _ hab
      rw [← map_inv, ← map_mul]
      exact h)
  have hΦ : Function.Bijective Φ := by
    constructor
    · intro q₁ q₂ h
      induction q₁ using QuotientGroup.induction_on with
      | H a =>
      induction q₂ using QuotientGroup.induction_on with
      | H b =>
      have h' : (QuotientGroup.mk (φ a) : K ⧸ K'.subgroupOf K) = QuotientGroup.mk (φ b) := h
      rw [QuotientGroup.eq] at h' ⊢
      have hm : π ((a : T')⁻¹ * b) ∈ K' := by
        rw [map_mul, map_inv]; exact h'
      exact hinj a a.2 b b.2 hm
    · intro q
      induction q using QuotientGroup.induction_on with
      | H c =>
      obtain ⟨a, ha, hac⟩ := hsurj c c.2
      exact ⟨QuotientGroup.mk ⟨a, ha⟩, congrArg QuotientGroup.mk (Subtype.ext hac)⟩
  refine (Fintype.sum_bijective Φ hΦ _ _ fun q₁ => ?_).symm
  induction q₁ using QuotientGroup.induction_on with
  | H a =>
  change (a : T') • f x = f ((π a) • x)
  rw [hf]

end TraceTransport

section ChartIntertwine
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (H : Subgroup Galois) (U : QBox A)

/-- **Translation and `[p]` on the level charts.** -/
theorem deck_pChart (N : ℕ) (g : orbitKernel A d.basis H (N + 1)) :
    (onFour A d.basis H (N + 1) (pre_stable (p := p) A (N + 1) (extendBox A U).val) g).left ≫
        pChart A U N =
      pChart A U N ≫ (onFour A d.basis H N (pre_stable (p := p) A N (extendBox A U).val)
        (kernelP A d.basis H N g)).left := by
  apply (cancel_mono (rationalEnter A U (p ^ N))).mp
  simp only [Category.assoc]
  rw [pChart_enter, ← Category.assoc, translate_enter, Category.assoc, totalMove_power,
    ← Category.assoc, ← pChart_enter, Category.assoc, translate_enter]

attribute [local instance] levelAction

/-- The `[p]`-pullback between level rings. -/
abbrev pChartHom (N : ℕ) : levelRing A U (p := p) N →+* levelRing A U (p := p) (N + 1) :=
  (pChart A U N).appTop.hom

/-- **`[p]^*` intertwines the deck actions through `p : K_{N+1} → K_N`.** -/
theorem pChartHom_smul (N : ℕ) (k : deckGroup A d.basis H (N + 1)) (x : levelRing A U (p := p) N) :
    pChartHom A U N (deckP A d.basis H N k • x) = k • pChartHom A U N x := by
  change ((onFour A d.basis H N
      (pre_stable (p := p) A N (extendBox A U).val) (kernelP A d.basis H N
        (Multiplicative.toAdd k))).left.appTop ≫ (pChart A U N).appTop).hom x =
    ((pChart A U N).appTop ≫ (onFour A d.basis H (N + 1)
      (pre_stable (p := p) A (N + 1) (extendBox A U).val)
      (Multiplicative.toAdd k)).left.appTop).hom x
  rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, deck_pChart]
  rfl

/-- **`[p]^*` carries `K_n`-fixed functions at level `N` to `K_{n+1}`-fixed ones at
level `N+1`.** -/
theorem pChartHom_fixed (N n : ℕ) {x : levelRing A U (p := p) N}
    (hx : ∀ k ∈ levelSubgroup A d.basis H N n, k • x = x) :
    ∀ k ∈ levelSubgroup A d.basis H (N + 1) (n + 1), k • pChartHom A U N x = pChartHom A U N x :=
  fun k hk => by rw [← pChartHom_smul, hx _ (deckP_level A d.basis H N n hk)]


/-- **`relTrace` commutes with `[p]^*`** whenever the depth-`n+3` kernel is saturated:
the trace over `K_{n+2} ⧸ K_{n+1}` at level `N`, pulled back along `[p]`, is the trace over
`K_{n+3} ⧸ K_{n+2}` at level `N+1`. `[p] : K_{n+3} ⧸ K_{n+2} → K_{n+2} ⧸ K_{n+1}` is onto by
`kernel_descends` and one-to-one by saturation. -/
theorem pChartHom_relTrace_of (N n : ℕ) (hN : n + 3 ≤ N + 1)
    (hsat : ∀ y ∈ orbitKernel A d.basis H (n + 3), p • y ∈ orbitKernel A d.basis H (n + 1) →
      y ∈ orbitKernel A d.basis H (n + 2))
    (x : levelRing A U (p := p) N) (hx : ∀ k ∈ levelSubgroup A d.basis H N (n + 1), k • x = x) :
    pChartHom A U N (relTrace (levelSubgroup_mono A d.basis H N (Nat.le_succ (n + 1))) x hx) =
      relTrace (levelSubgroup_mono A d.basis H (N + 1) (Nat.le_succ (n + 2))) (pChartHom A U N x)
        (pChartHom_fixed A d H U N (n + 1) hx) := by
  refine relTrace_transport (pChartHom A U N).toAddMonoidHom (deckP A d.basis H N)
    (fun g y => pChartHom_smul A d H U N g y) _ _
    (fun g hg => deckP_level A d.basis H N (n + 2) hg)
    (fun g hg => deckP_level A d.basis H N (n + 1) hg) (fun a ha b hb hab => ?_)
    (fun c hc => ?_) x hx
  · have hy : (Multiplicative.toAdd (a⁻¹ * b)).val ∈ orbitKernel A d.basis H (n + 3) :=
      (levelSubgroup A d.basis H (N + 1) (n + 3)).mul_mem
        ((levelSubgroup A d.basis H (N + 1) (n + 3)).inv_mem ha) hb
    exact hsat _ hy hab
  · have h := kernel_descends A d.basis H (n + 2)
    have hc' : (Multiplicative.toAdd c).val ∈
        (orbitKernel A d.basis H (n + 3)).map (mulP (p := p) A) := by rw [h]; exact hc
    obtain ⟨y, hy, hyc⟩ := hc'
    rw [mulP_apply, pow_one] at hyc
    refine ⟨Multiplicative.ofAdd ⟨y, kernel_mono A d.basis H hN hy⟩, hy, ?_⟩
    apply Multiplicative.toAdd.injective
    exact Subtype.ext hyc

end ChartIntertwine

section CanonicalRing
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)

local notation "H" => L.fixingSubgroup

attribute [local instance] levelAction

/-- **The canonical integral rings on the origin chart.** At level `0`: the translation hull
of the origin generators of `D_0`. At level `N+1`: the `K_{N+1}`-translation hull of the
`[p]`-pullback of the level-`N` ring. -/
def canRing : (N : ℕ) → Subring (levelRing A (originBox A) (p := p) N)
  | 0 => stableHull (T := deckGroup A d.basis (H) 0)
      (originToLevel A d L 0 '' (originGens A d L : Set Γ((arithObject A d L 0).left, originOpen A d L 0)))
  | N + 1 => stableHull (T := deckGroup A d.basis (H) (N + 1))
      (pChartHom A (originBox A) N '' (canRing N : Set (levelRing A (originBox A) (p := p) N)))

/-- **The depth-`n` canonical fixed ring at level `N`.** -/
abbrev canFixed (N n : ℕ) : Subring (levelRing A (originBox A) (p := p) N) :=
  towerFixedRing A (originBox A) d.basis (H) N n (canRing A d L N)

/-- The canonical rings are translation closed. -/
theorem canRing_smul (N : ℕ) (g : deckGroup A d.basis (H) N) {x : levelRing A (originBox A) (p := p) N}
    (hx : x ∈ canRing A d L N) : g • x ∈ canRing A d L N := by
  cases N with
  | zero => exact stableHull_smul_mem _ g hx
  | succ N => exact stableHull_smul_mem _ g hx

/-- The origin generators of `D_0` lie in the canonical ring, `K_0`-fixed. -/
theorem originGens_mem_canFixed (s : Γ((arithObject A d L 0).left, originOpen A d L 0))
    (hs : s ∈ originGens A d L) : originToLevel A d L 0 s ∈ canFixed A d L 0 0 :=
  ⟨subset_stableHull _ ⟨s, hs, rfl⟩, (originToLevel_mem A d L 0 s).2⟩

/-- **`[p]^*` maps the canonical fixed rings forward:** `R_can(N,n) → R_can(N+1,n+1)`. -/
theorem pChart_canFixed (N n : ℕ) {x : levelRing A (originBox A) (p := p) N}
    (hx : x ∈ canFixed A d L N n) : pChartHom A (originBox A) N x ∈ canFixed A d L (N + 1) (n + 1) :=
  ⟨subset_stableHull _ ⟨x, hx.1, rfl⟩, pChartHom_fixed A d (H) (originBox A) N n hx.2⟩

/-- `tower_relTrace_index` for any frame equal to the principal frame. -/
theorem tower_relTrace_index_of (H' : Subgroup Galois) (hH : H' = principalFrame A d.basis)
    (U : QBox A) :
    ∃ M r : ℕ, (r = 0 ↔ uniformFrames A d.basis) ∧ r ≤ 15 ∧
      ∀ n ≥ M, ∀ N, n + 2 ≤ N → ∀ R : Subring (levelRing A U (p := p) N),
        (∀ g : deckGroup A d.basis H' N, ∀ x ∈ R, g • x ∈ R) →
        (∀ x (hx : x ∈ towerFixedRing A U d.basis H' N (n + 1) R),
          relTrace (levelSubgroup_mono A d.basis _ N (Nat.le_succ (n + 1))) x hx.2 ∈
            towerFixedRing A U d.basis H' N (n + 2) R) ∧
        (∀ x (hx : x ∈ towerFixedRing A U d.basis H' N (n + 2) R),
          relTrace (levelSubgroup_mono A d.basis _ N (Nat.le_succ (n + 1))) x
              (fun k hk => hx.2 k (levelSubgroup_mono A d.basis _ N (Nat.le_succ (n + 1)) hk)) =
            p ^ (16 - r) • x) := by
  subst hH
  exact tower_relTrace_index A U d

/-- `kernel_saturated` for any frame equal to the principal frame. -/
theorem kernel_saturated_of (H' : Subgroup Galois) (hH : H' = principalFrame A d.basis) :
    ∃ M : ℕ, ∀ n ≥ M, ∀ y ∈ orbitKernel A d.basis H' (n + 3),
      p • y ∈ orbitKernel A d.basis H' (n + 1) → y ∈ orbitKernel A d.basis H' (n + 2) := by
  subst hH
  obtain ⟨M, -, -, -, h⟩ := kernel_saturated A d
  exact ⟨M, fun n hn => (h n hn).2⟩

/-- **The canonical trace tower.** Beyond the stable depth `M`, for `n + 2 ≤ N`:
* `relTrace : R_can(N, n+1) → R_can(N, n+2)`;
* `relTrace = p^{16-r}` on `R_can(N, n+2)`;
* `relTrace` commutes with `[p]^* : R_can(N, ·) → R_can(N+1, ·+1)`;
* consequently `p^{16-r} · R_can(N, n+2) ⊆ relTrace (R_can(N, n+1)) ⊆ R_can(N, n+2)`. -/
theorem canonical_trace_spec (eq : L.fixingSubgroup = principalFrame A d.basis) :
    ∃ M r : ℕ, (r = 0 ↔ uniformFrames A d.basis) ∧ r ≤ 15 ∧ ∀ n ≥ M, ∀ N, n + 2 ≤ N →
      (∀ x (hx : x ∈ canFixed A d L N (n + 1)),
        relTrace (levelSubgroup_mono A d.basis (H) N (Nat.le_succ (n + 1))) x hx.2 ∈
          canFixed A d L N (n + 2)) ∧
      (∀ x (hx : x ∈ canFixed A d L N (n + 2)),
        relTrace (levelSubgroup_mono A d.basis (H) N (Nat.le_succ (n + 1))) x
            (fun k hk => hx.2 k (levelSubgroup_mono A d.basis (H) N (Nat.le_succ (n + 1)) hk)) =
          p ^ (16 - r) • x) ∧
      (∀ x (hx : x ∈ canFixed A d L N (n + 1)),
        pChartHom A (originBox A) N
            (relTrace (levelSubgroup_mono A d.basis (H) N (Nat.le_succ (n + 1))) x hx.2) =
          relTrace (levelSubgroup_mono A d.basis (H) (N + 1) (Nat.le_succ (n + 2)))
            (pChartHom A (originBox A) N x) (pChartHom_fixed A d (H) (originBox A) N (n + 1) hx.2)) ∧
      (∀ x ∈ canFixed A d L N (n + 2), ∃ y, ∃ hy : y ∈ canFixed A d L N (n + 1),
        relTrace (levelSubgroup_mono A d.basis (H) N (Nat.le_succ (n + 1))) y hy.2 =
          p ^ (16 - r) • x) := by
  obtain ⟨M₁, r, hiff, hle, htr⟩ := tower_relTrace_index_of A d (H) eq (originBox A)
  obtain ⟨M₂, hsat⟩ := kernel_saturated_of A d (H) eq
  refine ⟨max M₁ M₂, r, hiff, hle, fun n hn N hN => ?_⟩
  obtain ⟨h1, h2⟩ := htr n (le_of_max_le_left hn) N hN (canRing A d L N)
    (fun g x hx => canRing_smul A d L N g hx)
  refine ⟨h1, h2, fun x hx => pChartHom_relTrace_of A d (H) (originBox A) N n (by omega)
    (hsat n (le_of_max_le_right hn)) x hx.2, fun x hx => ?_⟩
  exact ⟨x, ⟨hx.1, fun k hk => hx.2 k (levelSubgroup_mono A d.basis (H) N
    (Nat.le_succ (n + 1)) hk)⟩, h2 x hx⟩

theorem chartMap_back_le (n : ℕ) (v : arithObject A d L (n + 1) ⟶ arithObject A d L n)
    (hv : stepIsogeny A d L n ≫ v = (𝟙 (arithObject A d L n)) ^ p) :
    (⊤ : (rationalSpace A (originBox A) (p ^ (n + 1))).Opens) ≤
      chartMap A d L (originBox A) (n + 1) (n + 1) ⁻¹ᵁ (v.left ⁻¹ᵁ originOpen A d L n) :=
  fun x _ => by
    change (chartMap A d L (originBox A) (n + 1) (n + 1) ≫ v.left) x ∈ originOpen A d L n
    rw [chartMap_back A d L (originBox A) n n v hv, Scheme.Hom.comp_apply]
    exact chartMap_le A d L n (show pChart A (originBox A) n x ∈ ⊤ from trivial)

/-- **`[p]^*` on canonical origin sections.** For a back map `v` (`stepIsogeny n ≫ v = [p]`)
and a section `t` of `D_n`'s origin chart whose chart function lies in `R_can(n, n)`, the
`[p]`-pullback of that chart function is the chart pullback of `v^* t` and lies in
`R_can(n+1, n+1)`. -/
theorem pChart_origin (n : ℕ) (v : arithObject A d L (n + 1) ⟶ arithObject A d L n)
    (hv : stepIsogeny A d L n ≫ v = (𝟙 (arithObject A d L n)) ^ p)
    (t : Γ((arithObject A d L n).left, originOpen A d L n))
    (ht : originToLevel A d L n t ∈ canFixed A d L n n) :
    pChartHom A (originBox A) n (originToLevel A d L n t) =
        ((chartMap A d L (originBox A) (n + 1) (n + 1)).appLE (v.left ⁻¹ᵁ originOpen A d L n) ⊤
          (chartMap_back_le A d L n v hv)).hom ((v.left.app (originOpen A d L n)).hom t) ∧
      pChartHom A (originBox A) n (originToLevel A d L n t) ∈ canFixed A d L (n + 1) (n + 1) := by
  refine ⟨?_, pChart_canFixed A d L n n ht⟩
  rw [originToLevel_eq_appLE]
  exact (pChart_pull A d L (originBox A) n n v hv _ (chartMap_le A d L n)
    (chartMap_back_le A d L n v hv) t).1

/-- The canonical sections of `D_n`'s origin chart: those whose chart function lies in the
canonical depth-`n` fixed ring at level `n`. -/
def canSections (n : ℕ) : Subring (arithRing A d L n (originBox A)) :=
  (canFixed A d L n n).comap ((geoRing A d L n (originBox A)).subtype.comp
    (arithRing A d L n (originBox A)).subtype)

/-- **The canonical tangent lattice** `L_n ⊆ T_0(D_n)`, read from `R_can(n, n)` through the
origin chart (`originLattice`, i.e. `stalkDeriv` of germs). -/
def canLattice (n : ℕ) : AddSubgroup (Additive (tangent (closedPoint L) (arithObject A d L n))) :=
  originLattice A d L n (canSections A d L n)

theorem canLattice_eq_stalkLattice (n : ℕ) :
    canLattice A d L n = stalkLattice L (arithObject A d L n)
      ((fun r => ((arithObject A d L n).left.presheaf.germ (originOpen A d L n)
          (identityPoint L (arithObject A d L n)) (identity_mem_originOpen A d L n)).hom
        ((originSections A d L n).inv.hom r)) ''
        (canSections A d L n : Set (arithRing A d L n (originBox A)))) :=
  originLattice_eq_stalkLattice A d L n _

/-- **`L_0` sits in the base of the canonical origin tower.** -/
theorem canLattice_zero_le [NumberField L] (eq : L.fixingSubgroup = principalFrame A d.basis) :
    canLattice A d L 0 ≤ originTowerLattice A d L 0 := by
  rw [originTowerLattice_zero A d L eq]
  intro x hx s hs
  have hr : (originSections A d L 0).hom.hom s ∈ canSections A d L 0 :=
    originGens_mem_canFixed A d L s hs
  have h := (mem_originLattice A d L 0 _ x).mp hx _ hr
  rwa [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply] at h

set_option backward.isDefEq.respectTransparency true
set_option backward.defeqAttrib.useBackward false

theorem origin_p_bound [NumberField L] (eq : L.fixingSubgroup = principalFrame A d.basis) :
    ∀ n, ∀ x ∈ originTowerLattice A d L (n + 1), p • x ∈ originTowerLattice A d L n := by
  obtain ⟨-, -, step, -, -⟩ := origin_tower_spec A d L eq
  exact fun n x hx => step n ((mem_smulSubgroup p _ _).mpr ⟨x, hx, rfl⟩)

/-- **Step stabilization on the canonical origin tower.** `stepMulP : M_{n+2}/M_{n+1} → M_{n+1}/M_n`
is injective exactly when `M_{n+2} ∩ p⁻¹ M_n = M_{n+1}`; injectivity forces
`d_{n+1} ≤ d_n` and surjectivity forces `d_n ≤ d_{n+1}`. -/
theorem origin_stepMulP_spec [NumberField L] (eq : L.fixingSubgroup = principalFrame A d.basis)
    (n : ℕ) :
    (Function.Injective (stepMulP p (originTowerLattice A d L) (origin_p_bound A d L eq) n) ↔
        ∀ x ∈ originTowerLattice A d L (n + 2), p • x ∈ originTowerLattice A d L n →
          x ∈ originTowerLattice A d L (n + 1)) ∧
      (Function.Injective (stepMulP p (originTowerLattice A d L) (origin_p_bound A d L eq) n) →
        originStepExp A d L (n + 1) ≤ originStepExp A d L n) ∧
      (Function.Surjective (stepMulP p (originTowerLattice A d L) (origin_p_bound A d L eq) n) →
        originStepExp A d L n ≤ originStepExp A d L (n + 1)) := by
  obtain ⟨-, -, -, -, bal⟩ := origin_tower_spec A d L eq
  obtain ⟨h1, -, -⟩ := origin_exponent_spec A d L eq n
  obtain ⟨h2, -, -⟩ := origin_exponent_spec A d L eq (n + 1)
  have hf2 := (bal (n + 1)).1
  rw [show n + 1 + 1 = n + 2 from rfl] at h2 hf2
  refine ⟨stepMulP_injective_iff p _ _ n, fun hinj => ?_, fun hsurj => ?_⟩
  · exact step_exp_le_of_injective p (originTowerLattice A d L) (origin_p_bound A d L eq) n
      (originStepExp A d L n) (originStepExp A d L (n + 1)) h1 h2 (bal n).1 hinj
  · exact step_exp_le_of_surjective p (originTowerLattice A d L) (origin_p_bound A d L eq) n
      (originStepExp A d L n) (originStepExp A d L (n + 1)) h1 h2 hf2 hsurj

end CanonicalRing
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
