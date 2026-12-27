/- Ravel Project, various models
**Raynaud–Tate kernel module, Weil-purity determinants, and the local `p`-divisible dimension sum**
(Piece 2.2 of the Raynaud–Weil balance).

1. `tateQuotient_finrank`: `T_p(Y_m)` is a free `ℤ_p`-module of rank `16`. It is squeezed between
   `T_p(A⁴)` and itself by the injective maps `T_p(projectOrbit m)` and `T_p(reverseOrbit m)`,
   whose kernels are killed by `p ^ m` (`tateMap_injective_of_ker`).
   `tateKernel_basis`: via `tate_exact_splits` and `carrier_rank`, the kernel Tate module
   `T_p(G_m) = tateKernelSubmodule A d m` is free of rank `16 - r`.
2. `tateKernel_galois_stable`: `T_p(G_m)` is stable under the `principalFrame` action on `T_p(Y_m)`;
   `detCharKernel : H →* ℤ_pˣ` is its determinant character, computed by any basis
   (`detCharKernel_indep_basis`).
3. `det_restrict_norm_sq_eq_pow`: if every complex root `λ` of `T.charpoly.map φ` has `‖λ‖ ^ 2 = q`,
   then `‖φ (det (T|_W))‖ ^ 2 = q ^ dim W` for every `T`-invariant subspace `W`; the proof uses
   `charpoly_restrict_dvd` (block upper-triangular form). `det_restrict_pi4_norm_sq_eq_pow` is the
   same statement for the diagonal action on `Fin 4 → V`, using `diagEnd_charpoly`
   (`(diag T).charpoly = T.charpoly ^ n`).
4. `pdiv_dim_step_exp`: the primes `v ∣ p` have local `p`-quotient cards `p ^ f_v` with
   `∑ f_v = [F : ℚ]`, so stabilized step exponents `e_v = dim_v * f_v` sum to
   `d_∞ = ∑ dim_v * f_v`, which is `h * [F : ℚ]` when every `dim_v = h`.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TateModuleSplitting
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralFormalBaseChange
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TowerHeightStabilization
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti
open scoped CategoryTheory.MonObj
noncomputable section

section TateRank
variable {p : ℕ} [Fact p.Prime]

/-- `T_p(f)` is injective when the kernel of `f` is killed by `p ^ n`. -/
theorem tateMap_injective_of_ker {M N : Type*} [AddCommGroup M] [AddCommGroup N] (f : M →+ N)
    (n : ℕ) (hker : ∀ x, f x = 0 → p ^ n • x = 0) :
    Function.Injective (tateMap (p := p) f) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  apply Subtype.ext; funext k
  have hk : f (x.1 (k + n)) = 0 := congrArg (fun z => z.1 (k + n)) hx
  rw [← Tate.drop x n k, hker _ hk]
  rfl

/-- `T_p(J → M) ≃ J → T_p(M)`. -/
def tatePiEquiv (J M : Type*) [AddCommGroup M] :
    Tate.ModuleAt p (J → M) ≃ₗ[ℤ_[p]] (J → Tate.ModuleAt p M) where
  toFun x i := ⟨fun k => x.1 k i, congrFun x.2.1 i, fun k => congrFun (x.2.2 k) i⟩
  invFun y := ⟨fun k i => (y i).1 k, funext fun i => (y i).2.1,
    fun k => funext fun i => (y i).2.2 k⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end TateRank

section TateQuotientRank
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "K" => orbitKernel A d.basis (H)
local notation "Y" => orbitQuotient A d.basis (H)
local notation "Q" => projectOrbit A d.basis (H)
local notation "O" => ℤ_[p]

/-- The rank-`16` basis of `T_p(A⁴) = T_p(Quad A)` from the first-level basis. -/
def quadTateBasis : Module.Basis (Σ _ : Index, Index) O (Tate.ModuleAt p (Quad A)) :=
  (Pi.basis fun _ : Index => d.basis).map (tatePiEquiv (p := p) Index (Points A)).symm

include d in
theorem quadTate_finrank : Module.finrank O (Tate.ModuleAt p (Quad A)) = 16 := by
  rw [Module.finrank_eq_card_basis (quadTateBasis A d)]
  simp [Index]

/-- `T_p(projectOrbit m) : T_p(A⁴) → T_p(Y_m)` is injective (kernel `K_m` is killed by `p ^ m`). -/
theorem tateProject_injective (m : ℕ) : Function.Injective (tateMap (p := p) ((Q) m)) :=
  tateMap_injective_of_ker _ m fun u hu =>
    orbit_killed A d.basis (H) m u ((project_zero A d.basis (H) m u).mp hu)

/-- `T_p(reverseOrbit m) : T_p(Y_m) → T_p(A⁴)` is injective. -/
theorem tateReverse_injective (m : ℕ) :
    Function.Injective (tateMap (p := p) (reverseOrbit A d.basis (H) m)) := by
  refine tateMap_injective_of_ker _ m fun z hz => ?_
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective ((K) m) z
  change p ^ m • u = 0 at hz
  change p ^ m • (Q) m u = 0
  rw [← map_nsmul, hz, map_zero]

/-- `T_p(Y_m)` is isomorphic to a submodule of `T_p(A⁴)`. -/
def tateQuotientRangeEquiv (m : ℕ) :
    Tate.ModuleAt p ((Y) m) ≃ₗ[O]
      LinearMap.range (tateMap (p := p) (reverseOrbit A d.basis (H) m)) :=
  LinearEquiv.ofInjective _ (tateReverse_injective A d m)

/-- A `ℤ_p`-basis of `T_p(Y_m)`, through its image in `T_p(A⁴)` (`Submodule.basisOfPid`). -/
def tateQuotientPidBasis (m : ℕ) :
    Σ n, Module.Basis (Fin n) O (Tate.ModuleAt p ((Y) m)) :=
  ⟨(Submodule.basisOfPid (quadTateBasis A d)
      (LinearMap.range (tateMap (p := p) (reverseOrbit A d.basis (H) m)))).1,
    (Submodule.basisOfPid (quadTateBasis A d)
      (LinearMap.range (tateMap (p := p) (reverseOrbit A d.basis (H) m)))).2.map
      (tateQuotientRangeEquiv A d m).symm⟩

instance tateQuotient_free (m : ℕ) : Module.Free O (Tate.ModuleAt p ((Y) m)) :=
  Module.Free.of_basis (tateQuotientPidBasis A d m).2

instance tateQuotient_finite (m : ℕ) : Module.Finite O (Tate.ModuleAt p ((Y) m)) :=
  Module.Finite.of_basis (tateQuotientPidBasis A d m).2

/-- **`T_p(Y_m)` is free of rank `16` over `ℤ_p`.** -/
theorem tateQuotient_finrank (m : ℕ) : Module.finrank O (Tate.ModuleAt p ((Y) m)) = 16 := by
  have : Module.Free O (Tate.ModuleAt p (Quad A)) := Module.Free.of_basis (quadTateBasis A d)
  have : Module.Finite O (Tate.ModuleAt p (Quad A)) := Module.Finite.of_basis (quadTateBasis A d)
  apply le_antisymm
  · rw [← quadTate_finrank A d]
    exact LinearMap.finrank_le_finrank_of_injective (tateReverse_injective A d m)
  · rw [← quadTate_finrank A d]
    exact LinearMap.finrank_le_finrank_of_injective (tateProject_injective A d m)

theorem tateQuotient_basis (m : ℕ) :
    Nonempty (Module.Basis (Fin 16) O (Tate.ModuleAt p ((Y) m))) :=
  ⟨Module.finBasisOfFinrankEq O _ (tateQuotient_finrank A d m)⟩

instance tateKernel_free (m : ℕ) : Module.Free O (tateKernelSubmodule A d m) := inferInstance

instance tateKernel_finite (m : ℕ) : Module.Finite O (tateKernelSubmodule A d m) := inferInstance

/-- **The kernel Tate module `T_p(G_m)` is free of rank `16 - r`** where `r` is the carrier rank. -/
theorem tateKernel_basis :
    let r := carrierRank A d
    ∃ M : ℕ, (r = 0 ↔ uniformFrames A d.basis) ∧ (r = 0 ∨ 3 ≤ r) ∧ r ≤ 15 ∧
      (∀ m ≥ M, ∀ k, lossCount A d m k = p ^ (r * k)) ∧
      ∀ m : ℕ, Module.finrank O (tateKernelSubmodule A d m) = 16 - r ∧
        Nonempty (Module.Basis (Fin (16 - r)) O (tateKernelSubmodule A d m)) := by
  obtain ⟨M, r, hiff, halt, hle, hloss, -, ⟨b⟩, -⟩ := carrier_rank A d
  have : Module.Free O (StableTate A d) := Module.Free.of_basis b
  have : Module.Finite O (StableTate A d) := Module.Finite.of_basis b
  have hr : carrierRank A d = r := by
    rw [carrierRank, Module.finrank_eq_card_basis b, Fintype.card_fin]
  dsimp only
  rw [hr]
  refine ⟨M, hiff, halt, hle, hloss, fun m => ?_⟩
  obtain ⟨-, -, ⟨e⟩⟩ := tate_exact_splits A d m
  have hsum := e.finrank_eq
  rw [Module.finrank_prod, tateQuotient_finrank, Module.finrank_eq_card_basis b,
    Fintype.card_fin] at hsum
  have hk : Module.finrank O (tateKernelSubmodule A d m) = 16 - r := by omega
  exact ⟨hk, ⟨Module.finBasisOfFinrankEq O _ hk⟩⟩

end TateQuotientRank

section TateKernelGalois
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "K" => orbitKernel A d.basis (H)
local notation "Y" => orbitQuotient A d.basis (H)
local notation "O" => ℤ_[p]

/-- The `principalFrame` action on `T_p(Y_m)`. -/
def tateQuotientAction (m : ℕ) : H →* Module.End O (Tate.ModuleAt p ((Y) m)) :=
  Tate.action p (quotientAction A d.basis (H) m)

/-- The kernel of `stableProjection m` is `H`-stable (the eventual kernel is `H`-stable). -/
theorem stableProjection_galois_zero (m : ℕ) (g : H) (z : (Y) m)
    (hz : stableProjection A d m z = 0) :
    stableProjection A d m (quotientAction A d.basis (H) m g z) = 0 := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective ((K) m) z
  change stableRead A d u = 0 at hz
  change stableRead A d (diagonalAction A g.val u) = 0
  rw [stable_zero] at hz ⊢
  obtain ⟨n, hn⟩ := hz
  exact ⟨n, orbit_stable A d.basis (H) n g u hn⟩

/-- **`T_p(G_m)` is stable under the `principalFrame` Galois action.** -/
theorem tateKernel_galois_stable (m : ℕ) (g : H) {x : Tate.ModuleAt p ((Y) m)}
    (hx : x ∈ tateKernelSubmodule A d m) :
    tateQuotientAction A d m g x ∈ tateKernelSubmodule A d m := by
  change tateStableProj A d m _ = 0
  apply Subtype.ext; funext k
  exact stableProjection_galois_zero A d m g _ (congrArg (fun z => z.1 k) hx)

/-- The `principalFrame` action restricted to the kernel Tate module `T_p(G_m)`. -/
def kernelGaloisAction (m : ℕ) : H →* Module.End O (tateKernelSubmodule A d m) where
  toFun g := (tateQuotientAction A d m g).restrict fun _ hx => tateKernel_galois_stable A d m g hx
  map_one' := by
    apply LinearMap.ext; intro x; apply Subtype.ext
    change tateQuotientAction A d m 1 x.1 = x.1
    rw [map_one]; rfl
  map_mul' g h := by
    apply LinearMap.ext; intro x; apply Subtype.ext
    change tateQuotientAction A d m (g * h) x.1 =
      tateQuotientAction A d m g (tateQuotientAction A d m h x.1)
    rw [map_mul]; rfl

theorem kernelGaloisAction_apply (m : ℕ) (g : H) (x : tateKernelSubmodule A d m) :
    (kernelGaloisAction A d m g x : Tate.ModuleAt p ((Y) m)) = tateQuotientAction A d m g x :=
  rfl

/-- **The determinant character of the kernel Tate module** `det T_p(G_m) : H →* ℤ_pˣ`. -/
def detCharKernel (m : ℕ) : H →* Oˣ :=
  (LinearMap.det.comp (kernelGaloisAction A d m)).toHomUnits

theorem detCharKernel_val (m : ℕ) (g : H) :
    (detCharKernel A d m g : O) = LinearMap.det (kernelGaloisAction A d m g) := rfl

/-- **Basis independence of `detCharKernel`**: every `ℤ_p`-basis of `T_p(G_m)` computes it. -/
theorem detCharKernel_indep_basis (m : ℕ) {J : Type*} [Fintype J] [DecidableEq J]
    (b : Module.Basis J O (tateKernelSubmodule A d m)) (g : H) :
    (detCharKernel A d m g : O) = (LinearMap.toMatrix b b (kernelGaloisAction A d m g)).det := by
  rw [detCharKernel_val, LinearMap.det_toMatrix]

theorem detCharKernel_basis_eq (m : ℕ) {J J' : Type*} [Fintype J] [DecidableEq J] [Fintype J']
    [DecidableEq J'] (b : Module.Basis J O (tateKernelSubmodule A d m))
    (b' : Module.Basis J' O (tateKernelSubmodule A d m)) (g : H) :
    (LinearMap.toMatrix b b (kernelGaloisAction A d m g)).det =
      (LinearMap.toMatrix b' b' (kernelGaloisAction A d m g)).det := by
  rw [← detCharKernel_indep_basis A d m b, ← detCharKernel_indep_basis A d m b']

/-- **Kernel Tate module package**: free of rank `16 - r`, Galois-stable, with a
basis-independent determinant character computed by any rank-`(16 - r)` basis. -/
theorem tateKernel_rank_detChar :
    let r := carrierRank A d
    (r = 0 ↔ uniformFrames A d.basis) ∧ r ≤ 15 ∧
      ∀ m : ℕ, ∃ b : Module.Basis (Fin (16 - r)) O (tateKernelSubmodule A d m),
        ∀ g : H, (detCharKernel A d m g : O) =
          (LinearMap.toMatrix b b (kernelGaloisAction A d m g)).det := by
  obtain ⟨-, hiff, -, hle, -, hb⟩ := tateKernel_basis A d
  refine ⟨hiff, hle, fun m => ?_⟩
  obtain ⟨b⟩ := (hb m).2
  exact ⟨b, detCharKernel_indep_basis A d m b⟩

end TateKernelGalois

section WeilPurity

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem charpoly_restrict_dvd (T : V →ₗ[K] V) (W : Submodule K V) (hW : ∀ x ∈ W, T x ∈ W) :
    (T.restrict hW).charpoly ∣ T.charpoly := by
  classical
  obtain ⟨W', hc⟩ := W.exists_isCompl
  let e : (W × W') ≃ₗ[K] V := Submodule.prodEquivOfIsCompl W W' hc
  let ψ : Module.End K (W × W') := e.symm.conj T
  have hψ : ψ.charpoly = T.charpoly := LinearEquiv.charpoly_conj e.symm T
  let b₁ := Module.finBasis K W
  let b₂ := Module.finBasis K W'
  let b := b₁.prod b₂
  set Mψ := LinearMap.toMatrix b b ψ with hM
  have h21 : Mψ.toBlocks₂₁ = 0 := by
    ext i j
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.zero_apply, hM, LinearMap.toMatrix_apply]
    have hb : b (Sum.inl j) = (b₁ j, 0) := by
      ext <;> simp [b]
    rw [hb]
    have : ψ (b₁ j, 0) = ((T.restrict hW) (b₁ j), 0) := by
      simp only [ψ, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [LinearEquiv.symm_apply_eq]
      simp [e, LinearMap.restrict_apply]
    rw [this]
    simp [b]
  have h11 : Mψ.toBlocks₁₁ = LinearMap.toMatrix b₁ b₁ (T.restrict hW) := by
    ext i j
    simp only [Matrix.toBlocks₁₁, Matrix.of_apply, hM, LinearMap.toMatrix_apply]
    have hb : b (Sum.inl j) = (b₁ j, 0) := by
      ext <;> simp [b]
    rw [hb]
    have : ψ (b₁ j, 0) = ((T.restrict hW) (b₁ j), 0) := by
      simp only [ψ, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [LinearEquiv.symm_apply_eq]
      simp [e, LinearMap.restrict_apply]
    rw [this]
    simp [b]
  rw [← hψ, ← LinearMap.charpoly_toMatrix ψ b, ← LinearMap.charpoly_toMatrix (T.restrict hW) b₁,
    ← hM, ← Matrix.fromBlocks_toBlocks Mψ, h21, Matrix.charpoly_fromBlocks_zero₂₁, h11]
  exact dvd_mul_right _ _


theorem norm_sq_multiset_prod (s : Multiset ℂ) (q : ℝ) (h : ∀ z ∈ s, ‖z‖ ^ 2 = q) :
    ‖s.prod‖ ^ 2 = q ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul, mul_pow, Multiset.card_cons, pow_succ q,
      h a (Multiset.mem_cons_self a s), ih (fun z hz => h z (Multiset.mem_cons_of_mem hz)), mul_comm]

theorem det_restrict_norm_sq_eq_pow (φ : K →+* ℂ) (T : V →ₗ[K] V) (W : Submodule K V)
    (hW : ∀ x ∈ W, T x ∈ W) (q : ℝ)
    (hroots : ∀ z ∈ (T.charpoly.map φ).roots, ‖z‖ ^ 2 = q) :
    ‖φ (LinearMap.det (T.restrict hW))‖ ^ 2 = q ^ Module.finrank K W := by
  classical
  let b := Module.finBasis K W
  set A := LinearMap.toMatrix b b (T.restrict hW) with hA
  have hdet : φ (LinearMap.det (T.restrict hW)) = ((A.map φ).charpoly).roots.prod := by
    rw [← LinearMap.det_toMatrix b, ← hA, RingHom.map_det, RingHom.mapMatrix_apply,
      Matrix.det_eq_prod_roots_charpoly]
  have hcp : (A.map φ).charpoly = (T.restrict hW).charpoly.map φ := by
    rw [Matrix.charpoly_map, hA, LinearMap.charpoly_toMatrix]
  have hdvd : (T.restrict hW).charpoly.map φ ∣ T.charpoly.map φ :=
    Polynomial.map_dvd φ (charpoly_restrict_dvd T W hW)
  have hne : T.charpoly.map φ ≠ 0 := (T.charpoly_monic.map φ).ne_zero
  have hle := Polynomial.roots.le_of_dvd hne hdvd
  have hcard : Multiset.card ((A.map φ).charpoly).roots = Module.finrank K W := by
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  rw [hdet, norm_sq_multiset_prod _ q (fun z hz => hroots z (Multiset.subset_of_le hle
    (hcp ▸ hz))), hcard]

/-- Diagonal action of `T` on `Fin n → V`. -/
def diagEnd (n : ℕ) (T : V →ₗ[K] V) : Module.End K (Fin n → V) :=
  LinearMap.pi fun i => T.comp (LinearMap.proj i)

/-- `(Fin (n + 1) → V) ≃ V × (Fin n → V)`, `x ↦ (x 0, Fin.tail x)`. -/
def piFinSuccLinearEquiv (n : ℕ) : (Fin (n + 1) → V) ≃ₗ[K] V × (Fin n → V) where
  toFun x := (x 0, Fin.tail x)
  invFun y := Fin.cons y.1 y.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := Fin.cons_self_tail x
  right_inv y := by simp

theorem diagEnd_charpoly (n : ℕ) (T : V →ₗ[K] V) : (diagEnd n T).charpoly = T.charpoly ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    refine Polynomial.eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic _) ?_
    rw [LinearMap.charpoly_natDegree, Module.finrank_zero_of_subsingleton]
  | succ n ih =>
    let e := piFinSuccLinearEquiv (K := K) (V := V) n
    have hconj : e.conj (diagEnd (n + 1) T) = T.prodMap (diagEnd n T) := by
      apply LinearMap.ext; intro y
      rw [LinearEquiv.conj_apply]
      ext
      · rfl
      · rfl
    rw [← LinearEquiv.charpoly_conj e, hconj, LinearMap.charpoly_prodMap, ih, pow_succ, mul_comm]

omit [FiniteDimensional K V] in
theorem diagEnd_apply (n : ℕ) (T : V →ₗ[K] V) (x : Fin n → V) (i : Fin n) :
    diagEnd n T x i = T (x i) := rfl

theorem det_restrict_pi4_norm_sq_eq_pow (φ : K →+* ℂ) (T : V →ₗ[K] V)
    (W : Submodule K (Fin 4 → V)) (hW : ∀ x ∈ W, diagEnd 4 T x ∈ W) (q : ℝ)
    (hroots : ∀ z ∈ (T.charpoly.map φ).roots, ‖z‖ ^ 2 = q) :
    ‖φ (LinearMap.det ((diagEnd 4 T).restrict hW))‖ ^ 2 = q ^ Module.finrank K W := by
  refine det_restrict_norm_sq_eq_pow φ (diagEnd 4 T) W hW q fun z hz => hroots z ?_
  rw [diagEnd_charpoly, Polynomial.map_pow, Polynomial.roots_pow] at hz
  exact (Multiset.mem_nsmul.mp hz).2

end WeilPurity

section PDivisibleDimension
open IsDedekindDomain HeightOneSpectrum NumberField
variable {F : Type*} [Field F] [NumberField F]

/-- The exponent of the local quotient cardinality. -/
def formalResidueExponent (p : ℕ) (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  Nat.log p (Nat.card (v.adicCompletionIntegers F ⧸
    Ideal.span {(p : v.adicCompletionIntegers F)}))

/-- The global step exponent from the local dimensions. -/
def formalDimensionStepExp (p : ℕ) (dim : HeightOneSpectrum (𝓞 F) → ℕ) : ℕ :=
  ∑ v ∈ formalPrimesOver (F := F) p, dim v * formalResidueExponent p v

/-- **Local-to-global `p`-divisible dimension sum.**
The primes `v ∣ p` have local `p`-quotient cards `p ^ f_v` with `∑ f_v = [F : ℚ]`; hence any
stabilized step exponents `e_v = dim_v * f_v` sum to `d_∞ = ∑ dim_v * f_v`, which equals
`h * [F : ℚ]` when every local dimension is `h`. -/
theorem pdiv_dim_step_exp {p : ℕ} (hp : p.Prime) :
    let S := formalPrimesOver (F := F) p
    let f := formalResidueExponent (F := F) p
    (∀ v, Ideal.span {(p : 𝓞 F)} ≤ v.asIdeal ↔ v ∈ S) ∧
    (∀ v ∈ S, Nat.card (v.adicCompletionIntegers F ⧸
        Ideal.span {(p : v.adicCompletionIntegers F)}) = p ^ f v) ∧
    ∑ v ∈ S, f v = Module.finrank ℚ F ∧
    ∀ (dim : HeightOneSpectrum (𝓞 F) → ℕ) (h : ℕ),
      (∀ v ∈ S, dim v = h) →
        formalDimensionStepExp p dim = h * Module.finrank ℚ F := by
  classical
  let S := formalPrimesOver (F := F) p
  have hprod : (∏ v ∈ S, Nat.card (v.adicCompletionIntegers F ⧸
      Ideal.span {(p : v.adicCompletionIntegers F)})) = p ^ Module.finrank ℚ F :=
    prod_formalPrimesOver_quot_card hp
  let c : HeightOneSpectrum (𝓞 F) → ℕ := fun v =>
    Nat.card (v.adicCompletionIntegers F ⧸ Ideal.span {(p : v.adicCompletionIntegers F)})
  have hpow : ∀ v ∈ S, c v = p ^ Nat.log p (c v) := by
    intro v hv
    have hd : c v ∣ p ^ Module.finrank ℚ F := hprod ▸ Finset.dvd_prod_of_mem c hv
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp hd
    rw [hk, Nat.log_pow hp.one_lt]
  have hsum : ∑ v ∈ S, Nat.log p (c v) = Module.finrank ℚ F := by
    apply Nat.pow_right_injective hp.two_le
    change p ^ _ = p ^ _
    rw [← Finset.prod_pow_eq_pow_sum, ← hprod]
    exact (Finset.prod_congr rfl hpow).symm
  refine ⟨fun v => (mem_formalPrimesOver hp v).symm, hpow, hsum, fun dim h hdim => ?_⟩
  change (∑ v ∈ S, dim v * Nat.log p (c v)) = _
  rw [Finset.sum_congr rfl fun v hv => by rw [hdim v hv], ← Finset.mul_sum, hsum]

end PDivisibleDimension

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
