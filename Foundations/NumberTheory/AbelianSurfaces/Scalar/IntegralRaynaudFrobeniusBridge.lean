/- Ravel Project, various models
**Unified carrier rank and the Frobenius bridge for `detCharKernel`** (Piece 2.4).

1. `carrier_rank_unique`, `carrier_rank_eq_of_tower_volume`: every exponent of an exact loss growth
   law (`carrier_rank`) and every exponent of the tower volume law (`tower_volume`) are equal
   (via `kernel_step`, `loss_covolume`). `carrierRank A d` is the canonical value, and
   `unified_tower_tate_rank` packages, for this single `r`: `rank T_p(G_m) = 16 - r`, the
   kernel volume growth `p ^ ((16 - r) k)` and the loss growth `p ^ (r k)`.
   `kernel_towerHeight_stabilizes_unified` states `kernel_towerHeight_stabilizes` with this `r`.
2. `tateQuotientToFourVec`: the injective, `principalFrame`-equivariant coordinate map
   `Φ_m : T_p(Y_m) → Fin 4 → Index → ℚ_p` (through `T_p(reverseOrbit m)`, `d.basis` and
   `ℤ_p ⊆ ℚ_p`), intertwining the Galois action with the diagonal action of
   `frobLin g = mulVecLin (integralPrimal g ⊗ ℚ_p)`. The `ℚ_p`-span `W_m = kernelSpan` of
   `Φ_m(T_p(G_m))` has dimension `16 - r` and is `diag (frobLin g)`-stable; the matrix of the
   restriction in the transported basis is the scalar extension of the kernel Galois matrix,
   so `algebraMap (detCharKernel g) = det (diag (frobLin g) |_{W_m})`
   (`detCharKernel_eq_det_restrict`). Since `charpoly (frobLin g) = charpoly (matrixAction g⁻¹)`,
   Weil purity of `matrixAction g` gives `‖φ (detCharKernel g⁻¹)‖ ^ 2 = q ^ (16 - r)`
   (`detCharKernel_inv_norm_sq_of_weil_purity`, and `detCharKernel_norm_sq_of_weil_purity`).
3. `kernel_towerHeight_bounded_of_matrixAction_weil_reciprocity`: with the same `r`, Weil purity
   of `matrixAction` at the primes `w ∣ ℓ` and reciprocity for `detCharKernel` give
   `2 d_∞ = (16 - r) [L : ℚ]`, constancy beyond `k₀` and uniform boundedness of the kernel
   tower height.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralWeilReciprocityBalance
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti
open scoped CategoryTheory.MonObj
noncomputable section

section CarrierRankUnification
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "K" => orbitKernel A d.basis (H)

/-- **Uniqueness of the loss rank**: two exact loss growth laws have the same exponent. -/
theorem carrier_rank_unique {r₁ r₂ M₁ M₂ : ℕ}
    (h₁ : ∀ m ≥ M₁, ∀ k, lossCount A d m k = p ^ (r₁ * k))
    (h₂ : ∀ m ≥ M₂, ∀ k, lossCount A d m k = p ^ (r₂ * k)) : r₁ = r₂ := by
  have e := (h₁ (max M₁ M₂) (le_max_left _ _) 1).symm.trans (h₂ (max M₁ M₂) (le_max_right _ _) 1)
  rw [mul_one, mul_one] at e
  exact Nat.pow_right_injective (Fact.out : p.Prime).two_le e

/-- **The loss rank equals the tower-volume rank.** -/
theorem carrier_rank_eq_of_tower_volume {r₁ r₂ M₁ M₂ : ℕ} (hr₂ : r₂ ≤ 16)
    (h₁ : ∀ m ≥ M₁, ∀ k, lossCount A d m k = p ^ (r₁ * k))
    (h₂ : ∀ n ≥ M₂, ∀ k, Nat.card ((K) (n + 1 + k)) = Nat.card ((K) (n + 1)) * p ^ ((16 - r₂) * k)) :
    r₁ = r₂ := by
  have hp : p.Prime := Fact.out
  set n := max M₁ M₂
  have hfin : Finite ((K) (n + 1)) := (kernel_finite A d.basis (H) (n + 1)).to_subtype
  have hpos : 0 < Nat.card ((K) (n + 1)) := Nat.card_pos
  have hstep := kernel_step A d.basis (H) (n + 1)
  rw [h₂ n (le_max_right _ _) 1, mul_one] at hstep
  have htor : Nat.card ↥(torsionQuad (p := p) A 1 ⊓ (K) (n + 1 + 1)) = p ^ (16 - r₂) :=
    (Nat.eq_of_mul_eq_mul_left hpos hstep).symm
  have hcov := loss_covolume A d (n + 1)
  rw [h₁ (n + 1) (by omega) 1, mul_one, htor, ← pow_add] at hcov
  have := Nat.pow_right_injective hp.two_le hcov
  omega

/-- The canonical carrier rank `r` of the tower (the exponent of `carrier_rank`). -/
def carrierRank : ℕ := (carrier_rank A d).choose_spec.choose

theorem carrierRank_spec :
    (carrierRank A d = 0 ↔ uniformFrames A d.basis) ∧ (carrierRank A d = 0 ∨ 3 ≤ carrierRank A d) ∧
      carrierRank A d ≤ 15 ∧
      ∃ M, ∀ m ≥ M, ∀ k, lossCount A d m k = p ^ (carrierRank A d * k) := by
  obtain ⟨hiff, halt, hle, hloss, -⟩ := (carrier_rank A d).choose_spec.choose_spec
  exact ⟨hiff, halt, hle, _, hloss⟩

/-- Any exact loss growth exponent is `carrierRank A d`. -/
theorem eq_carrierRank_of_loss {r M : ℕ} (h : ∀ m ≥ M, ∀ k, lossCount A d m k = p ^ (r * k)) :
    r = carrierRank A d := by
  obtain ⟨-, -, -, M', h'⟩ := carrierRank_spec A d
  exact carrier_rank_unique A d h h'

/-- **Unified tower–Tate rank.** With `r = carrierRank A d`: the loss grows like `p ^ (r k)`,
the kernel Tate module `T_p(G_m)` has rank `16 - r`, and the orbit kernels grow like
`p ^ ((16 - r) k)` beyond the stable depth. Any rank occurring in `tower_volume` is this `r`. -/
theorem unified_tower_tate_rank :
    (carrierRank A d = 0 ↔ uniformFrames A d.basis) ∧ carrierRank A d ≤ 15 ∧
      (∃ M, ∀ m ≥ M, ∀ k, lossCount A d m k = p ^ (carrierRank A d * k)) ∧
      (∀ m : ℕ, Module.finrank ℤ_[p] (tateKernelSubmodule A d m) = 16 - carrierRank A d) ∧
      (∃ M, ∀ n ≥ M, ∀ k, Nat.card ((K) (n + 1 + k)) =
        Nat.card ((K) (n + 1)) * p ^ ((16 - carrierRank A d) * k)) ∧
      (∀ r₂ M₂, r₂ ≤ 16 → (∀ n ≥ M₂, ∀ k, Nat.card ((K) (n + 1 + k)) =
        Nat.card ((K) (n + 1)) * p ^ ((16 - r₂) * k)) → r₂ = carrierRank A d) := by
  obtain ⟨hiff, -, hle, M, hloss⟩ := carrierRank_spec A d
  obtain ⟨M₁, r₁, -, -, -, hloss₁, hk⟩ := tateKernel_basis A d
  have e₁ : r₁ = carrierRank A d := eq_carrierRank_of_loss A d hloss₁
  obtain ⟨M₂, r₂, -, hle₂, hvol⟩ := tower_volume A d
  have e₂ : carrierRank A d = r₂ :=
    carrier_rank_eq_of_tower_volume A d (by omega) hloss hvol
  refine ⟨hiff, hle, ⟨M, hloss⟩, fun m => e₁ ▸ (hk m).1, ⟨M₂, e₂ ▸ hvol⟩,
    fun r₃ M₃ hr₃ h₃ => (carrier_rank_eq_of_tower_volume A d hr₃ hloss h₃).symm⟩

theorem tateKernel_basis_carrierRank (m : ℕ) :
    Nonempty (Module.Basis (Fin (16 - carrierRank A d)) ℤ_[p] (tateKernelSubmodule A d m)) :=
  ⟨Module.finBasisOfFinrankEq ℤ_[p] _ ((unified_tower_tate_rank A d).2.2.2.1 m)⟩

end CarrierRankUnification

section KernelHeightUnified
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)

/-- **`kernel_towerHeight_stabilizes` with the unified rank `r = carrierRank A d`.** -/
theorem kernel_towerHeight_stabilizes_unified [NumberField L]
    (eq : L.fixingSubgroup = principalFrame A d.basis) :
    ∃ M k₀ d_inf : ℕ,
      (∀ n ≥ M, Function.Bijective (deckStepHom A d L n)) ∧
      (∀ k ≥ k₀, kerCotExp A d L M k = d_inf) ∧
      (∀ j : ℕ,
        towerHeight L p (fun _ => 16 - carrierRank A d) (kerCotExp A d L M) (k₀ + j) =
          towerHeight L p (fun _ => 16 - carrierRank A d) (kerCotExp A d L M) k₀ +
            (j : ℝ) * stepHeightDefect L p (16 - carrierRank A d) d_inf) ∧
      (2 * d_inf = (16 - carrierRank A d) * Module.finrank ℚ L →
        (∀ k ≥ k₀,
          towerHeight L p (fun _ => 16 - carrierRank A d) (kerCotExp A d L M) k =
            towerHeight L p (fun _ => 16 - carrierRank A d) (kerCotExp A d L M) k₀) ∧
        ∃ B : ℝ, ∀ k : ℕ,
          |towerHeight L p (fun _ => 16 - carrierRank A d) (kerCotExp A d L M) k| ≤ B) := by
  obtain ⟨M, hbij, k₀, d_inf, hconst⟩ := kerCotExp_eventually_const A d L eq
  refine ⟨M, k₀, d_inf, hbij, hconst, fun j => ?_, fun hbal => ?_⟩
  · exact towerHeight_eventually_linear p (fun _ => 16 - carrierRank A d) (kerCotExp A d L M)
      k₀ (16 - carrierRank A d) d_inf (fun _ _ => rfl) hconst j
  · exact towerHeight_bounded_of_balanced p (fun _ => 16 - carrierRank A d) (kerCotExp A d L M)
      k₀ (carrierRank A d) d_inf (fun _ _ => rfl) hconst hbal

end KernelHeightUnified

section FrobeniusIdentification
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "K" => orbitKernel A d.basis (H)
local notation "Y" => orbitQuotient A d.basis (H)
local notation "O" => ℤ_[p]
local notation "Qp" => ℚ_[p]
local notation "V4" => Fin 4 → Index → ℚ_[p]

/-- The ordering `Fin 4 ≃ Index = Fin 2 ⊕ Fin 2` of the four factors of `A⁴`. -/
def fourIndex : Fin 4 ≃ Index := (finSumFinEquiv (m := 2) (n := 2)).symm

/-- Coordinates `Index → T_p(A) → Fin 4 → Index → ℚ_p` through `d.basis`. -/
def fourVec : (Index → Integral A p) →ₗ[O] V4 where
  toFun y i j := algebraMap O Qp (d.basis.repr (y (fourIndex i)) j)
  map_add' y z := by funext i j; simp
  map_smul' c y := by funext i j; simp [Algebra.smul_def]

theorem fourVec_injective : Function.Injective (fourVec A d) := by
  intro y z h
  funext a
  apply d.basis.repr.injective
  ext j
  have := congrFun (congrFun h (fourIndex.symm a)) j
  simp only [fourVec, LinearMap.coe_mk, AddHom.coe_mk, Equiv.apply_symm_apply] at this
  exact IsFractionRing.injective O Qp this

/-- `integralPrimal` is the matrix of the Tate action in the basis `d.basis`. -/
theorem integralPrimal_eq_toMatrix (g : Galois) :
    integralPrimal d.basis (action A) g = LinearMap.toMatrix d.basis d.basis
      (Tate.action p (action A) g) := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  exact LinearMap.toMatrixAlgEquiv_apply d.basis _ i j

/-- The `ℚ_p`-linear Frobenius/Galois endomorphism of `Index → ℚ_p` given by the integral
primal matrix of `g`. -/
def frobLin (g : Galois) : Module.End Qp (Index → Qp) :=
  Matrix.mulVecLin ((integralPrimal d.basis (action A) g).map (algebraMap O Qp))

theorem fourVec_action (g : Galois) (y : Index → Integral A p) :
    fourVec A d (fun i => Tate.action p (action A) g (y i)) =
      diagEnd 4 (frobLin A d g) (fourVec A d y) := by
  funext i j
  change algebraMap O Qp (d.basis.repr (Tate.action p (action A) g (y (fourIndex i))) j) =
    (Matrix.mulVec ((integralPrimal d.basis (action A) g).map (algebraMap O Qp))
      (fun k => algebraMap O Qp (d.basis.repr (y (fourIndex i)) k))) j
  have h := congrFun (LinearMap.toMatrix_mulVec_repr d.basis d.basis
    (Tate.action p (action A) g) (y (fourIndex i))) j
  rw [← h, RingHom.map_mulVec, ← integralPrimal_eq_toMatrix]
  rfl

/-- `T_p` of the diagonal Galois action on `A⁴` is the coordinatewise Tate action. -/
theorem tatePi_diagonal (g : Galois) (z : Tate.ModuleAt p (Quad A)) :
    tatePiEquiv (p := p) Index (Points A) (tateMap (p := p) (diagonalAction A g) z) =
      fun i => Tate.action p (action A) g (tatePiEquiv (p := p) Index (Points A) z i) := by
  funext i
  apply Subtype.ext
  funext k
  rfl

/-- **The `ℚ_p`-linear coordinate map** `Φ_m : T_p(Y_m) → Fin 4 → Index → ℚ_p`, via
`T_p(reverseOrbit m)`, `T_p(A⁴) ≃ Index → T_p(A)`, `d.basis` and `ℤ_p ⊆ ℚ_p`. -/
def tateQuotientToFourVec (m : ℕ) : Tate.ModuleAt p ((Y) m) →ₗ[O] V4 :=
  (fourVec A d).comp ((tatePiEquiv (p := p) Index (Points A)).toLinearMap.comp
    (tateMap (p := p) (reverseOrbit A d.basis (H) m)))

theorem tateQuotientToFourVec_injective (m : ℕ) :
    Function.Injective (tateQuotientToFourVec A d m) :=
  (fourVec_injective A d).comp
    ((tatePiEquiv (p := p) Index (Points A)).injective.comp (tateReverse_injective A d m))

/-- **Equivariance of `Φ_m`**: the `principalFrame` action on `T_p(Y_m)` becomes the diagonal
action of `frobLin g`. -/
theorem tateQuotientToFourVec_equivariant (m : ℕ) (g : H) (x : Tate.ModuleAt p ((Y) m)) :
    tateQuotientToFourVec A d m (tateQuotientAction A d m g x) =
      diagEnd 4 (frobLin A d g.val) (tateQuotientToFourVec A d m x) := by
  have hrev : tateMap (p := p) (reverseOrbit A d.basis (H) m) (tateQuotientAction A d m g x) =
      tateMap (p := p) (diagonalAction A g.val)
        (tateMap (p := p) (reverseOrbit A d.basis (H) m) x) :=
    Subtype.ext (funext fun k => reverse_equivariant A d.basis (H) m g (x.1 k))
  simp only [tateQuotientToFourVec, LinearMap.comp_apply, LinearEquiv.coe_coe, hrev]
  rw [tatePi_diagonal]
  exact fourVec_action A d g.val _

/-- `Φ_m` restricted to the kernel Tate module `T_p(G_m)`. -/
def tateKernelToFourVec (m : ℕ) : tateKernelSubmodule A d m →ₗ[O] V4 :=
  (tateQuotientToFourVec A d m).comp (tateKernelSubmodule A d m).subtype

theorem tateKernelToFourVec_injective (m : ℕ) : Function.Injective (tateKernelToFourVec A d m) :=
  (tateQuotientToFourVec_injective A d m).comp Subtype.val_injective

theorem tateKernelToFourVec_equivariant (m : ℕ) (g : H) (x : tateKernelSubmodule A d m) :
    tateKernelToFourVec A d m (kernelGaloisAction A d m g x) =
      diagEnd 4 (frobLin A d g.val) (tateKernelToFourVec A d m x) :=
  tateQuotientToFourVec_equivariant A d m g x.1

/-- **The `ℚ_p`-span `W_m` of the kernel Tate module inside `Fin 4 → Index → ℚ_p`.** -/
def kernelSpan (m : ℕ) : Submodule Qp V4 :=
  Submodule.span Qp (Set.range (tateKernelToFourVec A d m))

/-- `W_m` is invariant under the diagonal Frobenius action of every `g ∈ principalFrame`. -/
theorem kernelSpan_stable (m : ℕ) (g : H) :
    ∀ x ∈ kernelSpan A d m, diagEnd 4 (frobLin A d g.val) x ∈ kernelSpan A d m := by
  have hle : kernelSpan A d m ≤ (kernelSpan A d m).comap (diagEnd 4 (frobLin A d g.val)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y, rfl⟩
    change diagEnd 4 (frobLin A d g.val) (tateKernelToFourVec A d m y) ∈ kernelSpan A d m
    rw [← tateKernelToFourVec_equivariant]
    exact Submodule.subset_span ⟨_, rfl⟩
  exact fun x hx => hle hx

/-- The `ℚ_p`-linearly independent image of a `ℤ_p`-basis of `T_p(G_m)`. -/
theorem kernelImage_linearIndependent (m : ℕ) {J : Type*}
    (bK : Module.Basis J O (tateKernelSubmodule A d m)) :
    LinearIndependent Qp (tateKernelToFourVec A d m ∘ bK) :=
  (LinearIndependent.iff_fractionRing O Qp).mp
    (bK.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (tateKernelToFourVec_injective A d m)))

theorem kernelSpan_eq_span_basis (m : ℕ) {J : Type*}
    (bK : Module.Basis J O (tateKernelSubmodule A d m)) :
    kernelSpan A d m = Submodule.span Qp (Set.range (tateKernelToFourVec A d m ∘ bK)) := by
  classical
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨y, rfl⟩
    have hy := bK.linearCombination_repr y
    rw [← hy, Finsupp.linearCombination_apply, map_finsuppSum]
    refine Submodule.sum_mem _ fun i _ => ?_
    change tateKernelToFourVec A d m ((bK.repr y) i • bK i) ∈ _
    rw [map_smul]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · exact Submodule.span_mono (Set.range_comp_subset_range _ _)

/-- The `ℚ_p`-basis of `W_m` transported from a `ℤ_p`-basis of `T_p(G_m)`. -/
def kernelSpanBasis (m : ℕ) {J : Type*} (bK : Module.Basis J O (tateKernelSubmodule A d m)) :
    Module.Basis J Qp (kernelSpan A d m) :=
  (Module.Basis.span (kernelImage_linearIndependent A d m bK)).map
    (LinearEquiv.ofEq _ _ (kernelSpan_eq_span_basis A d m bK).symm)

theorem kernelSpanBasis_apply (m : ℕ) {J : Type*}
    (bK : Module.Basis J O (tateKernelSubmodule A d m)) (j : J) :
    (kernelSpanBasis A d m bK j : V4) = tateKernelToFourVec A d m (bK j) := by
  simp [kernelSpanBasis, Module.Basis.span_apply]

theorem kernelSpan_finrank (m : ℕ) :
    Module.finrank Qp (kernelSpan A d m) = 16 - carrierRank A d := by
  rw [Module.finrank_eq_card_basis (kernelSpanBasis A d m (Module.finBasis O _)),
    Fintype.card_fin, (unified_tower_tate_rank A d).2.2.2.1 m]

/-- **The restricted diagonal Frobenius is the scalar extension of the kernel Galois matrix.** -/
theorem restrict_eq_toLin_kernelMatrix (m : ℕ) (g : H) {J : Type*} [Fintype J] [DecidableEq J]
    (bK : Module.Basis J O (tateKernelSubmodule A d m)) :
    (diagEnd 4 (frobLin A d g.val)).restrict (kernelSpan_stable A d m g) =
      Matrix.toLin (kernelSpanBasis A d m bK) (kernelSpanBasis A d m bK)
        ((LinearMap.toMatrix bK bK (kernelGaloisAction A d m g)).map (algebraMap O Qp)) := by
  apply (kernelSpanBasis A d m bK).ext
  intro j
  apply Subtype.ext
  rw [LinearMap.restrict_apply, Matrix.toLin_self]
  simp only [Submodule.coe_sum, Matrix.map_apply, algebraMap_smul, LinearMap.toMatrix_apply]
  rw [kernelSpanBasis_apply, ← tateKernelToFourVec_equivariant]
  conv_lhs => rw [← bK.sum_repr (kernelGaloisAction A d m g (bK j))]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Submodule.coe_smul_of_tower, kernelSpanBasis_apply]

/-- **`detCharKernel` is the determinant of the restricted diagonal Frobenius on `W_m`.** -/
theorem detCharKernel_eq_det_restrict (m : ℕ) (g : H) :
    algebraMap O Qp (detCharKernel A d m g) =
      LinearMap.det ((diagEnd 4 (frobLin A d g.val)).restrict (kernelSpan_stable A d m g)) := by
  let bK := Module.finBasis O (tateKernelSubmodule A d m)
  rw [restrict_eq_toLin_kernelMatrix A d m g bK, LinearMap.det_toLin,
    detCharKernel_indep_basis A d m bK, RingHom.map_det]
  rfl

/-- The characteristic polynomial of `frobLin g` is that of `matrixAction g⁻¹`
(`scalar_extension` and `Matrix.charpoly_transpose`). -/
theorem frobLin_charpoly (g : Galois) :
    (frobLin A d g).charpoly = (matrixAction d.basis (action A) g⁻¹).charpoly := by
  rw [frobLin, Matrix.charpoly_mulVecLin, ← scalar_extension]
  change _ = ((Matrix.transpose (integralPrimal d.basis (action A) g⁻¹⁻¹)).map
    (algebraMap O Qp)).charpoly
  rw [inv_inv, Matrix.transpose_map, Matrix.charpoly_transpose]

/-- **Weil purity of `detCharKernel`**: if every complex eigenvalue of `matrixAction g⁻¹` has
`‖z‖ ^ 2 = q`, then `‖φ (detCharKernel g)‖ ^ 2 = q ^ (16 - r)`. -/
theorem detCharKernel_norm_sq_of_weil_purity (m : ℕ) (g : H) (φ : Qp →+* ℂ) (q : ℝ)
    (hroots : ∀ z ∈ ((matrixAction d.basis (action A) (g⁻¹).val).charpoly.map φ).roots,
      ‖z‖ ^ 2 = q) :
    ‖φ (algebraMap O Qp (detCharKernel A d m g))‖ ^ 2 = q ^ (16 - carrierRank A d) := by
  rw [detCharKernel_eq_det_restrict, det_restrict_pi4_norm_sq_eq_pow φ _ _ _ q, kernelSpan_finrank]
  intro z hz
  rw [frobLin_charpoly] at hz
  exact hroots z hz

/-- **Weil purity of `detCharKernel g⁻¹`** from the eigenvalues of `matrixAction g`. -/
theorem detCharKernel_inv_norm_sq_of_weil_purity (m : ℕ) (g : H) (φ : Qp →+* ℂ) (q : ℝ)
    (hroots : ∀ z ∈ ((matrixAction d.basis (action A) g.val).charpoly.map φ).roots,
      ‖z‖ ^ 2 = q) :
    ‖φ (algebraMap O Qp (detCharKernel A d m g⁻¹))‖ ^ 2 = q ^ (16 - carrierRank A d) :=
  detCharKernel_norm_sq_of_weil_purity A d m g⁻¹ φ q (by rwa [inv_inv])

end FrobeniusIdentification

section MatrixActionWeil
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
open IsDedekindDomain HeightOneSpectrum NumberField

/-- **Kernel tower height bounded from `matrixAction` Weil purity and reciprocity**, with the
unified rank `r = carrierRank A d` (the rank `16 - r` of `T_p(G_m)`). At the primes `w ∣ ℓ` of
`L` choose `g w ∈ principalFrame` whose `matrixAction` eigenvalues have `‖z‖ ^ 2 = absNorm w`;
if `detCharKernel (g w)⁻¹` satisfies reciprocity at `ℓ ^ t` for the stabilized cotangent
exponent `d_∞`, then `2 d_∞ = (16 - r) [L : ℚ]` and the kernel tower height is constant
beyond `k₀` and uniformly bounded. -/
theorem kernel_towerHeight_bounded_of_matrixAction_weil_reciprocity
    (L : IntermediateField ℚ Closure) [NumberField L]
    (eq : L.fixingSubgroup = principalFrame A d.basis) {l : ℕ} (hl : l.Prime)
    (φ : ℚ_[p] →+* ℂ) :
    ∃ M k₀ d_inf : ℕ, (∀ k ≥ k₀, kerCotExp A d L M k = d_inf) ∧
      ∃ (Sl : Finset (HeightOneSpectrum (𝓞 L))) (el : HeightOneSpectrum (𝓞 L) → ℕ),
        (∀ w, Ideal.span {(l : 𝓞 L)} ≤ w.asIdeal ↔ w ∈ Sl) ∧
        ∏ w ∈ Sl, Ideal.absNorm w.asIdeal ^ el w = l ^ Module.finrank ℚ L ∧
        ∀ (m t : ℕ) (g : HeightOneSpectrum (𝓞 L) → principalFrame A d.basis) (ζ : ℤ_[p]),
          1 ≤ t → ‖φ (algebraMap ℤ_[p] ℚ_[p] ζ)‖ = 1 →
          (∀ w ∈ Sl, ∀ z ∈ ((matrixAction d.basis (action A) (g w).val).charpoly.map φ).roots,
            ‖z‖ ^ 2 = (Ideal.absNorm w.asIdeal : ℝ)) →
          ∏ w ∈ Sl, (detCharKernel A d m (g w)⁻¹ : ℤ_[p]) ^ (t * el w) =
            ζ * (l : ℤ_[p]) ^ (t * d_inf) →
          2 * d_inf = (16 - carrierRank A d) * Module.finrank ℚ L ∧
          (∀ k ≥ k₀,
            towerHeight L p (fun _ => 16 - carrierRank A d) (kerCotExp A d L M) k =
              towerHeight L p (fun _ => 16 - carrierRank A d) (kerCotExp A d L M) k₀) ∧
          ∃ B : ℝ, ∀ k : ℕ,
            |towerHeight L p (fun _ => 16 - carrierRank A d) (kerCotExp A d L M) k| ≤ B := by
  obtain ⟨M, k₀, d_inf, -, hconst, -, hbounded⟩ := kernel_towerHeight_stabilizes_unified A d L eq
  obtain ⟨Sl, el, hSl, hprod, hbal⟩ := raynaud_weil_balance_eq_int (F := L) hl φ
  refine ⟨M, k₀, d_inf, hconst, Sl, el, hSl, hprod, fun m t g ζ ht hζ hroots hrec => ?_⟩
  have hb := (hbal t (16 - carrierRank A d) d_inf (fun w => (detCharKernel A d m (g w)⁻¹ : ℤ_[p]))
    ζ ht hζ (fun w hw => detCharKernel_inv_norm_sq_of_weil_purity A d m (g w) φ _ (hroots w hw))
    hrec).2
  exact ⟨hb, (hbounded hb).1, (hbounded hb).2⟩

end MatrixActionWeil

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
