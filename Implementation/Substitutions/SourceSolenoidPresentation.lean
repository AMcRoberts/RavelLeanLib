import Implementation.Substitutions.SourceTilingInstance
import Implementation.Substitutions.SourceNeighborGlue
import Implementation.Substitutions.SourceSolenoidCoordinates
import Foundations.Substitutions.Geometry.SolenoidSource

/-! # Default configuration: the solenoid presentation of a Parry row

Everything here is computed from the row (matrix = companion, primes = `betaPrimes`) and its
word data (the localized return group); every obligation of `SolenoidPresentation` is proved:

* the diagonal map `(x, z) ↦ ((π_s x, z), c·ev_β x)` and its readback `ℝⁿ`;
* the scale `N` with `N·ℤⁿ ⊆ Q`, from the tiling's own cocompactness;
* integrality, rational compatibility, generation, continuity, `det ≠ 0`, distinct primes. -/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Implementation.Substitutions Foundations.Substitutions Foundations.Spectral
open Foundations.FiniteAdelicCarrier.Executable Foundations.Spectral.RationalLyapunov
open Foundations.Substitutions.Geometry.AdelicRepresentation.GeometricRealization
open Foundations.Spectral.BetaPrimary
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (p : ParrySourceParam)

/-- The Perron scale of the value: `value q = sourceValueScale p * ev_β q`. -/
noncomputable def sourceValueScale : ℝ := (source_value_scale_ne_zero p).choose

theorem sourceValueScale_ne : sourceValueScale p ≠ 0 := (source_value_scale_ne_zero p).choose_spec.1

theorem source_value_scale (q : QCoordinateState p.1.length) :
    (p.expanding () ()).value q = sourceValueScale p * realEvaluation p.domain.β (fun i => (q i : ℝ)) :=
  (source_value_scale_ne_zero p).choose_spec.2 q

theorem realEvaluation_add' (x y : Fin p.1.length → ℝ) :
    realEvaluation p.domain.β (x + y) = realEvaluation p.domain.β x + realEvaluation p.domain.β y := by
  simp [realEvaluation, add_mul, Finset.sum_add_distrib]

theorem realEvaluation_smul' (a : ℝ) (x : Fin p.1.length → ℝ) :
    realEvaluation p.domain.β (a • x) = a * realEvaluation p.domain.β x := by
  simp [realEvaluation, Finset.mul_sum, mul_assoc]

theorem realEvaluation_continuous' :
    Continuous (realEvaluation (n := p.1.length) p.domain.β) := by
  unfold realEvaluation; fun_prop

/-- The diagonal map `(x, z) ↦ ((π_s x, z), c · ev_β x)`. -/
noncomputable def sourceDiag : (Fin p.1.length → ℝ) × betaLocal (relationRing p) →+ PT p × ℝ where
  toFun xz := (⟨(powerBasisStableProjection p.domain xz.1, xz.2),
      powerBasisStableProjection_kernel p.domain p.law _⟩,
    sourceValueScale p * realEvaluation p.domain.β xz.1)
  map_zero' := by
    refine Prod.ext (Subtype.ext (Prod.ext (map_zero _) rfl)) ?_
    simp [realEvaluation]
  map_add' a b := by
    refine Prod.ext (Subtype.ext (Prod.ext (map_add _ _ _) rfl)) ?_
    change sourceValueScale p * realEvaluation p.domain.β (a.1 + b.1) = _
    rw [realEvaluation_add', mul_add]
    rfl

theorem sourceDiag_continuous : Continuous (sourceDiag p) := by
  change Continuous fun xz : (Fin p.1.length → ℝ) × betaLocal (relationRing p) =>
    ((⟨(powerBasisStableProjection p.domain xz.1, xz.2),
      powerBasisStableProjection_kernel p.domain p.law _⟩ : PT p),
      sourceValueScale p * realEvaluation p.domain.β xz.1)
  refine Continuous.prodMk (Continuous.subtype_mk (Continuous.prodMk
    ((LinearMap.continuous_of_finiteDimensional _).comp continuous_fst) continuous_snd) _) ?_
  exact continuous_const.mul ((realEvaluation_continuous' p).comp continuous_fst)

/-- The localized return group in the diagonal. -/
theorem sourceG_eq (q : PQ p) :
    (sourceTiling p).g q = sourceDiag p ((fun i => ((q : QCoordinateState p.1.length) i : ℝ)),
      fun i => BetaPrimary.mk _ _ (fun j => (((q : QCoordinateState p.1.length) j : ℚ) :
        ℚ_[(betaPrimes (relationRing p)).get i]))) :=
  Prod.ext (Subtype.ext rfl) (source_value_scale p q.val)

/-- Reading back the real vector. -/
noncomputable def sourceReadback : PT p × ℝ →+ (Fin p.1.length → ℝ) where
  toFun y := (y.1 : sourceMTTarget p).1 +
    (y.2 / (sourceValueScale p * realEvaluation p.domain.β (principalRight p.domain))) •
      principalRight p.domain
  map_zero' := by simp
  map_add' a b := by
    change ((a.1 : sourceMTTarget p).1 + (b.1 : sourceMTTarget p).1) + ((a.2 + b.2) / _) • _ = _
    rw [add_div, add_smul]; abel

theorem sourceReadback_continuous : Continuous (sourceReadback p) := by
  change Continuous fun y : PT p × ℝ => (y.1 : sourceMTTarget p).1 +
    (y.2 / (sourceValueScale p * realEvaluation p.domain.β (principalRight p.domain))) •
      principalRight p.domain
  exact (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).add
    ((continuous_snd.div_const _).smul continuous_const)

theorem sourceReadback_diag (xz : (Fin p.1.length → ℝ) × betaLocal (relationRing p)) :
    sourceReadback p (sourceDiag p xz) = xz.1 := by
  change powerBasisStableProjection p.domain xz.1 +
    (sourceValueScale p * realEvaluation p.domain.β xz.1 /
      (sourceValueScale p * realEvaluation p.domain.β (principalRight p.domain))) •
        principalRight p.domain = xz.1
  rw [mul_div_mul_left _ _ (sourceValueScale_ne p)]
  change xz.1 - (realEvaluation p.domain.β xz.1 /
    realEvaluation p.domain.β (principalRight p.domain)) • principalRight p.domain + _ = _
  abel

/-- The power-basis vector of `β^k` lies in the localized return group: `1` is the weight of the
distinguished letter, and the group is closed under multiplication by `β`, which shifts the
power basis. -/
theorem source_basis_mem (k : ℕ) (hk : k < p.1.length) :
    (fun i : Fin p.1.length => if i.val = k then (1 : ℚ) else 0) ∈ sourceLocalizedGroup p := by
  induction k with
  | zero =>
    have h0 := weight_mem p ⟨0, p.scan_pos⟩
    have e : rationalizeZVector p.1.length (p.weight ⟨0, p.scan_pos⟩) = qone p.rel :=
      wvec_zero p
    rw [e] at h0
    exact h0
  | succ k ih =>
    have hk' : k < p.1.length := by omega
    have hmem := (pAhom p ⟨_, ih hk'⟩).property
    convert hmem using 1
    funext i
    change (if i.val = k + 1 then (1 : ℚ) else 0) =
      (ratAct (sourceCompanion p) (fun j : Fin p.1.length => if j.val = k then (1 : ℚ) else 0)) i
    simp only [ratAct, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
    have hcol : ∀ j : Fin p.1.length, (if j.val = k then (1 : ℚ) else 0) =
        if j = ⟨k, hk'⟩ then 1 else 0 := by
      intro j; simp [Fin.ext_iff]
    simp_rw [hcol, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ (⟨k, hk'⟩ : Fin p.1.length), if_pos (Finset.mem_univ _)]
    have hA := betaCompanionMatrix_apply (relationRing p) i ⟨k, hk'⟩
    change sourceCompanion p i ⟨k, hk'⟩ = _ at hA
    have hne : k ≠ (relationRing p).rank - 1 := by
      show k ≠ p.1.length - 1; omega
    rw [hA]
    simp only [hne, if_false]
    by_cases hi : i.val = k + 1
    · simp [hi]
    · simp [hi]

/-- **Every integer vector lies in the localized return group.**  Hence the scale `N = 1`. -/
theorem source_int_mem (v : Fin p.1.length → ℤ) :
    (fun j => (v j : ℚ)) ∈ sourceLocalizedGroup p := by
  have : (fun j => (v j : ℚ)) = ∑ k : Fin p.1.length,
      (v k : ℤ) • (fun i : Fin p.1.length => if i.val = k.val then (1 : ℚ) else 0) := by
    funext j
    rw [Finset.sum_apply]
    have hk : ∀ k : Fin p.1.length, ((v k : ℤ) • (fun i : Fin p.1.length =>
        if i.val = k.val then (1 : ℚ) else 0)) j = if k = j then (v j : ℚ) else 0 := by
      intro k
      by_cases h : k = j
      · subst h; simp
      · have : j.val ≠ k.val := fun h' => h (Fin.ext h'.symm)
        simp [h, this]
    simp_rw [hk]
    rw [Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _)]
  rw [this]
  exact AddSubgroup.sum_mem _ fun k _ => AddSubgroup.zsmul_mem _ (source_basis_mem p k k.2) _

/-- The chosen scale: `1`. -/
def sourceScale (_p : ParrySourceParam) : ℕ := 1

theorem sourceScale_pos : 0 < sourceScale p := one_pos

theorem sourceScale_mem (v : Fin p.1.length → ℤ) :
    (fun j => (sourceScale p : ℚ) * v j) ∈ sourceLocalizedGroup p := by
  simpa [sourceScale] using source_int_mem p v

/-! ### The embeddings -/

/-- The real embedding: `r ↦ diag (N • r, 0)`. -/
noncomputable def sourceRealHom : (Fin p.1.length → ℝ) →+ PT p × ℝ :=
  (sourceDiag p).comp ((AddMonoidHom.inl _ _).comp
    (DistribSMul.toAddMonoidHom _ (sourceScale p)))

/-- The local embedding at the `i`-th selected prime. -/
noncomputable def sourceLocHom (i : Fin (betaPrimes (relationRing p)).length) :
    BetaPrimary.Prim ((betaPrimes (relationRing p)).get i) (sourceCompanion p) →+ PT p × ℝ :=
  (sourceDiag p).comp ((AddMonoidHom.inr _ _).comp
    ((AddMonoidHom.single (fun i => BetaPrimary.Prim ((betaPrimes (relationRing p)).get i)
      (sourceCompanion p)) i).comp (DistribSMul.toAddMonoidHom _ (sourceScale p))))

theorem sourceRealHom_apply (r : Fin p.1.length → ℝ) :
    sourceRealHom p r = sourceDiag p (sourceScale p • r, 0) := rfl

theorem sourceLocHom_apply (i : Fin (betaPrimes (relationRing p)).length)
    (z : BetaPrimary.Prim ((betaPrimes (relationRing p)).get i) (sourceCompanion p)) :
    sourceLocHom p i z = sourceDiag p (0, Pi.single i (sourceScale p • z)) := rfl

/-- Real and local parts combine into one diagonal image. -/
theorem source_real_add_loc (r : Fin p.1.length → ℝ) (z : betaLocal (relationRing p)) :
    sourceRealHom p r + ∑ i, sourceLocHom p i (z i) =
      sourceDiag p (sourceScale p • r, fun i => sourceScale p • z i) := by
  have h : ∑ i, sourceLocHom p i (z i) = sourceDiag p (0, fun i => sourceScale p • z i) := by
    simp only [sourceLocHom_apply]
    rw [← map_sum]
    congr 1
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]; simp
    rw [Prod.snd_sum]
    exact Finset.univ_sum_single (fun i => sourceScale p • z i)
  rw [h, sourceRealHom_apply, ← map_add]
  congr 1
  simp

theorem sourceRealHom_continuous : Continuous (sourceRealHom p) :=
  (sourceDiag_continuous p).comp
    (Continuous.prodMk (continuous_const_smul _) continuous_const)

theorem sourceLocHom_continuous (i : Fin (betaPrimes (relationRing p)).length) :
    Continuous (sourceLocHom p i) :=
  (sourceDiag_continuous p).comp
    (Continuous.prodMk continuous_const ((continuous_single i).comp (continuous_const_smul _)))

/-! ### Rational points of the diagonal lie in the return lattice -/

theorem source_Ar_cast (q : QCoordinateState p.1.length) :
    (CompanionSolenoid.Ar (sourceCompanion p)).mulVec (fun i => (q i : ℝ)) =
      fun i => ((ratAct (sourceCompanion p) q i : ℚ) : ℝ) := by
  funext i
  simp [CompanionSolenoid.Ar, ratAct, Matrix.mulVec, dotProduct, Matrix.map_apply]

theorem source_Ar_pow_cast (k : ℕ) (q : QCoordinateState p.1.length) :
    ((CompanionSolenoid.Ar (sourceCompanion p)) ^ k).mulVec (fun i => (q i : ℝ)) =
      fun i => ((((⇑(ratAct (sourceCompanion p)))^[k] q) i : ℚ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Function.iterate_succ_apply',
      source_Ar_cast]

theorem source_act_cast_iterate (ℓ : ℕ) [Fact ℓ.Prime] (k : ℕ) (q : QCoordinateState p.1.length) :
    (⇑(act ℓ (sourceCompanion p)))^[k] (fun i => ((q i : ℚ) : ℚ_[ℓ])) =
      fun i => ((((⇑(ratAct (sourceCompanion p)))^[k] q) i : ℚ) : ℚ_[ℓ]) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, act_cast, Function.iterate_succ_apply']

theorem source_Ar_pow_injective (k : ℕ) :
    Function.Injective ((CompanionSolenoid.Ar (sourceCompanion p) ^ k).mulVec) :=
  Matrix.mulVec_injective_iff_isUnit.2
    ((CompanionSolenoid.Ar_isUnit (sourceCompanion_det_ne_zero p)).pow k)

theorem source_intVec_nsmul (ℓ : ℕ) [Fact ℓ.Prime] (v : Fin p.1.length → ℤ) :
    BetaPrimary.intVec ℓ (fun j => ((sourceScale p : ℤ) * v j)) =
      sourceScale p • BetaPrimary.intVec ℓ v := by
  funext j
  simp [BetaPrimary.intVec]

/-- **Key lemma.** A diagonal image whose real part and local parts both reach an integral
vector `u` of the localized return group after `k` applications of `A` lies in the return lattice. -/
theorem sourceDiag_mem_returnLattice (k : ℕ) (u : Fin p.1.length → ℤ)
    (hu : (fun j => (u j : ℚ)) ∈ sourceLocalizedGroup p)
    (x : Fin p.1.length → ℝ) (w : betaLocal (relationRing p))
    (hx : ((CompanionSolenoid.Ar (sourceCompanion p)) ^ k).mulVec x = CompanionSolenoid.rv u)
    (hw : ∀ i, (primAct ((betaPrimes (relationRing p)).get i) (sourceCompanion p)
        (sourceCompanion_det_ne_zero p))^[k] (w i) =
      BetaPrimary.mk _ _ (BetaPrimary.intVec _ u)) :
    sourceDiag p (x, w) ∈ (sourceTiling p).returnLattice := by
  obtain ⟨q0, hq0⟩ := ratAct_iterate_surjective (sourceCompanion p)
    (sourceCompanion_det_ne_zero p) k (fun j => (u j : ℚ))
  have hq0Q : q0 ∈ sourceLocalizedGroup p :=
    sourceLocalizedGroup_of_iterate_mem p k q0 (by rw [hq0]; exact hu)
  refine ⟨⟨q0, hq0Q⟩, ?_⟩
  rw [sourceG_eq]
  congr 1
  refine Prod.ext ?_ ?_
  · apply source_Ar_pow_injective p k
    change _ = ((CompanionSolenoid.Ar (sourceCompanion p)) ^ k).mulVec x
    rw [hx, source_Ar_pow_cast, hq0]
    funext j
    simp [CompanionSolenoid.rv]
  · funext i
    apply (Function.Injective.iterate (primAct_bijective _ _ (sourceCompanion_det_ne_zero p)).1 k)
    rw [hw i, primAct_iterate_mk]
    congr 1
    rw [source_act_cast_iterate, hq0]
    funext j
    simp [BetaPrimary.intVec]

theorem source_integral (v : Fin p.1.length → ℤ) :
    sourceRealHom p (CompanionSolenoid.rv v) +
        ∑ i, sourceLocHom p i (BetaPrimary.mk _ _ (BetaPrimary.intVec
          ((betaPrimes (relationRing p)).get i) v)) ∈ (sourceTiling p).returnLattice := by
  rw [source_real_add_loc]
  refine sourceDiag_mem_returnLattice p 0 (fun j => ((sourceScale p : ℤ) * v j)) ?_ _ _ ?_ ?_
  · have := sourceScale_mem p v
    convert this using 2 with j
    push_cast; rfl
  · funext j; simp [CompanionSolenoid.rv]
  · intro i
    simp only [Function.iterate_zero, id_eq]
    rw [source_intVec_nsmul, map_nsmul]

/-! ### Rational compatibility, generation, direction -/

theorem source_primAct_iterate_nsmul (i : Fin (betaPrimes (relationRing p)).length) (k N : ℕ)
    (w : Prim ((betaPrimes (relationRing p)).get i) (sourceCompanion p)) :
    (primAct ((betaPrimes (relationRing p)).get i) (sourceCompanion p)
        (sourceCompanion_det_ne_zero p))^[k] (N • w) =
      N • (primAct ((betaPrimes (relationRing p)).get i) (sourceCompanion p)
        (sourceCompanion_det_ne_zero p))^[k] w := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_nsmul]

theorem source_rational :
    (CompanionSolenoid.CarryTarget.mk (sourceRealHom p) (sourceLocHom p) (sourceTiling p).returnLattice
      (source_integral p)).RationalCompatible (sourceCompanion_det_ne_zero p) := by
  intro k v r z hr hz
  change sourceRealHom p r + ∑ i, sourceLocHom p i (z i) ∈ (sourceTiling p).returnLattice
  rw [source_real_add_loc]
  refine sourceDiag_mem_returnLattice p k (fun j => ((sourceScale p : ℤ) * v j)) ?_ _ _ ?_ ?_
  · have := sourceScale_mem p v
    convert this using 2 with j
    push_cast; rfl
  · have hN : sourceScale p • r = ((sourceScale p : ℝ)) • r := (Nat.cast_smul_eq_nsmul ℝ _ _).symm
    rw [hN, Matrix.mulVec_smul, hr]
    funext j; simp [CompanionSolenoid.rv]
  · intro i
    rw [source_primAct_iterate_nsmul, hz i, source_intVec_nsmul, map_nsmul]

theorem sourceEval_principal_ne : realEvaluation p.domain.β (principalRight p.domain) ≠ 0 :=
  (pP_pos p).ne'

theorem sourceStable_principal : powerBasisStableProjection p.domain (principalRight p.domain) = 0 := by
  change principalRight p.domain - (realEvaluation p.domain.β (principalRight p.domain) /
    realEvaluation p.domain.β (principalRight p.domain)) • principalRight p.domain = 0
  rw [div_self (sourceEval_principal_ne p), one_smul, sub_self]

theorem sourceDiag_readback (y : PT p × ℝ) :
    sourceDiag p (sourceReadback p y, (y.1 : sourceMTTarget p).2) = y := by
  have hy : realEvaluation p.domain.β (y.1 : sourceMTTarget p).1 = 0 := y.1.property
  have hc := sourceValueScale_ne p
  have hu := sourceEval_principal_ne p
  refine Prod.ext (Subtype.ext (Prod.ext ?_ rfl)) ?_
  · change powerBasisStableProjection p.domain (sourceReadback p y) = _
    change powerBasisStableProjection p.domain ((y.1 : sourceMTTarget p).1 +
      (y.2 / (sourceValueScale p * realEvaluation p.domain.β (principalRight p.domain))) •
        principalRight p.domain) = _
    rw [map_add, map_smul, sourceStable_principal, smul_zero, add_zero,
      powerBasisStableProjection_fixes_kernel p.domain _ hy]
  · change sourceValueScale p * realEvaluation p.domain.β ((y.1 : sourceMTTarget p).1 +
      (y.2 / (sourceValueScale p * realEvaluation p.domain.β (principalRight p.domain))) •
        principalRight p.domain) = y.2
    rw [realEvaluation_add', realEvaluation_smul', hy, zero_add]
    field_simp

theorem source_generates :
    (CompanionSolenoid.CarryTarget.mk (sourceRealHom p) (sourceLocHom p) (sourceTiling p).returnLattice
      (source_integral p)).Generates := by
  intro g
  have hN : (sourceScale p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (sourceScale_pos p).ne'
  refine ⟨((sourceScale p : ℝ))⁻¹ • sourceReadback p g,
    fun i => ((sourceScale p : ℚ_[(betaPrimes (relationRing p)).get i])⁻¹) • (g.1 : sourceMTTarget p).2 i, ?_⟩
  change g - (sourceRealHom p _ + ∑ i, sourceLocHom p i _) ∈ (sourceTiling p).returnLattice
  rw [source_real_add_loc]
  have h1 : sourceScale p • (((sourceScale p : ℝ))⁻¹ • sourceReadback p g) = sourceReadback p g := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hN, one_smul]
  have h2 : ∀ i, sourceScale p • (((sourceScale p : ℚ_[(betaPrimes (relationRing p)).get i]))⁻¹ •
      (g.1 : sourceMTTarget p).2 i) = (g.1 : sourceMTTarget p).2 i := by
    intro i
    have hq : (sourceScale p : ℚ_[(betaPrimes (relationRing p)).get i]) ≠ 0 :=
      Nat.cast_ne_zero.2 (sourceScale_pos p).ne'
    rw [← Nat.cast_smul_eq_nsmul ℚ_[(betaPrimes (relationRing p)).get i], smul_smul,
      mul_inv_cancel₀ hq, one_smul]
  have h3 : (fun i => sourceScale p • (((sourceScale p : ℚ_[(betaPrimes (relationRing p)).get i]))⁻¹ •
      (g.1 : sourceMTTarget p).2 i)) = (g.1 : sourceMTTarget p).2 := funext h2
  rw [h1, h3, sourceDiag_readback, sub_self]
  exact (sourceTiling p).returnLattice.zero_mem

/-- **The time direction**: the Perron direction of height one is pure time in the ambient. -/
theorem source_real_direction (t : ℝ) :
    sourceRealHom p (t • (Implementation.Substitutions.SourceCoordinates.direction p).vector) =
      ((0 : PT p), sourceValueScale p * (sourceScale p : ℝ) * t) := by
  have hu := sourceEval_principal_ne p
  have hv : (Implementation.Substitutions.SourceCoordinates.direction p).vector =
      (realEvaluation p.domain.β (principalRight p.domain))⁻¹ • principalRight p.domain := rfl
  have h1 := Implementation.Substitutions.SourceCoordinates.direction_height_one p
  refine Prod.ext (Subtype.ext (Prod.ext ?_ rfl)) ?_
  · change powerBasisStableProjection p.domain (sourceScale p • t • (Implementation.Substitutions.SourceCoordinates.direction p).vector) = 0
    rw [hv, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, map_smul, sourceStable_principal]
    simp
  · change sourceValueScale p * realEvaluation p.domain.β
      (sourceScale p • t • (Implementation.Substitutions.SourceCoordinates.direction p).vector) = _
    rw [← Nat.cast_smul_eq_nsmul ℝ, realEvaluation_smul', realEvaluation_smul', h1]
    ring

/-- **The default configuration**: only the matrix (the row's companion) and the word data
(the localized return group) enter; the primes, scale, embeddings and every obligation are
computed or proved here. -/
noncomputable def sourceSolenoidPresentation :
    (sourceTiling p).SolenoidPresentation (sourceCompanion p)
      (fun i : Fin (betaPrimes (relationRing p)).length => (betaPrimes (relationRing p)).get i) where
  real := sourceRealHom p
  loc := sourceLocHom p
  integral := source_integral p
  real_continuous := sourceRealHom_continuous p
  loc_continuous := sourceLocHom_continuous p
  det_ne := sourceCompanion_det_ne_zero p
  primes_injective := List.nodup_iff_injective_get.1 (List.nodup_dedup _)
  rational := source_rational p
  generates := source_generates p

#print axioms sourceSolenoidPresentation
#print axioms source_real_direction

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
