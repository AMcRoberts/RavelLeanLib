import Mathlib

/-!
# Osterwalder–Schrader reconstruction of a transfer operator

An `OSSystem` on a compact space: a probability measure, a reflection `θ` and an invertible unit
time shift `τ`, both measure preserving, with `θ τ = τ⁻¹ θ`, and a subspace `Pos` of continuous
positive-time observables, closed under `τ`, on which `Re ∫ G · conj (G ∘ θ) ≥ 0`.

* `osCoreG`: `⟨G, G'⟩ = ∫ conj (G ∘ θ) · G'` is a Hermitian positive semidefinite form on `Pos`.
* `OSHilbertG`: its Hilbert space (completed separation quotient).
* `transfer_symm`: `T G = G ∘ τ` is symmetric for the OS form.
* `transfer_contraction`: `‖T G‖ ≤ ‖G‖`. The norms `bₖ = ‖Tᵏ G‖` are log-convex
  (`bₖ₊₁² ≤ bₖ bₖ₊₂` by Cauchy–Schwarz and symmetry) and bounded by `sup |G|`, so nonincreasing.
* `transferOp`: the transfer operator on the Hilbert space, a contraction.
-/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Topology

noncomputable section

variable (X : Type*) [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Reflection-positive data with a time shift. -/
structure OSSystem where
  μ : Measure X
  prob : IsProbabilityMeasure μ
  θ : X → X
  θ_cont : Continuous θ
  θ_invol : ∀ x, θ (θ x) = x
  θ_mp : MeasurePreserving θ μ μ
  τ : X → X
  τi : X → X
  τ_cont : Continuous τ
  τi_cont : Continuous τi
  τ_left : ∀ x, τi (τ x) = x
  τ_right : ∀ x, τ (τi x) = x
  τ_mp : MeasurePreserving τ μ μ
  θτ : ∀ x, θ (τ x) = τi (θ x)
  Pos : Submodule ℂ C(X, ℂ)
  pos_shift : ∀ G ∈ Pos, G.comp ⟨τ, τ_cont⟩ ∈ Pos
  positive : ∀ G ∈ Pos, 0 ≤ (∫ x, G x * starRingEnd ℂ (G (θ x)) ∂μ).re

variable {X}
variable (S : OSSystem X)

/-- Positive-time observables, with only the OS structure. -/
def OSPreG : Type _ := S.Pos

instance : AddCommGroup (OSPreG S) := inferInstanceAs (AddCommGroup S.Pos)
instance : Module ℂ (OSPreG S) := inferInstanceAs (Module ℂ S.Pos)

/-- The underlying function. -/
def OSPreG.val {S : OSSystem X} (G : OSPreG S) : C(X, ℂ) := (show S.Pos from G).val

def OSSystem.θEquiv : X ≃ᵐ X where
  toFun := S.θ
  invFun := S.θ
  left_inv := S.θ_invol
  right_inv := S.θ_invol
  measurable_toFun := S.θ_cont.measurable
  measurable_invFun := S.θ_cont.measurable

def OSSystem.τEquiv : X ≃ᵐ X where
  toFun := S.τ
  invFun := S.τi
  left_inv := S.τ_left
  right_inv := S.τ_right
  measurable_toFun := S.τ_cont.measurable
  measurable_invFun := S.τi_cont.measurable

/-- The OS form. -/
def osInnerG (G G' : OSPreG S) : ℂ := ∫ x, starRingEnd ℂ (G.val (S.θ x)) * G'.val x ∂S.μ

theorem osInnerG_integrable (G G' : OSPreG S) :
    Integrable (fun x => starRingEnd ℂ (G.val (S.θ x)) * G'.val x) S.μ := by
  have := S.prob
  exact ((Complex.continuous_conj.comp (G.val.continuous.comp S.θ_cont)).mul
    G'.val.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem θ_integral (f : X → ℂ) : ∫ x, f (S.θ x) ∂S.μ = ∫ x, f x ∂S.μ :=
  S.θ_mp.integral_comp S.θEquiv.measurableEmbedding f

theorem τ_integral (f : X → ℂ) : ∫ x, f (S.τ x) ∂S.μ = ∫ x, f x ∂S.μ :=
  S.τ_mp.integral_comp S.τEquiv.measurableEmbedding f

/-- **The OS core.** -/
instance osCoreG : PreInnerProductSpace.Core ℂ (OSPreG S) where
  inner := osInnerG S
  conj_inner_symm x y := by
    show starRingEnd ℂ (osInnerG S y x) = osInnerG S x y
    unfold osInnerG
    rw [← integral_conj]
    have e := θ_integral S (fun z => y.val z * starRingEnd ℂ (x.val (S.θ z)))
    simp only [S.θ_invol] at e
    calc ∫ z, starRingEnd ℂ (starRingEnd ℂ (y.val (S.θ z)) * x.val z) ∂S.μ
        = ∫ z, y.val (S.θ z) * starRingEnd ℂ (x.val z) ∂S.μ := by
          simp only [map_mul, Complex.conj_conj]
      _ = ∫ z, y.val z * starRingEnd ℂ (x.val (S.θ z)) ∂S.μ := e
      _ = _ := integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
  re_inner_nonneg x := by
    show 0 ≤ (osInnerG S x x).re
    have e : osInnerG S x x = ∫ z, x.val z * starRingEnd ℂ (x.val (S.θ z)) ∂S.μ :=
      integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
    rw [e]
    exact S.positive x.val x.2
  add_left x y z := by
    show osInnerG S (x + y) z = osInnerG S x z + osInnerG S y z
    unfold osInnerG
    rw [← integral_add (osInnerG_integrable S x z) (osInnerG_integrable S y z)]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    show starRingEnd ℂ ((x.val + y.val) (S.θ w)) * z.val w = _
    simp only [ContinuousMap.add_apply, map_add, add_mul]
  smul_left x y r := by
    show osInnerG S (r • x) y = starRingEnd ℂ r * osInnerG S x y
    unfold osInnerG
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    show starRingEnd ℂ ((r • x.val) (S.θ w)) * y.val w = _
    simp only [ContinuousMap.smul_apply, smul_eq_mul, map_mul, mul_assoc]

instance : SeminormedAddCommGroup (OSPreG S) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
instance : InnerProductSpace ℂ (OSPreG S) := InnerProductSpace.ofCore (osCoreG S)

/-- **The OS Hilbert space.** -/
abbrev OSHilbertG := UniformSpace.Completion (SeparationQuotient (OSPreG S))

theorem inner_eq_osInnerG (G G' : OSPreG S) : inner ℂ G G' = osInnerG S G G' := rfl

/-! ## The transfer operator on observables -/

/-- `T G = G ∘ τ`. -/
def transferPre : OSPreG S →ₗ[ℂ] OSPreG S where
  toFun G := (⟨G.val.comp ⟨S.τ, S.τ_cont⟩, S.pos_shift _ (show S.Pos from G).2⟩ : S.Pos)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem transferPre_val (G : OSPreG S) (x : X) : (transferPre S G).val x = G.val (S.τ x) := rfl

/-- **Symmetry of the transfer.** -/
theorem transfer_symm (G G' : OSPreG S) :
    osInnerG S (transferPre S G) G' = osInnerG S G (transferPre S G') := by
  unfold osInnerG
  simp only [transferPre_val]
  have e := τ_integral S (fun y => starRingEnd ℂ (G.val (S.τ (S.θ (S.τi y)))) * G'.val (S.τ (S.τi y)))
  -- θ (τi y) = τ (θ y)
  have hθ : ∀ y, S.θ (S.τi y) = S.τ (S.θ y) := fun y => by
    have := S.θτ (S.τi y)
    rw [S.τ_right] at this
    rw [← S.τ_right (S.θ (S.τi y)), ← this]
  have hθ' : ∀ y, S.θ (S.τ y) = S.τi (S.θ y) := S.θτ
  calc ∫ x, starRingEnd ℂ (G.val (S.τ (S.θ x))) * G'.val x ∂S.μ
      = ∫ y, starRingEnd ℂ (G.val (S.θ y)) * G'.val (S.τ y) ∂S.μ := by
        rw [← τ_integral S (fun x => starRingEnd ℂ (G.val (S.τ (S.θ x))) * G'.val x)]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [hθ', S.τ_right]
    _ = _ := rfl

theorem norm_le_sup (G : OSPreG S) (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ x, ‖G.val x‖ ≤ C) : ‖G‖ ≤ C := by
  have := S.prob
  rw [InnerProductSpace.Core.norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  refine Real.sqrt_le_iff.mpr ⟨hC0, ?_⟩
  show (osInnerG S G G).re ≤ C ^ 2
  calc (osInnerG S G G).re ≤ ‖osInnerG S G G‖ := Complex.re_le_norm _
    _ ≤ ∫ x, ‖starRingEnd ℂ (G.val (S.θ x)) * G.val x‖ ∂S.μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _x, C ^ 2 ∂S.μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (integrable_const _) (Eventually.of_forall fun x => ?_)
        simp only [norm_mul, Complex.norm_conj]
        nlinarith [hC (S.θ x), hC x, norm_nonneg (G.val (S.θ x)), norm_nonneg (G.val x)]
    _ = C ^ 2 := by simp

theorem transfer_pow_val (G : OSPreG S) (k : ℕ) (x : X) :
    (((transferPre S)^k) G).val x = G.val (S.τ^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, transferPre_val, ih, Function.iterate_succ_apply]

/-- A nonnegative, log-convex, bounded sequence does not increase at its first step. -/
theorem logconvex_bounded_le (b : ℕ → ℝ) (h0 : ∀ k, 0 ≤ b k)
    (hlc : ∀ k, b (k + 1) ^ 2 ≤ b k * b (k + 2)) (C : ℝ) (hC : ∀ k, b k ≤ C) : b 1 ≤ b 0 := by
  by_contra hcon
  push Not at hcon
  have hb0 : 0 < b 0 := by
    rcases (h0 0).lt_or_eq with h | h
    · exact h
    · exfalso
      have := hlc 0
      rw [← h, zero_mul] at this
      have : b 1 = 0 := by nlinarith [h0 1]
      linarith
  set r := b 1 / b 0 with hr_def
  have hr : 1 < r := by rw [hr_def, lt_div_iff₀ hb0]; linarith
  have key : ∀ k, r ^ k * b 0 ≤ b k ∧ 0 < b k ∧ r * b k ≤ b (k + 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp, hb0, ?_⟩
      rw [hr_def, div_mul_cancel₀ _ hb0.ne']
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have hpos : 0 < b (k + 1) := lt_of_lt_of_le (by positivity) h3
      refine ⟨?_, hpos, ?_⟩
      · calc r ^ (k + 1) * b 0 = r * (r ^ k * b 0) := by ring
          _ ≤ r * b k := mul_le_mul_of_nonneg_left h1 (by linarith)
          _ ≤ b (k + 1) := h3
      · have h5 := hlc k
        have h6 : (r * b k) * b (k + 1) ≤ b (k + 1) * b (k + 1) :=
          mul_le_mul_of_nonneg_right h3 hpos.le
        have h4 : b k * (r * b (k + 1)) ≤ b k * b (k + 2) := by nlinarith
        exact le_of_mul_le_mul_left h4 h2
  have ht : Tendsto (fun k => r ^ k * b 0) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hr).atTop_mul_const hb0
  obtain ⟨k, hk⟩ := (ht.eventually_gt_atTop C).exists
  linarith [(key k).1, hC k]

/-- **The transfer is a contraction.** -/
theorem transfer_contraction (G : OSPreG S) : ‖transferPre S G‖ ≤ ‖G‖ := by
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ G.val.continuous.continuousOn
  set b : ℕ → ℝ := fun k => ‖((transferPre S)^k) G‖ with hb
  have hbound : ∀ k, b k ≤ max C 0 := fun k =>
    norm_le_sup S _ (max C 0) (le_max_right _ _) fun x => by
      rw [transfer_pow_val]; exact (hC _ trivial).trans (le_max_left _ _)
  have hlc : ∀ k, b (k + 1) ^ 2 ≤ b k * b (k + 2) := by
    intro k
    set y := ((transferPre S)^k) G
    have e1 : ((transferPre S)^(k + 1)) G = transferPre S y := by rw [pow_succ', Module.End.mul_apply]
    have e2 : ((transferPre S)^(k + 2)) G = transferPre S (transferPre S y) := by
      rw [show k + 2 = (k + 1) + 1 by ring, pow_succ', Module.End.mul_apply, e1]
    simp only [hb, e1, e2]
    have hsq : ‖transferPre S y‖ ^ 2 = (inner ℂ y (transferPre S (transferPre S y))).re := by
      rw [@norm_sq_eq_re_inner ℂ, inner_eq_osInnerG, inner_eq_osInnerG, transfer_symm]
      rfl
    rw [hsq]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have := logconvex_bounded_le b (fun _ => norm_nonneg _) hlc (max C 0) hbound
  simpa [hb] using this

/-! ## The transfer operator on the Hilbert space -/

/-- The transfer as a continuous linear map of observables. -/
def transferCLM : OSPreG S →L[ℂ] OSPreG S :=
  (transferPre S).mkContinuous 1 fun G => by rw [one_mul]; exact transfer_contraction S G

/-- The transfer on the separation quotient. -/
def transferSQ : SeparationQuotient (OSPreG S) →L[ℂ] SeparationQuotient (OSPreG S) :=
  SeparationQuotient.liftCLM ((SeparationQuotient.mkCLM ℂ (OSPreG S)).comp (transferCLM S))
    fun x y hxy => by
      show SeparationQuotient.mk (transferCLM S x) = SeparationQuotient.mk (transferCLM S y)
      rw [SeparationQuotient.mk_eq_mk, Metric.inseparable_iff, dist_eq_norm]
      rw [Metric.inseparable_iff, dist_eq_norm] at hxy
      rw [← map_sub]
      exact le_antisymm ((transfer_contraction S _).trans_eq hxy) (norm_nonneg _)

/-- **The transfer operator** on the OS Hilbert space. -/
def transferOp : OSHilbertG S →L[ℂ] OSHilbertG S :=
  ((UniformSpace.Completion.toComplL (𝕜 := ℂ)).comp (transferSQ S)).extend
    (UniformSpace.Completion.toComplL (𝕜 := ℂ))

/-- The OS vector of an observable. -/
def osVecG (G : OSPreG S) : OSHilbertG S :=
  ((SeparationQuotient.mk G : SeparationQuotient (OSPreG S)) : OSHilbertG S)

theorem osVecG_inner (G G' : OSPreG S) :
    inner ℂ (osVecG S G) (osVecG S G') = osInnerG S G G' := by
  unfold osVecG
  rw [UniformSpace.Completion.inner_coe, SeparationQuotient.inner_mk_mk]
  rfl

theorem transferOp_coe (a : SeparationQuotient (OSPreG S)) :
    transferOp S (a : OSHilbertG S) = ((transferSQ S a : SeparationQuotient (OSPreG S)) : OSHilbertG S) :=
  ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _) a

theorem transferOp_vec (G : OSPreG S) : transferOp S (osVecG S G) = osVecG S (transferPre S G) := by
  unfold osVecG
  rw [transferOp_coe]
  congr 1

/-- **The transfer operator is self-adjoint.** -/
theorem transferOp_symm (x y : OSHilbertG S) :
    inner ℂ (transferOp S x) y = inner ℂ x (transferOp S y) := by
  induction x, y using UniformSpace.Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq ((transferOp S).continuous.fst'.inner continuous_snd)
      (continuous_fst.inner ((transferOp S).continuous.snd'))
  | ih a b =>
    obtain ⟨G, rfl⟩ := SeparationQuotient.surjective_mk a
    obtain ⟨G', rfl⟩ := SeparationQuotient.surjective_mk b
    have e1 := transferOp_vec S G
    have e2 := transferOp_vec S G'
    unfold osVecG at e1 e2
    rw [e1, e2]
    have := transfer_symm S G G'
    rw [← osVecG_inner, ← osVecG_inner] at this
    exact this

/-- **The transfer operator is a contraction.** -/
theorem transferOp_contraction (x : OSHilbertG S) : ‖transferOp S x‖ ≤ ‖x‖ := by
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le ((transferOp S).continuous.norm) continuous_norm
  | ih a =>
    obtain ⟨G, rfl⟩ := SeparationQuotient.surjective_mk a
    have e1 := transferOp_vec S G
    unfold osVecG at e1
    rw [e1, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe,
      SeparationQuotient.norm_mk, SeparationQuotient.norm_mk]
    exact transfer_contraction S G

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.transferOp_symm
#print axioms Foundations.Substitutions.WilsonTick.transferOp_contraction
