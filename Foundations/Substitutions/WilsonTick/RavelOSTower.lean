import Foundations.Substitutions.WilsonTick.RavelOSTransfer

/-!
# Towers of OS systems: dyadic time

A coarse OS system `S` and a fine one `S'` linked by a continuous map `c : X' → X` that pushes the
fine measure to the coarse one, commutes with the reflections, carries positive-time observables
to positive-time observables, and turns two fine time steps into one coarse step.

* `embedPre`: `G ↦ G ∘ c`, an isometry of the OS forms (`embedPre_inner`).
* `embedPre_transfer`: `E (T G) = T'² (E G)`: one coarse step is two fine steps.

Applied to the levels of the infinite-volume Wilson solenoid this is a contraction semigroup indexed
by dyadic times on the inductive limit of the OS spaces.
-/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Topology

noncomputable section

variable {X X' : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace X'] [CompactSpace X'] [MeasurableSpace X'] [BorelSpace X']

/-- A refinement link between a coarse and a fine OS system. -/
structure OSLink (S : OSSystem X) (S' : OSSystem X') where
  c : X' → X
  c_cont : Continuous c
  push : S'.μ.map c = S.μ
  refl : ∀ x, c (S'.θ x) = S.θ (c x)
  pos : ∀ G ∈ S.Pos, G.comp ⟨c, c_cont⟩ ∈ S'.Pos
  step : ∀ x, c (S'.τ (S'.τ x)) = S.τ (c x)

variable {S : OSSystem X} {S' : OSSystem X'} (K : OSLink S S')

/-- The refinement embedding of observables. -/
def embedPre : OSPreG S →ₗ[ℂ] OSPreG S' where
  toFun G := (⟨G.val.comp ⟨K.c, K.c_cont⟩, K.pos _ (show S.Pos from G).2⟩ : S'.Pos)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem embedPre_val (G : OSPreG S) (x : X') : (embedPre K G).val x = G.val (K.c x) := rfl

/-- **The refinement embedding is an isometry of the OS forms.** -/
theorem embedPre_inner (G G' : OSPreG S) :
    osInnerG S' (embedPre K G) (embedPre K G') = osInnerG S G G' := by
  unfold osInnerG
  simp only [embedPre_val, K.refl]
  rw [← K.push]
  exact (integral_map (f := fun y => starRingEnd ℂ (G.val (S.θ y)) * G'.val y)
    K.c_cont.measurable.aemeasurable
    ((Complex.continuous_conj.comp (G.val.continuous.comp S.θ_cont)).mul
      G'.val.continuous).aestronglyMeasurable).symm

theorem embedPre_norm (G : OSPreG S) : ‖embedPre K G‖ = ‖G‖ := by
  rw [InnerProductSpace.Core.norm_eq_sqrt_re_inner (𝕜 := ℂ),
    InnerProductSpace.Core.norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  congr 2
  exact embedPre_inner K G G

/-- **One coarse step is two fine steps.** -/
theorem embedPre_transfer (G : OSPreG S) :
    embedPre K (transferPre S G) = transferPre S' (transferPre S' (embedPre K G)) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  show G.val (S.τ (K.c x)) = G.val (K.c (S'.τ (S'.τ x)))
  rw [K.step]

/-- The refinement embedding on OS vectors preserves inner products. -/
theorem embed_vec_inner (G G' : OSPreG S) :
    inner ℂ (osVecG S' (embedPre K G)) (osVecG S' (embedPre K G')) =
      inner ℂ (osVecG S G) (osVecG S G') := by
  rw [osVecG_inner, osVecG_inner, embedPre_inner]

/-- On OS vectors, the fine transfer applied twice is the coarse transfer. -/
theorem transferOp_two_steps (G : OSPreG S) :
    transferOp S' (transferOp S' (osVecG S' (embedPre K G))) =
      osVecG S' (embedPre K (transferPre S G)) := by
  rw [transferOp_vec, transferOp_vec, embedPre_transfer]

/-! ## The embedding on the Hilbert spaces -/

/-- The embedding as a continuous linear map of observables. -/
def embedCLM : OSPreG S →L[ℂ] OSPreG S' :=
  (embedPre K).mkContinuous 1 fun G => by rw [one_mul, embedPre_norm]

/-- The embedding on separation quotients. -/
def embedSQ : SeparationQuotient (OSPreG S) →L[ℂ] SeparationQuotient (OSPreG S') :=
  SeparationQuotient.liftCLM ((SeparationQuotient.mkCLM ℂ (OSPreG S')).comp (embedCLM K))
    fun x y hxy => by
      show SeparationQuotient.mk (embedCLM K x) = SeparationQuotient.mk (embedCLM K y)
      rw [SeparationQuotient.mk_eq_mk, Metric.inseparable_iff, dist_eq_norm]
      rw [Metric.inseparable_iff, dist_eq_norm] at hxy
      rw [← map_sub]
      show ‖embedPre K (x - y)‖ = 0
      rw [embedPre_norm, hxy]

/-- **The refinement embedding** of OS Hilbert spaces. -/
def embedOp : OSHilbertG S →L[ℂ] OSHilbertG S' :=
  ((UniformSpace.Completion.toComplL (𝕜 := ℂ)).comp (embedSQ K)).extend
    (UniformSpace.Completion.toComplL (𝕜 := ℂ))

theorem embedOp_coe (a : SeparationQuotient (OSPreG S)) :
    embedOp K (a : OSHilbertG S) = ((embedSQ K a : SeparationQuotient (OSPreG S')) : OSHilbertG S') :=
  ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _) a

theorem embedOp_vec (G : OSPreG S) : embedOp K (osVecG S G) = osVecG S' (embedPre K G) := by
  unfold osVecG
  rw [embedOp_coe]
  congr 1

theorem embedOp_norm (x : OSHilbertG S) : ‖embedOp K x‖ = ‖x‖ := by
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (embedOp K).continuous.norm continuous_norm
  | ih a =>
    obtain ⟨G, rfl⟩ := SeparationQuotient.surjective_mk a
    have e := embedOp_vec K G
    unfold osVecG at e
    rw [e, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe,
      SeparationQuotient.norm_mk, SeparationQuotient.norm_mk, embedPre_norm]

/-- **One coarse step is two fine steps**, on the Hilbert spaces. -/
theorem embedOp_transfer (x : OSHilbertG S) :
    embedOp K (transferOp S x) = transferOp S' (transferOp S' (embedOp K x)) := by
  induction x using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq ((embedOp K).continuous.comp (transferOp S).continuous)
      ((transferOp S').continuous.comp ((transferOp S').continuous.comp (embedOp K).continuous))
  | ih a =>
    obtain ⟨G, rfl⟩ := SeparationQuotient.surjective_mk a
    show embedOp K (transferOp S (osVecG S G)) =
      transferOp S' (transferOp S' (embedOp K (osVecG S G)))
    rw [transferOp_vec, embedOp_vec, embedOp_vec, transferOp_two_steps]

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.embedOp_transfer
