import Foundations.Substitutions.Model.NativeMass
import Foundations.Substitutions.Model.Diamagnetic

/-! The native gap with a non-abelian link field, and why it is not a Wilson time step.

Put a contraction of a Hilbert space on every edge of the unmatched-overlap graph. The native
lower bound for `1 - P` holds for the twisted operator with the same constant, whatever the link
field. But the twisted operator acts at a fixed link field, so it commutes with multiplication by
every function of the field; a time step with two positive off-diagonal entries does not. -/

namespace Foundations.Substitutions.YangMills

open Foundations.Substitutions.Model Foundations.Substitutions.Dynamics.SurvivalMass MeasureTheory
open PisotSpec Foundations.Substitutions.Model.PisotMassGap

section Tagged

variable {Node Act Edge : Type*} [Fintype Node] [Nonempty Node] [Fintype Edge]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The transfer with a link variable on every edge. -/
noncomputable def taggedTransfer (K : Kernel Node Act Edge) (link : Node → Edge → E →L[ℂ] E) (a : Act)
    (f : Node → E) (s : Node) : E := ∑ e, (K.weight s a e : ℂ) • link s e (f (K.target s a e))

/-- A change of frame at the nodes conjugates the link variables. -/
theorem tagged_covariant (K : Kernel Node Act Edge) (link : Node → Edge → E →L[ℂ] E) (a : Act)
    (g : Node → E ≃L[ℂ] E) (f : Node → E) (s : Node) :
    taggedTransfer K (fun s e => ((g s : E →L[ℂ] E).comp (link s e)).comp ((g (K.target s a e)).symm : E →L[ℂ] E)) a
      (fun t => g t (f t)) s = g s (taggedTransfer K link a f s) := by
  simp only [taggedTransfer,map_sum,map_smul]
  exact Finset.sum_congr rfl fun e _ => by simp

theorem tagged_residual (K : Kernel Node Act Edge) (link : Node → Edge → E →L[ℂ] E) (a : Act)
    (contract : ∀ s e v, ‖link s e v‖ ≤ ‖v‖) (f : Node → E) (s : Node) :
    ‖f s‖ ≤ K.transfer a (fun t => ‖f t‖) s + ‖f s - taggedTransfer K link a f s‖ := by
  have dom : ‖taggedTransfer K link a f s‖ ≤ K.transfer a (fun t => ‖f t‖) s := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (K.nonneg s a e)]
    exact mul_le_mul_of_nonneg_left (contract s e _) (K.nonneg s a e)
  calc ‖f s‖ = ‖taggedTransfer K link a f s + (f s - taggedTransfer K link a f s)‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add dom le_rfl)

/-- The neutral lower bound holds for every link field. -/
theorem tagged_gap (K : Kernel Node Act Edge) (link : Node → Edge → E →L[ℂ] E) (a : Act)
    (contract : ∀ s e v, ‖link s e v‖ ≤ ‖v‖) (reachable : ∀ s, ReachesAbsorption K a s) {gap : ℝ} (gap0 : 0 ≤ gap)
    (neutral : ∀ z : Node → ℝ, gap*(∑ s, (z s)^2) ≤ ∑ s, (z s - K.transfer a z s)^2) (f : Node → E) :
    gap*(∑ s, ‖f s‖^2) ≤ ∑ s, ‖f s - taggedTransfer K link a f s‖^2 := by
  obtain ⟨z,equation⟩ := (boundary_invertible_of_reachable K a reachable).2
    (fun s => ‖f s - taggedTransfer K link a f s‖)
  have point (s : Node) : z s - K.transfer a z s = ‖f s - taggedTransfer K link a f s‖ := congrFun equation s
  have below := escaping_subsolution_nonpositive K a reachable (fun s => ‖f s‖ - z s) (fun s => by
    have t := congrFun ((kernelLinearTransfer K a).map_sub (fun t => ‖f t‖) z) s
    change K.transfer a (fun t => ‖f t‖ - z t) s = K.transfer a (fun t => ‖f t‖) s - K.transfer a z s at t
    rw [t]
    linarith [tagged_residual K link a contract f s,point s])
  calc gap*(∑ s, ‖f s‖^2) ≤ gap*(∑ s, (z s)^2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) gap0
        have : ‖f s‖ ≤ z s := sub_nonpos.mp (below s)
        nlinarith [norm_nonneg (f s)]
    _ ≤ ∑ s, (z s - K.transfer a z s)^2 := neutral z
    _ = _ := Finset.sum_congr rfl fun s _ => by rw [point]

/-- The bound averaged over any law of the link field, for example the Wilson law. -/
theorem tagged_gap_average {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (K : Kernel Node Act Edge) (a : Act)
    (link : Ω → Node → Edge → E →L[ℂ] E) (contract : ∀ U s e v, ‖link U s e v‖ ≤ ‖v‖)
    (reachable : ∀ s, ReachesAbsorption K a s) {gap : ℝ} (gap0 : 0 ≤ gap)
    (neutral : ∀ z : Node → ℝ, gap*(∑ s, (z s)^2) ≤ ∑ s, (z s - K.transfer a z s)^2) (f : Ω → Node → E)
    (left : Integrable (fun U => ∑ s, ‖f U s‖^2) μ)
    (right : Integrable (fun U => ∑ s, ‖f U s - taggedTransfer K (link U) a (f U) s‖^2) μ) :
    gap*∫ U, ∑ s, ‖f U s‖^2 ∂μ ≤ ∫ U, ∑ s, ‖f U s - taggedTransfer K (link U) a (f U) s‖^2 ∂μ := by
  rw [← integral_const_mul]
  exact integral_mono (left.const_mul gap) right fun U => tagged_gap K (link U) a (contract U) reachable gap0 neutral (f U)

/-- The twisted operator commutes with multiplication by any function of the link field. -/
theorem tagged_commutes {Ω : Type*} (K : Kernel Node Act Edge) (a : Act) (link : Ω → Node → Edge → E →L[ℂ] E)
    (F : Ω → ℂ) (f : Ω → Node → E) (U : Ω) (s : Node) :
    taggedTransfer K (link U) a (fun t => F U • f U t) s = F U • taggedTransfer K (link U) a (f U) s := by
  simp only [taggedTransfer,map_smul,Finset.smul_sum]
  exact Finset.sum_congr rfl fun e _ => smul_comm _ _ _

/-- A matrix that commutes with all multiplications moves nothing between different fields. -/
theorem commutes_diagonal {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (T : Matrix Ω Ω ℂ)
    (commutes : ∀ F : Ω → ℂ, T * Matrix.diagonal F = Matrix.diagonal F * T) {U V : Ω} (ne : U ≠ V) : T U V = 0 := by
  have h := congrFun (congrFun (commutes (Pi.single V 1)) U) V
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Pi.single_eq_same,Pi.single_eq_of_ne ne] at h
  simpa using h

end Tagged

section Native

variable {Label V : Type*} [DecidableEq Label] [Fintype V] [DecidableEq V] (C : CompletePacket Label V ℝ) [Nonempty C.NC]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The native ground energy bounds the twisted operator for every link field. -/
theorem native_tagged_gap (paths : ∀ i : C.NC, C.ReachesCoincidence i) (link : C.NC → C.NC → E →L[ℂ] E)
    (contract : ∀ s e v, ‖link s e v‖ ≤ ‖v‖) (f : C.NC → E) :
    C.neutralGroundEnergy*(∑ s, ‖f s‖^2) ≤ ∑ s, ‖f s - taggedTransfer C.ncKernel link () f s‖^2 := by
  refine tagged_gap C.ncKernel link () contract (fun i => C.reachesCoincidence_reachesAbsorption i (paths i))
    (C.neutral_ground_positive_iff_access.mpr paths).le (fun z => ?_) f
  have b := gram_leastEigenvalue_quadratic_bound (1 - C.neutralSurvival) z
  have e (s : C.NC) : (1 - C.neutralSurvival).mulVec z s = z s - C.ncKernel.transfer () z s := by
    rw [Matrix.sub_mulVec,Matrix.one_mulVec]
    rfl
  simp only [e] at b
  exact b

end Native

/-- For an irreducible Pisot substitution on at least two letters the bound is positive. -/
theorem pisot_tagged_gap {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ} (pisot : IsPisotPoly σ.mat.charpoly β)
    (det : σ.mat.det ≠ 0) (lengths : σ.LengthVec β ℓ) (size : 2 ≤ n) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    letI := nodeFintype pisot det lengths; letI := Classical.decEq (Node σ β ℓ)
    ∃ gap : ℝ, 0 < gap ∧ ∀ (link : (packet pisot det lengths).NC → (packet pisot det lengths).NC → E →L[ℂ] E),
      (∀ s e v, ‖link s e v‖ ≤ ‖v‖) → ∀ f : (packet pisot det lengths).NC → E,
        gap*(∑ s, ‖f s‖^2) ≤ ∑ s, ‖f s - taggedTransfer (packet pisot det lengths).ncKernel link () f s‖^2 := by
  let _ := nodeFintype pisot det lengths
  let _ := Classical.decEq (Node σ β ℓ)
  have ne := nc_nonempty pisot det lengths size
  exact ⟨_,ground_energy_pos pisot det lengths,fun link contract f =>
    native_tagged_gap _ (access pisot det lengths) link contract f⟩

end Foundations.Substitutions.YangMills
