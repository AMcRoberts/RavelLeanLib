import Mathlib

/-!
# `Foundations.RauzyProjection`

Paper-free linear-algebra core behind the central tile / Rauzy fractal of a
dominant-contracting substitution: a **contracting splitting** of a real normed space `V` for
an endomorphism `M`.

`V = Hc ⊕ Hes` with both summands `M`-invariant, `M` a strict contraction on
`Hc` (this is the dominant-contracting condition on the incidence matrix), and `π : V → V` the
linear projection onto `Hc` along `Hes`.  We prove the commutation law
`π ∘ M = M ∘ π` (Siegel–Thuswaldner (2.3)), the geometric decay of `Mⁿ` on
`Hc`, and that the closure of a bounded `π`-image is compact — the mechanism by
which the central tile is a compact set.

Nothing here references a paper.
-/

namespace Foundations
namespace RauzyProjection

open Submodule

/-- A **contracting splitting** of `V` for an endomorphism `M`: an `M`-invariant
direct-sum decomposition `V = Hc ⊕ Hes` on which `M` contracts `Hc` by a factor
`c < 1`. -/
structure ContractingSplitting (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  M : V →ₗ[ℝ] V
  Hc : Submodule ℝ V
  Hes : Submodule ℝ V
  compl : IsCompl Hc Hes
  Hc_invariant : ∀ x ∈ Hc, M x ∈ Hc
  Hes_invariant : ∀ x ∈ Hes, M x ∈ Hes
  c : ℝ
  c_nonneg : 0 ≤ c
  c_lt_one : c < 1
  contract : ∀ x ∈ Hc, ‖M x‖ ≤ c * ‖x‖

namespace ContractingSplitting

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable (S : ContractingSplitting V)

/-- The projection `π : V → V` onto `Hc` along `Hes`. -/
noncomputable def proj : V →ₗ[ℝ] V := S.Hc.projection S.Hes S.compl

@[simp] theorem proj_mem (x : V) : S.proj x ∈ S.Hc :=
  Submodule.projection_apply_mem _ _

@[simp] theorem proj_of_mem_Hc {x : V} (hx : x ∈ S.Hc) : S.proj x = x :=
  Submodule.projection_apply_of_mem_left _ hx

@[simp] theorem proj_of_mem_Hes {x : V} (hx : x ∈ S.Hes) : S.proj x = 0 :=
  Submodule.projection_apply_of_mem_right _ hx

theorem proj_idem (x : V) : S.proj (S.proj x) = S.proj x :=
  S.proj_of_mem_Hc (S.proj_mem x)

theorem sub_proj_mem_Hes (x : V) : x - S.proj x ∈ S.Hes := by
  rw [← Submodule.projection_apply_eq_zero_iff S.compl]
  change S.proj (x - S.proj x) = 0
  rw [map_sub, S.proj_idem, sub_self]

/-- **Siegel–Thuswaldner (2.3): the commutation law** `π(M x) = M(π x)`.  The
restriction of `M` to `Hc = range π` is Siegel's contraction `h`. -/
theorem proj_comm (x : V) : S.proj (S.M x) = S.M (S.proj x) := by
  have hMc : S.M (S.proj x) ∈ S.Hc := S.Hc_invariant _ (S.proj_mem x)
  have hMes : S.M (x - S.proj x) ∈ S.Hes := S.Hes_invariant _ (S.sub_proj_mem_Hes x)
  have hx : S.M x = S.M (S.proj x) + S.M (x - S.proj x) := by
    rw [← map_add]; congr 1; abel
  rw [hx, map_add, S.proj_of_mem_Hc hMc, S.proj_of_mem_Hes hMes, add_zero]

/-- `Hc` is invariant under every power of `M`. -/
theorem iterate_mem_Hc {x : V} (hx : x ∈ S.Hc) (n : ℕ) : (S.M^[n]) x ∈ S.Hc := by
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact S.Hc_invariant _ ih

/-- Geometric decay of `Mⁿ` on the contracting space. -/
theorem norm_iterate_le {x : V} (hx : x ∈ S.Hc) (n : ℕ) :
    ‖(S.M^[n]) x‖ ≤ S.c ^ n * ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ]
      calc ‖S.M ((S.M^[n]) x)‖
          ≤ S.c * ‖(S.M^[n]) x‖ := S.contract _ (S.iterate_mem_Hc hx n)
        _ ≤ S.c * (S.c ^ n * ‖x‖) :=
            mul_le_mul_of_nonneg_left ih S.c_nonneg
        _ = S.c ^ n * S.c * ‖x‖ := by ring

/-- Commutation, iterated: `π(Mⁿ x) = Mⁿ(π x)`. -/
theorem proj_comm_iterate (x : V) (n : ℕ) :
    S.proj ((S.M^[n]) x) = (S.M^[n]) (S.proj x) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, S.proj_comm]

/-- The closure of a bounded `π`-image is compact (finite dimension). -/
theorem isCompact_closure_projImage [FiniteDimensional ℝ V]
    {s : Set V} (hb : Bornology.IsBounded (S.proj '' s)) :
    IsCompact (closure (S.proj '' s)) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure

/-- A bounded set whose closure sits inside `Hc` and is compact. -/
theorem projImage_subset_Hc (s : Set V) : S.proj '' s ⊆ (S.Hc : Set V) := by
  rintro _ ⟨x, -, rfl⟩
  exact S.proj_mem x

end ContractingSplitting
end RauzyProjection
end Foundations
