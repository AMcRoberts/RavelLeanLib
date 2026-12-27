import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonEnergyCut
import Foundations.Substitutions.Model.NativeMass
import Foundations.Substitutions.Quantum.BonacciPisot

/-! # Exact row and forest facts for the Wilson conditioner

The bonacci tower lifts supertiles verbatim, and every forest node is a realized overlap. No Pisot,
finiteness or trap hypothesis is used. -/

namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
open PisotSpec PisotSpec.Subst PisotSpec.StaggeredReturnFamily PisotSpec.OverlapCoincidence
open UV.Recut UV.Recut.SpectralBalance GridProduct GridProduct.Block
open Foundations.Substitutions.Model
open Foundations.Substitutions.Model.PisotMassGap
open Foundations.Substitutions.Model.NativeMass
open Foundations.Substitutions.Quantum
noncomputable section
open scoped Classical

/-- Lifting a `d`-letter bonacci supertile (`k ≤ d`) into `bonacci (d + 1)`
preserves the entire tile word verbatim via `Fin.castSucc`. -/
theorem bonacci_iter_lift (d k j : ℕ) (hjk : j + k ≤ d) :
    ((bonacci d).iter k ⟨j, by omega⟩).map Fin.castSucc =
      (bonacci (d + 1)).iter k ⟨j, by omega⟩ := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [iter_step (d := d) k j (by omega), iter_step (d := d + 1) k j (by omega),
      List.map_append]
    congr 1
    · simpa [tower] using ih 0 (by omega)
    · simpa using ih (j + 1) (by omega)

theorem tower_lift (d k : ℕ) (hk : k ≤ d) :
    (tower d k).map Fin.castSucc = tower (d + 1) k := by
  simpa [tower] using bonacci_iter_lift d k 0 (by omega)

/-- The `(d + 2)`-th letter (for `d = 3`, the fifth letter `4 : Fin 5`) does not
appear in `tower (d + 1) k` for `k ≤ d`, and first enters at depth `d + 1`. -/
theorem fifth_letter_not_mem (d k : ℕ) (hk : k ≤ d) :
    (⟨d + 1, by omega⟩ : Fin (d + 2)) ∉ tower (d + 1) k := by
  rw [← tower_lift d k hk]
  intro hmem
  obtain ⟨a, _, ha⟩ := List.mem_map.mp hmem
  have := congrArg Fin.val ha
  dsimp [Fin.castSucc] at this
  omega

theorem fifth_letter_enters (d : ℕ) :
    (⟨d + 1, by omega⟩ : Fin (d + 2)) ∈ tower (d + 1) (d + 1) := by
  obtain ⟨w, _, hw⟩ := tower_succ (d := d + 1) d (by omega)
  rw [hw]
  simp

/-- Every indexed occurrence `F.node d b j` in a `Forest P` is a realized overlap
of `P.sigma`, hence defines a node in `targetPacket P`. -/
theorem forest_node_realized {P : Target} (F : Forest P) (d : ℕ)
    (b : Fin F.roots) (j : F.Index d b) :
    P.sigma.RealOverlap P.beta P.ell (F.node d b j) := by
  have hb : 0 < P.beta := zero_lt_one.trans_le P.one_le
  induction d with
  | zero =>
    have hmem : F.node 0 b j ∈ [F.seed b] := by
      change (F.row 0 b).get j ∈ _
      exact List.get_mem _ j
    rw [List.mem_singleton.mp hmem]
    exact F.realized b
  | succ d ih =>
    let expand := P.sigma.trapSub P.beta P.ell
    have hmem : F.node (d + 1) b j ∈ (F.row d b).flatMap expand := by
      change (F.row (d + 1) b).get j ∈ _
      have heq : F.row (d + 1) b = (F.row d b).flatMap expand := rfl
      rw [← heq]
      exact List.get_mem _ j
    obtain ⟨o, ho, hchild⟩ := List.mem_flatMap.mp hmem
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp ho
    have hro : P.sigma.RealOverlap P.beta P.ell (F.node d b k) := ih k
    rw [← hk] at hchild
    have hov : IsOverlap P.ell (F.node d b k) := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hro
      exact h
    exact PisotSpec.realOverlap_child_realized P.sigma P.beta hb P.ell P.lengths hro
      (P.sigma.trapSub_mem P.lengths hb hov hchild)

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
