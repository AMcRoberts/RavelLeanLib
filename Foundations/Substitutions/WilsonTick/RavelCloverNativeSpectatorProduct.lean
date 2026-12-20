import Foundations.Substitutions.WilsonTick.RavelCloverNativeMixedOutcome

/-! # An arbitrary number of bounded plaquettes on the same side of a Wilson cut -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Bands
open CompactlySupported
open scoped InnerProductSpace
variable {d : ℕ}

namespace Wordwise
variable {m o : ℕ → ℕ} {r : Rows} {H : Densities}
variable {N p K : ℕ}

open Recut (half cost)
local notation "L" => ravelLattice g slope N p

variable {a b : Letter} {x y : Site (ravelLattice g slope N p)}


def SingleScale (v : Letters d) (i : Fin d) :=
  Scaled (v i) ∧ ∀ j ≠ i, ∃ u, v j = plaq u

theorem product_cap (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    {v : Letters d} {i : Fin d} (single : SingleScale v i)
    {z : Sites g slope N p d} (hi : z i = reflSite y) (iy : Interior (half N p) y)
    (rest : ∀ j ≠ i, Interior (half N p) (z j))
    {B : ℝ} (price : cost g slope N p (realRead g slope N p (v i) y) ≤ B) :
    ‖entry g slope v N p z‖ ≤ 2 * max ((((g.n:ℝ)+1)^(d-1))^2) B := by
  have assign (j) : ∃ u : Directions, j ≠ i → v j = plaq u := by
    by_cases e : j = i
    · exact ⟨⟨(0,1),by decide⟩,fun h => (h e).elim⟩
    obtain ⟨u,eq⟩ := single.2 j e
    exact ⟨u,fun _ => eq⟩
  choose dir hd using assign
  let S := (Finset.univ : Finset (Fin d)).erase i
  let X := fun U : halfField g slope N p => ∏ j ∈ S, faceRead g slope N p (dir j) (z j) U
  have cx : Continuous X := continuous_finsetProd S fun _ _ => face_cont _ _ _ _ _ _
  have bd (V) : ‖X V‖ ≤ ((g.n:ℝ)+1)^(d-1) := by
    unfold X
    rw [norm_prod]
    refine (Finset.prod_le_prod (s := S) (fun _ _ => norm_nonneg _)
      (fun j _ => plaqTrace_norm_le (dir j) (z j) (recon V 1 1))).trans_eq ?_
    simp [S]
  have eq : entry g slope v N p z =
      ∫ U, X (posPart U) * (realRead g slope N p (v i) y (mirPart U) : ℂ) ∂law g slope N p := by
    unfold entry WilsonFamily.finiteMoment
    apply integral_congr_ae
    filter_upwards with U
    let f := fun j => (family g slope).insertion N p (basis (v j)) (z j) U
    have e : f i = (realRead g slope N p (v i) y (mirPart U) : ℂ) := by
      unfold f
      rw [hi]
      exact real_mir hz single.1 iy U
    refine (Finset.prod_erase_mul Finset.univ f (Finset.mem_univ i)).symm.trans ?_
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl ?_) e
    intro j hj
    have ne := (Finset.mem_erase.mp hj).1
    unfold f
    rw [hd j ne]
    exact face_pos _ (rest j ne) U
  rw [eq]
  exact cross_complex hs cx (real_cont _ _ _ _ _ _) bd price

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
