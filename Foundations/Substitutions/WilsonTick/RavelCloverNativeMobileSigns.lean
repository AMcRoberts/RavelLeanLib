import Foundations.Substitutions.WilsonTick.RavelCloverNativeMobilePermute

/-! # A single reflection budget for all spectator orientations -/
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


variable {i : Fin d} {v : Letters d} {t : WilsonFamily.SeparatedTest d}


open scoped ComplexConjugate

theorem signed_product (hs : 0 < slope) (hz : 0 < traceNormalization g slope N)
    (single : SingleScale v i) (anchor : v i = none) (σ : Equiv.Perm Axis)
    (z : Sites g slope N p d) (w : Site L) (hi : permuteSite σ (z i)+w = reflSite y)
    (iy : Interior (half N p) y)
    (rest : ∀ j ≠ i, Interior (half N p) (permuteSite σ (z j)+w))
    {B : ℝ} (price : cost g slope N p (realRead g slope N p none y) ≤ B) :
    ‖entry g slope v N p z‖ ≤ 2 * max ((((g.n:ℝ)+1)^(d-1))^2) B := by
  let P := fun j => permuteSite σ (z j)+w
  have assign (j) : ∃ b : Bool, ∃ f : Directions, j ≠ i → ∀ U : Configuration g L,
      (family g slope).insertion N p (basis (v j)) (z j) (permuteConf σ (shiftConf w U)) =
        orient b (plaqTrace f (P j) U) := by
    by_cases e : j = i
    · exact ⟨false,⟨(0,1),by decide⟩,fun h => (h e).elim⟩
    obtain ⟨u,eq⟩ := single.2 j e
    obtain ⟨b,f,h⟩ := oriented_shift σ u (z j) w
    rw [eq]
    exact ⟨b,f,fun _ => h⟩
  choose sign dir hd using assign
  let S := (Finset.univ : Finset (Fin d)).erase i
  let X := fun U : halfField g slope N p =>
    ∏ j ∈ S, orient (sign j) (faceRead g slope N p (dir j) (P j) U)
  have cx : Continuous X := by
    apply continuous_finsetProd
    intro j _
    have c := face_cont g slope N p (dir j) (P j)
    unfold orient
    split
    · exact continuous_star.comp c
    exact c
  have bd (V) : ‖X V‖ ≤ ((g.n:ℝ)+1)^(d-1) := by
    unfold X
    rw [norm_prod]
    simp_rw [orient_norm]
    refine (Finset.prod_le_prod (s := S) (fun _ _ => norm_nonneg _)
      (fun j _ => plaqTrace_norm_le (dir j) (P j) (recon V 1 1))).trans_eq ?_
    simp [S]
  have eq : entry g slope v N p z =
      ∫ U, X (posPart U) * (realRead g slope N p none y (mirPart U) : ℂ) ∂law g slope N p := by
    rw [moved_entry hs v z σ w]
    apply integral_congr_ae
    filter_upwards with U
    let f := fun j => (family g slope).insertion N p (basis (v j)) (z j) (permuteConf σ (shiftConf w U))
    have e : f i = (realRead g slope N p none y (mirPart U) : ℂ) := by
      unfold f
      rw [anchor]
      refine (rotated_anchor hz σ (z i) w U).trans ?_
      rw [hi]
      exact real_mir hz (.inl rfl) iy U
    refine (Finset.prod_erase_mul Finset.univ f (Finset.mem_univ i)).symm.trans ?_
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl ?_) e
    intro j hj
    have ne := (Finset.mem_erase.mp hj).1
    exact (hd j ne U).trans (congrArg (orient (sign j))
      (positive_face (ravel_lattice_even (g := g) slope N p) (dir j) (rest j ne) U))
  rw [eq]
  exact cross_complex hs.le cx (real_cont _ _ _ _ _ _) bd price

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
