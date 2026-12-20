import Implementation.Substitutions.SourceNeighborCertificate
import Foundations.Substitutions.Geometry.ModelTiling

/-! # The Parry tile flow: tilings of the real line, for every row

The abstract theorem `SelfReplicatingTiling.model_tiling` applied to the actual Parry tiling
`sourceTiling p` of each admitted row.  The relative space `PT p` carries the real stable part
*and* the β-primary local factors, so non-unit rows are covered by the same statement as unit
rows; nothing here depends on the alphabet size, the degree of the relation, or whether `β` is
a unit.

A point `z : PT p` is *regular* when every `Q`-translate `z + γ q` lies on no tile frontier.
Regular points form a dense `G_δ` set.  When the row has covering multiplicity one
(`pmult p = 1`, e.g. from an accepted `neighborCheck`), the model tiles of a regular point cover
the real line and are pairwise disjoint: a genuine tiling of `ℝ` by tiles of type `b` and length
`w_b` (the Perron dual weight). -/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Foundations.Substitutions Foundations.Substitutions.Geometry Implementation.Substitutions
open Foundations.FiniteAdelicCarrier.Executable

/-- Regular points of the relative space: every `Q`-translate lies on no tile frontier. -/
def sourceRegular (p : ParrySourceParam) : Set (PT p) :=
  {z | ∀ q : PQ p, z + pγ p q ∈ (sourceTiling p).Off}

instance (p : ParrySourceParam) : Countable (PQ p) := by
  unfold PQ
  infer_instance

/-- Regular points form a dense `G_δ`: a countable intersection of translates of the dense `G_δ`
set of off-frontier points. -/
theorem sourceRegular_gδ_dense (p : ParrySourceParam) :
    IsGδ (sourceRegular p) ∧ Dense (sourceRegular p) := by
  have hOff := (sourceTiling p).Off_gδ_dense
  have hset : sourceRegular p = ⋂ q : PQ p, (fun z : PT p => z + pγ p q) ⁻¹' (sourceTiling p).Off := by
    ext z; simp [sourceRegular]
  rw [hset]
  have hcont : ∀ q : PQ p, Continuous (fun z : PT p => z + pγ p q) :=
    fun q => continuous_id.add continuous_const
  refine ⟨IsGδ.iInter fun q => hOff.1.preimage (hcont q), ?_⟩
  refine dense_iInter_of_Gδ (fun q => hOff.1.preimage (hcont q)) fun q => ?_
  exact hOff.2.preimage (Homeomorph.addRight (pγ p q)).isOpenMap

/-- **The Parry tile flow geometry, for every row with covering multiplicity one.**  A regular
point determines a tiling of `ℝ`: the intervals `[-v q, -v q + w b)` over the model tiles `(q, b)`
(those with `z - γ q ∈ tile b`) cover `ℝ` and are pairwise disjoint. -/
theorem source_model_tiling (p : ParrySourceParam) (hm : pmult p = 1) (z : PT p)
    (hz : z ∈ sourceRegular p) :
    (∀ h : ℝ, ∃ r ∈ (sourceTiling p).modelTiles z, h ∈ (sourceTiling p).modelInterval r) ∧
    (∀ r ∈ (sourceTiling p).modelTiles z, ∀ r' ∈ (sourceTiling p).modelTiles z, r ≠ r' →
      Disjoint ((sourceTiling p).modelInterval r) ((sourceTiling p).modelInterval r')) := by
  refine (sourceTiling p).model_tiling z fun q => ?_
  exact (pmult_eq p _ (hz q)).symm.trans hm

/-- The same, from an accepted neighbor certificate: no Property (F), no alphabet restriction. -/
theorem source_model_tiling_of_neighborCheck (p : ParrySourceParam) (D : NeighborData p)
    (hc : neighborCheck p D = true) (z : PT p) (hz : z ∈ sourceRegular p) :
    (∀ h : ℝ, ∃ r ∈ (sourceTiling p).modelTiles z, h ∈ (sourceTiling p).modelInterval r) ∧
    (∀ r ∈ (sourceTiling p).modelTiles z, ∀ r' ∈ (sourceTiling p).modelTiles z, r ≠ r' →
      Disjoint ((sourceTiling p).modelInterval r) ((sourceTiling p).modelInterval r')) :=
  source_model_tiling p (pmult_eq_one_of_neighborCheck p D hc) z hz

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
