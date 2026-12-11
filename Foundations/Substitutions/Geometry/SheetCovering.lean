import Foundations.Substitutions.Geometry.MultipleTiling

/-! # The sheets form a genuine covering off the tile frontiers

At a point `z` on no tile frontier (`S.Off`), the set `S.cov z` of translated tiles containing `z`
is locally constant: every tile through `z` contains a neighbourhood (`z` is interior to it), and
no new tile can appear nearby (upper semicontinuity of the degree, `degree_usc`).  So over the
open set where `cov` is locally constant (which contains the dense `Gδ` set `Off`) the
multiple tiling is a locally trivial `degree`-sheeted covering.

Consequence for the sheet question: the sheets of the multiple tiling can be rearranged only
across tile frontiers.  Whatever structure keeps two sheets apart (a nontrivial sheet monodromy)
must be carried by the frontiers of the tiles, which the substitution itself generates.
-/

namespace Foundations.Substitutions.Geometry
open Filter Topology

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B] [DecidableEq B] [Fintype E]
  [DecidableEq E] [AddCommGroup Q] (S : SelfReplicatingTiling T B E Q)

namespace SelfReplicatingTiling

variable [Countable Q] [MeasurableSpace T] [BorelSpace T] [ProperSpace T]

/-- **Off the frontiers, the covering set is locally constant.** -/
theorem cov_eventually_eq_of_off {z : T} (hz : z ∈ S.Off) :
    ∀ᶠ z' in 𝓝 z, S.cov z' = S.cov z := by
  have hsub : ∀ᶠ z' in 𝓝 z, S.cov z ⊆ S.cov z' := by
    have hall : ∀ᶠ z' in 𝓝 z, ∀ p ∈ S.cov z, p ∈ S.cov z' := by
      rw [Filter.eventually_all_finite (S.cov_finite z)]
      intro p hp
      obtain ⟨hpG, hmem⟩ := hp
      have hint : z - S.γ p.1 ∈ interior (S.tile p.2) := by
        by_contra hni
        exact hz p hpG ⟨subset_closure hmem, hni⟩
      have hcont : Continuous (fun z' : T => z' - S.γ p.1) := continuous_id.sub continuous_const
      filter_upwards [hcont.continuousAt.eventually (isOpen_interior.mem_nhds hint)] with z' hz'
      exact ⟨hpG, interior_subset hz'⟩
    filter_upwards [hall] with z' h p hp
    exact h p hp
  filter_upwards [S.degree_usc z, hsub] with z' h1 h2
  exact (Set.eq_of_subset_of_ncard_le h2 h1 (S.cov_finite z')).symm

/-- The open set over which the multiple tiling is a locally trivial covering. -/
def SheetRegular : Set T := {z | ∀ᶠ z' in 𝓝 z, S.cov z' = S.cov z}

theorem isOpen_sheetRegular : IsOpen S.SheetRegular := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hz' : ∀ᶠ z' in 𝓝 z, ∀ᶠ z'' in 𝓝 z', S.cov z'' = S.cov z :=
    (eventually_eventually_nhds).2 hz
  filter_upwards [hz', hz] with z' h1 h2
  show ∀ᶠ z'' in 𝓝 z', S.cov z'' = S.cov z'
  filter_upwards [h1] with z'' h
  rw [h, h2]

theorem off_subset_sheetRegular : S.Off ⊆ S.SheetRegular := fun _ hz =>
  S.cov_eventually_eq_of_off hz

/-- The regular set is open and dense. -/
theorem dense_sheetRegular : Dense S.SheetRegular :=
  S.Off_gδ_dense.2.mono S.off_subset_sheetRegular

/-- On the regular set the degree is the generic degree (the sheet count). -/
theorem degree_eq_generic_of_regular {z : T} (hz : z ∈ S.SheetRegular) :
    S.degree z = S.genericDegree := by
  obtain ⟨y, hyOff, hyz⟩ : ∃ y ∈ S.Off, S.cov y = S.cov z := by
    obtain ⟨U, hU, hUo, hzU⟩ := eventually_nhds_iff.1 hz
    obtain ⟨y, hyOff, hyU⟩ := S.Off_gδ_dense.2.exists_mem_open hUo ⟨z, hzU⟩
    exact ⟨y, hyOff, hU y hyU⟩
  unfold degree
  rw [← hyz]
  exact S.degree_eq_generic hyOff

end SelfReplicatingTiling

end Foundations.Substitutions.Geometry
