import Implementation.Substitutions.ParryTilingInstance
import Foundations.Substitutions.Geometry.TilingBlockLemmas

/-!
# The multiple tiling block of an admitted Parry relation

`parryMultipleTilingBlock p : MultipleTilingBlock (parryRelativeMTTarget p)`: the Γ-translated
MT subtiles cover the relative representation space, are locally finite, and have one constant
covering degree at every point of no tile frontier (the exact multiplicity), with disjoint
interiors when that degree is one.  No Property (F), no almost-everywhere statement.
-/

namespace Foundations.Substitutions.Geometry.UnimodularSpecialization.MinervinoThuswaldnerBridge

open Implementation.Substitutions Foundations.Substitutions
open Foundations.RauzyTiling Foundations.Substitutions.Geometry
open Foundations.FiniteAdelicCarrier.Executable
open Filter Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The translation set: the lifts of the windowed localized return vectors. -/
def ptrans (p : ParrySourceParam) : Set (PT p × Fin p.scan.N) :=
  {x | ∃ q : PQ p, (q, x.2) ∈ (parryTiling p).Gam ∧ x.1 = pγ p q}

theorem mem_translatedTile_iff (p : ParrySourceParam) (b : Fin p.scan.N) (t z : PT p) :
    z ∈ translatedTile (ptile p b) t ↔ z - t ∈ ptile p b := by
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro h; exact ⟨z - t, h, by abel⟩

theorem ptrans_cover_eq (p : ParrySourceParam) (z : PT p) :
    {x ∈ ptrans p | z ∈ translatedTile (ptile p x.2) x.1} =
      (fun r : PQ p × Fin p.scan.N => (pγ p r.1, r.2)) '' (parryTiling p).cov z := by
  ext x
  constructor
  · rintro ⟨⟨q, hq, hx⟩, hz⟩
    refine ⟨(q, x.2), ⟨hq, ?_⟩, ?_⟩
    · rw [mem_translatedTile_iff, hx] at hz; exact hz
    · exact Prod.ext hx.symm rfl
  · rintro ⟨⟨q, b⟩, ⟨hq, hz⟩, rfl⟩
    refine ⟨⟨q, hq, rfl⟩, ?_⟩
    rw [mem_translatedTile_iff]; exact hz

theorem tileCoverCount_eq_degree (p : ParrySourceParam) (z : PT p) :
    tileCoverCount (ptile p) (ptrans p) z = (parryTiling p).degree z := by
  unfold tileCoverCount SelfReplicatingTiling.degree
  rw [ptrans_cover_eq]
  exact Set.ncard_image_of_injective _ (by
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (pγ_injective p h.1) h.2)

theorem offBoundary_subset_Off (p : ParrySourceParam) (z : PT p)
    (hz : z ∈ offBoundary (ptile p) (ptrans p)) : z ∈ (parryTiling p).Off := by
  intro r hr hfront
  have hmem : (pγ p r.1, r.2) ∈ ptrans p := ⟨r.1, hr, rfl⟩
  apply hz _ hmem
  show z ∈ frontier (translatedTile (ptile p r.2) (pγ p r.1))
  rw [translatedTile_eq_image]
  show z ∈ frontier ((Homeomorph.addRight (pγ p r.1)) '' ptile p r.2)
  rw [← Homeomorph.image_frontier]
  exact ⟨z - pγ p r.1, hfront, by simp⟩

theorem ptrans_locallyFinite (p : ParrySourceParam) (K : Set (PT p)) (hK : IsCompact K) :
    Set.Finite {q ∈ ptrans p | (translatedTile (ptile p q.2) q.1 ∩ K).Nonempty} := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨Rt, hRt⟩ : ∃ Rt : ℝ, ∀ b, ∀ x ∈ ptile p b, ‖x‖ ≤ Rt := (parryTiling p).tile_bound
  set Wm : ℝ := ∑ c, (p.perronData () ()).omega_dual c with hWm
  have hfin := pslab p (max (R + Rt) Wm)
  have himg : Set.Finite ((fun r : PQ p × Fin p.scan.N => (pγ p r.1, r.2)) ''
      ({q : PQ p | ‖pγ p q‖ ≤ max (R + Rt) Wm ∧ |pv p q| ≤ max (R + Rt) Wm} ×ˢ
        (Set.univ : Set (Fin p.scan.N)))) :=
    (hfin.prod Set.finite_univ).image _
  refine himg.subset ?_
  rintro ⟨t, b⟩ ⟨⟨q, hq, ht⟩, ⟨z, ⟨x, hx, hzx⟩, hzK⟩⟩
  simp only at ht
  subst ht
  refine ⟨(q, b), ⟨⟨?_, ?_⟩, trivial⟩, rfl⟩
  · -- the lift is bounded
    have h1 : ‖z‖ ≤ R := hR z hzK
    have h2 : ‖x‖ ≤ Rt := hRt b x hx
    have h3 : pγ p q = z - x := by rw [hzx]; abel
    rw [h3]
    exact le_trans (norm_sub_le z x) (le_trans (add_le_add h1 h2) (le_max_left _ _))
  · have h0 : 0 ≤ pv p q := hq.1
    have h1 : pv p q < (p.perronData () ()).omega_dual b := hq.2
    show |pv p q| ≤ max (R + Rt) Wm
    rw [abs_of_nonneg h0]
    exact (h1.le.trans ((parryTiling p).w_le_sum b)).trans (le_max_right _ _)

open Classical in
/-- The constant covering degree. -/
noncomputable def pmult (p : ParrySourceParam) : ℕ :=
  if h : ∃ y, y ∈ (parryTiling p).Off then (parryTiling p).degree h.choose else 0

theorem pcover_univ (p : ParrySourceParam) :
    (Set.univ : Set (PT p)) = ⋃ q ∈ ptrans p, translateSet (ptile p q.2) q.1 := by
  symm
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨q, b, h0, h1, hx⟩ := cover_parry p x
  refine Set.mem_iUnion₂.2 ⟨(pγ p q, b), ⟨q, ⟨h0, h1⟩, rfl⟩, ?_⟩
  exact ⟨x - pγ p q, hx, by abel⟩

theorem pmult_eq (p : ParrySourceParam) (x : PT p) (hx : x ∈ (parryTiling p).Off) :
    pmult p = (parryTiling p).degree x := by
  have h : ∃ y, y ∈ (parryTiling p).Off := ⟨x, hx⟩
  unfold pmult
  rw [dif_pos h]
  exact parry_degree_const p _ _ h.choose_spec hx

theorem pfinite_ptrans (p : ParrySourceParam) (z : PT p) :
    {x ∈ ptrans p | z ∈ translatedTile (ptile p x.2) x.1}.Finite := by
  rw [ptrans_cover_eq]
  exact ((parryTiling p).cov_finite z).image _

/-- **The multiple tiling block of an admitted Parry relation.** -/
noncomputable def parryMultipleTilingBlock (p : ParrySourceParam) :
    MultipleTilingBlock (PT p) where
  alphabet := Fin p.scan.N
  pieces := ptile p
  translations := ptrans p
  covering := pcover_univ p
  locally_finite := fun K hK => ptrans_locallyFinite p K hK
  multiplicity := pmult p
  exactMultiplicity := by
    intro x hx
    have hxOff := offBoundary_subset_Off p x hx
    rw [show tileCoverCount (ptile p) (ptrans p) x = (parryTiling p).degree x from
      tileCoverCount_eq_degree p x]
    exact (pmult_eq p x hxOff).symm
  tiling_of_multiplicity_one := by
    intro hm q1 hq1 q2 hq2 hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    set U : Set (PT p) := interior (translatedTile (ptile p q1.2) q1.1) ∩
      interior (translatedTile (ptile p q2.2) q2.1) with hU
    have hUo : IsOpen U := isOpen_interior.inter isOpen_interior
    obtain ⟨z, hzU, hzoff⟩ := exists_offBoundary_in_open (ptile p)
      (fun b => (ptile_compact p b).isClosed) (ptrans p)
      (fun K hK => ptrans_locallyFinite p K hK) U hUo ⟨x, hx1, hx2⟩
    have hz1 : z ∈ translatedTile (ptile p q1.2) q1.1 := interior_subset hzU.1
    have hz2 : z ∈ translatedTile (ptile p q2.2) q2.1 := interior_subset hzU.2
    have hcount : tileCoverCount (ptile p) (ptrans p) z = 1 := by
      rw [tileCoverCount_eq_degree, ← pmult_eq p z (offBoundary_subset_Off p z hzoff)]
      exact hm
    have hsub : ({q1, q2} : Set (PT p × Fin p.scan.N)) ⊆
        {x ∈ ptrans p | z ∈ translatedTile (ptile p x.2) x.1} := by
      intro q hq
      rcases hq with rfl | rfl
      · exact ⟨hq1, hz1⟩
      · exact ⟨hq2, hz2⟩
    have h2 := Set.ncard_le_ncard hsub (pfinite_ptrans p z)
    rw [Set.ncard_pair hne] at h2
    unfold tileCoverCount at hcount
    omega

theorem pmult_pos (p : ParrySourceParam) : 0 < pmult p := by
  obtain ⟨z, -, hzoff⟩ := exists_offBoundary_in_open (ptile p)
    (fun b => (ptile_compact p b).isClosed) (ptrans p)
    (fun K hK => ptrans_locallyFinite p K hK) Set.univ isOpen_univ ⟨0, trivial⟩
  rw [pmult_eq p z (offBoundary_subset_Off p z hzoff)]
  obtain ⟨q, b, h0, h1, hx⟩ := cover_parry p z
  unfold SelfReplicatingTiling.degree
  exact Set.ncard_pos ((parryTiling p).cov_finite z) |>.2 ⟨(q, b), ⟨h0, h1⟩, hx⟩

/-- **Multiple tiling of the relative representation space, for every irreducible Pisot
relation.**  The Γ-translated MT subtiles cover the relative representation space, form a
locally finite family, and every point lying on no tile frontier is covered exactly `m ≥ 1`
times, for one `m`.  When `m = 1` the translated subtiles have pairwise disjoint interiors
(a genuine tiling).  No Property (F) and no almost-everywhere statement is used. -/
theorem parry_multiple_tiling (p : ParrySourceParam) :
    ∃ M : MultipleTilingBlock.{0, 0} (PT p), 0 < M.multiplicity ∧
      (Set.univ : Set (PT p)) = ⋃ q ∈ M.translations, translateSet (M.pieces q.2) q.1 ∧
      (∀ x ∈ offBoundary M.pieces M.translations,
        tileCoverCount M.pieces M.translations x = M.multiplicity) ∧
      (M.multiplicity = 1 → ∀ q₁ ∈ M.translations, ∀ q₂ ∈ M.translations, q₁ ≠ q₂ →
        Disjoint (interior (translatedTile (M.pieces q₁.2) q₁.1))
          (interior (translatedTile (M.pieces q₂.2) q₂.1))) :=
  ⟨parryMultipleTilingBlock p, pmult_pos p, (parryMultipleTilingBlock p).covering,
    (parryMultipleTilingBlock p).exactMultiplicity,
    (parryMultipleTilingBlock p).tiling_of_multiplicity_one⟩

end Foundations.Substitutions.Geometry.UnimodularSpecialization.MinervinoThuswaldnerBridge
