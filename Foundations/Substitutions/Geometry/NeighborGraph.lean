import Foundations.Substitutions.Geometry.ConstantDegree
import Foundations.Substitutions.Geometry.StrictMassContraction

/-!
# The neighbor (contact) graph certificate

For a `SelfReplicatingTiling`, the contact sets `N(d, b, b') = R_b ∩ (γ d + R_b')` satisfy the
graph-directed inclusion
`N(d, b, b') ⊆ {two points} ∪ ⋃_{e, e'} (γ(dq e) + Φ N(A⁻¹(d + dq e' − dq e), parent e, parent e'))`
over pairs of incoming edges.  A finite vertex set `Z` closed under these edges (up to vertices
certified empty), without a diagonal vertex `(0, b, b)`, and carrying a positive weight vector
`u` with `Σ_{edges into Z} u ≤ s · u` for some `s < λ`, forces every contact set in `Z` to be
Haar-null: the largest ratio `m / u` contracts by the factor `κ s < 1`, using the proved bound
`κ λ ≤ 1`.  Distinct translated tiles then have null intersection, hence disjoint interiors, and
the covering degree off the frontiers is one.  No Property (F), no a.e. statement about the
tiling itself.
-/

namespace Foundations.Substitutions.Geometry

open MeasureTheory
open scoped ENNReal NNReal

namespace SelfReplicatingTiling

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B] [DecidableEq B] [Fintype E]
  [AddCommGroup Q] (S : SelfReplicatingTiling T B E Q)

/-- The contact set of the tile `b` with the tile `b'` translated by `γ d`. -/
def contact (d : Q) (b b' : B) : Set T := {x | x ∈ S.tile b ∧ x - S.γ d ∈ S.tile b'}

/-- The vertex reached from `(d, b, b')` along the pair of incoming edges `(e, e')`. -/
def nbTarget (d : Q) (e e' : E) : Q × B × B :=
  (S.A.symm (d + S.dq e' - S.dq e), S.parent e, S.parent e')

theorem contact_isClosed (d : Q) (b b' : B) : IsClosed (S.contact d b b') := by
  have h1 := (S.tile_compact b).isClosed
  have h2 := (S.tile_compact b').isClosed
  have : S.contact d b b' = S.tile b ∩ (fun x => x - S.γ d) ⁻¹' S.tile b' := rfl
  rw [this]
  exact h1.inter (h2.preimage (by fun_prop))

theorem contact_subset (d : Q) (b b' : B) :
    ∃ z1 z2 : T, S.contact d b b' ⊆ {z1} ∪ {z2} ∪
      ⋃ e ∈ Finset.univ.filter (fun e => S.letter e = b),
        ⋃ e' ∈ Finset.univ.filter (fun e' => S.letter e' = b'),
          (fun y => S.γ (S.dq e) + S.Φ y) ''
            S.contact (S.nbTarget d e e').1 (S.nbTarget d e e').2.1 (S.nbTarget d e e').2.2 := by
  classical
  obtain ⟨z1, h1⟩ := S.tile_sub b
  obtain ⟨z0', h2⟩ := S.tile_sub b'
  refine ⟨z1, S.γ d + z0', ?_⟩
  intro x hx
  obtain ⟨hxb, hxb'⟩ := hx
  have a1 := h1 hxb
  have a2 := h2 hxb'
  rcases a1 with a1 | a1
  · left; left; exact a1
  rcases a2 with a2 | a2
  · left; right
    show x = S.γ d + z0'
    have : x - S.γ d = z0' := a2
    rw [← this]; abel
  right
  simp only [Set.mem_iUnion, exists_prop] at a1 a2
  obtain ⟨e, he, y, hy, hx⟩ := a1
  obtain ⟨e', he', y', hy', hx'⟩ := a2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he he'
  simp only [Set.mem_iUnion, exists_prop]
  refine ⟨e, by simpa using he, e', by simpa using he', y, ?_, hx⟩
  refine ⟨?_, ?_⟩
  · show y ∈ S.tile (S.parent e)
    exact hy
  · show y - S.γ (S.A.symm (d + S.dq e' - S.dq e)) ∈ S.tile (S.parent e')
    have hyy : S.γ (S.dq e) + S.Φ y - S.γ d = S.γ (S.dq e') + S.Φ y' := by
      have h1 : x = S.γ (S.dq e) + S.Φ y := hx.symm
      have h2 : x - S.γ d = S.γ (S.dq e') + S.Φ y' := hx'.symm
      rw [h1] at h2; exact h2
    have hΦ : S.Φ (y - S.γ (S.A.symm (d + S.dq e' - S.dq e))) = S.Φ y' := by
      rw [map_sub, ← S.A_γ, S.A.apply_symm_apply, map_sub, map_add]
      calc S.Φ y - (S.γ d + S.γ (S.dq e') - S.γ (S.dq e))
          = (S.γ (S.dq e) + S.Φ y - S.γ d) - S.γ (S.dq e') := by abel
        _ = S.Φ y' := by rw [hyy]; abel
    have := S.Φ.injective hΦ
    rw [this]; exact hy'

section measureSide

variable [ProperSpace T] [MeasurableSpace T] [BorelSpace T] [Countable Q]

theorem measure_contact_le (μ : Measure T) [μ.IsAddHaarMeasure] (κ : ℝ≥0)
    (hκ : ∀ X : Set T, MeasurableSet X → μ (S.Φ '' X) = (κ : ℝ≥0∞) * μ X) (d : Q) (b b' : B) :
    μ (S.contact d b b') ≤
      ∑ e ∈ Finset.univ.filter (fun e => S.letter e = b),
        ∑ e' ∈ Finset.univ.filter (fun e' => S.letter e' = b'),
          (κ : ℝ≥0∞) * μ (S.contact (S.nbTarget d e e').1 (S.nbTarget d e e').2.1
            (S.nbTarget d e e').2.2) := by
  classical
  haveI := S.nhdsNe_neBot
  obtain ⟨z1, z2, hsub⟩ := S.contact_subset d b b'
  have himg : ∀ e e', μ ((fun y => S.γ (S.dq e) + S.Φ y) ''
      S.contact (S.nbTarget d e e').1 (S.nbTarget d e e').2.1 (S.nbTarget d e e').2.2) =
      (κ : ℝ≥0∞) * μ (S.contact (S.nbTarget d e e').1 (S.nbTarget d e e').2.1
        (S.nbTarget d e e').2.2) := by
    intro e e'
    have h1 : (fun y => S.γ (S.dq e) + S.Φ y) ''
        S.contact (S.nbTarget d e e').1 (S.nbTarget d e e').2.1 (S.nbTarget d e e').2.2 =
        (fun x => S.γ (S.dq e) + x) ''
          (S.Φ '' S.contact (S.nbTarget d e e').1 (S.nbTarget d e e').2.1
            (S.nbTarget d e e').2.2) := by rw [Set.image_image]
    rw [h1, Set.image_add_left, measure_preimage_add]
    exact hκ _ (S.contact_isClosed _ _ _).measurableSet
  calc μ (S.contact d b b') ≤ μ ({z1} ∪ {z2} ∪ _) := measure_mono hsub
    _ ≤ μ ({z1} ∪ {z2}) + μ (⋃ e ∈ Finset.univ.filter (fun e => S.letter e = b),
        ⋃ e' ∈ Finset.univ.filter (fun e' => S.letter e' = b'),
          (fun y => S.γ (S.dq e) + S.Φ y) ''
            S.contact (S.nbTarget d e e').1 (S.nbTarget d e e').2.1
              (S.nbTarget d e e').2.2) := measure_union_le _ _
    _ ≤ 0 + _ := by
        gcongr
        refine (measure_union_le _ _).trans ?_
        simp
    _ ≤ _ := by
        rw [zero_add]
        refine (measure_biUnion_finset_le _ _).trans ?_
        refine Finset.sum_le_sum fun e _ => ?_
        refine (measure_biUnion_finset_le _ _).trans ?_
        refine Finset.sum_le_sum fun e' _ => ?_
        rw [himg]

open Classical in
/-- The weighted number of edge pairs leaving `v` that land in the finite vertex set `Z`. -/
noncomputable def nbSum (Z : Finset (Q × B × B)) (u : Q × B × B → ℚ) (v : Q × B × B) : ℚ :=
  ∑ e ∈ Finset.univ.filter (fun e => S.letter e = v.2.1),
    ∑ e' ∈ Finset.univ.filter (fun e' => S.letter e' = v.2.2),
      if S.nbTarget v.1 e e' ∈ Z then u (S.nbTarget v.1 e e') else 0

/-- **A neighbor-graph certificate.**  A finite vertex set `Z` of contact triples, closed under
the edge pairs up to vertices whose contact set is empty (`empty`, decided geometrically by the
caller), containing every nonempty contact of two distinct window-licit tiles, with a positive
weight vector `u` and a rational `s < λ` such that the weighted out-degree is at most `s · u`. -/
structure NeighborCertificate where
  Z : Finset (Q × B × B)
  empty : Q × B × B → Prop
  empty_spec : ∀ v, empty v → S.contact v.1 v.2.1 v.2.2 = ∅
  closed : ∀ v ∈ Z, ∀ e e', S.letter e = v.2.1 → S.letter e' = v.2.2 →
    S.nbTarget v.1 e e' ∈ Z ∨ empty (S.nbTarget v.1 e e')
  u : Q × B × B → ℚ
  u_pos : ∀ v ∈ Z, 0 < u v
  s : ℚ
  s_lt : (s : ℝ) < S.lam
  drift : ∀ v ∈ Z, S.nbSum Z u v ≤ s * u v
  start : ∀ q q' : Q, ∀ b b' : B, 0 ≤ S.v q → S.v q < S.w b → 0 ≤ S.v q' → S.v q' < S.w b' →
    (q ≠ q' ∨ b ≠ b') → (q' - q, b, b') ∈ Z ∨ empty (q' - q, b, b')

theorem contact_measure_ne_top (μ : Measure T) [μ.IsAddHaarMeasure] (d : Q) (b b' : B) :
    μ (S.contact d b b') ≠ ∞ :=
  (((S.tile_compact b).of_isClosed_subset (S.contact_isClosed d b b') (fun x hx => hx.1))
    ).measure_lt_top.ne

theorem NeighborCertificate.contact_null (C : S.NeighborCertificate) (μ : Measure T)
    [μ.IsAddHaarMeasure] (κ : ℝ≥0) (hκ0 : κ ≠ 0)
    (hκ : ∀ X : Set T, MeasurableSet X → μ (S.Φ '' X) = (κ : ℝ≥0∞) * μ X)
    (hκlam : (κ : ℝ) * S.lam ≤ 1) :
    ∀ v ∈ C.Z, μ (S.contact v.1 v.2.1 v.2.2) = 0 := by
  classical
  set m : Q × B × B → ℝ := fun v => (μ (S.contact v.1 v.2.1 v.2.2)).toReal with hm
  have hm0 : ∀ v, 0 ≤ m v := fun v => ENNReal.toReal_nonneg
  have hfin : ∀ v : Q × B × B, μ (S.contact v.1 v.2.1 v.2.2) ≠ ∞ :=
    fun v => S.contact_measure_ne_top μ _ _ _
  have hstep : ∀ v ∈ C.Z, m v ≤ (κ : ℝ) *
      ∑ e ∈ Finset.univ.filter (fun e => S.letter e = v.2.1),
        ∑ e' ∈ Finset.univ.filter (fun e' => S.letter e' = v.2.2),
          (if S.nbTarget v.1 e e' ∈ C.Z then m (S.nbTarget v.1 e e') else 0) := by
    intro v hv
    have h := S.measure_contact_le μ κ hκ v.1 v.2.1 v.2.2
    have hterm : ∀ e e', S.letter e = v.2.1 → S.letter e' = v.2.2 →
        (κ : ℝ≥0∞) * μ (S.contact (S.nbTarget v.1 e e').1 (S.nbTarget v.1 e e').2.1
          (S.nbTarget v.1 e e').2.2) ≠ ∞ := by
      intro e e' _ _
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (hfin (S.nbTarget v.1 e e'))
    have hrhs : (∑ e ∈ Finset.univ.filter (fun e => S.letter e = v.2.1),
        ∑ e' ∈ Finset.univ.filter (fun e' => S.letter e' = v.2.2),
          (κ : ℝ≥0∞) * μ (S.contact (S.nbTarget v.1 e e').1 (S.nbTarget v.1 e e').2.1
            (S.nbTarget v.1 e e').2.2)) ≠ ∞ := by
      refine ENNReal.sum_ne_top.2 fun e he => ENNReal.sum_ne_top.2 fun e' he' => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he he'
      exact hterm e e' he he'
    have h2 := ENNReal.toReal_mono hrhs h
    rw [ENNReal.toReal_sum (fun e he => ENNReal.sum_ne_top.2 fun e' he' => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he he'
      exact hterm e e' he he')] at h2
    refine h2.trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [ENNReal.toReal_sum (fun e' he' => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he he'
      exact hterm e e' he he'), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e' he' => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he he'
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
    by_cases hz : S.nbTarget v.1 e e' ∈ C.Z
    · simp [hz, hm]
    · have hemp := (C.closed v hv e e' he he').resolve_left hz
      have := C.empty_spec _ hemp
      simp [hz, this]
  by_cases hZ : C.Z.Nonempty
  · obtain ⟨v0, hv0, hmax⟩ := C.Z.exists_max_image (fun v => m v / (C.u v : ℝ)) hZ
    set t : ℝ := m v0 / (C.u v0 : ℝ) with ht
    have hupos : ∀ v ∈ C.Z, (0 : ℝ) < (C.u v : ℝ) := fun v hv => by exact_mod_cast C.u_pos v hv
    have hle : ∀ w ∈ C.Z, m w ≤ t * (C.u w : ℝ) := by
      intro w hw
      have := hmax w hw
      rwa [div_le_iff₀ (hupos w hw)] at this
    have ht0 : 0 ≤ t := div_nonneg (hm0 _) (hupos v0 hv0).le
    have hs1 : (κ : ℝ) * (C.s : ℝ) < 1 := by
      have hκpos : (0 : ℝ) < κ := by exact_mod_cast pos_iff_ne_zero.2 hκ0
      exact scaled_drift_lt_one hκpos C.s_lt hκlam
    have hdr := C.drift v0 hv0
    have hdrR : (S.nbSum C.Z C.u v0 : ℝ) ≤ (C.s : ℝ) * (C.u v0 : ℝ) := by exact_mod_cast hdr
    have hcast : (S.nbSum C.Z C.u v0 : ℝ) =
        ∑ e ∈ Finset.univ.filter (fun e => S.letter e = v0.2.1),
          ∑ e' ∈ Finset.univ.filter (fun e' => S.letter e' = v0.2.2),
            (if S.nbTarget v0.1 e e' ∈ C.Z then (C.u (S.nbTarget v0.1 e e') : ℝ) else 0) := by
      unfold nbSum
      push_cast
      simp [apply_ite]
    have hbound : m v0 ≤ (κ : ℝ) * (t * (S.nbSum C.Z C.u v0 : ℝ)) := by
      refine (hstep v0 hv0).trans ?_
      gcongr
      rw [hcast, Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e' _ => ?_
      by_cases hz : S.nbTarget v0.1 e e' ∈ C.Z
      · simp only [hz, if_true]
        exact hle _ hz
      · simp [hz]
    have hmv0 : m v0 = t * (C.u v0 : ℝ) := by
      rw [ht]; field_simp [(hupos v0 hv0).ne']
    have hfin2 : t * (C.u v0 : ℝ) ≤ (κ : ℝ) * (t * ((C.s : ℝ) * (C.u v0 : ℝ))) := by
      calc t * (C.u v0 : ℝ) = m v0 := hmv0.symm
        _ ≤ (κ : ℝ) * (t * (S.nbSum C.Z C.u v0 : ℝ)) := hbound
        _ ≤ _ := by gcongr
    have htz : t = 0 := by
      have mass_bound : t * (C.u v0 : ℝ) ≤
          ((κ : ℝ) * (C.s : ℝ)) * (t * (C.u v0 : ℝ)) :=
        hfin2.trans_eq (by ring)
      have zero := mass_eq_zero_of_strict_contraction
        (mul_nonneg ht0 (hupos v0 hv0).le) hs1 mass_bound
      exact (mul_eq_zero.mp zero).resolve_right (hupos v0 hv0).ne'
    intro w hw
    have h1 := hle w hw
    rw [htz, zero_mul] at h1
    have h2 : m w = 0 := le_antisymm h1 (hm0 w)
    exact (ENNReal.toReal_eq_zero_iff _).1 h2 |>.resolve_right (hfin w)
  · intro v hv; exact absurd ⟨v, hv⟩ hZ

theorem NeighborCertificate.tile_inter_null (C : S.NeighborCertificate) (μ : Measure T)
    [μ.IsAddHaarMeasure] (κ : ℝ≥0) (hκ0 : κ ≠ 0)
    (hκ : ∀ X : Set T, MeasurableSet X → μ (S.Φ '' X) = (κ : ℝ≥0∞) * μ X)
    (hκlam : (κ : ℝ) * S.lam ≤ 1) (p p' : Q × B) (hp : p ∈ S.Gam) (hp' : p' ∈ S.Gam)
    (hne : p ≠ p') :
    μ ({z | z - S.γ p.1 ∈ S.tile p.2} ∩ {z | z - S.γ p'.1 ∈ S.tile p'.2}) = 0 := by
  classical
  have hset : {z | z - S.γ p.1 ∈ S.tile p.2} ∩ {z | z - S.γ p'.1 ∈ S.tile p'.2} =
      (fun x => S.γ p.1 + x) '' S.contact (p'.1 - p.1) p.2 p'.2 := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨z - S.γ p.1, ⟨h1, ?_⟩, by simp⟩
      show z - S.γ p.1 - S.γ (p'.1 - p.1) ∈ S.tile p'.2
      have : z - S.γ p.1 - S.γ (p'.1 - p.1) = z - S.γ p'.1 := by rw [map_sub]; abel
      rw [this]; exact h2
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      refine ⟨by simpa using hx1, ?_⟩
      have : S.γ p.1 + x - S.γ p'.1 = x - S.γ (p'.1 - p.1) := by rw [map_sub]; abel
      show S.γ p.1 + x - S.γ p'.1 ∈ S.tile p'.2
      rw [this]; exact hx2
  rw [hset, Set.image_add_left, measure_preimage_add]
  have hne' : p.1 ≠ p'.1 ∨ p.2 ≠ p'.2 := by
    by_contra h
    push Not at h
    exact hne (Prod.ext h.1 h.2)
  have hst := C.start p.1 p'.1 p.2 p'.2 hp.1 hp.2 hp'.1 hp'.2 hne'
  rcases hst with hZ | hE
  · exact NeighborCertificate.contact_null S C μ κ hκ0 hκ hκlam _ hZ
  · have := C.empty_spec _ hE
    simp only at this
    rw [this]; simp

/-- Null pairwise intersections of the translated tiles force covering degree one off the
frontiers. -/
theorem degree_eq_one_of_null (μ : Measure T) [μ.IsAddHaarMeasure]
    (hnull : ∀ p ∈ S.Gam, ∀ p' ∈ S.Gam, p ≠ p' →
      μ ({z | z - S.γ p.1 ∈ S.tile p.2} ∩ {z | z - S.γ p'.1 ∈ S.tile p'.2}) = 0)
    (z : T) (hz : z ∈ S.Off) : S.degree z = 1 := by
  classical
  have hge : 1 ≤ S.degree z := by
    obtain ⟨q, b, h0, h1, hx⟩ := S.cover z
    exact (Set.ncard_pos (S.cov_finite z)).2 ⟨(q, b), ⟨h0, h1⟩, hx⟩
  have hle : S.degree z ≤ 1 := by
    by_contra hlt
    push Not at hlt
    unfold degree at hlt
    obtain ⟨p1, hp1, p2, hp2, hne⟩ := (Set.one_lt_ncard (S.cov_finite z)).1 hlt
    have hint : ∀ p ∈ S.cov z, z - S.γ p.1 ∈ interior (S.tile p.2) := by
      intro p hp
      have hcl := (S.tile_compact p.2).isClosed
      by_contra hni
      apply hz p hp.1
      exact ⟨by rw [hcl.closure_eq]; exact hp.2, hni⟩
    have hopen : IsOpen ({z' | z' - S.γ p1.1 ∈ interior (S.tile p1.2)} ∩
        {z' | z' - S.γ p2.1 ∈ interior (S.tile p2.2)}) :=
      (isOpen_interior.preimage (by fun_prop)).inter (isOpen_interior.preimage (by fun_prop))
    have hpos := hopen.measure_pos μ ⟨z, hint p1 hp1, hint p2 hp2⟩
    refine hpos.ne' (measure_mono_null ?_ (hnull p1 hp1.1 p2 hp2.1 hne))
    intro z' ⟨h1, h2⟩
    exact ⟨(interior_subset (s := S.tile p1.2)) h1, (interior_subset (s := S.tile p2.2)) h2⟩
  omega

/-- **Degree one from a neighbor-graph certificate.** -/
theorem NeighborCertificate.degree_eq_one (C : S.NeighborCertificate) :
    ∀ z ∈ S.Off, S.degree z = 1 := by
  obtain ⟨μ, hμ, κ, hκ0, hκ, hκlam⟩ := S.exists_haar_data
  intro z hz
  exact S.degree_eq_one_of_null μ
    (fun p hp p' hp' hne => NeighborCertificate.tile_inter_null S C μ κ hκ0 hκ hκlam p p' hp hp' hne)
    z hz

end measureSide

end SelfReplicatingTiling

end Foundations.Substitutions.Geometry
