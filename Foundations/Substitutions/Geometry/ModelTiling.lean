import Foundations.Substitutions.Geometry.ConstantDegree
import Mathlib.Topology.Algebra.Order.Archimedean

/-! # The tiling of the real line attached to a point of a degree-one self-replicating tiling

For a self-replicating tiling `S` (tiles `S.tile b ⊆ T`, cocompact `Q ↪ T × ℝ` with height `v`,
height windows `S.w b`), a point `z : T` determines the family of *model tiles*
`(q, b)` with `z - γ q ∈ S.tile b`, the tile `(q, b)` occupying the interval
`[-v q, -v q + w b)` of the real line.

If every translate `z + γ q'` has covering degree one, these intervals tile `ℝ`: they cover every
real height and any two distinct model tiles are disjoint.  Nothing about the alphabet size, the
degree of the relation, or integrality of the expansion is used: only the fields of
`SelfReplicatingTiling` (`cover`, `slab`, `A_v`, `v_pos`) and the degree-one hypothesis. -/
namespace Foundations.Substitutions.Geometry
open SelfReplicatingTiling

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B] [DecidableEq B] [Fintype E]
  [AddCommGroup Q] (S : SelfReplicatingTiling T B E Q)

namespace SelfReplicatingTiling

/-- The model tiles of `z`: `(q, b)` with `z - γ q ∈ tile b`. -/
def modelTiles (z : T) : Set (Q × B) := {p | z - S.γ p.1 ∈ S.tile p.2}

/-- The interval of the real line occupied by the model tile `(q, b)`. -/
def modelInterval (p : Q × B) : Set ℝ := Set.Ico (-S.v p.1) (-S.v p.1 + S.w p.2)

/-- The heights `v q` are dense: the group `v(Q)` contains `v q₀ / λ^j → 0`. -/
theorem v_range_dense : Dense (S.v.range : Set ℝ) := by
  classical
  obtain ⟨q0, hq0⟩ := S.v_pos
  have hA_iter : ∀ j : ℕ, ∀ q : Q, S.v ((S.A)^[j] q) = S.lam ^ j * S.v q := by
    intro j; induction j with
    | zero => intro q; simp
    | succ j ih => intro q; rw [Function.iterate_succ_apply, ih, S.A_v]; ring
  apply AddSubgroup.dense_of_not_isolated_zero
  intro ε hε
  have hlam : 1 < S.lam := S.lam_gt
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (S.v q0 / ε) hlam
  refine ⟨S.v ((S.A.symm)^[j] q0), ⟨(S.A.symm)^[j] q0, rfl⟩, ?_, ?_⟩
  · have hfA : (S.A)^[j] ((S.A.symm)^[j] q0) = q0 :=
      (Function.LeftInverse.iterate (fun y => S.A.apply_symm_apply y) j) q0
    have hv := hA_iter j ((S.A.symm)^[j] q0)
    rw [hfA] at hv
    have hpos : 0 < S.lam ^ j := pow_pos (by linarith) j
    have : S.v ((S.A.symm)^[j] q0) = S.v q0 / S.lam ^ j := by
      field_simp
      linarith
    rw [this]
    positivity
  · have hfA : (S.A)^[j] ((S.A.symm)^[j] q0) = q0 :=
      (Function.LeftInverse.iterate (fun y => S.A.apply_symm_apply y) j) q0
    have hv := hA_iter j ((S.A.symm)^[j] q0)
    rw [hfA] at hv
    have hpos : 0 < S.lam ^ j := pow_pos (by linarith) j
    have : S.v ((S.A.symm)^[j] q0) = S.v q0 / S.lam ^ j := by
      field_simp
      linarith
    rw [this, div_lt_iff₀ hpos]
    rw [div_lt_iff₀ hε] at hj
    linarith

/-- If the translate `z + γ q'` has degree one, exactly one translated tile of the window slab
contains it. -/
theorem degree_one_unique {x : T} (hx : S.degree x = 1) {p p' : Q × B}
    (hp : p ∈ S.cov x) (hp' : p' ∈ S.cov x) : p = p' := by
  have h1 : (S.cov x).ncard = 1 := hx
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h1
  rw [ha] at hp hp'
  rw [Set.mem_singleton_iff.mp hp, Set.mem_singleton_iff.mp hp']

/-- Existence of a model tile over every height of the form `v q'`. -/
theorem modelTile_exists_at_height (z : T) (q' : Q) :
    ∃ p ∈ S.modelTiles z, S.v q' ∈ S.modelInterval p := by
  obtain ⟨q0, b, h0, h1, h2⟩ := S.cover (z + S.γ q')
  refine ⟨(q0 - q', b), ?_, ?_⟩
  · change z - S.γ (q0 - q') ∈ S.tile b
    have : z - S.γ (q0 - q') = z + S.γ q' - S.γ q0 := by simp [map_sub]; abel
    rw [this]; exact h2
  · change S.v q' ∈ Set.Ico (-S.v (q0 - q')) (-S.v (q0 - q') + S.w b)
    simp only [map_sub, Set.mem_Ico]
    constructor <;> linarith

/-- Uniqueness of the model tile over a height `v q'`, when the translate `z + γ q'` has degree one. -/
theorem modelTile_unique_at_height (z : T) (q' : Q) (hdeg : S.degree (z + S.γ q') = 1)
    {p p' : Q × B} (hp : p ∈ S.modelTiles z) (hp' : p' ∈ S.modelTiles z)
    (hi : S.v q' ∈ S.modelInterval p) (hi' : S.v q' ∈ S.modelInterval p') : p = p' := by
  have key : ∀ r : Q × B, r ∈ S.modelTiles z → S.v q' ∈ S.modelInterval r →
      (r.1 + q', r.2) ∈ S.cov (z + S.γ q') := by
    intro r hr hir
    obtain ⟨r1, r2⟩ := r
    simp only [modelTiles, modelInterval, Set.mem_setOf_eq, Set.mem_Ico] at hr hir
    refine ⟨?_, ?_⟩
    · simp only [Gam, Set.mem_setOf_eq, map_add]
      constructor <;> linarith [hir.1, hir.2]
    · change z + S.γ q' - S.γ (r1 + q') ∈ S.tile r2
      have : z + S.γ q' - S.γ (r1 + q') = z - S.γ r1 := by simp [map_add]
      rw [this]; exact hr
  have h := S.degree_one_unique hdeg (key p hp hi) (key p' hp' hi')
  obtain ⟨p1, p2⟩ := p
  obtain ⟨p1', p2'⟩ := p'
  simp only [Prod.mk.injEq] at h ⊢
  exact ⟨add_right_cancel h.1, h.2⟩

/-- The model tiles meeting a bounded set of heights form a finite set. -/
theorem modelTiles_finite (z : T) (a b : ℝ) :
    {p ∈ S.modelTiles z | (S.modelInterval p ∩ Set.Icc a b).Nonempty}.Finite := by
  obtain ⟨K, hK⟩ := S.tile_bound
  have hfin := S.slab (max (max (‖z‖ + K) |a|) (max |b| (∑ c, S.w c)) + (∑ c, S.w c))
  refine (hfin.prod (Set.finite_univ (α := B))).subset ?_
  rintro ⟨q, c⟩ ⟨hq, ⟨h, hh1, hh2⟩⟩
  simp only [modelTiles, Set.mem_setOf_eq] at hq
  simp only [modelInterval, Set.mem_Ico] at hh1
  have hw : S.w c ≤ ∑ c, S.w c := S.w_le_sum c
  refine ⟨⟨?_, ?_⟩, Set.mem_univ _⟩
  · have hn : ‖S.γ q‖ ≤ ‖z‖ + K := by
      have h1 : ‖z - S.γ q‖ ≤ K := hK c _ hq
      have h2 : ‖S.γ q‖ ≤ ‖z‖ + ‖z - S.γ q‖ := by
        calc ‖S.γ q‖ = ‖z - (z - S.γ q)‖ := by congr 1; abel
          _ ≤ ‖z‖ + ‖z - S.γ q‖ := norm_sub_le _ _
      linarith
    exact le_trans hn (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ => (S.w_pos i).le))))
  · have hab : |S.v q| ≤ max |a| |b| + S.w c := by
      rw [abs_le]
      rcases hh2 with ⟨ha, hb⟩
      constructor
      · have : -S.v q ≤ max |a| |b| + S.w c := by
          have : -S.v q ≤ h := hh1.1
          linarith [le_abs_self a, le_abs_self b, le_max_left |a| |b|, le_max_right |a| |b|, hh1.2,
            S.w_pos c]
        linarith [this]
      · have : S.v q ≤ max |a| |b| + S.w c := by
          linarith [hh1.2, le_abs_self a, le_abs_self b, le_max_left |a| |b|,
            le_max_right |a| |b|, neg_abs_le a, neg_abs_le b, S.w_pos c, ha, hb, hh1.1]
        exact this
    refine le_trans hab ?_
    have : max |a| |b| ≤ max (max (‖z‖ + K) |a|) (max |b| (∑ c, S.w c)) :=
      max_le (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) (le_max_right _ _))
    linarith

/-- Every real height lies in some model tile. -/
theorem modelTile_cover (z : T) (h : ℝ) : ∃ p ∈ S.modelTiles z, h ∈ S.modelInterval p := by
  classical
  by_contra hno
  push Not at hno
  have hF := S.modelTiles_finite z (h - 1) (h + 1)
  -- the finitely many nearby tiles all avoid a right-neighbourhood of `h`
  have hev : ∀ᶠ x in nhdsWithin h (Set.Ioi h), ∀ p ∈ {p ∈ S.modelTiles z |
      (S.modelInterval p ∩ Set.Icc (h - 1) (h + 1)).Nonempty}, x ∉ S.modelInterval p := by
    rw [Filter.eventually_all_finite hF]
    intro p hp
    have hph : h ∉ S.modelInterval p := hno p hp.1
    simp only [modelInterval, Set.mem_Ico, not_and_or, not_le, not_lt] at hph
    rcases hph with hlt | hge
    · have hx : ∀ᶠ x in nhdsWithin h (Set.Ioi h), x < -S.v p.1 :=
        nhdsWithin_le_nhds (Iio_mem_nhds hlt)
      filter_upwards [hx] with x hx
      rintro ⟨h1, -⟩
      linarith
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : h < x := hx
      rintro ⟨-, h2⟩
      linarith
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  have hne : (Set.Ioo h (min u (h + 1))).Nonempty :=
    Set.nonempty_Ioo.2 (lt_min hu (by linarith))
  obtain ⟨y, ⟨q', rfl⟩, hy⟩ := S.v_range_dense.exists_mem_open isOpen_Ioo hne
  obtain ⟨p, hp, hyp⟩ := S.modelTile_exists_at_height z q'
  have hyu : S.v q' ∈ Set.Ioo h u := ⟨hy.1, lt_of_lt_of_le hy.2 (min_le_left _ _)⟩
  have hmem : p ∈ {p ∈ S.modelTiles z | (S.modelInterval p ∩ Set.Icc (h - 1) (h + 1)).Nonempty} :=
    ⟨hp, ⟨S.v q', hyp, ⟨by linarith [hy.1], by linarith [hy.2, min_le_right u (h + 1)]⟩⟩⟩
  exact hsub hyu p hmem hyp

/-- Two distinct model tiles occupy disjoint intervals, when every translate has degree one. -/
theorem modelTile_disjoint (z : T) (hdeg : ∀ q' : Q, S.degree (z + S.γ q') = 1)
    {p p' : Q × B} (hp : p ∈ S.modelTiles z) (hp' : p' ∈ S.modelTiles z) (hne : p ≠ p') :
    Disjoint (S.modelInterval p) (S.modelInterval p') := by
  rw [Set.disjoint_left]
  intro h hh hh'
  simp only [modelInterval, Set.mem_Ico] at hh hh'
  have hlt : max (-S.v p.1) (-S.v p'.1) < min (-S.v p.1 + S.w p.2) (-S.v p'.1 + S.w p'.2) :=
    lt_of_le_of_lt (max_le hh.1 hh'.1) (lt_min hh.2 hh'.2)
  have hne' : (Set.Ioo (max (-S.v p.1) (-S.v p'.1))
      (min (-S.v p.1 + S.w p.2) (-S.v p'.1 + S.w p'.2))).Nonempty := Set.nonempty_Ioo.2 hlt
  obtain ⟨y, ⟨q', rfl⟩, hy⟩ := S.v_range_dense.exists_mem_open isOpen_Ioo hne'
  have hi : S.v q' ∈ S.modelInterval p := by
    refine ⟨?_, ?_⟩
    · exact le_of_lt (lt_of_le_of_lt (le_max_left _ _) hy.1)
    · exact lt_of_lt_of_le hy.2 (min_le_left _ _)
  have hi' : S.v q' ∈ S.modelInterval p' := by
    refine ⟨?_, ?_⟩
    · exact le_of_lt (lt_of_le_of_lt (le_max_right _ _) hy.1)
    · exact lt_of_lt_of_le hy.2 (min_le_right _ _)
  exact hne (S.modelTile_unique_at_height z q' (hdeg q') hp hp' hi hi')

/-- **The tiling of the real line attached to a degree-one point.**  If every translate
`z + γ q'` has covering degree one, the model tiles of `z` cover `ℝ` and are pairwise disjoint. -/
theorem model_tiling (z : T) (hdeg : ∀ q' : Q, S.degree (z + S.γ q') = 1) :
    (∀ h : ℝ, ∃ p ∈ S.modelTiles z, h ∈ S.modelInterval p) ∧
    (∀ p ∈ S.modelTiles z, ∀ p' ∈ S.modelTiles z, p ≠ p' →
      Disjoint (S.modelInterval p) (S.modelInterval p')) :=
  ⟨S.modelTile_cover z, fun _ hp _ hp' hne => S.modelTile_disjoint z hdeg hp hp' hne⟩

end SelfReplicatingTiling

end Foundations.Substitutions.Geometry
