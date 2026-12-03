import Foundations.Substitutions.Geometry.HaarModulus

/-!
# Constant covering degree of a self-replicating translation family

Abstract proof of the multiple-tiling theorem (Minervino–Thuswaldner Thm 9.2), exact version:
the covering degree is constant at every point lying on no tile frontier.

Ingredients, all internal: a Haar measure, the Haar modulus of the contraction `Φ` (at most
`1/λ` by the lattice packing bound), the Perron–Frobenius weights forcing equality in the
subadditivity of the tile equations (hence pairwise null overlap of the branches), Baire
category, and a patch-translation argument using coverage.
-/

namespace Foundations.Substitutions.Geometry

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

section nullOverlap

variable {T : Type*} [MeasurableSpace T]

/-- If the measure of a finite union equals the sum of the (finite) measures, the pairwise
overlaps are null. -/
theorem pairwise_null_of_union_eq_sum {ι : Type*} [DecidableEq ι] (μ : Measure T)
    (s : Finset ι) (A : ι → Set T) (hA : ∀ i, MeasurableSet (A i)) (hfin : ∀ i, μ (A i) ≠ ∞)
    (h : μ (⋃ i ∈ s, A i) = ∑ i ∈ s, μ (A i)) :
    ∀ i ∈ s, ∀ j ∈ s, i ≠ j → μ (A i ∩ A j) = 0 := by
  intro i hi j hj hij
  have hsub : (s.erase i).erase j ⊆ s := fun x hx =>
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
  have hsplit : ⋃ k ∈ s, A k ⊆ (A i ∪ A j) ∪ ⋃ k ∈ (s.erase i).erase j, A k := by
    intro x hx
    obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.1 hx
    by_cases hki : k = i
    · subst hki; exact Or.inl (Or.inl hxk)
    by_cases hkj : k = j
    · subst hkj; exact Or.inl (Or.inr hxk)
    exact Or.inr (Set.mem_iUnion₂.2 ⟨k, Finset.mem_erase.2 ⟨hkj, Finset.mem_erase.2 ⟨hki, hk⟩⟩, hxk⟩)
  have hj' : j ∈ s.erase i := Finset.mem_erase.2 ⟨hij.symm, hj⟩
  have h1 : μ (⋃ k ∈ s, A k) ≤ μ (A i ∪ A j) + ∑ k ∈ (s.erase i).erase j, μ (A k) :=
    calc μ (⋃ k ∈ s, A k) ≤ μ ((A i ∪ A j) ∪ ⋃ k ∈ (s.erase i).erase j, A k) := measure_mono hsplit
      _ ≤ μ (A i ∪ A j) + μ (⋃ k ∈ (s.erase i).erase j, A k) := measure_union_le _ _
      _ ≤ _ := by gcongr; exact measure_biUnion_finset_le _ _
  have h2 : ∑ k ∈ s, μ (A k) = μ (A i) + μ (A j) + ∑ k ∈ (s.erase i).erase j, μ (A k) := by
    rw [← Finset.add_sum_erase s _ hi, ← Finset.add_sum_erase (s.erase i) _ hj', add_assoc]
  have h3 := measure_union_add_inter (A i) (hA j) (μ := μ)
  have hfinU : μ (⋃ k ∈ s, A k) ≠ ∞ := by
    rw [h]
    exact ENNReal.sum_ne_top.2 (fun k _ => hfin k)
  have h4 : μ (⋃ k ∈ s, A k) + μ (A i ∩ A j) ≤ μ (⋃ k ∈ s, A k) := by
    calc μ (⋃ k ∈ s, A k) + μ (A i ∩ A j)
        ≤ (μ (A i ∪ A j) + ∑ k ∈ (s.erase i).erase j, μ (A k)) + μ (A i ∩ A j) :=
          by gcongr
      _ = (μ (A i ∪ A j) + μ (A i ∩ A j)) + ∑ k ∈ (s.erase i).erase j, μ (A k) := by ring
      _ = μ (A i) + μ (A j) + ∑ k ∈ (s.erase i).erase j, μ (A k) := by rw [h3]
      _ = μ (⋃ k ∈ s, A k) := by rw [h, h2]
  have h5 : μ (⋃ k ∈ s, A k) + μ (A i ∩ A j) ≤ μ (⋃ k ∈ s, A k) + 0 := by simpa using h4
  exact le_antisymm ((ENNReal.add_le_add_iff_left hfinU).1 h5) bot_le

end nullOverlap

/-! ## The abstract data -/

/-- Abstract data of a self-replicating tiling of a proper additive group `T`:
tiles `R_b` satisfying the contracted graph-directed equation `R_b = ⋃_{e : letter e = b}
(γ(dq e) + Φ R_{parent e})` (up to a point), a discrete cocompact subgroup `Q ↪ T × ℝ` with
height `v`, Perron weights `w` giving the height windows, and the equivariance `γ(Aq) = Φ γ(q)`,
`v(Aq) = λ v(q)`. -/
structure SelfReplicatingTiling (T B E Q : Type*) [NormedAddCommGroup T] [Fintype B]
    [DecidableEq B] [Fintype E] [AddCommGroup Q] where
  letter : E → B
  parent : E → B
  tile : B → Set T
  tile_compact : ∀ b, IsCompact (tile b)
  Φ : T ≃+ T
  Φ_cont : Continuous Φ
  Φ_cont' : Continuous Φ.symm
  Φ_contract : ∀ r δ : ℝ, 0 < δ → ∃ k : ℕ, ∀ z : T, ‖z‖ ≤ r → ‖(Φ^[k]) z‖ < δ
  lam : ℝ
  lam_gt : 1 < lam
  γ : Q →+ T
  v : Q →+ ℝ
  dq : E → Q
  w : B → ℝ
  w_pos : ∀ b, 0 < w b
  pf : ∀ c : B, ∑ e ∈ Finset.univ.filter (fun e => parent e = c), w (letter e) = lam * w c
  branch_sub : ∀ e, (fun x => γ (dq e) + Φ x) '' tile (parent e) ⊆ tile (letter e)
  tile_sub : ∀ b, ∃ z0 : T, tile b ⊆ {z0} ∪
    ⋃ e ∈ Finset.univ.filter (fun e => letter e = b), (fun x => γ (dq e) + Φ x) '' tile (parent e)
  A : Q ≃+ Q
  A_γ : ∀ q, γ (A q) = Φ (γ q)
  A_v : ∀ q, v (A q) = lam * v q
  slab : ∀ K : ℝ, {q : Q | ‖γ q‖ ≤ K ∧ |v q| ≤ K}.Finite
  inj0 : ∀ q, γ q = 0 → v q = 0 → q = 0
  cover : ∀ x : T, ∃ (q : Q) (b : B), 0 ≤ v q ∧ v q < w b ∧ x - γ q ∈ tile b
  parent_exists : ∀ (q : Q) (c : B), 0 ≤ v q → v q < w c →
    ∃ e, parent e = c ∧ 0 ≤ v (A q - dq e) ∧ v (A q - dq e) < w (letter e)
  v_pos : ∃ q0, 0 < v q0

namespace SelfReplicatingTiling

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B] [DecidableEq B] [Fintype E]
  [AddCommGroup Q] (S : SelfReplicatingTiling T B E Q)

/-- The branch image of the parent tile along the edge `e`. -/
def branch (e : E) : Set T := (fun x => S.γ (S.dq e) + S.Φ x) '' S.tile (S.parent e)

/-- The embedding `Q → T × ℝ`. -/
def g : Q →+ T × ℝ := S.γ.prod S.v

theorem g_A (q : Q) : S.g (S.A q) = (S.Φ (S.γ q), S.lam * S.v q) := by
  simp [g, S.A_γ, S.A_v]

include S in
/-- `T` has no isolated point: nonzero elements of arbitrarily small norm.  (Derived: the
heights `v(A⁻ᵏ q*)` are distinct, so slab finiteness forces some `γ q ≠ 0`, and `Φᵏ γ q → 0`.) -/
theorem nondisc : ∀ ε : ℝ, 0 < ε → ∃ x : T, x ≠ 0 ∧ ‖x‖ < ε := by
  classical
  intro ε hε
  obtain ⟨qs, hqs⟩ := S.v_pos
  have hA_iter : ∀ j : ℕ, ∀ q : Q, S.v ((S.A)^[j] q) = S.lam ^ j * S.v q := by
    intro j; induction j with
    | zero => intro q; simp
    | succ j ih => intro q; rw [Function.iterate_succ_apply, ih, S.A_v]; ring
  -- some `γ q ≠ 0`
  have hex : ∃ q : Q, S.γ q ≠ 0 := by
    by_contra hall
    push Not at hall
    have hfin := S.slab (S.v qs)
    set f : ℕ → Q := fun k => (S.A.symm)^[k] qs with hf
    have hfA : ∀ k, (S.A)^[k] (f k) = qs := fun k =>
      (Function.LeftInverse.iterate (fun y => S.A.apply_symm_apply y) k) qs
    have hfv : ∀ k, S.v (f k) = S.v qs / S.lam ^ k := by
      intro k
      have := hA_iter k (f k)
      rw [hfA k] at this
      have hpos : 0 < S.lam ^ k := pow_pos (by linarith [S.lam_gt]) k
      apply (eq_div_iff hpos.ne').mpr
      simpa only [mul_comm] using this.symm
    have hmem : ∀ k, f k ∈ {q : Q | ‖S.γ q‖ ≤ S.v qs ∧ |S.v q| ≤ S.v qs} := by
      intro k
      refine ⟨by rw [hall (f k)]; simpa using hqs.le, ?_⟩
      have hpos : 0 < S.lam ^ k := pow_pos (by linarith [S.lam_gt]) k
      rw [hfv k, abs_of_pos (by positivity), div_le_iff₀ hpos]
      have : 1 ≤ S.lam ^ k := one_le_pow₀ (by linarith [S.lam_gt])
      exact le_mul_of_one_le_right hqs.le this
    have hinj : Function.Injective f := by
      intro k l hkl
      have h1 := hfv k
      have h2 := hfv l
      rw [hkl] at h1
      have h3 : S.v qs / S.lam ^ k = S.v qs / S.lam ^ l := h1.symm.trans h2
      have hk : 0 < S.lam ^ k := pow_pos (by linarith [S.lam_gt]) k
      have hl : 0 < S.lam ^ l := pow_pos (by linarith [S.lam_gt]) l
      have h4 : S.lam ^ k = S.lam ^ l := by
        rw [div_eq_div_iff hk.ne' hl.ne'] at h3
        exact (mul_left_cancel₀ hqs.ne' h3).symm
      exact (pow_right_injective₀ (by linarith [S.lam_gt]) (by linarith [S.lam_gt]) h4)
    exact (Set.infinite_range_of_injective hinj) (hfin.subset (by
      rintro _ ⟨k, rfl⟩; exact hmem k))
  obtain ⟨q, hq⟩ := hex
  obtain ⟨K, hK⟩ := S.Φ_contract ‖S.γ q‖ ε hε
  refine ⟨S.Φ^[K] (S.γ q), ?_, hK _ le_rfl⟩
  intro h0
  apply hq
  have hinj : Function.Injective (S.Φ^[K]) := S.Φ.injective.iterate K
  have hz : ∀ j : ℕ, S.Φ^[j] 0 = 0 := by
    intro j; induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply, map_zero]; exact ih
  have : S.Φ^[K] (S.γ q) = S.Φ^[K] 0 := by rw [h0, hz]
  exact hinj this

/-- Discreteness: a packing radius. -/
theorem exists_packing_radius :
    ∃ r : ℝ, 0 < r ∧ ∀ q : Q, q ≠ 0 → ∀ x ∈ Metric.ball (0 : T) r ×ˢ Set.Ioo (-r) r,
      x + S.g q ∉ Metric.ball (0 : T) r ×ˢ Set.Ioo (-r) r := by
  classical
  have hfin := S.slab 1
  set F : Finset Q := hfin.toFinset.filter (fun q => q ≠ 0) with hF
  have hFmem : ∀ q, q ∈ F ↔ (‖S.γ q‖ ≤ 1 ∧ |S.v q| ≤ 1) ∧ q ≠ 0 := by
    intro q; simp [hF]
  have hpos : ∀ q ∈ F, 0 < max ‖S.γ q‖ |S.v q| := by
    intro q hq
    obtain ⟨_, hq0⟩ := (hFmem q).1 hq
    by_contra h
    push Not at h
    apply hq0
    apply S.inj0
    · exact norm_eq_zero.1 (le_antisymm ((le_max_left _ _).trans h) (norm_nonneg _))
    · exact abs_eq_zero.1 (le_antisymm ((le_max_right _ _).trans h) (abs_nonneg _))
  obtain ⟨r, hr, hrF⟩ : ∃ r : ℝ, 0 < r ∧ ∀ q ∈ F, r ≤ max ‖S.γ q‖ |S.v q| := by
    by_cases hne : F.Nonempty
    · obtain ⟨q1, hq1, hmin⟩ := Finset.exists_min_image F (fun q => max ‖S.γ q‖ |S.v q|) hne
      exact ⟨_, hpos q1 hq1, hmin⟩
    · exact ⟨1, one_pos, fun q hq => absurd ⟨q, hq⟩ hne⟩
  refine ⟨min (1 / 2) (r / 2), lt_min (by norm_num) (by positivity), ?_⟩
  intro q hq x hx hxq
  have h2 : min (1 / 2 : ℝ) (r / 2) ≤ 1 / 2 := min_le_left _ _
  have h3 : min (1 / 2 : ℝ) (r / 2) ≤ r / 2 := min_le_right _ _
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hxq
  have hg1 : (S.g q).1 = S.γ q := rfl
  have hg2 : (S.g q).2 = S.v q := rfl
  have hγ : ‖S.γ q‖ < 2 * min (1 / 2 : ℝ) (r / 2) := by
    have : S.γ q = (x + S.g q).1 - x.1 := by simp [hg1]
    rw [this]
    calc ‖(x + S.g q).1 - x.1‖ ≤ ‖(x + S.g q).1‖ + ‖x.1‖ := norm_sub_le _ _
      _ < min (1 / 2) (r / 2) + min (1 / 2) (r / 2) := by
        have a1 : ‖(x + S.g q).1‖ < min (1 / 2) (r / 2) := by simpa using hy1
        have a2 : ‖x.1‖ < min (1 / 2) (r / 2) := by simpa using hx1
        linarith
      _ = _ := by ring
  have hv : |S.v q| < 2 * min (1 / 2 : ℝ) (r / 2) := by
    have : S.v q = (x + S.g q).2 - x.2 := by simp [hg2]
    rw [this]
    obtain ⟨a1, a2⟩ := Set.mem_Ioo.1 hy2
    obtain ⟨b1, b2⟩ := Set.mem_Ioo.1 hx2
    rw [abs_lt]; constructor <;> linarith
  have hqF : q ∈ F := (hFmem q).2 ⟨⟨by linarith, by linarith⟩, hq⟩
  have := hrF q hqF
  have hlt : max ‖S.γ q‖ |S.v q| < 2 * min (1 / 2 : ℝ) (r / 2) := max_lt hγ hv
  linarith

/-- Cocompactness: a compact set `C` with `C + g(Q) = T × ℝ`. -/
theorem exists_cocompact :
    ∃ C : Set (T × ℝ), IsCompact C ∧ ∀ y : T × ℝ, ∃ q : Q, y - S.g q ∈ C := by
  obtain ⟨qs, hqs⟩ := S.v_pos
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (S.v qs) S.lam_gt
  have hlamk : 0 < S.lam ^ k := pow_pos (by linarith [S.lam_gt]) k
  let q1 : Q := (S.A.symm)^[k] qs
  have hA_iter : ∀ j : ℕ, ∀ q : Q, S.v ((S.A)^[j] q) = S.lam ^ j * S.v q := by
    intro j; induction j with
    | zero => intro q; simp
    | succ j ih => intro q; rw [Function.iterate_succ_apply, ih, S.A_v]; ring
  have hq1A : (S.A)^[k] q1 = qs :=
    (Function.LeftInverse.iterate (fun y => S.A.apply_symm_apply y) k) qs
  have hv1 : S.v q1 = S.v qs / S.lam ^ k := by
    have := hA_iter k q1
    rw [hq1A] at this
    field_simp
    linarith
  set s : ℝ := S.v q1 with hs
  have hspos : 0 < s := by rw [hv1]; positivity
  have hslt : s < 1 := by rw [hv1, div_lt_one hlamk]; exact hk
  set W : ℝ := ∑ b, S.w b with hW
  have hwW : ∀ b, S.w b ≤ W := fun b =>
    Finset.single_le_sum (fun b _ => (S.w_pos b).le) (Finset.mem_univ b)
  refine ⟨(⋃ b, S.tile b) ×ˢ Set.Icc (-W) 1,
    (isCompact_iUnion fun b => S.tile_compact b).prod isCompact_Icc, ?_⟩
  rintro ⟨x, t⟩
  set n : ℤ := ⌊t / s⌋ with hn
  have hn1 : (n : ℝ) ≤ t / s := Int.floor_le _
  have hn2 : t / s < n + 1 := Int.lt_floor_add_one _
  have hns1 : (n : ℝ) * s ≤ t := by
    have := mul_le_mul_of_nonneg_right hn1 hspos.le
    rwa [div_mul_cancel₀ _ hspos.ne'] at this
  have hns2 : t < ((n : ℝ) + 1) * s := by
    have := mul_lt_mul_of_pos_right hn2 hspos
    rwa [div_mul_cancel₀ _ hspos.ne'] at this
  let q0 : Q := n • q1
  have hvq0 : S.v q0 = n * s := by simp [q0, hs]
  obtain ⟨q, b, hq1', hq2', hmem⟩ := S.cover (x - S.γ q0)
  refine ⟨q0 + q, ?_⟩
  refine ⟨Set.mem_iUnion.2 ⟨b, ?_⟩, ?_⟩
  · have : (x, t) - S.g (q0 + q) = (x - S.γ q0 - S.γ q, t - S.v q0 - S.v q) := by
      simp [g, sub_sub]
    rw [this]
    simpa [sub_sub] using hmem
  · have : ((x, t) - S.g (q0 + q)).2 = t - S.v q0 - S.v q := by simp [g, sub_sub]
    rw [this, hvq0]
    constructor
    · have := hwW b; linarith
    · linarith

section measureSide

variable [ProperSpace T] [MeasurableSpace T] [BorelSpace T] [Countable Q]

/-- A Haar measure on `T`, together with the modulus `κ` of `Φ` and the bound `κ λ ≤ 1`. -/
theorem exists_haar_data :
    ∃ (μ : Measure T) (_ : μ.IsAddHaarMeasure) (κ : ℝ≥0), κ ≠ 0 ∧
      (∀ E : Set T, MeasurableSet E → μ (S.Φ '' E) = (κ : ℝ≥0∞) * μ E) ∧
      (κ : ℝ) * S.lam ≤ 1 := by
  classical
  haveI : Nonempty T := ⟨0⟩
  let K0 : TopologicalSpace.PositiveCompacts T := Classical.arbitrary _
  let μ : Measure T := Measure.addHaarMeasure K0
  haveI : μ.IsAddHaarMeasure := inferInstance
  obtain ⟨κ, hκ0, hκ⟩ := exists_haar_modulus μ S.Φ S.Φ_cont S.Φ_cont'
  obtain ⟨C, hCc, hC⟩ := S.exists_cocompact
  obtain ⟨r, hr, hD0⟩ := S.exists_packing_radius
  refine ⟨μ, inferInstance, κ, hκ0, hκ, ?_⟩
  exact modulus_mul_le_one μ S.Φ S.Φ_cont S.Φ_cont' κ hκ S.lam (by linarith [S.lam_gt])
    S.g S.A (fun q => S.g_A q) C hCc hC hr hD0

theorem branch_compact (e : E) : IsCompact (S.branch e) :=
  (S.tile_compact _).image (by
    have := S.Φ_cont
    fun_prop)

include S in
theorem nhdsNe_neBot : (𝓝[≠] (0 : T)).NeBot := by
  refine (Metric.nhdsWithin_basis_ball.neBot_iff).2 ?_
  intro ε hε
  obtain ⟨x, hx0, hx⟩ := S.nondisc ε hε
  exact ⟨x, ⟨by simpa using hx, hx0⟩⟩

theorem measure_branch (μ : Measure T) [μ.IsAddHaarMeasure] (κ : ℝ≥0)
    (hκ : ∀ E : Set T, MeasurableSet E → μ (S.Φ '' E) = (κ : ℝ≥0∞) * μ E) (e : E) :
    μ (S.branch e) = (κ : ℝ≥0∞) * μ (S.tile (S.parent e)) := by
  have h1 : S.branch e = (fun x => S.γ (S.dq e) + x) '' (S.Φ '' S.tile (S.parent e)) := by
    rw [branch, Set.image_image]
  rw [h1, Set.image_add_left, measure_preimage_add]
  exact hκ _ (S.tile_compact _).isClosed.measurableSet

/-- **Disjoint interiors of the branches** (open set condition): two distinct incoming
branches of the same tile have overlap with empty interior.  Proof: subadditivity of Haar
measure along the tile equation, summed against the Perron weights, together with the packing
bound `κ λ ≤ 1`, forces equality, hence null overlap. -/
theorem exists_haar_branch_null :
    ∃ (μ : Measure T) (_ : μ.IsAddHaarMeasure) (κ : ℝ≥0), κ ≠ 0 ∧
      (∀ A' : Set T, MeasurableSet A' → μ (S.Φ '' A') = (κ : ℝ≥0∞) * μ A') ∧
      (κ : ℝ) * S.lam ≤ 1 ∧
      ∀ e e' : E, e ≠ e' → S.letter e = S.letter e' → μ (S.branch e ∩ S.branch e') = 0 := by
  classical
  obtain ⟨μ, hμ, κ, hκ0, hκ, hκlam⟩ := S.exists_haar_data
  haveI := S.nhdsNe_neBot
  have hmeasT : ∀ b, MeasurableSet (S.tile b) := fun b => (S.tile_compact b).isClosed.measurableSet
  have hfinT : ∀ b, μ (S.tile b) ≠ ∞ := fun b => (S.tile_compact b).measure_lt_top.ne
  have hmeasBr : ∀ e, MeasurableSet (S.branch e) := fun e =>
    (S.branch_compact e).isClosed.measurableSet
  have hbr := S.measure_branch μ κ hκ
  have hfinBr : ∀ e, μ (S.branch e) ≠ ∞ := fun e => (S.branch_compact e).measure_lt_top.ne
  set In : B → Finset E := fun b => Finset.univ.filter (fun e => S.letter e = b) with hIn
  have hsub : ∀ b, μ (S.tile b) ≤ ∑ e ∈ In b, μ (S.branch e) := by
    intro b
    obtain ⟨z0, hz0⟩ := S.tile_sub b
    calc μ (S.tile b) ≤ μ ({z0} ∪ ⋃ e ∈ In b, S.branch e) := measure_mono hz0
      _ ≤ μ {z0} + μ (⋃ e ∈ In b, S.branch e) := measure_union_le _ _
      _ = μ (⋃ e ∈ In b, S.branch e) := by rw [measure_singleton, zero_add]
      _ ≤ ∑ e ∈ In b, μ (S.branch e) := measure_biUnion_finset_le _ _
  set t : B → ℝ := fun b => (μ (S.tile b)).toReal with ht
  have ht0 : ∀ b, 0 ≤ t b := fun b => ENNReal.toReal_nonneg
  have hbrR : ∀ e, (μ (S.branch e)).toReal = (κ : ℝ) * t (S.parent e) := by
    intro e
    rw [hbr e, ENNReal.toReal_mul]
    simp [ht]
  have hineq : ∀ b, t b ≤ (κ : ℝ) * ∑ e ∈ In b, t (S.parent e) := by
    intro b
    have h1 := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 (fun e _ => hfinBr e)) (hsub b)
    rw [ENNReal.toReal_sum (fun e _ => hfinBr e)] at h1
    simp_rw [hbrR] at h1
    rwa [← Finset.mul_sum] at h1
  -- weighted sum
  set R : B → ℝ := fun b => (κ : ℝ) * ∑ e ∈ In b, t (S.parent e) - t b with hR
  have hR0 : ∀ b, 0 ≤ R b := fun b => sub_nonneg.2 (hineq b)
  have hswap : ∑ b, S.w b * ((κ : ℝ) * ∑ e ∈ In b, t (S.parent e)) =
      (κ : ℝ) * S.lam * ∑ c, S.w c * t c := by
    have h1 : ∑ b, S.w b * ((κ : ℝ) * ∑ e ∈ In b, t (S.parent e)) =
        (κ : ℝ) * ∑ b, ∑ e ∈ In b, S.w (S.letter e) * t (S.parent e) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      have : S.letter e = b := (Finset.mem_filter.1 he).2
      rw [this]; ring
    rw [h1]
    have h2 : ∑ b, ∑ e ∈ In b, S.w (S.letter e) * t (S.parent e) =
        ∑ e, S.w (S.letter e) * t (S.parent e) :=
      Finset.sum_fiberwise Finset.univ S.letter (fun e => S.w (S.letter e) * t (S.parent e))
    have h2' : ∑ c, ∑ e ∈ Finset.univ.filter (fun e => S.parent e = c),
        S.w (S.letter e) * t (S.parent e) = ∑ e, S.w (S.letter e) * t (S.parent e) :=
      Finset.sum_fiberwise Finset.univ S.parent (fun e => S.w (S.letter e) * t (S.parent e))
    have h3 : ∀ c, ∑ e ∈ Finset.univ.filter (fun e => S.parent e = c),
        S.w (S.letter e) * t (S.parent e) = S.lam * (S.w c * t c) := by
      intro c
      have h : ∑ e ∈ Finset.univ.filter (fun e => S.parent e = c),
          S.w (S.letter e) * t (S.parent e) =
          (∑ e ∈ Finset.univ.filter (fun e => S.parent e = c), S.w (S.letter e)) * t c := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun e he => ?_
        have : S.parent e = c := (Finset.mem_filter.1 he).2
        rw [this]
      rw [h, S.pf c]; ring
    rw [h2, ← h2']
    simp_rw [h3]
    rw [← Finset.mul_sum]
    ring
  have hsumR : ∑ b, S.w b * R b ≤ 0 := by
    have : ∑ b, S.w b * R b = (κ : ℝ) * S.lam * ∑ c, S.w c * t c - ∑ c, S.w c * t c := by
      rw [← hswap, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [hR]; ring
    rw [this]
    have hS0 : 0 ≤ ∑ c, S.w c * t c :=
      Finset.sum_nonneg fun c _ => mul_nonneg (S.w_pos c).le (ht0 c)
    exact sub_nonpos.mpr (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hκlam hS0)
  have hR_zero : ∀ b, R b = 0 := by
    have hnn : ∀ b ∈ (Finset.univ : Finset B), 0 ≤ S.w b * R b := fun b _ =>
      mul_nonneg (S.w_pos b).le (hR0 b)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
      (le_antisymm hsumR (Finset.sum_nonneg hnn))
    intro b
    have := hz b (Finset.mem_univ b)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (S.w_pos b).ne'
    · exact h
  -- equality of measures
  have hEq : ∀ b, μ (S.tile b) = ∑ e ∈ In b, μ (S.branch e) := by
    intro b
    have h1 : t b = ∑ e ∈ In b, (μ (S.branch e)).toReal := by
      have := hR_zero b
      simp only [hR] at this
      simp_rw [hbrR]
      rw [← Finset.mul_sum]; linarith
    have h2 : (μ (S.tile b)).toReal = (∑ e ∈ In b, μ (S.branch e)).toReal := by
      rw [ENNReal.toReal_sum (fun e _ => hfinBr e)]; exact h1
    exact (ENNReal.toReal_eq_toReal_iff' (hfinT b)
      (ENNReal.sum_ne_top.2 (fun e _ => hfinBr e))).1 h2
  have hunion : ∀ b, μ (⋃ e ∈ In b, S.branch e) = ∑ e ∈ In b, μ (S.branch e) := by
    intro b
    refine le_antisymm (measure_biUnion_finset_le _ _) ?_
    rw [← hEq b]
    obtain ⟨z0, hz0⟩ := S.tile_sub b
    calc μ (S.tile b) ≤ μ ({z0} ∪ ⋃ e ∈ In b, S.branch e) := measure_mono hz0
      _ ≤ μ {z0} + μ (⋃ e ∈ In b, S.branch e) := measure_union_le _ _
      _ = μ (⋃ e ∈ In b, S.branch e) := by rw [measure_singleton, zero_add]
  refine ⟨μ, hμ, κ, hκ0, hκ, hκlam, fun e e' hne hl => ?_⟩
  exact pairwise_null_of_union_eq_sum μ (In (S.letter e)) S.branch hmeasBr hfinBr
    (hunion (S.letter e)) e (by simp [hIn]) e' (by simp [hIn, hl]) hne

theorem branch_interior_inter_empty (e e' : E) (hne : e ≠ e') (hl : S.letter e = S.letter e') :
    interior (S.branch e ∩ S.branch e') = ∅ := by
  classical
  obtain ⟨μ, hμ, κ, hκ0, hκ, hκlam, hn⟩ := S.exists_haar_branch_null
  by_contra hne'
  have hopen : IsOpen (interior (S.branch e ∩ S.branch e')) := isOpen_interior
  have hpos := hopen.measure_pos μ (Set.nonempty_iff_ne_empty.2 hne')
  exact hpos.ne' (measure_mono_null interior_subset (hn e e' hne hl))

end measureSide



/-! ## Covering degree -/

/-- The index set of translated tiles: a height in the window of its label. -/
def Gam : Set (Q × B) := {p | 0 ≤ S.v p.1 ∧ S.v p.1 < S.w p.2}

/-- The translated tiles containing `z`. -/
def cov (z : T) : Set (Q × B) := {p | p ∈ S.Gam ∧ z - S.γ p.1 ∈ S.tile p.2}

/-- The covering degree. -/
noncomputable def degree (z : T) : ℕ := (S.cov z).ncard

theorem tile_bound : ∃ R : ℝ, ∀ b, ∀ x ∈ S.tile b, ‖x‖ ≤ R := by
  obtain ⟨R, hR⟩ := (isCompact_iUnion fun b => S.tile_compact b).isBounded.exists_norm_le
  exact ⟨R, fun b x hx => hR x (Set.mem_iUnion.2 ⟨b, hx⟩)⟩

theorem w_le_sum (b : B) : S.w b ≤ ∑ c, S.w c :=
  Finset.single_le_sum (fun c _ => (S.w_pos c).le) (Finset.mem_univ b)

theorem cov_subset_slab (z : T) (K : ℝ) (hK : ∀ b, ∀ x ∈ S.tile b, ‖x‖ ≤ K) :
    ∀ p ∈ S.cov z, ‖S.γ p.1‖ ≤ ‖z‖ + K ∧ |S.v p.1| ≤ ∑ c, S.w c := by
  intro p hp
  obtain ⟨⟨h0, h1⟩, hmem⟩ := hp
  refine ⟨?_, ?_⟩
  · have := hK _ _ hmem
    calc ‖S.γ p.1‖ = ‖z - (z - S.γ p.1)‖ := by simp
      _ ≤ ‖z‖ + ‖z - S.γ p.1‖ := norm_sub_le _ _
      _ ≤ ‖z‖ + K := by linarith
  · rw [abs_of_nonneg h0]
    exact (h1.le).trans (S.w_le_sum _)

theorem cov_finite (z : T) : (S.cov z).Finite := by
  obtain ⟨K, hK⟩ := S.tile_bound
  have hfin := S.slab (max (‖z‖ + K) (∑ c, S.w c))
  have : S.cov z ⊆ {q | ‖S.γ q‖ ≤ max (‖z‖ + K) (∑ c, S.w c) ∧
      |S.v q| ≤ max (‖z‖ + K) (∑ c, S.w c)} ×ˢ (Set.univ : Set B) := by
    intro p hp
    obtain ⟨h1, h2⟩ := S.cov_subset_slab z K hK p hp
    exact ⟨⟨h1.trans (le_max_left _ _), h2.trans (le_max_right _ _)⟩, trivial⟩
  exact (hfin.prod Set.finite_univ).subset this

/-- Points lying on no frontier of a translated tile. -/
def Off : Set T := {z | ∀ p ∈ S.Gam, z - S.γ p.1 ∉ frontier (S.tile p.2)}

theorem eventually_cov_eq (z : T) (hz : z ∈ S.Off) : ∀ᶠ z' in 𝓝 z, S.cov z' = S.cov z := by
  classical
  obtain ⟨K, hK⟩ := S.tile_bound
  set F : Set (Q × B) := {p | p ∈ S.Gam ∧ ‖S.γ p.1‖ ≤ ‖z‖ + 1 + K} with hF
  have hFfin : F.Finite := by
    have hfin := S.slab (max (‖z‖ + 1 + K) (∑ c, S.w c))
    refine (hfin.prod Set.finite_univ).subset ?_
    intro p hp
    obtain ⟨⟨h0, h1⟩, h2⟩ := hp
    refine ⟨⟨h2.trans (le_max_left _ _), ?_⟩, trivial⟩
    rw [abs_of_nonneg h0]
    exact (h1.le.trans (S.w_le_sum _)).trans (le_max_right _ _)
  have hball : ∀ᶠ z' in 𝓝 z, dist z' z < 1 := Metric.ball_mem_nhds z one_pos
  have hF' : ∀ z', dist z' z < 1 → S.cov z' ⊆ F := by
    intro z' hz' p hp
    obtain ⟨hpG, hmem⟩ := hp
    refine ⟨hpG, ?_⟩
    have h1 := hK _ _ hmem
    have hd : ‖z' - z‖ < 1 := by rw [← dist_eq_norm]; exact hz'
    have a1 : ‖z'‖ ≤ ‖z‖ + ‖z' - z‖ := by
      calc ‖z'‖ = ‖z + (z' - z)‖ := by congr 1; abel
        _ ≤ ‖z‖ + ‖z' - z‖ := norm_add_le _ _
    calc ‖S.γ p.1‖ = ‖z' - (z' - S.γ p.1)‖ := by congr 1; abel
      _ ≤ ‖z'‖ + ‖z' - S.γ p.1‖ := norm_sub_le _ _
      _ ≤ ‖z‖ + 1 + K := by linarith
  have hall : ∀ᶠ z' in 𝓝 z, ∀ p ∈ F, (z' - S.γ p.1 ∈ S.tile p.2 ↔ z - S.γ p.1 ∈ S.tile p.2) := by
    rw [Filter.eventually_all_finite hFfin]
    intro p hp
    have hcont : Continuous (fun z' : T => z' - S.γ p.1) := continuous_id.sub continuous_const
    by_cases hin : z - S.γ p.1 ∈ S.tile p.2
    · have hint : z - S.γ p.1 ∈ interior (S.tile p.2) := by
        by_contra hni
        exact hz p hp.1 ⟨subset_closure hin, hni⟩
      have : ∀ᶠ z' in 𝓝 z, z' - S.γ p.1 ∈ interior (S.tile p.2) :=
        hcont.continuousAt.eventually (isOpen_interior.mem_nhds hint)
      filter_upwards [this] with z' hz'
      exact ⟨fun _ => hin, fun _ => interior_subset hz'⟩
    · have : ∀ᶠ z' in 𝓝 z, z' - S.γ p.1 ∈ (S.tile p.2)ᶜ :=
        hcont.continuousAt.eventually
          ((S.tile_compact _).isClosed.isOpen_compl.mem_nhds hin)
      filter_upwards [this] with z' hz'
      exact ⟨fun h => absurd h hz', fun h => absurd h hin⟩
  filter_upwards [hball, hall] with z' hz'b hz'a
  ext p
  constructor
  · intro hp
    refine ⟨hp.1, ?_⟩
    exact (hz'a p (hF' z' hz'b hp)).1 hp.2
  · intro hp
    have hpF : p ∈ F := hF' z (by simp) hp
    refine ⟨hp.1, ?_⟩
    exact (hz'a p hpF).2 hp.2

/-! ## The parent map and the degree inequality -/

/-- The parent edge of a translated tile in the window. -/
noncomputable def pe (p : Q × B) (h : p ∈ S.Gam) : E :=
  Classical.choose (S.parent_exists p.1 p.2 h.1 h.2)

theorem pe_spec (p : Q × B) (h : p ∈ S.Gam) :
    S.parent (S.pe p h) = p.2 ∧ 0 ≤ S.v (S.A p.1 - S.dq (S.pe p h)) ∧
      S.v (S.A p.1 - S.dq (S.pe p h)) < S.w (S.letter (S.pe p h)) :=
  Classical.choose_spec (S.parent_exists p.1 p.2 h.1 h.2)

open Classical in
/-- The parent translated tile. -/
noncomputable def pmap (p : Q × B) : Q × B :=
  if h : p ∈ S.Gam then (S.A p.1 - S.dq (S.pe p h), S.letter (S.pe p h)) else p

theorem pmap_mem (p : Q × B) (h : p ∈ S.Gam) : S.pmap p ∈ S.Gam := by
  obtain ⟨_, h1, h2⟩ := S.pe_spec p h
  simp only [pmap, dif_pos h]
  exact ⟨h1, h2⟩

theorem relation (z : T) (p : Q × B) (hp : p ∈ S.cov z) :
    S.Φ z - S.γ (S.pmap p).1 ∈ S.branch (S.pe p hp.1) := by
  have h := hp.1
  simp only [pmap, dif_pos h]
  refine ⟨z - S.γ p.1, ?_, ?_⟩
  · rw [(S.pe_spec p h).1]; exact hp.2
  · simp only [map_sub, S.A_γ]
    abel

theorem pmap_mem_cov (z : T) (p : Q × B) (hp : p ∈ S.cov z) : S.pmap p ∈ S.cov (S.Φ z) := by
  refine ⟨S.pmap_mem p hp.1, ?_⟩
  have h := S.relation z p hp
  have h2 := S.branch_sub (S.pe p hp.1) h
  have : (S.pmap p).2 = S.letter (S.pe p hp.1) := by simp [pmap, dif_pos hp.1]
  rw [this]; exact h2

theorem pmap_fst (p : Q × B) (h : p ∈ S.Gam) :
    (S.pmap p).1 = S.A p.1 - S.dq (S.pe p h) := by simp [pmap, dif_pos h]

theorem pmap_snd (p : Q × B) (h : p ∈ S.Gam) :
    (S.pmap p).2 = S.letter (S.pe p h) := by simp [pmap, dif_pos h]

open Classical in
/-- The bad sets: where the parent map can fail to be injective. -/
def badSet (i : Q × E × E) : Set T :=
  if i.2.1 ≠ i.2.2 ∧ S.letter i.2.1 = S.letter i.2.2 then
    {z | S.Φ z - S.γ i.1 ∈ S.branch i.2.1 ∩ S.branch i.2.2}
  else ∅

theorem pmap_injOn_cov (z : T) (hz : z ∉ ⋃ i, S.badSet i) : Set.InjOn S.pmap (S.cov z) := by
  intro p hp p' hp' hpp
  have hG := hp.1
  have hG' := hp'.1
  have h1 : S.A p.1 - S.dq (S.pe p hG) = S.A p'.1 - S.dq (S.pe p' hG') := by
    rw [← S.pmap_fst p hG, ← S.pmap_fst p' hG', hpp]
  have h2 : S.letter (S.pe p hG) = S.letter (S.pe p' hG') := by
    rw [← S.pmap_snd p hG, ← S.pmap_snd p' hG', hpp]
  by_cases he : S.pe p hG = S.pe p' hG'
  · have hq : S.A p.1 = S.A p'.1 := by
      rw [he] at h1; exact sub_left_injective h1
    have hq' : p.1 = p'.1 := S.A.injective hq
    have hb : p.2 = p'.2 := by
      rw [← (S.pe_spec p hG).1, ← (S.pe_spec p' hG').1, he]
    exact Prod.ext hq' hb
  · exfalso
    apply hz
    refine Set.mem_iUnion.2 ⟨(S.A p.1 - S.dq (S.pe p hG), S.pe p hG, S.pe p' hG'), ?_⟩
    simp only [badSet]
    rw [if_pos ⟨he, h2⟩]
    have r1 := S.relation z p hp
    rw [S.pmap_fst p hG] at r1
    have r2 := S.relation z p' hp'
    rw [S.pmap_fst p' hG', ← h1] at r2
    exact ⟨r1, r2⟩

theorem degree_le_of_not_bad (z : T) (hz : z ∉ ⋃ i, S.badSet i) : S.degree z ≤ S.degree (S.Φ z) := by
  unfold degree
  exact Set.ncard_le_ncard_of_injOn S.pmap (fun p hp => S.pmap_mem_cov z p hp)
    (S.pmap_injOn_cov z hz) (S.cov_finite _)

theorem exists_pos_le_of_finite {α : Type*} (F : Set α) (hF : F.Finite) (g : α → ℝ)
    (hg : ∀ x ∈ F, 0 < g x) : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ F, ε ≤ g x := by
  classical
  by_cases hne : hF.toFinset.Nonempty
  · obtain ⟨x1, hx1, hmin⟩ := Finset.exists_min_image hF.toFinset g hne
    exact ⟨g x1, hg x1 (hF.mem_toFinset.1 hx1), fun x hx => hmin x (hF.mem_toFinset.2 hx)⟩
  · exact ⟨1, one_pos, fun x hx => absurd ⟨x, hF.mem_toFinset.2 hx⟩ hne⟩

section iterates

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B] [DecidableEq B] [Fintype E]
  [AddCommGroup Q] (S : SelfReplicatingTiling T B E Q)

theorem Φ_iter_sub (k : ℕ) (a b : T) : S.Φ^[k] (a - b) = S.Φ^[k] a - S.Φ^[k] b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_sub]

theorem Φ_iter_symm (k : ℕ) (y : T) : S.Φ^[k] ((S.Φ.symm)^[k] y) = y :=
  (Function.LeftInverse.iterate (fun y => S.Φ.apply_symm_apply y) k) y

end iterates

section measureSide2

variable [ProperSpace T] [MeasurableSpace T] [BorelSpace T] [Countable Q]

/-- `Φ` as a homeomorphism. -/
def Φh : T ≃ₜ T := ⟨S.Φ.toEquiv, S.Φ_cont, S.Φ_cont'⟩

theorem Φh_apply (z : T) : S.Φh z = S.Φ z := rfl

theorem badSet_closed (i : Q × E × E) : IsClosed (S.badSet i) := by
  classical
  unfold badSet
  split_ifs with h
  · have hX : IsClosed (S.branch i.2.1 ∩ S.branch i.2.2) :=
      (S.branch_compact _).isClosed.inter (S.branch_compact _).isClosed
    have hc : Continuous (fun z : T => S.Φ z - S.γ i.1) :=
      S.Φ_cont.sub continuous_const
    exact hX.preimage hc
  · exact isClosed_empty

theorem badSet_interior (i : Q × E × E) : interior (S.badSet i) = ∅ := by
  classical
  unfold badSet
  split_ifs with h
  · let hh : T ≃ₜ T := S.Φh.trans (Homeomorph.subRight (S.γ i.1))
    have hhap : ∀ z, hh z = S.Φ z - S.γ i.1 := fun z => rfl
    have hset : {z : T | S.Φ z - S.γ i.1 ∈ S.branch i.2.1 ∩ S.branch i.2.2} =
        hh ⁻¹' (S.branch i.2.1 ∩ S.branch i.2.2) := by
      ext z; simp [hhap]
    rw [hset, ← hh.preimage_interior, S.branch_interior_inter_empty i.2.1 i.2.2 h.1 h.2]
    simp
  · simp

theorem isOpenMap_iterate (j : ℕ) : IsOpenMap (S.Φ^[j]) := by
  induction j with
  | zero => exact IsOpenMap.id
  | succ j ih =>
    rw [Function.iterate_succ]
    exact ih.comp S.Φh.isOpenMap

/-- The dense set of points whose forward orbit avoids every bad set. -/
def goodSet : Set T := ⋂ (j : ℕ) (i : Q × E × E), (S.Φ^[j]) ⁻¹' (S.badSet i)ᶜ

theorem goodSet_dense : Dense S.goodSet := by
  classical
  have hrw : S.goodSet = ⋂ ji : ℕ × (Q × E × E), (S.Φ^[ji.1]) ⁻¹' (S.badSet ji.2)ᶜ := by
    ext z; simp [goodSet]
  rw [hrw]
  haveI : Countable (ℕ × (Q × E × E)) := inferInstance
  refine dense_iInter_of_isOpen (fun ji => ?_) (fun ji => ?_)
  · exact (S.badSet_closed ji.2).isOpen_compl.preimage ((S.Φ_cont.iterate ji.1))
  · refine Dense.preimage ?_ (S.isOpenMap_iterate ji.1)
    rw [← interior_eq_empty_iff_dense_compl]
    exact S.badSet_interior _

theorem degree_le_iterate (z : T) (hz : z ∈ S.goodSet) (k : ℕ) :
    S.degree z ≤ S.degree (S.Φ^[k] z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine ih.trans ?_
    rw [Function.iterate_succ_apply']
    apply S.degree_le_of_not_bad
    intro hb
    have h2 : ∀ i, S.Φ^[k] z ∉ S.badSet i := fun i =>
      Set.mem_iInter.1 (Set.mem_iInter.1 hz k) i
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hb
    exact h2 i hi

/-- **Patch translation.**  If `y₂` carries a patch of `d(y₂)` translated tiles and `y₁` has a
neighbourhood of constant degree, a translate of the patch lands inside a far inflation of that
neighbourhood; by coverage-density the translate can be taken with a small height shift, so the
patch survives, and the degree inequality along the forward orbit bounds it. -/
theorem degree_le_of_off (y1 y2 : T) (h1 : y1 ∈ S.Off) (h2 : y2 ∈ S.Off) :
    S.degree y2 ≤ S.degree y1 := by
  classical
  -- (i) constancy near y1
  obtain ⟨δ, hδ, hδc⟩ := Metric.eventually_nhds_iff.1 (S.eventually_cov_eq y1 h1)
  -- (ii) stability of the patch near y2
  obtain ⟨ε1, hε1, hε1c⟩ := Metric.eventually_nhds_iff.1 (S.eventually_cov_eq y2 h2)
  set P2 := S.cov y2 with hP2
  have hP2fin : P2.Finite := S.cov_finite y2
  -- (iii) room in the windows
  obtain ⟨ε', hε', hεP⟩ := exists_pos_le_of_finite P2 hP2fin (fun p => S.w p.2 - S.v p.1)
    (fun p hp => sub_pos.2 hp.1.2)
  -- (iv) a tiny positive height
  obtain ⟨qs, hqs⟩ := S.v_pos
  obtain ⟨k0, hk0⟩ := pow_unbounded_of_one_lt (S.v qs / (ε' / 2)) S.lam_gt
  have hlamk : 0 < S.lam ^ k0 := pow_pos (by linarith [S.lam_gt]) k0
  have hA_iter : ∀ j : ℕ, ∀ q : Q, S.v ((S.A)^[j] q) = S.lam ^ j * S.v q := by
    intro j; induction j with
    | zero => intro q; simp
    | succ j ih => intro q; rw [Function.iterate_succ_apply, ih, S.A_v]; ring
  set x0 : Q := (S.A.symm)^[k0] qs with hx0
  have hx0A : (S.A)^[k0] x0 = qs :=
    (Function.LeftInverse.iterate (fun y => S.A.apply_symm_apply y) k0) qs
  have hv0 : S.v x0 = S.v qs / S.lam ^ k0 := by
    have := hA_iter k0 x0
    rw [hx0A] at this
    field_simp
    linarith
  set s0 : ℝ := S.v x0 with hs0
  have hs0pos : 0 < s0 := by rw [hv0]; positivity
  have hs0small : s0 < ε' / 2 := by
    rw [hv0, div_lt_iff₀ hlamk]
    rw [div_lt_iff₀ (by positivity)] at hk0
    linarith
  -- (v) constants
  obtain ⟨Rt, hRt⟩ := S.tile_bound
  set W : ℝ := ∑ c, S.w c with hW
  set C0 : ℝ := ‖S.γ x0‖ with hC0
  set M0 : ℝ := W / s0 + 1 with hM0
  set R3 : ℝ := Rt + M0 * C0 with hR3
  obtain ⟨K, hK⟩ := S.Φ_contract (ε1 + R3 + 1) δ hδ
  -- (vi) the shifted translation
  set c : T := (S.Φ.symm)^[K] y1 - y2 with hc
  obtain ⟨q, b, hq0, hqw, hqm⟩ := S.cover c
  set m : ℤ := -⌊S.v q / s0⌋ with hm
  set g : Q := q + m • x0 with hg
  have hvg : 0 ≤ S.v g ∧ S.v g < s0 := by
    have h1 : (⌊S.v q / s0⌋ : ℝ) ≤ S.v q / s0 := Int.floor_le _
    have h2 : S.v q / s0 < ⌊S.v q / s0⌋ + 1 := Int.lt_floor_add_one _
    have hvg' : S.v g = S.v q - (⌊S.v q / s0⌋ : ℝ) * s0 := by
      simp [hg, hm, hs0]; ring
    rw [hvg']
    constructor
    · have := mul_le_mul_of_nonneg_right h1 hs0pos.le
      rw [div_mul_cancel₀ _ hs0pos.ne'] at this; linarith
    · have := mul_lt_mul_of_pos_right h2 hs0pos
      rw [div_mul_cancel₀ _ hs0pos.ne'] at this; linarith
  have hm_bound : |(m : ℝ)| ≤ M0 := by
    have h1 : (⌊S.v q / s0⌋ : ℝ) ≤ S.v q / s0 := Int.floor_le _
    have h2 : 0 ≤ S.v q / s0 := div_nonneg hq0 hs0pos.le
    have h3 : S.v q / s0 ≤ W / s0 := by
      apply div_le_div_of_nonneg_right _ hs0pos.le
      exact hqw.le.trans (S.w_le_sum b)
    have h4 : (0 : ℝ) ≤ ⌊S.v q / s0⌋ := by exact_mod_cast Int.floor_nonneg.2 h2
    simp only [hm, Int.cast_neg, abs_neg, abs_of_nonneg h4]
    linarith
  have hγg : ‖S.γ g - c‖ ≤ R3 := by
    have e1 : S.γ g - c = (S.γ q - c) + m • S.γ x0 := by simp [hg, map_add, map_zsmul]; abel
    rw [e1]
    calc ‖(S.γ q - c) + m • S.γ x0‖ ≤ ‖S.γ q - c‖ + ‖m • S.γ x0‖ := norm_add_le _ _
      _ ≤ Rt + M0 * C0 := by
        have a1 : ‖S.γ q - c‖ ≤ Rt := by
          have := hRt b _ hqm
          rw [← norm_neg]; simpa using this
        have a2 : ‖m • S.γ x0‖ ≤ M0 * C0 := by
          refine (norm_zsmul_le m (S.γ x0)).trans ?_
          rw [Int.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right hm_bound (norm_nonneg _)
        linarith
  -- (vii) a good point in the translated ball
  obtain ⟨z, hzG, hzB⟩ := S.goodSet_dense.exists_mem_open Metric.isOpen_ball
    (⟨y2 + S.γ g, Metric.mem_ball_self hε1⟩ : (Metric.ball (y2 + S.γ g) ε1).Nonempty)
  set y : T := z - S.γ g with hy
  have hyd : dist y y2 < ε1 := by
    rw [dist_eq_norm]
    have : y - y2 = z - (y2 + S.γ g) := by simp [hy]; abel
    rw [this, ← dist_eq_norm]; exact hzB
  have hPy : P2 ⊆ S.cov y := by
    have := hε1c hyd
    rw [this]
  -- the translated patch lies in the cover of z
  have hinj : Set.InjOn (fun p : Q × B => (p.1 + g, p.2)) P2 := by
    intro p _ p' _ h
    have := Prod.mk.inj h
    exact Prod.ext (add_right_cancel this.1) this.2
  have hmaps : Set.MapsTo (fun p : Q × B => (p.1 + g, p.2)) P2 (S.cov z) := by
    intro p hp
    have hpy := hPy hp
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [map_add]; linarith [hp.1.1, hvg.1]
    · simp only [map_add]
      have := hεP p hp
      linarith [hvg.2]
    · have : z - S.γ (p.1 + g) = y - S.γ p.1 := by simp [hy, map_add]; abel
      rw [this]; exact hpy.2
  have hdz : S.degree y2 ≤ S.degree z :=
    Set.ncard_le_ncard_of_injOn _ hmaps hinj (S.cov_finite z)
  -- (viii) push forward and compare at y1
  have hnear : dist (S.Φ^[K] z) y1 < δ := by
    have e1 : z - (S.Φ.symm)^[K] y1 = (y - y2) + (S.γ g - c) := by simp [hy, hc]; abel
    have hn : ‖z - (S.Φ.symm)^[K] y1‖ ≤ ε1 + R3 + 1 := by
      rw [e1]
      calc ‖(y - y2) + (S.γ g - c)‖ ≤ ‖y - y2‖ + ‖S.γ g - c‖ := norm_add_le _ _
        _ ≤ ε1 + R3 + 1 := by
          have : ‖y - y2‖ < ε1 := by rw [← dist_eq_norm]; exact hyd
          linarith
    have := hK _ hn
    rw [Φ_iter_sub, Φ_iter_symm] at this
    rwa [dist_eq_norm]
  have hdeg1 : S.degree (S.Φ^[K] z) = S.degree y1 := by
    have := hδc hnear
    unfold degree; rw [this]
  calc S.degree y2 ≤ S.degree z := hdz
    _ ≤ S.degree (S.Φ^[K] z) := S.degree_le_iterate z hzG K
    _ = S.degree y1 := hdeg1

/-- **Constant degree**: the covering degree is the same at every point off all tile
frontiers. -/
theorem degree_eq_of_off (y1 y2 : T) (h1 : y1 ∈ S.Off) (h2 : y2 ∈ S.Off) :
    S.degree y1 = S.degree y2 :=
  le_antisymm (S.degree_le_of_off y2 y1 h2 h1) (S.degree_le_of_off y1 y2 h1 h2)

theorem Off_eq_iInter : S.Off = ⋂ p : Q × B, {z : T | p ∈ S.Gam → z - S.γ p.1 ∉ frontier (S.tile p.2)} := by
  ext z; simp [Off]

theorem Off_gδ_dense : IsGδ S.Off ∧ Dense S.Off := by
  classical
  rw [S.Off_eq_iInter]
  have hopen : ∀ p : Q × B, IsOpen {z : T | p ∈ S.Gam → z - S.γ p.1 ∉ frontier (S.tile p.2)} := by
    intro p
    by_cases hp : p ∈ S.Gam
    · have : {z : T | p ∈ S.Gam → z - S.γ p.1 ∉ frontier (S.tile p.2)} =
          (fun z => z - S.γ p.1) ⁻¹' (frontier (S.tile p.2))ᶜ := by
        ext z; simp [hp]
      rw [this]
      exact isClosed_frontier.isOpen_compl.preimage (continuous_id.sub continuous_const)
    · have : {z : T | p ∈ S.Gam → z - S.γ p.1 ∉ frontier (S.tile p.2)} = Set.univ := by
        ext z; simp [hp]
      rw [this]; exact isOpen_univ
  have hdense : ∀ p : Q × B, Dense {z : T | p ∈ S.Gam → z - S.γ p.1 ∉ frontier (S.tile p.2)} := by
    intro p
    by_cases hp : p ∈ S.Gam
    · have : {z : T | p ∈ S.Gam → z - S.γ p.1 ∉ frontier (S.tile p.2)} =
          (fun z => z - S.γ p.1) ⁻¹' (frontier (S.tile p.2))ᶜ := by
        ext z; simp [hp]
      rw [this]
      refine Dense.preimage ?_ ((Homeomorph.subRight (S.γ p.1)).isOpenMap)
      rw [← interior_eq_empty_iff_dense_compl]
      exact interior_frontier (S.tile_compact _).isClosed
    · have : {z : T | p ∈ S.Gam → z - S.γ p.1 ∉ frontier (S.tile p.2)} = Set.univ := by
        ext z; simp [hp]
      rw [this]; exact dense_univ
  exact ⟨IsGδ.iInter_of_isOpen hopen, dense_iInter_of_isOpen hopen hdense⟩

theorem exists_good_off : ∃ z, z ∈ S.goodSet ∧ z ∈ S.Off := by
  have hg : IsGδ S.goodSet := by
    classical
    have hrw : S.goodSet = ⋂ ji : ℕ × (Q × E × E), (S.Φ^[ji.1]) ⁻¹' (S.badSet ji.2)ᶜ := by
      ext z; simp [goodSet]
    rw [hrw]
    exact IsGδ.iInter_of_isOpen fun ji =>
      (S.badSet_closed ji.2).isOpen_compl.preimage (S.Φ_cont.iterate ji.1)
  obtain ⟨hOg, hOd⟩ := S.Off_gδ_dense
  exact (Dense.inter_of_Gδ hg hOg S.goodSet_dense hOd).nonempty

theorem pmap_iter_mem_cov (z : T) (n : ℕ) (p : Q × B) (hp : p ∈ S.cov z) :
    S.pmap^[n] p ∈ S.cov (S.Φ^[n] z) := by
  induction n generalizing z p with
  | zero => simpa using hp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (S.Φ z) (S.pmap p) (S.pmap_mem_cov z p hp)

/-- **Degree one from zero-seed chains and coincidence.**  If every translated tile reaches the
closed set `U` by iterating the parent map, `U` is `pmap`-invariant, and any two members of `U`
eventually coincide under `pmap` (strong coincidence), then the covering degree is `1`. -/
theorem exists_off_degree_one (U : Set (Q × B)) (hUc : ∀ p ∈ U, S.pmap p ∈ U)
    (hF : ∀ p ∈ S.Gam, ∃ n, S.pmap^[n] p ∈ U)
    (hcoin : ∀ p ∈ U, ∀ p' ∈ U, ∃ n, S.pmap^[n] p = S.pmap^[n] p') :
    ∃ z, z ∈ S.Off ∧ S.degree z = 1 := by
  classical
  obtain ⟨z, hzg, hzo⟩ := S.exists_good_off
  refine ⟨z, hzo, ?_⟩
  have hgood : ∀ k, S.Φ^[k] z ∉ ⋃ i, S.badSet i := by
    intro k hb
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hb
    exact (Set.mem_iInter.1 (Set.mem_iInter.1 hzg k) i) hi
  have hinjIter : ∀ n k, Set.InjOn (S.pmap^[n]) (S.cov (S.Φ^[k] z)) := by
    intro n; induction n with
    | zero => intro k; exact Set.injOn_id _
    | succ n ih =>
      intro k
      rw [Function.iterate_succ]
      refine Set.InjOn.comp (ih (k + 1)) (S.pmap_injOn_cov _ (hgood k)) ?_
      intro p hp
      have := S.pmap_mem_cov _ p hp
      have e : S.Φ^[k + 1] z = S.Φ (S.Φ^[k] z) := Function.iterate_succ_apply' _ _ _
      show S.pmap p ∈ S.cov (S.Φ^[k + 1] z)
      rw [e]; exact this
  have hUiter : ∀ n p, p ∈ U → S.pmap^[n] p ∈ U := by
    intro n; induction n with
    | zero => intro p hp; exact hp
    | succ n ih => intro p hp; rw [Function.iterate_succ_apply]; exact ih _ (hUc p hp)
  have hle : S.degree z ≤ 1 := by
    by_contra hlt
    push Not at hlt
    unfold degree at hlt
    obtain ⟨p1, hp1, p2, hp2, hne⟩ := (Set.one_lt_ncard (S.cov_finite z)).1 hlt
    obtain ⟨n1, hn1⟩ := hF p1 hp1.1
    obtain ⟨n2, hn2⟩ := hF p2 hp2.1
    set L := max n1 n2
    have hq1 : S.pmap^[L] p1 ∈ U := by
      have : S.pmap^[L] p1 = S.pmap^[L - n1] (S.pmap^[n1] p1) := by
        rw [← Function.iterate_add_apply]; congr 1; omega
      rw [this]; exact hUiter _ _ hn1
    have hq2 : S.pmap^[L] p2 ∈ U := by
      have : S.pmap^[L] p2 = S.pmap^[L - n2] (S.pmap^[n2] p2) := by
        rw [← Function.iterate_add_apply]; congr 1; omega
      rw [this]; exact hUiter _ _ hn2
    have hc1 := S.pmap_iter_mem_cov z L p1 hp1
    have hc2 := S.pmap_iter_mem_cov z L p2 hp2
    have hne' : S.pmap^[L] p1 ≠ S.pmap^[L] p2 := fun h => hne (hinjIter L 0 hp1 hp2 h)
    obtain ⟨n, hn⟩ := hcoin _ hq1 _ hq2
    apply hne'
    refine (hinjIter n L) ?_ ?_ ?_
    · exact hc1
    · exact hc2
    · exact hn
  have hge : 1 ≤ S.degree z := by
    obtain ⟨q, b, h0, h1, hx⟩ := S.cover z
    exact (Set.ncard_pos (S.cov_finite z)).2 ⟨(q, b), ⟨h0, h1⟩, hx⟩
  omega

end measureSide2

end SelfReplicatingTiling







end Foundations.Substitutions.Geometry
