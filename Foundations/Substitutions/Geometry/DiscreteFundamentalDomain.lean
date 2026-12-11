import Mathlib

/-! # Measurable fundamental domains for separated cocompact subgroups

Let `L` be a countable subgroup of a topological additive group `G`.  Suppose an open set `V`
containing `0` *separates* `L` (two points of one translate `c + V` differing by an element of `L`
are equal) and a compact set `C` meets every coset of `L`.  Then `L` has a measurable fundamental
domain: cover `C` by finitely many translates `c_i + V`, and keep from the `i`-th translate only
the points whose coset avoids the earlier translates.  Each coset then meets the domain in exactly
one point.  Nothing here is specific to tilings; it is applied to the return lattice of a
self-replicating tiling, whose ambient group need not be a real vector space. -/
namespace Foundations.Substitutions.Geometry

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]

/-- The `L`-saturation of a set. -/
def latticeSaturation (L : AddSubgroup G) (A : Set G) : Set G := ⋃ g : L, {x | x - g ∈ A}

theorem exists_fundamentalDomain [MeasurableSpace G] [OpensMeasurableSpace G]
    (L : AddSubgroup G) [Countable L] (V : Set G) (hV : IsOpen V) (h0 : (0 : G) ∈ V)
    (hsep : ∀ c x y : G, x - c ∈ V → y - c ∈ V → y - x ∈ L → x = y)
    (C : Set G) (hC : IsCompact C) (hcov : ∀ x, ∃ l ∈ L, x - l ∈ C)
    (K₀ : Set G) (hK₀ : IsCompact K₀) (hVK : V ⊆ K₀) :
    ∃ F : Set G, MeasurableSet F ∧ (∀ x : G, ∃! g : L, (g : G) + x ∈ F) ∧
      ∃ K : Set G, IsCompact K ∧ F ⊆ K := by
  classical
  -- finite cover of `C` by translates of `V`
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun c : C => {x : G | x - (c : G) ∈ V})
    (fun c => hV.preimage (continuous_id.sub continuous_const))
    (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, by simpa using h0⟩)
  set N := t.card with hN
  let e : Fin N ≃ t := t.equivFin.symm
  let c : Fin N → G := fun i => ((e i : C) : G)
  let A : Fin N → Set G := fun i => {x | x - c i ∈ V}
  let F : Set G := ⋃ i : Fin N, (A i \ ⋃ j : Fin N, ⋃ (_ : j < i), latticeSaturation L (A j))
  have hAopen : ∀ i, IsOpen (A i) := fun i => hV.preimage (continuous_id.sub continuous_const)
  have hsatm : ∀ i, MeasurableSet (latticeSaturation L (A i)) := by
    intro i
    refine MeasurableSet.iUnion fun g => ?_
    exact ((hAopen i).preimage (continuous_id.sub continuous_const)).measurableSet
  have hFm : MeasurableSet F := by
    refine MeasurableSet.iUnion fun i => (hAopen i).measurableSet.diff ?_
    exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hsatm j
  -- every point of `C` lies in some `A i`
  have hCA : ∀ y ∈ C, ∃ i, y ∈ A i := by
    intro y hy
    obtain ⟨cc, hcc, hy'⟩ := Set.mem_iUnion₂.mp (ht hy)
    obtain ⟨i, hi⟩ := e.surjective ⟨cc, hcc⟩
    exact ⟨i, by simp only [A, c, hi]; exact hy'⟩
  refine ⟨F, hFm, fun x => ?_, ⋃ i : Fin N, (fun y => c i + y) '' K₀,
    isCompact_iUnion fun i => hK₀.image (continuous_const.add continuous_id), ?_⟩
  rotate_left
  · intro y hy
    obtain ⟨i, hi, -⟩ := Set.mem_iUnion.mp hy
    refine Set.mem_iUnion.2 ⟨i, y - c i, hVK hi, by abel⟩
  -- the minimal piece meeting the coset of `x`
  have hP : ∃ n : ℕ, ∃ h : n < N, ∃ g : L, (g : G) + x ∈ A ⟨n, h⟩ := by
    obtain ⟨l, hl, hlx⟩ := hcov x
    obtain ⟨i, hi⟩ := hCA _ hlx
    refine ⟨i.val, i.isLt, ⟨-l, L.neg_mem hl⟩, ?_⟩
    have : ((⟨-l, L.neg_mem hl⟩ : L) : G) + x = x - l := by
      change -l + x = x - l; abel
    rw [this]; exact hi
  let n := Nat.find hP
  obtain ⟨hn, g, hg⟩ := Nat.find_spec hP
  have hmin : ∀ j : Fin N, j.val < n → ∀ h : L, (h : G) + x ∉ A j := by
    intro j hj h hh
    exact Nat.find_min hP hj ⟨j.isLt, h, by simpa using hh⟩
  have hsatpt : ∀ (j : Fin N) (y : G) (k : L), (k : G) + x = y →
      y ∈ latticeSaturation L (A j) → ∃ h : L, (h : G) + x ∈ A j := by
    intro j y k hk hy
    obtain ⟨h, hh⟩ := Set.mem_iUnion.mp hy
    refine ⟨k - h, ?_⟩
    change ((k : G) - (h : G)) + x ∈ A j
    have : ((k : G) - (h : G)) + x = y - h := by rw [← hk]; abel
    rw [this]; exact hh
  refine ⟨g, ?_, ?_⟩
  · -- existence
    refine Set.mem_iUnion.2 ⟨⟨n, hn⟩, hg, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    intro j hj hsat
    obtain ⟨h, hh⟩ := hsatpt j _ g rfl hsat
    exact hmin j hj h hh
  · -- uniqueness
    intro g' hg'
    obtain ⟨i', hi'A, hi'not⟩ := Set.mem_iUnion.mp hg'
    have hgF : (g : G) + x ∈ A ⟨n, hn⟩ := hg
    -- the piece of `g' + x` is not earlier than `n` (minimality) nor later (saturation)
    have hlt : ¬ i'.val < n := fun h => hmin i' h g' hi'A
    have hgt : ¬ n < i'.val := by
      intro h
      apply hi'not
      refine Set.mem_iUnion.2 ⟨⟨n, hn⟩, Set.mem_iUnion.2 ⟨h, ?_⟩⟩
      refine Set.mem_iUnion.2 ⟨g' - g, ?_⟩
      change (g' : G) + x - ((g' : G) - (g : G)) ∈ A ⟨n, hn⟩
      have : (g' : G) + x - ((g' : G) - (g : G)) = (g : G) + x := by abel
      rw [this]; exact hgF
    have heq : i' = ⟨n, hn⟩ := Fin.ext (show i'.val = n by omega)
    rw [heq] at hi'A
    have hxy := hsep (c ⟨n, hn⟩) _ _ hgF hi'A (by
      have : (g' : G) + x - ((g : G) + x) = ((g' - g : L) : G) := by push_cast; abel
      rw [this]; exact (g' - g).property)
    exact Subtype.ext (add_right_cancel hxy).symm

end Foundations.Substitutions.Geometry
