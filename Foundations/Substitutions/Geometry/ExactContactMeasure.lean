import Foundations.Substitutions.Geometry.NeighborGraph
import Foundations.Substitutions.Geometry.ExactHaarBalance

/-!
# Exact contact-measure equations on the completed return carrier

The full indexed contact refinement, rather than a polygonal approximation,
determines exact Haar mass equations. Null overlaps used here are overlaps
between distinct incoming branches of ONE subtile. No assertion that distinct
tiles have null intersection (the desired tiling property) is assumed.
-/
namespace Foundations.Substitutions.Geometry

open MeasureTheory
open scoped ENNReal NNReal

namespace SelfReplicatingTiling

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B] [DecidableEq B] [Fintype E]
  [AddCommGroup Q] [ProperSpace T] [MeasurableSpace T] [BorelSpace T] [Countable Q]
  (S : SelfReplicatingTiling T B E Q)

theorem branch_inter_null_haar (μ : Measure T) [μ.IsAddHaarMeasure]
    (e f : E) (hne : e ≠ f) (hl : S.letter e = S.letter f) :
    μ (S.branch e ∩ S.branch f) = 0 := by
  obtain ⟨ν, hν, _, _, _, _, hn⟩ := S.exists_haar_branch_null
  letI := hν
  exact (Measure.absolutelyContinuous_isAddHaarMeasure μ ν) (hn e f hne hl)

def contactBranch (d : Q) (ij : E × E) : Set T :=
  (fun y => S.γ (S.dq ij.1) + S.Φ y) ''
    S.contact (S.nbTarget d ij.1 ij.2).1
      (S.parent ij.1) (S.parent ij.2)

theorem contact_isCompact (d : Q) (b b' : B) : IsCompact (S.contact d b b') :=
  (S.tile_compact b).of_isClosed_subset (S.contact_isClosed d b b') (fun _ h => h.1)

theorem contactBranch_isCompact (d : Q) (ij : E × E) : IsCompact (S.contactBranch d ij) :=
  (S.contact_isCompact _ _ _).image (continuous_const.add S.Φ_cont)

theorem contactBranch_subset_left (d : Q) (ij : E × E) :
    S.contactBranch d ij ⊆ S.branch ij.1 := by
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, hy.1, rfl⟩

theorem contactBranch_sub_mem_right (d : Q) (ij : E × E)
    {x : T} (hx : x ∈ S.contactBranch d ij) : x - S.γ d ∈ S.branch ij.2 := by
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨y-S.γ (S.nbTarget d ij.1 ij.2).1, hy.2, ?_⟩
  have ht : S.Φ (S.γ (S.nbTarget d ij.1 ij.2).1) =
      S.γ d + S.γ (S.dq ij.2) - S.γ (S.dq ij.1) := by
    rw [← S.A_γ]
    simp only [nbTarget, S.A.apply_symm_apply, map_sub, map_add]
  change S.γ (S.dq ij.2) + S.Φ (y-S.γ (S.nbTarget d ij.1 ij.2).1) =
    S.γ (S.dq ij.1) + S.Φ y - S.γ d
  rw [map_sub, ht]
  abel

theorem contactBranch_subset_contact (d : Q) (b b' : B) (ij : E × E)
    (h₁ : S.letter ij.1 = b) (h₂ : S.letter ij.2 = b') :
    S.contactBranch d ij ⊆ S.contact d b b' := by
  intro x hx
  constructor
  · rw [← h₁]
    exact S.branch_sub ij.1 (S.contactBranch_subset_left d ij hx)
  · rw [← h₂]
    exact S.branch_sub ij.2 (S.contactBranch_sub_mem_right d ij hx)

theorem contactBranches_aedisjoint (μ : Measure T) [μ.IsAddHaarMeasure]
    (d : Q) (ij kl : E × E) (hne : ij ≠ kl)
    (h₁ : S.letter ij.1 = S.letter kl.1) (h₂ : S.letter ij.2 = S.letter kl.2) :
    AEDisjoint μ (S.contactBranch d ij) (S.contactBranch d kl) := by
  classical
  by_cases hp : ij.1 = kl.1
  · have hm : ij.2 ≠ kl.2 := fun he => hne (Prod.ext hp he)
    apply measure_mono_null
      (t := (fun x : T => x-S.γ d) ⁻¹' (S.branch ij.2 ∩ S.branch kl.2))
    · intro x hx
      exact ⟨S.contactBranch_sub_mem_right d ij hx.1, S.contactBranch_sub_mem_right d kl hx.2⟩
    · have he : (fun x : T => x-S.γ d) = fun x => x + -S.γ d := by
        funext x
        exact sub_eq_add_neg _ _
      rw [he, measure_preimage_add_right]
      exact S.branch_inter_null_haar μ ij.2 kl.2 hm h₂
  · exact measure_mono_null
      (Set.inter_subset_inter (S.contactBranch_subset_left d ij) (S.contactBranch_subset_left d kl))
      (S.branch_inter_null_haar μ ij.1 kl.1 hp h₁)

/-- Exact mass of the COMPLETE incoming contact refinement. Parallel indexed
edges are retained; their branch images are proved a.e. disjoint. -/
theorem measure_contact_eq (μ : Measure T) [μ.IsAddHaarMeasure]
    (d : Q) (b b' : B) :
    μ (S.contact d b b') =
      ∑ e ∈ Finset.univ.filter (fun e => S.letter e = b),
        ∑ e' ∈ Finset.univ.filter (fun e' => S.letter e' = b'),
          ENNReal.ofReal S.lam⁻¹ * μ (S.contact (S.nbTarget d e e').1 (S.parent e) (S.parent e')) := by
  classical
  let I := (Finset.univ.filter (fun e : E => S.letter e = b)).product
    (Finset.univ.filter (fun e : E => S.letter e = b'))
  have hI (ij : E × E) (hij : ij ∈ I) : S.letter ij.1 = b ∧ S.letter ij.2 = b' := by
    simpa [I] using hij
  have hd : Set.Pairwise (↑I : Set (E × E))
      (fun ij kl => AEDisjoint μ (S.contactBranch d ij) (S.contactBranch d kl)) := by
    intro ij hij kl hkl hne
    exact S.contactBranches_aedisjoint μ d ij kl hne
      ((hI ij hij).1.trans (hI kl hkl).1.symm)
      ((hI ij hij).2.trans (hI kl hkl).2.symm)
  have hmass (ij : E × E) : μ (S.contactBranch d ij) =
      ENNReal.ofReal S.lam⁻¹ * μ (S.contact (S.nbTarget d ij.1 ij.2).1
        (S.parent ij.1) (S.parent ij.2)) := by
    have he : S.contactBranch d ij =
        (fun z => S.γ (S.dq ij.1)+z) ''
          (S.Φ '' S.contact (S.nbTarget d ij.1 ij.2).1 (S.parent ij.1) (S.parent ij.2)) := by
      rw [Set.image_image]
      rfl
    rw [he, Set.image_add_left, measure_preimage_add, S.haar_image_exact μ _
      (S.contact_isClosed _ _ _).measurableSet]
  have hsum : (∑ ij ∈ I, μ (S.contactBranch d ij)) ≤ μ (S.contact d b b') := by
    rw [← measure_biUnion_finset₀ hd (fun ij _ =>
      (S.contactBranch_isCompact d ij).isClosed.measurableSet.nullMeasurableSet)]
    exact measure_mono (Set.iUnion₂_subset fun ij hij =>
      S.contactBranch_subset_contact d b b' ij (hI ij hij).1 (hI ij hij).2)
  simp_rw [hmass] at hsum
  simp only [I, Finset.product_eq_sprod, Finset.sum_product] at hsum
  refine le_antisymm ?_ hsum
  obtain ⟨c, hn, hc⟩ := exists_haar_modulus μ S.Φ S.Φ_cont S.Φ_cont'
  have heq := S.haar_modulus_balance μ c hn hc
  have hcr : (c : ℝ) = S.lam⁻¹ := by
    have hln : S.lam ≠ 0 := ne_of_gt (by linarith [S.lam_gt])
    simpa only [one_div] using (eq_div_iff hln).2 heq
  have hce : (c : ℝ≥0∞) = ENNReal.ofReal S.lam⁻¹ := by rw [← hcr]; simp
  simpa only [hce, nbTarget] using S.measure_contact_le μ c hc d b b'

end SelfReplicatingTiling
end Foundations.Substitutions.Geometry
