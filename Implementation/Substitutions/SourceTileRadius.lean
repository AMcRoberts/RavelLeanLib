import Implementation.Substitutions.SourceTilingInstance
import Foundations.Substitutions.GreedyStableEnergy
import Foundations.Substitutions.BoundedRecursion
import Foundations.Substitutions.NeighborSup

/-!
# Energy radius of the source subtiles

Every point of a subtile is either the stray base point (whose stable component is `0`) or a
branch image `γ(digit) + Φ y` of a point `y` of the parent subtile.  In the stable energy norm
the branch images contract by an explicit factor, so the tile radius is bounded by the
largest digit energy divided by one minus the contraction factor.
-/

namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Implementation.Substitutions Foundations.Substitutions
open Foundations.FiniteAdelicCarrier.Executable Foundations.Spectral.BetaPrimary
open Foundations.Spectral Foundations.Spectral.RationalLyapunov
open Foundations.Substitutions.Dynamics Foundations.WordSubstitution
open Foundations.Substitutions.Geometry.ExactGamma
open Foundations.Substitutions.Geometry.AdelicRepresentation.GeometricRealization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem pt0_fst (p : SourceData) : (sourceMTPoint p 0).1 = 0 := by
  rw [sourceMTPoint_formula]
  show powerBasisStableProjection p.domain (vectorReal ⟨p.rel.length, p.rel.map Neg.neg⟩ (sourceWeightedBase p 0)) = 0
  have h : sourceWeightedBase p 0 = zzero p.rel.length := latticePowerBasisVector_zero _ _ _
  rw [h]
  have : vectorReal (⟨p.rel.length, p.rel.map Neg.neg⟩ : ExactPowerBasisRing) (zzero p.rel.length) = 0 := by
    ext i; simp [vectorReal, zzero, zcoeff]
  rw [this]; simp

/-- Dichotomy for subtile points. -/
theorem ptile_cases (p : SourceData) (b : Fin p.N) (x : PT p) (hx : x ∈ ptile p b) :
    x.val = sourceMTPoint p 0 ∨
      ∃ i : pE p, pletter p i = b ∧ ∃ y ∈ ptile p (pparent p i), x = pγ p (pdq p i) + sourceΦ p y := by
  have hgifs := sourceMTGIFS p b
  have hz' : x.val ∈ (sourceMTProper p).completedRHS b := by
    rw [← hgifs]; exact hx
  rcases hz' with ⟨_, hze⟩ | hbr
  · left; exact hze
  · right
    obtain ⟨e, he, hl, y, hy, hye⟩ := ((sourceMTProper p).mem_completedBranchUnion_incoming_iff
      b x.val).1 hbr
    obtain ⟨i, hi⟩ : ∃ i : pE p, (pL p).get i = e := List.mem_iff_get.1 he
    refine ⟨i, ?_, ⟨y, sourceMTPieces_subset_stableKernel p e.parent hy⟩, ?_, ?_⟩
    · show ((pL p).get i).letter = b
      rw [hi]; exact hl
    · show y ∈ sourceMTPieces p (pparent p i)
      have : pparent p i = e.parent := by
        show ((pL p).get i).parent = e.parent
        rw [hi]
      rw [this]; exact hy
    · apply Subtype.ext
      show x.val = (pγ p (pdq p i)).val + sourceMTInflate p y
      rw [← hye, source_affine_eq]
      show _ = sourceGammaTranslation p (digitQ p ((pL p).get i)) + sourceMTInflate p y
      rw [hi]

theorem pγ_fst (p : SourceData) (q : PQ p) :
    (pγ p q).val.1 = powerBasisStableProjection p.domain (fun k => (q.val k : ℝ)) := rfl

theorem pΦ_fst (p : SourceData) (z : PT p) :
    (sourceΦ p z).val.1 = (realGreedyCompanion p.rel).mulVec z.val.1 := rfl

theorem pstable (p : SourceData) (z : PT p) : InStable p.domain.β z.val.1 := z.property

theorem pγ_stable (p : SourceData) (q : PQ p) : InStable p.domain.β (pγ p q).val.1 :=
  pstable p _

theorem cpow_add (rel : List ℤ) (k : ℕ) (v w : Fin rel.length → ℝ) :
    cpow rel k (v + w) = cpow rel k v + cpow rel k w := by
  rw [cpow_eq, cpow_eq, cpow_eq, Matrix.mulVec_add]

theorem cpow_succ' (rel : List ℤ) (k : ℕ) (w : Fin rel.length → ℝ) :
    cpow rel (k + 1) w = cpow rel k ((realGreedyCompanion rel).mulVec w) := by
  unfold cpow; rw [Function.iterate_succ_apply]

theorem cpow_zero_vec (rel : List ℤ) (k : ℕ) : cpow rel k (0 : Fin rel.length → ℝ) = 0 := by
  rw [cpow_eq, Matrix.mulVec_zero]

/-- **Sup-norm radius of the subtiles.**  After `K` steps the branch recursion contracts by
`θ`, and the accumulated digit contributions are at most `Σ_{k<K} a_k`. -/
theorem ptile_sup_le (p : SourceData) (K : ℕ)
    (bnd : Fin p.rel.length → Fin p.rel.length → ℚ) {θ ρ : ℝ} (a : ℕ → ℝ)
    (hP : 0 < realEvaluation p.domain.β (principalRight p.domain))
    (hb : ∀ i j, |qeval p.domain.β (pmEntry p.rel K i j)| ≤
      (bnd i j : ℝ) * realEvaluation p.domain.β (principalRight p.domain))
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hθ : ∀ i, ∑ j, (bnd i j : ℝ) ≤ θ)
    (ha0 : ∀ k < K, 0 ≤ a k)
    (ha : ∀ k < K, ∀ i : pE p, ‖cpow p.rel k (pγ p (pdq p i)).val.1‖ ≤ a k)
    (hcρ : (∑ k ∈ Finset.range K, a k) + θ * ρ ≤ ρ) (hρ0 : 0 ≤ ρ)
    (b : Fin p.N) (x : PT p) (hx : x ∈ ptile p b) : ‖x.val.1‖ ≤ ρ := by
  set S : Set (PT p) := ⋃ b, ptile p b with hS
  let ν : PT p → ℝ := fun z => ‖z.val.1‖
  have hcont : Continuous ν := (continuous_fst.comp continuous_subtype_val).norm
  have hbdd : ∃ M, ∀ z ∈ S, ν z ≤ M := by
    have : ∀ b, ∃ M, ∀ z ∈ ptile p b, ν z ≤ M := fun b =>
      (((ptile_compact p b).image hcont).bddAbove).imp fun M hM z hz => hM ⟨z, hz, rfl⟩
    choose M hM using this
    refine ⟨∑ b, |M b|, ?_⟩
    intro z hz
    obtain ⟨b, hb'⟩ := Set.mem_iUnion.1 hz
    refine (hM b z hb').trans ((le_abs_self _).trans ?_)
    exact Finset.single_le_sum (f := fun b => |M b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
  have claim : ∀ k ≤ K, ∀ z ∈ S, ‖z.val.1‖ ≤ ∑ j ∈ Finset.range k, a j ∨
      ∃ (h : Fin p.rel.length → ℝ) (y : PT p), y ∈ S ∧ ‖h‖ ≤ ∑ j ∈ Finset.range k, a j ∧
        z.val.1 = h + cpow p.rel k y.val.1 := by
    intro k
    induction k with
    | zero =>
      intro _ z hz
      right
      exact ⟨0, z, hz, by simp, by simp [cpow]⟩
    | succ k ih =>
      intro hk z hz
      rcases ih (by omega) z hz with hl | ⟨h, y, hy, hh, hzy⟩
      · left
        exact hl.trans (by rw [Finset.sum_range_succ]; linarith [ha0 k (by omega)])
      · obtain ⟨b', hb'⟩ := Set.mem_iUnion.1 hy
        rcases ptile_cases p b' y hb' with h0 | ⟨i, _, y', hy', rfl⟩
        · left
          have : y.val.1 = 0 := by rw [h0]; exact pt0_fst p
          rw [hzy, this, cpow_zero_vec, add_zero]
          exact hh.trans (by rw [Finset.sum_range_succ]; linarith [ha0 k (by omega)])
        · right
          refine ⟨h + cpow p.rel k (pγ p (pdq p i)).val.1, y', Set.mem_iUnion.2 ⟨_, hy'⟩, ?_, ?_⟩
          · refine (norm_add_le _ _).trans ?_
            rw [Finset.sum_range_succ]
            linarith [ha k (by omega) i]
          · have hadd : (pγ p (pdq p i) + sourceΦ p y').val.1 =
                (pγ p (pdq p i)).val.1 + (realGreedyCompanion p.rel).mulVec y'.val.1 := rfl
            rw [hzy, hadd, cpow_add, cpow_succ']
            abel
  have hc0 : 0 ≤ ∑ j ∈ Finset.range K, a j := Finset.sum_nonneg fun j hj => ha0 j (Finset.mem_range.1 hj)
  have key := bounded_rec_le (S := S) ν (c := ∑ j ∈ Finset.range K, a j) hθ0 hθ1 hcρ hbdd (by
    intro z hz
    rcases claim K le_rfl z hz with hl | ⟨h, y, hy, hh, hzy⟩
    · left
      exact hl.trans (by nlinarith [mul_nonneg hθ0 hρ0])
    · right
      refine ⟨y, hy, ?_⟩
      show ‖z.val.1‖ ≤ (∑ j ∈ Finset.range K, a j) + θ * ‖y.val.1‖
      rw [hzy]
      refine (norm_add_le _ _).trans (add_le_add hh ?_)
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      have := cpow_entry_le p.domain hP K bnd hb y.val.1 (pstable p y) i
      have h1 : ‖cpow p.rel K y.val.1 i‖ ≤ (∑ j, (bnd i j : ℝ)) * ‖y.val.1‖ := by simpa using this
      exact h1.trans (mul_le_mul_of_nonneg_right (hθ i) (norm_nonneg _)))
  exact key x (Set.mem_iUnion.2 ⟨b, hx⟩)

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
