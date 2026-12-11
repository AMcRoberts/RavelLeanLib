import Foundations.Substitutions.Geometry.ModelLegality

/-! # Deep points: where every window lies inside a supertile, and legality there

The deflation `(z, s) ↦ (Φ⁻¹ z, s / λ)` undoes the inflation; the tiles of the `k`-fold deflated
point, inflated by `λ^k`, are the level-`k` supertiles.  A point is *deep* when every window
`[-L, L]` lies inside a single supertile at some level.  At a deep point whose tiles are pairwise
disjoint, every finite run of tiles is a word of the substitution's language
(`legal_of_deep`).  This is the cofinality condition of the history approach, stated
geometrically. -/
namespace Foundations.Substitutions.Geometry
open Foundations.FiniteAdelicCarrier.Executable

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B] [DecidableEq B] [Fintype E]
  [DecidableEq E] [AddCommGroup Q] (S : SelfReplicatingTiling T B E Q)

namespace SelfReplicatingTiling

/-- The ambient deflation. -/
noncomputable def deflate (x : T × ℝ) : T × ℝ := (S.Φ.symm x.1, x.2 / S.lam)

theorem lam_pos : 0 < S.lam := by linarith [S.lam_gt]

theorem inflate_deflate (x : T × ℝ) : S.inflate (S.deflate x) = x := by
  have := S.lam_pos
  ext
  · simp [inflate, deflate]
  · simp only [inflate, deflate]; field_simp

/-- The deflation iterate (deflate first). -/
noncomputable def deflateIter (S : SelfReplicatingTiling T B E Q) : ℕ → T × ℝ → T × ℝ
  | 0, x => x
  | k + 1, x => S.deflateIter k (S.deflate x)

theorem inflateIter_deflateIter : ∀ (k : ℕ) (x : T × ℝ),
    S.inflateIter k (S.deflateIter k x) = x
  | 0, x => rfl
  | k + 1, x => by
    simp only [inflateIter, deflateIter]
    rw [inflateIter_deflateIter k (S.deflate x), S.inflate_deflate]

/-- A point is deep when every window `[-L, L]` lies in one supertile at some level. -/
def IsDeep (y : T × ℝ) : Prop :=
  ∀ L : ℝ, ∃ k : ℕ, ∃ r ∈ S.ambientTileSet (S.deflateIter k y),
    S.lam ^ k * r.1 ≤ -L ∧ L ≤ S.lam ^ k * (r.1 + S.w r.2)

namespace Presentation
variable {S} (P : S.Presentation)

/-- Legal words: infixes of some substitution iterate of a letter. -/
def Legal (w : List B) : Prop := ∃ k : ℕ, ∃ c : B, w <:+: P.substIter k [c]

/-- **At a deep point with pairwise-disjoint tiles, every run of tiles is legal.** -/
theorem legal_of_deep {y : T × ℝ}
    (hdisj : ∀ t ∈ S.ambientTileSet y, ∀ t' ∈ S.ambientTileSet y, t ≠ t' →
      Disjoint (S.tileInterval t) (S.tileInterval t'))
    (hdeep : S.IsDeep y) (I : S.IndexedRun (S.ambientTileSet y)) (i : ℤ) (n : ℕ) :
    P.Legal ((List.range n).map fun m : ℕ => I.label (i + (m : ℤ))) := by
  obtain ⟨k, r, hr, hlo, hhi⟩ := hdeep (max |I.endpoint i| |I.endpoint (i + (n : ℤ))|)
  have hmem : ∀ t ∈ P.descendants k r, t ∈ S.ambientTileSet y := by
    intro t ht
    have := P.descendants_mem hr k t ht
    rwa [S.inflateIter_deflateIter] at this
  refine ⟨k, r.2, ?_⟩
  rw [← P.descendants_labels]
  refine S.run_infix_chain hdisj I _ _ _ (P.descendants_chain k r) hmem i n ?_ ?_
  · have h1 := neg_abs_le (I.endpoint i)
    have h2 := le_max_left |I.endpoint i| |I.endpoint (i + (n : ℤ))|
    linarith
  · have h1 := le_abs_self (I.endpoint (i + (n : ℤ)))
    have h2 := le_max_right |I.endpoint i| |I.endpoint (i + (n : ℤ))|
    linarith

end Presentation

end SelfReplicatingTiling

end Foundations.Substitutions.Geometry
