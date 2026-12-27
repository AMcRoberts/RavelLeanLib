import Foundations.Substitutions.Dynamics.SingularTiling

namespace PisotSpec.SingularTiling

open Foundations Foundations.Substitutions.Geometry
open Foundations.Substitutions.Geometry.PhysicalWordRealization
open CompactOriginalPhysicalSource MeasureTheory
open ResetBranching TileChains UnmatchedDecay

variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}

/-- Exact saturation at the specified level and tile is equivalent to finding
sheet tilings in every descendant. The window is inside a further descendant,
and every sheet starts on the support of that same inflated closed chain.
Each configuration uses its own seam. -/
theorem full_critical_tiling_iff (lengths : σ.LengthVec β ℓ) (expands : 1 < β)
    {X : Fin n → Lau n} (closed : bd X = 0) (k : ℕ) (Q : Tile n) :
    critVal σ β ℓ X k Q = ℓ Q.1 ↔
    (∃ μ : Measure (PhysicalTiling σ.img ℓ), IsProbabilityMeasure μ ∧
      ∀ t, MeasurePreserving ((physicalFlow σ.img ℓ).act t) μ μ) ∧
    ∀ d R, Below σ d Q R →
      ∃ j B lo hi S, Below σ j R B ∧ lft ℓ B ≤ lo ∧ hi ≤ rgt ℓ B ∧
        Family σ β ℓ (fun a b => a = b) lo hi S ∧ 2 ≤ S.card ∧
        (∀ P ∈ S, coef (infl σ (k+d+j) X) P ≠ 0) ∧
        (∀ m t, β^m * lo ≤ t → t < β^m * hi → (cfg σ ℓ S m t).card = S.card) ∧
        ∀ P ∈ S, ∃ (m J p : ℕ) (b : ℝ) (C : Configuration σ.img ℓ),
          β^m * lo < b ∧ b < β^m * hi ∧ 0 < p ∧
          ∀ N (i : ℤ), i.natAbs ≤ N → ∃ A, Below σ (m + J + p*N) P A ∧
            A.1 = C.label i ∧ lft ℓ A = β^(J + p*N) * b + C.endpoint i := by
  have hb := zero_lt_one.trans expands
  rw [critVal_eq_iff lengths hb]
  constructor
  · intro live
    refine ⟨(tiling_flow lengths expands Q.1).1, ?_⟩
    intro d R under
    obtain ⟨j,B,lo,hi,S,child,left,right,F,count,supp⟩ :=
      persistent_family lengths expands closed (live.below under)
    exact ⟨j,B,lo,hi,S,child,left,right,F,count,supp,
      fun _ _ a b => cfg_card lengths expands (fun _ => rfl) F a b,
      fun _ hP => sheet_tiling lengths expands F hP⟩
  · rintro ⟨_,sheets⟩ d R under clear
    obtain ⟨j,B,lo,hi,S,child,left,right,F,count,supp,_,_⟩ := sheets d R under
    obtain ⟨P,hP⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) count)
    obtain ⟨lb,ub⟩ := below_inside lengths child
    have away := ((clear.infl lengths hb.le j).mono (lb.trans left) (right.trans ub)) P (supp P hP)
    obtain ⟨a,b⟩ := F.inside P hP
    exact F.room.not_ge (away.elim (fun h => b.trans h) (fun h => h.trans a))

end PisotSpec.SingularTiling

