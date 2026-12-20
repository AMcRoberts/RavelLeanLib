import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonRenewal

/-! # A normalized return seed on the original Wilson grid

The assignment below fixes the entire root vector from a realized
noncoincident overlap and the Wilson denominator. Its scale never
depends on the requested horizon or a proposed continuum coefficient.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
open MeasureTheory Filter Topology YangMills
open CloverSplit (nested nested_mesh)
open UV.Recut UV.Recut.SpectralBalance
open PisotSpec.Subst PisotSpec.StaggeredReturnFamily PisotSpec.OverlapCoincidence
open WilsonTicks Passage
noncomputable section
open scoped Classical

variable {P : Target} {F : Forest P} {clock : Clock} {G : Grid}

namespace Grid
variable (G : Grid)

theorem exact_le_tail (r : Fin (G.horizon+1)) : G.exactDemand r ≤ G.tailDemand r := by
  apply Finset.card_le_card
  intro t ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ht).2.1.ge⟩

theorem tail_le (r : Fin (G.horizon+1)) : G.tailDemand r ≤ G.denominator := by
  simpa [tailDemand,Tick] using (Finset.card_filter_le
    (s := (Finset.univ : Finset G.Tick)) (fun t => r ≤ G.stopsAt t))

/-- Once mark zero has passed, a cut at or beyond that passage can
no longer produce a censored observation. -/
theorem all_seen_after {q : ℕ}
    (hit : Hit G.group G.slope G.meshOrder G.volumeOrder G.start G.index 0 q)
    (t : G.Tick) (big : q < (G.stopsAt t).val) : G.paidWithin t := by
  have lt : q < G.copies G.horizon t := big
  obtain ⟨k,hk,band,qk⟩ := locate lt
  let s : G.State := ⟨t,k,k,band,hk,le_rfl⟩
  refine ⟨s,rfl,?_⟩
  have zero : s.mark = 0 := Nat.sub_self _
  rw [State.paid,zero]
  obtain ⟨b,bq,p⟩ := hit
  exact ⟨b,bq.trans_le qk,p⟩

theorem tail_recursion (r : Fin (G.horizon+1)) (hr : r.val < G.horizon)
    (seen : ∀ t, G.stopsAt t = r → G.paidWithin t) :
    G.tailDemand r = G.exactDemand r +
      G.tailDemand ⟨r.val+1,Nat.succ_lt_succ hr⟩ := by
  let T := Finset.univ.filter fun t => r ≤ G.stopsAt t
  let next : Fin (G.horizon+1) := ⟨r.val+1,Nat.succ_lt_succ hr⟩
  have e : T.filter (fun t => G.stopsAt t = r) =
      Finset.univ.filter (fun t => G.stopsAt t = r ∧
        (G.paidWithin t ∨ r.val = G.horizon)) := by
    ext t
    simp only [T,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h => ⟨h.2,Or.inl (seen t h.2)⟩,fun h => ⟨h.1.ge,h.1⟩⟩
  have n : T.filter (fun t => ¬ G.stopsAt t = r) =
      Finset.univ.filter (fun t => next ≤ G.stopsAt t) := by
    ext t
    simp only [T,Finset.mem_filter,Finset.mem_univ,true_and,Fin.le_def,Fin.ext_iff,next]
    omega
  have split := Finset.card_filter_add_card_filter_not (s := T) (fun t => G.stopsAt t = r)
  rw [e,n] at split
  exact split.symm

/-- After a first payment only the exact bin inequalities are needed.
The later tails follow by backward accumulation including the final bin. -/
theorem recover_tails {q : ℕ}
    (hit : Hit G.group G.slope G.meshOrder G.volumeOrder G.start G.index 0 q)
    (c : ℕ → ℝ)
    (one : ∀ r : Fin (G.horizon+1), (G.exactDemand r:ℝ) +
      (if r.val < G.horizon then c (r.val+1) else 0) ≤ c r.val)
    (early : ∀ r : Fin (G.horizon+1), r.val ≤ q → (G.tailDemand r:ℝ) ≤ c r.val)
    (r : Fin (G.horizon+1)) : (G.tailDemand r:ℝ) ≤ c r.val := by
  by_cases low : r.val ≤ q
  · exact early r low
  by_cases last : r.val < G.horizon
  · let next : Fin (G.horizon+1) := ⟨r.val+1,Nat.succ_lt_succ last⟩
    have after := recover_tails hit c one early next
    have seen (t) (e : G.stopsAt t = r) : G.paidWithin t :=
      G.all_seen_after hit t (by rw [e]; omega)
    rw [G.tail_recursion r last seen,Nat.cast_add]
    exact (add_le_add le_rfl after).trans (by simpa [last,next] using one r)
  have e : G.tailDemand r = G.exactDemand r := by
    unfold tailDemand exactDemand
    congr 1
    ext t
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fin.le_def,Fin.ext_iff]
    omega
  rw [e]
  simpa [last] using one r
termination_by G.horizon - r.val
decreasing_by omega

end Grid

namespace Forest
variable (F : Forest P)

def directScale (b : Fin F.roots) (G : Grid) (z : Fin F.roots) :=
  if b = z then (G.denominator:ℝ) / ovLen P.ell (F.seed b) else 0

theorem root_pos (b : Fin F.roots) : 0 < ovLen P.ell (F.seed b) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,ov⟩ := F.realized b
  exact ovLen_pos P.lengths.1 ov

theorem direct_nn (b : Fin F.roots) (G : Grid) (z : Fin F.roots) :
    0 ≤ F.directScale b G z := by
  unfold directScale
  split
  · exact div_nonneg (by positivity) (F.root_pos b).le
  · exact le_rfl

theorem direct_total (b : Fin F.roots) (G : Grid) :
    ∑ z, F.directScale b G z * ovLen P.ell (F.seed z) = (G.denominator:ℝ) := by
  simp [directScale,ite_mul,div_mul_cancel₀ _ (F.root_pos b).ne']

theorem direct_prior (b : Fin F.roots) (G : Grid) (clock : Clock) (r : ℕ) :
    priorMass F (F.directScale b G) clock r =
      G.denominator * (F.beforeRank b clock r / ovLen P.ell (F.seed b)) := by
  simp [priorMass,directScale,ite_mul,div_mul_eq_mul_div,mul_div_assoc]

theorem initial_supply (b : Fin F.roots) (nc : ¬ coincident (F.seed b))
    (G : Grid) (clock : Clock) :
    priorMass F (F.directScale b G) clock 0 = G.denominator ∧
    priorMass F (F.directScale b G) clock 1 = G.denominator := by
  rw [F.direct_prior,F.direct_prior]
  simp [beforeRank,liveWidth,clock.initial,unmatchedWidth,wordIter,unmatchedWeight,
    nc,(F.root_pos b).ne']

end Forest

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
