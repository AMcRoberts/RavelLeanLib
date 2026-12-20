import Foundations.Substitutions.WilsonTick.RavelCloverNativeMixedAll

/-! # Common normal jets give convergent differences of the original pair smears -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Bands
open CompactlySupported
open scoped InnerProductSpace
variable {d : ℕ}

namespace Wordwise
variable {m o : ℕ → ℕ} {r : Rows} {H : Densities}
variable {N p K : ℕ}

open Recut (half cost)
local notation "L" => ravelLattice g slope N p

variable {a b : Letter} {x y : Site (ravelLattice g slope N p)}


open scoped ContDiff

theorem jet_sub (t s : WilsonFamily.SeparatedTest 2) (k : ℕ) (x : Points 2) :
    jet (t-s) k x = jet t k x - jet s k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have e : jet (t-s) k = fun y => jet t k y - jet s k y := funext ih
    simp only [jet.eq_2,e,fderiv_fun_sub ((contDiff_infty_iff_fderiv.mp (jet_smooth t k).1).1 x)
      ((contDiff_infty_iff_fderiv.mp (jet_smooth s k).1).1 x),sub_apply]

def SameJet (t s : WilsonFamily.SeparatedTest 2) :=
  ∀ y : Points 2, y 1 timeAxis = y 0 timeAxis → ∀ k : ℕ, k < 8 → jet t k y = jet s k y

theorem compare_tests (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m) (ho : StrictMono o)
    {D : Answers} (h : Recovering g slope m o D)
    (v : Fin 2 → Token) (t s : WilsonFamily.SeparatedTest 2) (eq : SameJet t s) :
    Integrable (fun x => (t x - s x) * extend D v x) volume ∧
    ∃ row : ℕ → ℂ, (∀ p, (family g slope).suitable p t → (family g slope).suitable p s →
      Tendsto (fun j => full g slope v t (m j) p - full g slope v s (m j) p) atTop (𝓝 (row p))) ∧
      Tendsto (fun i => row (o i)) atTop (𝓝 (∫ x, (t x - s x) * extend D v x)) := by
  have flat : FlatJet (t-s) := by
    intro y hy k hk
    exact (jet_sub _ _ k y).trans (sub_eq_zero.mpr (eq y hy k hk))
  obtain ⟨ig,_,row,mesh,vol⟩ := extend_read hs ho h v (t-s)
    (fun a _ => tight_quiet (eighth_tight hg hs hm ho a _ (flat_eighth flat)))
  refine ⟨ig,row,fun p ht hsp => ?_,vol⟩
  have fit : (family g slope).suitable p (t-s) := by
    intro x hx
    have hz : x ∈ tsupport (fun y => t y - s y) := hx
    exact (tsupport_sub t s hz).elim (fun h => ht h) (fun h => hsp h)
  apply (mesh p fit).congr
  intro j
  have sub (x) : (t-s) x = t x - s x := rfl
  simp only [full,WilsonFamily.smear,sub,sub_mul,Finset.sum_sub_distrib,mul_sub]

def NoSlice (v : Fin 2 → Token) :=
  ∀ a : Letters 2, weight v a ≠ 0 → ∀ i, promote (a i) ≠ traceLetter

theorem all_separated (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m) (ho : StrictMono o)
    {D : Answers} (h : Recovering g slope m o D)
    (v : Fin 2 → Token) (t : WilsonFamily.SeparatedTest 2)
    (safe : NoSlice v ∨ apartTime t ∨ Eighth t) :
    ReadLimit g slope m o v (extend D v) t := by
  apply extend_read hs ho h
  intro a nonzero
  apply tight_quiet
  rcases safe with safe|apart|flat
  · exact axis_tight hg hs hm ho a t (safe a nonzero)
  · exact time_tight hg hs hm ho a t apart
  · exact eighth_tight hg hs hm ho a t flat

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Bands.Wordwise.compare_tests
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Bands.Wordwise.all_separated
