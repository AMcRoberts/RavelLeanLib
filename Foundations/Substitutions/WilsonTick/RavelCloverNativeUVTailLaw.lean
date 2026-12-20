import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVMassRate

/-! # A grid-only selection rule for Wilson refinement and all physical cuts -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


namespace UV
variable {N p A B : ℕ} {s t : ℝ}


variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
open CloverSplit (nested nested_limit nested_mesh)

open scoped InnerProductSpace
variable {ρ : Measure ℝ}

namespace Recut
variable {d : ℝ} {k n : ℕ} {X Y : ℝ → ℝ}

def Stable (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (r ε : ℝ) (a : ℕ × ℕ) :=
  Integrable (sheet (finiteRead g slope m o a)) future ∧
    ∀ᶠ b in nested, ∀ u ∈ Icc r traceRadius,
      |finiteRead g slope m o a u - finiteRead g slope m o b u| ≤ ε

theorem finite_eq (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (a : ℕ × ℕ)
    {u : ℝ} (up : 0 < u) (fit : u ≤ traceRadius) :
    finiteRead g slope m o a u = sample g slope m o a u := by
  have b : traceRadius ≤ 1/2 := by
    rw [traceRadius,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  have mem : u ∈ Ioc (0:ℝ) (((o a.1:ℝ)+1)/2) :=
    ⟨up,by linarith [Nat.cast_nonneg (α := ℝ) (o a.1)]⟩
  rw [finiteRead,grid,inside,indicator_of_mem mem]
  rfl

variable {r ε : ℝ}

theorem stable_tail (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (rp : 0 < r) (ep : 0 < ε) :
    ∀ᶠ a in nested, Stable g slope m o r ε a := by
  have w := physical_uniform hg hs L R (lt_min rp (half_pos ep))
  filter_upwards [(sheet_convergence hg hs L).2.1,w] with a i h
  refine ⟨i,?_⟩
  filter_upwards [w] with b k u hu
  have z := rp.trans_le hu.1
  have mem : u ∈ Icc (min r (ε/2)) traceRadius :=
    ⟨(min_le_left _ _).trans hu.1,hu.2⟩
  rw [finite_eq _ _ _ _ _ z hu.2,finite_eq _ _ _ _ _ z hu.2]
  apply (abs_sub_le _ (G u) _).trans
  rw [abs_sub_comm (G u)]
  linarith only [h u mem,k u mem,min_le_right r (ε/2)]

theorem stable_fits (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    {a : ℕ × ℕ} (rp : 0 < r) (h : Stable g slope m o r ε a) :
    Fits (finiteRead g slope m o a) G r ε := by
  intro t d low dp fit T
  apply invoice h.1 (sheet_convergence hg hs L).1 (rp.le.trans low) dp _ T
  intro u hu
  have up := (rp.trans_le low).trans hu.1
  have hi := hu.2.le.trans fit
  apply le_of_tendsto ((fixed L up (hi.trans_lt radius_lt)).const_sub
    (finiteRead g slope m o a u)).abs
  filter_upwards [h.2] with b k
  rw [← finite_eq g slope m o b up hi]
  exact k u ⟨low.trans hu.1.le,hi⟩

theorem increasing (f : ℕ → ℕ) : ∃ a : ℕ → ℕ, StrictMono a ∧ ∀ i, f i ≤ a i := by
  let a := fun i => (Finset.range (i+1)).sup f + i
  refine ⟨a,strictMono_nat_of_lt_succ (fun i => ?_),fun i => ?_⟩
  · exact Nat.add_lt_add_of_le_of_lt
      (Finset.sup_mono (Finset.range_mono (Nat.le_succ _))) (Nat.lt_succ_self _)
  exact le_trans (Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_self i)))
    (Nat.le_add_right _ _)

theorem choose_grid (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (r ε : ℕ → ℝ) (rp : ∀ i, 0 < r i) (ep : ∀ i, 0 < ε i) :
    ∃ a b : ℕ → ℕ, StrictMono a ∧ StrictMono b ∧
      ∀ i, Stable g slope m o (r i) (ε i) (a i,b i) := by
  have all (i) := eventually_atTop.1 (eventually_curry_iff.mp
    (stable_tail hg hs L R (rp i) (ep i)))
  choose f hf using all
  obtain ⟨a,ma,ha⟩ := increasing f
  have row (i) := eventually_atTop.1 (hf i _ (ha i))
  choose u hu using row
  obtain ⟨b,mb,hb⟩ := increasing u
  exact ⟨a,b,ma,mb,fun i => hu i _ (hb i)⟩

end Recut

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.choose_grid
