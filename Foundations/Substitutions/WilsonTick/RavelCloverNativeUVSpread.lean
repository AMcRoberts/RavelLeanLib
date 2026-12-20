import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVNear

/-! # Positive clover signal propagates over every bounded ratio of radii -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {ρ : Measure ℝ}

open CloverSplit (nested nested_limit nested_mesh)

variable {N p : ℕ} {s t : ℝ}


def Comparable (R s t : ℝ) := t ≤ R*s ∧ s ≤ R*t

def Step (g : GaugeGroup) (slope : ℝ) (C : ℝ) (N p : ℕ) :=
  ∀ s t, s ∈ Ioc (0:ℝ) traceRadius → t ∈ Ioc (0:ℝ) traceRadius →
    Comparable (5/4) s t → score g slope N p s ^ 2 ≤ C * score g slope N p t

theorem uniform_step (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ C > (0:ℝ), ∀ᶠ N in atTop, ∀ p, Step g slope C N p := by
  obtain ⟨A,ap,cap⟩ := first_ticks hg hs
  let C := max A (256^2)
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [regular_grid hg hs,cap,eventually_ge_atTop 1] with N h b hn p s t sm tm near
  have nn := ((h p).2.1 t tm).1
  have e := (h p).2.1 s sm
  have small := mul_le_of_le_one_right e.1 e.2
  rw [← sq] at small
  rcases le_total t s with ts|st
  · have u := backward (g := g) (p := p) hs hn sm tm ts (by linarith [near.2,tm.1])
    exact small.trans (u.trans (mul_le_mul_of_nonneg_right
      ((by norm_num : (256:ℝ) ≤ 256^2).trans (le_max_right _ _)) nn))
  by_cases wide : 8 ≤ s*((N:ℝ)+2)
  · exact (forward_square hs hn (h p) sm tm st near.1 wide).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) nn)
  have fit : t*((N:ℝ)+2) ≤ 10 := by
    linarith only [wide,mul_le_mul_of_nonneg_right near.1 (by positivity : 0 ≤ (N:ℝ)+2)]
  exact small.trans ((b p s t sm tm st fit).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) nn))

def retainedFloor (C : ℝ) : ℕ → ℝ
  | 0 => 1/2
  | n+1 => retainedFloor C n ^ 2 / C

theorem retainedFloor_pos {C : ℝ} (cp : 0 < C) (k : ℕ) : 0 < retainedFloor C k := by
  induction k with
  | zero => norm_num [retainedFloor]
  | succ k ih => rw [retainedFloor]; positivity

theorem step_iterate {C : ℝ} (cp : 0 < C) (step : Step g slope C N p)
    (k : ℕ) (sm : s ∈ Ioc (0:ℝ) traceRadius) (tm : t ∈ Ioc (0:ℝ) traceRadius)
    (start : 1/2 ≤ score g slope N p s) (near : Comparable ((5/4)^k) s t) :
    retainedFloor C k ≤ score g slope N p t := by
  induction k generalizing t with
  | zero =>
    simp only [Comparable,pow_zero,one_mul] at near
    rw [le_antisymm near.1 near.2]
    exact start
  | succ k ih =>
    let R : ℝ := (5/4)^k
    have rp : 1 ≤ R := one_le_pow₀ (by norm_num)
    obtain ⟨left,right⟩ := near
    rw [pow_succ] at left right
    have next (u : ℝ) (um : u ∈ Ioc (0:ℝ) traceRadius)
        (su : Comparable R s u) (ut : Comparable (5/4) u t) :
        retainedFloor C (k+1) ≤ score g slope N p t := by
      rw [retainedFloor,div_le_iff₀' cp]
      exact (pow_le_pow_left₀ (retainedFloor_pos cp k).le (ih um su) 2).trans (step _ _ um tm ut)
    change t ≤ R*(5/4)*s at left
    change s ≤ R*(5/4)*t at right
    rcases le_total s t with st|ts
    · let u := max s (4/5*t)
      have su : s ≤ u := le_max_left _ _
      have ut : u ≤ t := max_le st (by linarith [tm.1])
      refine next u ⟨sm.1.trans_le su,ut.trans tm.2⟩ ?_ ?_
      · exact ⟨max_le (le_mul_of_one_le_left sm.1.le rp) (by linarith),
          su.trans (le_mul_of_one_le_left (sm.1.le.trans su) rp)⟩
      exact ⟨by linarith [show 4/5*t ≤ u from le_max_right _ _],by linarith [tm.1]⟩
    · let u := min s (5/4*t)
      have us : u ≤ s := min_le_left _ _
      have tu : t ≤ u := le_min ts (by linarith [tm.1])
      refine next u ⟨tm.1.trans_le tu,us.trans sm.2⟩ ?_ ?_
      · refine ⟨us.trans (le_mul_of_one_le_left sm.1.le rp),?_⟩
        unfold u
        rw [mul_min_of_nonneg _ _ (by linarith : 0 ≤ R)]
        exact le_min (le_mul_of_one_le_left sm.1.le rp) (by linarith)
      exact ⟨by linarith [tm.1],min_le_right _ _⟩

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
