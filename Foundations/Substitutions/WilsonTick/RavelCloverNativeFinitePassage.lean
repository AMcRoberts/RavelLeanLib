import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordBudget

/-! # Finite horizon first passages, without a prescribed sequence of deadlines

A passing comparison eliminates an entry at all later levels of the same
prefix. The budget includes every unresolved entry through the last cut.
No choices of first passages need to agree between different prefixes.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested nested_mesh nested_volume)
open Bands.Wordwise
open scoped InnerProductSpace
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}


open UV.Recut UV.Recut.SpectralBalance
namespace Passage

def Hit (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (i : ℕ)
    (a : ℕ × ℕ) (j k : ℕ) :=
  ∃ h < k, j ≤ h ∧ SpectralBalance.placed g slope m o a (i+j) (i+h) (radius h)

open scoped Classical in
def unpaid (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (i : ℕ)
    (a : ℕ × ℕ) (j k : ℕ) : ℝ :=
  if Hit g slope m o i a j k then 0 else 1

def cost (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (i K : ℕ) (a : ℕ × ℕ) :=
  ∑ k ∈ Finset.range K, tick (i+k) * ∑ j ∈ Finset.range (k+1), unpaid g slope m o i a j k

def Bound (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (i : ℕ) (B : ℝ) :=
  ∀ K : ℕ, ∃ᶠ a in nested, cost g slope m o i K a ≤ B

variable {i : ℕ} {B : ℝ}

theorem inheritance (L : Joint g slope m o F G) (R : CloverSplit.Represents G ρ)
    (fit : radius i ≤ traceRadius) (j k : ℕ) :
    ∀ᶠ a in nested, Hit g slope m o i a j k →
      threshold (i+j+1) ≤ speed ρ (i+k) := by
  have mono : Monotone (speed ρ) := by
    obtain ⟨cut,hn,_⟩ := R
    exact monotone_speed cut hn
  have each (h) (hk : h ∈ Finset.range k) :
      ∀ᶠ a in nested, SpectralBalance.placed g slope m o a (i+j) (i+h) (radius h) →
        threshold (i+j+1) ≤ speed ρ (i+k) := by
    by_cases yes : ∃ᶠ a in nested, SpectralBalance.placed g slope m o a (i+j) (i+h) (radius h)
    · have r := (radius_anti (Nat.le_add_right i h)).trans fit
      have q := (placed_limit L R (radius_positive h) r yes).2
      have lt := Finset.mem_range.mp hk
      exact Eventually.of_forall fun _ _ => q.trans (mono (by omega))
    exact (not_frequently.mp yes).mono fun _ no bad => (no bad).elim
  filter_upwards [(eventually_all_finset _).mpr each] with a all hit
  obtain ⟨h,hk,_,obs⟩ := hit
  exact all h (Finset.mem_range.mpr hk) obs

theorem ledger (L : Joint g slope m o F G) (R : CloverSplit.Represents G ρ)
    (fit : radius i ≤ traceRadius) (k : ℕ) :
    ∀ᶠ a in nested, shortfall ρ (i+k) ≤ tick (i+k)*Clearance.initial ρ i +
      10*(tick (i+k)*∑ j ∈ Finset.range (k+1), unpaid g slope m o i a j k) := by
  classical
  have mono : Monotone (speed ρ) := by
    obtain ⟨cut,hn,_⟩ := R
    exact monotone_speed cut hn
  filter_upwards [(eventually_all_finset (Finset.range (k+1))).mpr
      (fun j _ => inheritance L R fit j k)] with a cover
  let f := fun j => unpaid g slope m o i a j k
  have nn (j) : 0 ≤ f j := by unfold f unpaid; split <;> norm_num
  have positive (n) : 0 ≤ Clearance.initial ρ i + 10*∑ j ∈ Finset.range n, f j :=
    add_nonneg (le_max_left _ _) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => nn j))
  have step (n : ℕ) (nk : n ≤ k+1) :
      threshold (i+n) - speed ρ (i+k) ≤ Clearance.initial ρ i +
        10*∑ j ∈ Finset.range n, f j := by
    induction n with
    | zero =>
      rw [Nat.add_zero,Finset.sum_range_zero,mul_zero,add_zero]
      unfold Clearance.initial
      apply le_trans _ (le_max_right _ _)
      linarith only [mono (Nat.le_add_right i k)]
    | succ n ih =>
      by_cases h : Hit g slope m o i a n k
      · have e := cover n (Finset.mem_range.mpr (by omega)) h
        rw [← Nat.add_assoc]
        exact (sub_nonpos.mpr e).trans (positive _)
      have e : f n = 1 := by simp [f,unpaid,h]
      rw [← Nat.add_assoc,Finset.sum_range_succ,e]
      linarith only [entry_cost ((radius_anti (Nat.le_add_right i n)).trans fit),ih (by omega)]
  apply (charge_step ((radius_anti (Nat.le_add_right i k)).trans fit)).trans
  rw [mul_left_comm (10:ℝ) (tick _),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (tick_pos _).le
  exact max_le (positive _) (by simpa only [Nat.add_assoc,f] using step (k+1) le_rfl)

theorem budget (L : Joint g slope m o F G) (R : CloverSplit.Represents G ρ)
    (fit : radius i ≤ traceRadius) (h : Bound g slope m o i B) (K : ℕ) :
    (∑ k ∈ Finset.range K, shortfall ρ (i+k)) ≤ radius i * Clearance.initial ρ i + 10*B := by
  have simultaneous := (eventually_all_finset (Finset.range K)).mpr
    (fun k _ => ledger L R fit k)
  obtain ⟨a,price,all⟩ := ((h K).and_eventually simultaneous).exists
  apply (Finset.sum_le_sum all).trans
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]
  have e : ∑ k ∈ Finset.range K, tick (i+k) = radius i-radius (i+K) := by
    simpa [tick,Nat.add_assoc] using Finset.sum_range_sub' (fun k => radius (i+k)) K
  rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_right (sub_le_self _ (radius_positive _).le)
    (le_max_left _ _)) (mul_le_mul_of_nonneg_left price (by norm_num))

theorem positive (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (fit : radius i ≤ traceRadius)
    (h : Bound g slope m o i B) :
    ∃ A : ℝ, UVRead G A ∧
      0 < tilt ρ i * Real.exp (-(radius i*Clearance.initial ρ i+10*B)) ∧
      tilt ρ i * Real.exp (-(radius i*Clearance.initial ρ i+10*B)) ≤ A := by
  have all := budget L R fit h
  have p := summable_of_sum_range_le (fun k =>
    show 0 ≤ shortfall ρ (i+k) from le_max_left _ _) all
  have b := le_of_tendsto p.hasSum.tendsto_sum_nat (Eventually.of_forall all)
  obtain ⟨A,_,law,lo,up⟩ := positive_of_shortfall hg hs L R fit p
  have nz := pos_of_mul_pos_left lo (Real.exp_pos _).le
  exact ⟨A,law,mul_pos nz (Real.exp_pos _),
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg b)) nz.le).trans up⟩

theorem alternative (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) :
    (∃ A : ℝ, 0 < A ∧ UVRead G A) ∨
    ∀ i, radius i ≤ traceRadius → ∀ B : ℝ, ∃ K : ℕ, ∀ᶠ a in nested, B < cost g slope m o i K a := by
  by_cases e : ∃ A : ℝ, 0 < A ∧ UVRead G A
  · exact .inl e
  right
  intro i fit B
  by_contra bad
  have ok : Bound g slope m o i B := by
    intro K
    by_contra none
    exact bad ⟨K,(not_frequently.mp none).mono fun _ h => lt_of_not_ge h⟩
  obtain ⟨A,law,p,q⟩ := positive hg hs L R fit ok
  exact e ⟨A,p.trans_le q,law⟩

end Passage
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly

#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Passage.alternative

