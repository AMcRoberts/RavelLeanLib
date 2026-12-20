import Foundations.Substitutions.WilsonTick.RavelCloverNativeAnnulusControl
import Foundations.Spectral.UnifiedCarrierGap

/-! # Inherited and fresh entries of the waiting count

The Pisot block estimate applies to excess population above the
replacement level. Only descendants of the earlier population enter
the block loss. No bound is imposed on the time at which a particular
entry is first matched.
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
open Foundations.Spectral.UnifiedCarrierGap
namespace Waiting
variable (ν : History.Law) (i : ℕ)

open scoped Classical in
def live (j k : ℕ) : ℝ := if caught ν i j k then 0 else 1

def count (k : ℕ) := ∑ j ∈ Finset.range (k+1), live ν i j k

def inherited (k r : ℕ) := ∑ j ∈ Finset.range (k+1), live ν i j (k+r)

theorem bounds (j k : ℕ) : live ν i j k ∈ Icc (0:ℝ) 1 := by
  unfold live
  split <;> simp

theorem parent (j k r : ℕ) : live ν i j (k+r) ≤ live ν i j k := by
  by_cases hit : caught ν i j k
  · obtain ⟨h,hk,le,p,b⟩ := hit
    have e : caught ν i j (k+r) := ⟨h,by omega,le,p,b⟩
    rw [live,if_pos e]
    exact (bounds ν i j k).1
  conv_rhs => rw [live,if_neg hit]
  exact (bounds ν i j (k+r)).2

theorem inherited_bound (k r : ℕ) : inherited ν i k r ≤ count ν i k :=
  Finset.sum_le_sum fun j _ => parent ν i j k r

theorem fresh (k r : ℕ) : count ν i (k+r) ≤ inherited ν i k r + r := by
  let f := fun j => live ν i j (k+r)
  have eq := Finset.sum_range_add f (k+1) r
  rw [show k+1+r=k+r+1 by omega] at eq
  unfold count inherited
  rw [eq]
  have b := Finset.sum_le_sum (s := Finset.range r)
    (fun j _ => (bounds ν i (k+1+j) (k+r)).2)
  exact add_le_add le_rfl (by simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    mul_one] using b)

theorem elementary (k : ℕ) : count ν i k ≤ (k:ℝ)+1 := by
  simpa only [count,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,
    Nat.cast_add,Nat.cast_one] using
    Finset.sum_le_sum (s := Finset.range (k+1)) (fun j _ => (bounds ν i j k).2)

theorem pay_of_count {B : ℝ} (bp : 0 ≤ B) (cap : ∀ k, count ν i k ≤ B) (K : ℕ) :
    costAt ν i K ≤ radius i * B := by
  change (∑ k ∈ Finset.range K, tick (i+k) * count ν i k) ≤ _
  refine (Finset.sum_le_sum (s := Finset.range K) fun k _ =>
    mul_le_mul_of_nonneg_left (cap k) (tick_pos (i+k)).le).trans ?_
  rw [← Finset.sum_mul]
  have e : ∑ k ∈ Finset.range K, tick (i+k) = radius i-radius (i+K) := by
    simpa [tick,Nat.add_assoc] using Finset.sum_range_sub' (fun k => radius (i+k)) K
  rw [e]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (radius_positive _).le) bp

/-- Only large inherited populations need a strict contraction. The
initial and all small populations are covered by the replacement level. -/
structure Drop (K : ℕ) (q b : ℝ) : Prop where
  width : 0 < K
  nonneg : 0 ≤ q
  strict : q < 1
  baseline : 0 ≤ b
  erase : ∀ n : ℕ, b < count ν i (n*K) →
    inherited ν i (n*K) K ≤ q * count ν i (n*K)

def ceiling (K : ℕ) (q b : ℝ) := max 1 (max (b+K) (K/(1-q)))

variable {ν i} {K : ℕ} {q b : ℝ}

theorem excess_system (h : Drop ν i K q b) :
    BlockedScaleSystem (fun n => max 0 (count ν i (n*K) - ceiling K q b)) 1 1 q := by
  let B := ceiling K q b
  have le : b+K ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have price : (K:ℝ) ≤ B*(1-q) :=
    (div_le_iff₀ (sub_pos.mpr h.strict)).mp
      ((le_max_right _ _).trans (le_max_right _ _))
  apply BlockedScaleSystem.of_one_step (fun _ => le_max_left _ _) h.nonneg h.strict.le
  intro n
  rw [Nat.succ_mul]
  apply max_le (mul_nonneg h.nonneg (le_max_left _ _))
  have a := fresh ν i (n*K) K
  by_cases small : count ν i (n*K) ≤ b
  · apply le_trans _ (mul_nonneg h.nonneg (le_max_left _ _))
    change count ν i (n*K+K)-B ≤ 0
    linarith only [a,inherited_bound ν i (n*K) K,le,small]
  have pay := h.erase n (not_le.mp small)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) h.nonneg)
  change count ν i (n*K+K)-B ≤ q*(count ν i (n*K)-B)
  linarith only [a,pay,price]

theorem uniform (h : Drop ν i K q b) (k : ℕ) :
    count ν i k ≤ ceiling K q b + K := by
  have sys := excess_system h
  have e := sys.block_bound (k/K)
  have start : max 0 (count ν i 0-ceiling K q b) = 0 :=
    max_eq_left (sub_nonpos.mpr ((elementary ν i 0).trans (by simpa using
      (show (1:ℝ) ≤ ceiling K q b from le_max_left _ _))))
  simp only [Nat.mul_one,Nat.zero_mul,start,mul_zero] at e
  have u := (le_max_right _ _).trans e
  have eq : k/K*K + k%K = k := by rw [Nat.mul_comm,Nat.div_add_mod]
  have up := (fresh ν i (k/K*K) (k%K)).trans
    (add_le_add (inherited_bound ν i _ _) (le_refl _))
  rw [eq] at up
  exact up.trans (add_le_add (sub_nonpos.mp u)
    (by exact_mod_cast (Nat.mod_lt k h.width).le))

theorem funded (fit : radius i ≤ traceRadius) (h : Drop ν i K q b) : Funded ν := by
  have one : (1:ℝ) ≤ ceiling K q b := le_max_left _ _
  refine ⟨i,fit,radius i*(ceiling K q b+K),?_⟩
  rintro _ ⟨k,rfl⟩
  exact pay_of_count ν i (by linarith [Nat.cast_nonneg (α := ℝ) K]) (uniform h) k

/-- If the native record is unfunded, every block length and every
strict loss fraction has arbitrarily large violating parent populations. -/
theorem obstruction (bad : ¬ Funded ν) (fit : radius i ≤ traceRadius)
    (kp : 0 < K) (qn : 0 ≤ q) (qp : q < 1) (bp : 0 ≤ b) :
    ∃ n, b < count ν i (n*K) ∧ q*count ν i (n*K) < inherited ν i (n*K) K := by
  by_contra! no
  exact bad (funded fit (show Drop ν i K q b from ⟨kp,qn,qp,bp,no⟩))

end Waiting
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly

#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.funded
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.obstruction

