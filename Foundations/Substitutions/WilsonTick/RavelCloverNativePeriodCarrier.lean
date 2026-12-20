import Foundations.Substitutions.WilsonTick.RavelCloverNativePeriodProjection

/-! # The large-gain part of the Wilson spectrum must carry the response -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}

variable {d H k : ℕ}


open scoped Classical

def Excursion (g : GaugeGroup) (slope : ℝ) (N p c r K R : ℕ) (s A γ B : ℝ)
    (x : Site (ravelLattice g slope N p)) (y : Chain (ravelLattice g slope N p)) : Prop :=
  let S := profile g slope N p c x y
  S 0 ≤ A ∧
  (∀ j < K, 2*γ*S j < S (j+1) ∧ A*(2*γ)^(j+1) < S (j+1)) ∧
  ShortTest g slope N p c r K R s (2*γ) B x y ∧
  ∃ D : ℕ, ∃ t w : Fin D → ℝ, (∀ i, 0 ≤ t i) ∧ (∀ i, 0 ≤ w i) ∧
    (∑ i, w i) = S 0 ∧
    (∀ j ≤ K, S j = ∑ i, w i*t i^j) ∧
    (∀ j, 2^(j+1) ≤ K → periodic g slope N p c j x y.sites = ∑ i, w i*t i^(2^(j+1))) ∧
    ∀ j < K, S (j+1) / 2 < ∑ i ∈ Finset.univ.filter (fun i => γ < t i), w i*t i^(j+1)

theorem assemble_excursion (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    {x : Site (ravelLattice g slope N p)} {y : Chain (ravelLattice g slope N p)}
    {r K R : ℕ} {A γ B s : ℝ} (ap : 0 < A) (gp : 0 < γ)
    (hd : 1 ≤ oddScale s N) (hc : c ≤ R*(N+2))
    (hx : Strip (oddScale s N) c (fun _ : Fin 1 => x))
    (hy : Strip (oddScale s N) (R*(N+2)) y.sites)
    (fit : (2*(K+1)+1)*R*(N+2) ≤ half N p)
    (small : diag g slope N p y.sites ≤ A)
    (large : A*(2*γ) < diag g slope N p (attach c (fun _ : Fin 1 => x) y.sites))
    (bound : ∀ z : Chain (ravelLattice g slope N p), z.count ≤ r →
      Window g slope N p z.count ((K+1)*R) s z.sites → diag g slope N p z.sites ≤ B) :
    Excursion g slope N p c r K R s A γ B x y := by
  have room : 2*(K+1)*c + R*(N+2) ≤ half N p := by
    rw [mul_assoc (2*(K+1)+1),Nat.succ_mul] at fit
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ hc) _).trans fit
  have steps := all_steps hs hz hd hx hy (k := K)
    ((Nat.add_le_add_right (Nat.mul_le_mul_right _ (show K+1 ≤ 2*(K+1) by omega)) _).trans room)
    ap (by positivity : 0 < 2*γ) small large
  have test := all_short hs hz (by positivity : 0 < 2*γ) hd hc hx hy
    (k := K) ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right R
      (show K+1 ≤ 2*(K+1)+1 by omega))).trans fit)
    (fun j hj => (steps j hj.le).1) bound
  obtain ⟨D,t,w,ht,hw,mass,eq⟩ := column_spectrum hs hz hd hx hy (by omega : 1 ≤ K+1) room
  refine ⟨small,fun j hj => steps j hj.le,test,D,t,w,ht,hw,mass,fun j hj => eq j (by omega),
    fun j hj => (periodic_eq hz c j x y).trans (eq _ (by omega)),?_⟩
  intro j hj
  let S := profile g slope N p c x y
  have h := (steps j hj.le).1
  have low : (∑ i ∈ Finset.univ.filter (fun i => ¬ γ < t i), w i*t i^(j+1)) ≤ S j*γ := by
    rw [show S j = _ from eq j (by omega),Finset.sum_mul]
    refine le_trans (b := ∑ i ∈ Finset.univ.filter (fun i => ¬ γ < t i),
        w i * t i^j * γ) (Finset.sum_le_sum fun i hi => ?_) ?_
    · rw [pow_succ,← mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt (Finset.mem_filter.mp hi).2)
        (mul_nonneg (hw i) (pow_nonneg (ht i) _))
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
        mul_nonneg (mul_nonneg (hw i) (pow_nonneg (ht i) _)) gp.le
  have split := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => γ < t i)
    (fun i => w i*t i^(j+1))
  change 2*γ*S j < S (j+1) at h
  have e : S (j+1) = _ := eq (j+1) (by omega)
  change S (j+1) / 2 < _
  linarith only [low,h,e,split]

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
