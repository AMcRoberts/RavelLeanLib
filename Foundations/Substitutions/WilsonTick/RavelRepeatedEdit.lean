import Foundations.Substitutions.WilsonTick.RavelScoreArray

/-! # Repeated signed comparisons on disjoint blocks of a single ordered edge -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
noncomputable section
variable {g : GaugeGroup} {L : ℕ+} {m M : ℕ} {β : ℝ}
  (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

def linkDifference (v : g.image) (H : Configuration g (dyadicLen L m) → ℝ) :
    ℕ → Configuration g (dyadicLen L m) → ℝ
  | 0 => H
  | k+1 => linkDiff v (linkDifference v H k)

theorem linkDifference_cont (v : g.image) {H : Configuration g (dyadicLen L m) → ℝ}
    (ch : Continuous H) (k : ℕ) : Continuous (linkDifference v H k) := by
  induction k with
  | zero => exact ch
  | succ k ih => exact (ih.comp (editLink_continuous _ _)).sub ih

namespace FramedPlacements
variable (P : FramedPlacements g L m M)

theorem iterated_cost (hl : 2 ≤ (dyadicLen L M).val) (hb : 0 ≤ β) (v : g.image)
    {H : Configuration g (dyadicLen L m) → ℝ} (ch : Continuous H) {n : ℕ} (hn : 0 < n)
    (k : ℕ) (slot : Fin (k*n) → P.I)
    (ord : StrictMono (fun j => (P.x (slot j) 0).val))
    {F : Configuration g (dyadicLen L M) → ℝ} (cf : Continuous F)
    (fixed : ∀ j, P.avoids (slot j) F) :
    let μ := wilsonLaw g (dyadicLen L M) β haar
    let D := dyadicDown (g := g) L m M
    let cost := Real.exp (24*β*(gaugeCore g).price v)-1
    (n:ℝ)^k * (∫ U, F U * linkDifference v H k (D U) ∂μ)^2 ≤
      cost^k * (∫ U, F U^2 ∂μ) * ∫ U, H (D U)^2 ∂μ := by
  intro μ D cost
  have hp : 0 ≤ cost := sub_nonneg.mpr (Real.one_le_exp_iff.mpr
    (mul_nonneg (by positivity) ((gaugeCore g).price_range v).1))
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have cd : Continuous D := dyadicDown_continuous _ _ _
  induction k generalizing F with
  | zero =>
    rw [pow_zero,pow_zero,one_mul,one_mul]
    exact real_pair_cs μ cf (ch.comp cd)
  | succ k ih =>
    have size : (k+1)*n = n+k*n := by ring
    let fst : Fin n → Fin ((k+1)*n) := fun i => ⟨i.val,by omega⟩
    let rst : Fin (k*n) → Fin ((k+1)*n) := fun i => ⟨n+i.val,by omega⟩
    let idx := slot ∘ fst
    have inj : Function.Injective idx := by
      intro i j e
      have h : fst i = fst j := ord.injective (by simp only [show slot (fst i) = slot (fst j) from e])
      exact Fin.ext (congrArg (fun t : Fin ((k+1)*n) => t.val) h)
    let A := fun U => (∑ j, P.score β v (idx j) U) * F U
    have ca : Continuous A := (continuous_finsetSum _ fun i _ => P.score_cont β v (idx i)).mul cf
    have later (j : Fin (k*n)) : P.avoids (slot (rst j)) A := by
      intro u U
      have eq (i) : P.score β v (idx i) (editLink (axisLink (P.x (slot (rst j)))) u U) =
          P.score β v (idx i) U := by
        have lt : fst i < rst j := show i.val < n+j.val by omega
        have l := ord lt
        have ne : idx i ≠ slot (rst j) := fun e => (ne_of_lt l)
          (congrArg (fun a => (P.x a 0).val) e)
        exact P.score_later v ne l.le _ _
      unfold A
      simp only [eq,fixed (rst j) u U]
    have tailord : StrictMono (fun i => (P.x ((slot ∘ rst) i) 0).val) := by
      intro i j hij
      exact ord (show rst i < rst j from Nat.add_lt_add_left hij n)
    have recB := ih (slot ∘ rst) tailord ca later
    have pay : (∫ U, A U^2 ∂μ) ≤ (n:ℝ)*cost*(∫ U, F U^2 ∂μ) :=
      P.weighted_collective haar idx inj hl hb v cf (fun j => fixed (fst j))
    have pull : (∫ U, A U * linkDifference v H k (D U) ∂μ) =
        n * ∫ U, F U * linkDifference v H (k+1) (D U) ∂μ :=
      P.group_response haar idx β v cf (fun j => fixed (fst j)) (linkDifference_cont v ch k)
    rw [pull] at recB
    have step := recB.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left pay (pow_nonneg hp k))
      (integral_nonneg fun _ => sq_nonneg _))
    apply le_of_mul_le_mul_left _ np
    rw [pow_succ (n:ℝ),pow_succ cost]
    linarith

theorem complete_block_cost (hl : 2 ≤ (dyadicLen L M).val) (hb : 0 ≤ β) (v : g.image)
    {H : Configuration g (dyadicLen L m) → ℝ} (ch : Continuous H) {n k : ℕ} (hn : 0 < n)
    (fit : k*n ≤ 2^(M-m))
    {F : Configuration g (dyadicLen L M) → ℝ} (cf : Continuous F)
    (fixed : ∀ j, P.avoids j F) :
    let μ := wilsonLaw g (dyadicLen L M) β haar
    let D := dyadicDown (g := g) L m M
    let q := (Real.exp (24*β*(gaugeCore g).price v)-1)/n
    (∫ U, F U * linkDifference v H k (D U) ∂μ)^2 ≤
      q^k * (∫ U, F U^2 ∂μ) * ∫ U, H (D U)^2 ∂μ := by
  intro μ D q
  obtain ⟨slot,ord⟩ := P.ordered_slots fit
  have h := P.iterated_cost haar hl hb v ch hn k slot ord cf (fun j => fixed _)
  unfold q
  rw [div_pow,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact h


theorem centered_block (hl : 2 ≤ (dyadicLen L M).val) (hb : 0 ≤ β) (v : g.image)
    {H : Configuration g (dyadicLen L m) → ℝ} (ch : Continuous H) {n k : ℕ} (hn : 0 < n)
    (fit : k*n+1 ≤ 2^(M-m))
    {F : Configuration g (dyadicLen L M) → ℝ} (cf : Continuous F)
    (fixed : ∀ j, 0 < (P.x j 0).val → P.avoids j F) :
    let μ := wilsonLaw g (dyadicLen L M) β haar
    let D := dyadicDown (g := g) L m M
    let q := (Real.exp (24*β*(gaugeCore g).price v)-1)/n
    (∫ U, F U * linkDifference v H k (D U) ∂μ)^2 ≤
      q^k * (∫ U, F U^2 ∂μ) * ∫ U, H (D U)^2 ∂μ := by
  intro μ D q
  obtain ⟨slot,ord⟩ := P.ordered_slots fit
  have h := P.iterated_cost haar hl hb v ch hn k (slot ∘ Fin.succ)
    (fun _ _ lt => ord (Fin.succ_lt_succ_iff.mpr lt)) cf (fun j =>
      fixed (slot j.succ) (lt_of_le_of_lt (Nat.zero_le _) (ord (Fin.succ_pos j))))
  unfold q
  rw [div_pow,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact h

end FramedPlacements
end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.FramedPlacements.complete_block_cost

#print axioms Foundations.Substitutions.WilsonTick.FramedPlacements.centered_block
