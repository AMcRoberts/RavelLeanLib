import Foundations.Substitutions.WilsonTick.RavelSlowObservable
import Foundations.Spectral.UnifiedCarrierGap

/-! # The Pisot blocked-scale theorem on normalized Wilson scores

Each complete group uses n placements. The norm is measured under the
original Wilson law. The sums are normalized before composition. There are
k complete groups at this resolution, with no further placements afterward.
The read identity is asserted through k only. -/
namespace Foundations.Substitutions.WilsonTick.FramedPlacements
open MeasureTheory YangMills Filter Foundations.Spectral.UnifiedCarrierGap
noncomputable section
variable {g : GaugeGroup} {L : ℕ+} {m M n k : ℕ} {β : ℝ}
  (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
  (P : FramedPlacements g L m M)

structure Groups (P : FramedPlacements g L m M) (n k : ℕ) where
  slot : Fin k → Fin n → P.I
  inj : ∀ j, Function.Injective (slot j)
  ordered : ∀ j l, j < l → ∀ i r, (P.x (slot j i) 0).val < (P.x (slot l r) 0).val
  outside : ∀ j i, 0 < (P.x (slot j i) 0).val

theorem groups_exist (fit : k*n+1 ≤ 2^(M-m)) : Nonempty (Groups P n k) := by
  obtain ⟨f,h⟩ := P.ordered_slots fit
  let a (j : Fin k) (i : Fin n) : Fin (k*n+1) := ⟨j.val*n+i.val+1,by
    have b := Nat.mul_le_mul_right n j.isLt
    rw [Nat.succ_mul] at b
    omega⟩
  refine ⟨⟨fun j i => f (a j i),?_,?_,?_⟩⟩
  · intro j i r e
    have eq : a j i = a j r := h.injective (congrArg (fun z => (P.x z 0).val) e)
    have z : j.val*n+i.val+1 = j.val*n+r.val+1 := congrArg Fin.val eq
    omega
  · intro j l lt i r
    apply h
    have z := Nat.mul_le_mul_right n (show j.val+1 ≤ l.val from lt)
    rw [Nat.succ_mul] at z
    change j.val*n+i.val+1 < l.val*n+r.val+1
    omega
  · intro j i
    exact lt_of_le_of_lt (Nat.zero_le _) (h (show (0 : Fin (k*n+1)) < a j i from Nat.zero_lt_succ _))

variable {P} (G : Groups P n k) (v : g.image)
  (F : Configuration g (dyadicLen L M) → ℝ)

def Groups.probe (β : ℝ) : ℕ → Configuration g (dyadicLen L M) → ℝ
  | 0 => F
  | j+1 => if hj : j < k then fun U =>
      ((∑ i, P.score β v (G.slot ⟨j,hj⟩ i) U) * Groups.probe β j U) / n
    else fun _ => 0

variable {F} (cf : Continuous F)
  (fix : ∀ j, 0 < (P.x j 0).val → P.avoids j F)

include cf in
theorem Groups.cont (β : ℝ) (j : ℕ) : Continuous (G.probe v F β j) := by
  induction j with
  | zero => exact cf
  | succ j ih =>
    rw [Groups.probe]
    split
    · exact ((continuous_finsetSum _ fun i _ => P.score_cont β v _).mul ih).div_const _
    · exact continuous_const

include fix in
theorem Groups.earlier (β : ℝ) (j : ℕ) (l : Fin k) (hl : j ≤ l.val) (r : Fin n) :
    P.avoids (G.slot l r) (G.probe v F β j) := by
  induction j with
  | zero => exact fix _ (G.outside l r)
  | succ j ih =>
    have hj : j < k := by omega
    have prev := ih (by omega)
    have lt : (⟨j,hj⟩ : Fin k) < l := hl
    rw [Groups.probe,dif_pos hj]
    intro u U
    have e (i) : P.score β v (G.slot ⟨j,hj⟩ i) (editLink (axisLink (P.x (G.slot l r))) u U) =
        P.score β v (G.slot ⟨j,hj⟩ i) U := by
      have z := G.ordered _ _ lt i r
      exact P.score_later v (fun eq => z.ne (congrArg (fun a => (P.x a 0).val) eq)) z.le u U
    simp only [e,prev u U]

def scoreFactor (β : ℝ) (v : g.image) (n : ℕ) :=
  (Real.exp (24*β*(gaugeCore g).price v)-1)/n

include cf fix in
theorem Groups.system (hl : 2 ≤ (dyadicLen L M).val) (hb : 0 ≤ β) (hn : 0 < n)
    (hq : scoreFactor β v n ≤ 1) :
    BlockedScaleSystem (fun j => ∫ U, (G.probe v F β j U)^2
      ∂wilsonLaw g (dyadicLen L M) β haar) 1 1 (scoreFactor β v n) := by
  let μ := wilsonLaw g (dyadicLen L M) β haar
  have q0 : 0 ≤ scoreFactor β v n := div_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr
    (mul_nonneg (by positivity) ((gaugeCore g).price_range _).1))) (by positivity)
  refine BlockedScaleSystem.of_one_step (fun j => integral_nonneg fun _ => sq_nonneg _) q0 hq ?_
  intro j
  rw [Groups.probe]
  split
  · rename_i hj
    let idx := G.slot ⟨j,hj⟩
    have h := P.weighted_collective haar idx (G.inj _) hl hb v (G.cont v cf β j)
      (G.earlier v fix β j ⟨j,hj⟩ le_rfl)
    simp_rw [div_pow,integral_div]
    refine (div_le_div_of_nonneg_right h (sq_nonneg (n:ℝ))).trans_eq ?_
    unfold scoreFactor
    have : 0 < (n:ℝ) := by exact_mod_cast hn
    field_simp
  · simp only [zero_pow (by decide : (2:ℕ) ≠ 0),integral_zero]
    exact mul_nonneg q0 (integral_nonneg fun _ => sq_nonneg _)

include cf fix in
theorem Groups.read (β : ℝ) (hn : 0 < n)
    {H : Configuration g (dyadicLen L m) → ℝ} (ch : Continuous H) (j : ℕ) (fit : j ≤ k) :
    let μ := wilsonLaw g (dyadicLen L M) β haar
    let D := dyadicDown (g := g) L m M
    (∫ U, G.probe v F β j U * H (D U) ∂μ) =
      ∫ U, F U * linkDifference v H j (D U) ∂μ := by
  intro μ D
  induction j generalizing H with
  | zero => rfl
  | succ j ih =>
    have hj : j < k := fit
    have c : Continuous (linkDiff v H) :=
      (ch.comp (editLink_continuous _ _)).sub ch
    have e : ∀ r : ℕ, linkDifference v (linkDiff v H) r = linkDifference v H (r+1) := by
      intro r
      induction r with
      | zero => rfl
      | succ j eq =>
        rw [linkDifference,eq]
        rfl
    rw [← e j,← ih c hj.le,Groups.probe,dif_pos hj]
    simp only [div_mul_eq_mul_div,integral_div]
    have h := P.group_response haar (G.slot ⟨j,hj⟩) β v (G.cont v cf β j)
      (G.earlier v fix β j ⟨j,hj⟩ le_rfl) ch
    exact (congrArg (· / (n:ℝ)) h).trans (mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne'))

include cf fix in
theorem pisot_block_bound (hl : 2 ≤ (dyadicLen L M).val) (hb : 0 ≤ β) (hn : 0 < n)
    (hq : scoreFactor β v n ≤ 1) (fit : k*n+1 ≤ 2^(M-m))
    {H : Configuration g (dyadicLen L m) → ℝ} (ch : Continuous H) :
    let μ := wilsonLaw g (dyadicLen L M) β haar
    let D := dyadicDown (g := g) L m M
    (∫ U, F U * linkDifference v H k (D U) ∂μ)^2 ≤
      (scoreFactor β v n)^k * (∫ U, F U^2 ∂μ) * ∫ U, H (D U)^2 ∂μ := by
  obtain ⟨B⟩ := P.groups_exist fit
  intro μ D
  have sys := B.system haar v cf fix hl hb hn hq
  have block := sys.block_bound k
  simp only [mul_one,one_pow,Groups.probe] at block
  rw [← B.read haar v cf fix β hn ch k le_rfl]
  exact (real_pair_cs μ (B.cont v cf _ k) (ch.comp (dyadicDown_continuous _ _ _))).trans
    (mul_le_mul_of_nonneg_right block (integral_nonneg fun _ => sq_nonneg _))

end
end Foundations.Substitutions.WilsonTick.FramedPlacements
#print axioms Foundations.Substitutions.WilsonTick.FramedPlacements.pisot_block_bound
