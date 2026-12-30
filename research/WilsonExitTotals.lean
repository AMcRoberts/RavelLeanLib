import research.WilsonTranslationProjection

/-! Integer cutoffs remove entire groups of translated Wilson entries at once.
The marked section averages their signed contributions. The last group with
nonzero total determines the least cutoff clearing every later signed tail. -/
namespace Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection
open Foundations.Logic.Survival WilsonSlots
open Foundations.NumberTheory.AbelianSurfaces Scalar
open Foundations.Substitutions.WilsonTick CloverNative Bands Bands.Wordwise
open _root_.YangMills
open scoped Classical
noncomputable section

variable {X : Surface.Variety} {M : PointCounts.Model X} {bad : Finset PointCounts.Place}
  (D : MarkedSection M bad) {g : GaugeGroup} {s : ℝ} {d : ℕ}
  (b : Thread (Fine.forgetGrid g s)) (N p e : ℕ) (v : Fin d → Token)
  (f : Sites g s N p d → ℂ)

def exitAt (y : Sites g s N p d) := ⌈‖Fine.read g s b (d,N,p) v y‖⌉₊

def exitLevels := Finset.univ.image (exitAt b N p v)

def exitGroup (q : ℕ) := Finset.univ.filter fun y => exitAt b N p v y = q

def exitPart (y : Sites g s N p d) :=
  D.weight N d e * (D.translationProjection e f y * Fine.read g s b (d,N,p) v y)

def exitTotal (q : ℕ) := ∑ y ∈ exitGroup b N p v q, D.exitPart b N p e v f y

/-- Every good place recovers the same signed group from its Hecke sheets. -/
theorem exitTotal_from_sheets (a : Thread (PointCounts.allDown M bad))
    (w : PointCounts.Site bad) (k : ATG.FiniteG → ℕ) (q : ℕ) :
    D.exitTotal b N p e v f q = D.meshFromSheets a w N d k *
      ∑ y ∈ exitGroup b N p v q, D.translationProjection e f y * Fine.read g s b (d,N,p) v y := by
  rw [D.mesh_from_sheets,D.mesh_weight g s,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [exitPart,D.mesh_weight g s]

private theorem group_sum (h : Sites g s N p d → ℂ) (mask : ℕ → ℂ) :
    ∑ y, mask (exitAt b N p v y) * h y =
      ∑ q ∈ exitLevels b N p v, mask q * ∑ y ∈ exitGroup b N p v q, h y := by
  have cover : ∀ y ∈ Finset.univ, exitAt b N p v y ∈ exitLevels b N p v :=
    fun _ hy => Finset.mem_image_of_mem _ hy
  rw [← Finset.sum_fiberwise_of_maps_to cover]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [(Finset.mem_filter.mp hy).2]

/-- At a group of size m the scalar m gives m⁻². Multiplication by m
supplies the reciprocal for its mean, even when the size changes. -/
def exitMean (k q : ℕ) :=
  let m := (exitGroup b N p v q).card
  (m : ℂ) * D.read (positionAt (m-1) 1) k * D.exitTotal b N p e v f q

theorem exitMean_total (k q : ℕ) (hq : q ∈ exitLevels b N p v) :
    ∑ _y ∈ exitGroup b N p v q, D.exitMean b N p e v f k q =
      D.exitTotal b N p e v f q := by
  obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp hq
  have pos : 0 < (exitGroup b N p v q).card :=
    Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,eq⟩⟩
  have nz : ((exitGroup b N p v q).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
  rw [Finset.sum_const,nsmul_eq_mul,exitMean]
  rw [D.scalar_read,Nat.sub_add_cancel pos,show 1*2 = 2 by decide,
    ← mul_assoc,← mul_assoc,← pow_two,inv_pow,mul_inv_cancel₀ (pow_ne_zero 2 nz),one_mul]

/-- Every mask on the exit levels annihilates the difference from the
marked mean, with the complex phase included before averaging. -/
theorem exitMean_residual (k : ℕ) (mask : ℕ → ℂ) :
    ∑ y, mask (exitAt b N p v y) * (D.exitPart b N p e v f y -
      D.exitMean b N p e v f k (exitAt b N p v y)) = 0 := by
  rw [group_sum b N p v]
  refine Finset.sum_eq_zero fun q hq => ?_
  rw [Finset.sum_sub_distrib]
  have eq : (∑ y ∈ exitGroup b N p v q, D.exitMean b N p e v f k (exitAt b N p v y)) =
      D.exitTotal b N p e v f q := by
    refine Eq.trans ?_ (D.exitMean_total b N p e v f k q hq)
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [(Finset.mem_filter.mp hy).2]
  rw [eq,exitTotal,sub_self,mul_zero]

def exitTail (r extra : ℕ) :=
  D.testRead b N p extra v f (fun z => z - if ‖z‖ ≤ r then z else 0)

private theorem exit_filter (hs : 0 < s) (r extra : ℕ) :
    D.exitTail b N p v f r extra =
      ∑ y, if r < exitAt b N p v y then D.exitPart b N p e v f y else 0 := by
  have same : D.weight N d extra = D.weight N d e := by
    rw [D.mesh_weight g s,D.mesh_weight g s]
  rw [exitTail,← D.testRead_projection b hs N p extra e v f,testRead,
    SignedCapacity.unchanged,same,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [exitAt]
  by_cases h : ‖Fine.read g s b (d,N,p) v y‖ ≤ (r : ℝ)
  · rw [if_pos h,if_neg (Nat.ceil_le.mpr h).not_gt,sub_self,mul_zero,mul_zero]
  · rw [if_neg h,if_pos (Nat.lt_ceil.mpr (lt_of_not_ge h)),sub_zero]
    rfl

theorem exitSum (hs : 0 < s) (r extra : ℕ) :
    D.exitTail b N p v f r extra =
      ∑ q ∈ exitLevels b N p v, if r < q then D.exitTotal b N p e v f q else 0 := by
  rw [D.exit_filter b N p e v f hs]
  simpa only [ite_mul,one_mul,zero_mul,exitTotal] using
    group_sum b N p v (D.exitPart b N p e v f) (fun q => if r < q then 1 else 0)

/-- Adjacent masks recover the actual signed total, even at different
recovery depths. -/
theorem exitRecovered (hs : 0 < s) (q extra next : ℕ) :
    D.exitTail b N p v f q extra - D.exitTail b N p v f (q+1) next =
      D.exitTotal b N p e v f (q+1) := by
  rw [D.exit_filter b N p e v f hs,D.exit_filter b N p e v f hs,
    ← Finset.sum_sub_distrib,exitTotal,exitGroup,Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  rcases lt_trichotomy (exitAt b N p v y) (q+1) with lo | eq | hi
  · rw [if_neg (Nat.le_of_lt_succ lo).not_gt,if_neg lo.not_gt,if_neg lo.ne,sub_zero]
  · rw [eq,if_pos (Nat.lt_succ_self q),if_neg (lt_irrefl _),if_pos rfl,sub_zero]
  · rw [if_pos ((Nat.lt_succ_self q).trans hi),if_pos hi,if_neg hi.ne',sub_self]

def exitCut :=
  ((exitLevels b N p v).filter fun q => D.exitTotal b N p e v f q ≠ 0).sup fun q => q

theorem leastExitCut (hs : 0 < s) (r : ℕ) :
    D.exitCut b N p e v f ≤ r ↔ ∀ k ≥ r, ∀ extra, D.exitTail b N p v f k extra = 0 := by
  rw [exitCut,Finset.sup_le_iff]
  constructor
  · intro bound k hk extra
    rw [D.exitSum b N p e v f hs]
    refine Finset.sum_eq_zero fun q hq => ?_
    by_cases above : k < q
    · rw [if_pos above]
      by_contra ne
      exact above.not_ge ((bound q (Finset.mem_filter.mpr ⟨hq,ne⟩)).trans hk)
    · exact if_neg above
  · intro clear q hq
    cases q with
    | zero => exact Nat.zero_le r
    | succ q =>
      by_contra large
      have le : r ≤ q := Nat.le_of_lt_succ (lt_of_not_ge large)
      apply (Finset.mem_filter.mp hq).2
      rw [← D.exitRecovered b N p e v f hs q 0 0,clear q le 0,
        clear (q+1) (le.trans (Nat.le_succ q)) 0,sub_zero]

theorem tableTail_exitTail (hs : 0 < s) (a : Letters d)
    (t : WilsonFamily.SeparatedTest d) (k extra : ℕ) :
    tableTail g s b a k N p t extra =
      D.exitTail b N p (basis ∘ a) (fun y => t (locate (family g s) N p y)) k extra :=
  (D.projected_tail b hs N p extra 0 k a t).symm.trans
    (D.testRead_projection b hs N p extra 0 _ _ _)

theorem tableTail_leastExitCut (hs : 0 < s) (a : Letters d)
    (t : WilsonFamily.SeparatedTest d) (r : ℕ) :
    D.exitCut b N p e (basis ∘ a) (fun y => t (locate (family g s) N p y)) ≤ r ↔
      ∀ k ≥ r, ∀ extra, tableTail g s b a k N p t extra = 0 := by
  rw [D.leastExitCut b N p e _ _ hs]
  simp only [D.tableTail_exitTail b N p hs]

/-- At one common depth, each grid admitted through stage n contributes
all its surviving signed totals. The place and the grid can both change. -/
theorem changingExitSum (hs : 0 < s) (a : Thread (PointCounts.allDown M bad))
    (w : ℕ → PointCounts.Site bad) (z : ℕ → Fine.Grid) (n i : ℕ) (hi : i ≤ n)
    (later r : ℕ) :
    let H := SignedCapacity.commonDepth w z n + later
    let d := (z i).1
    let N := (z i).2.1
    let p := (z i).2.2
    ∀ u : Letters d, ∀ t : WilsonFamily.SeparatedTest d,
      SignedCapacity.contribution b D a (w i) N p H r u t true =
        ∑ q ∈ exitLevels b N p (basis ∘ u), if r < q then
          D.exitTotal b N p e (basis ∘ u) (fun y => t (locate (family g s) N p y)) q else 0 := by
  intro H d N p u t
  obtain ⟨seen,ready⟩ := SignedCapacity.covers w z n i hi
  have inc := Nat.le_add_right (SignedCapacity.commonDepth w z n) later
  rw [(SignedCapacity.recentered b D a (w i) N p H r u t 0
    (seen.trans inc) (ready.trans inc)).2.1,D.tableTail_exitTail b N p hs]
  exact D.exitSum b N p e _ _ hs r 0


/-- Full signed totals recover exactly what remains after translation
averaging. The cutoff uses nonzero totals after cancellation. -/
def SignedTotals : Prop :=
  ∀ N p e d, ∀ w : Fin d → Token, ∀ u : Sites g s N p d → ℂ,
    (∀ k, ∀ mask : ℕ → ℂ, ∑ y, mask (exitAt b N p w y) *
      (D.exitPart b N p e w u y - D.exitMean b N p e w u k (exitAt b N p w y)) = (0 : ℂ)) ∧
    (∀ r extra, D.exitTail b N p w u r extra =
      ∑ q ∈ exitLevels b N p w, if r < q then D.exitTotal b N p e w u q else 0) ∧
    (∀ q extra next, D.exitTail b N p w u q extra - D.exitTail b N p w u (q+1) next =
      D.exitTotal b N p e w u (q+1)) ∧
    (∀ r, D.exitCut b N p e w u ≤ r ↔ ∀ k ≥ r, ∀ extra, D.exitTail b N p w u k extra = 0)

theorem signed_totals (hs : 0 < s) : D.SignedTotals b :=
  fun N p e _d w u => ⟨D.exitMean_residual b N p e w u,D.exitSum b N p e w u hs,
    D.exitRecovered b N p e w u hs,D.leastExitCut b N p e w u hs⟩

end
end Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection

#print axioms Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection.exitTotal_from_sheets
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection.exitMean_residual
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection.exitSum
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection.exitRecovered
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection.tableTail_leastExitCut
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection.changingExitSum
