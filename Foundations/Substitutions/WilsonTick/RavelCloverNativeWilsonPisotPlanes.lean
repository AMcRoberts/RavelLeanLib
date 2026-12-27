import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonStripLimit

/-! # Pisot first entry on the conditioned Wilson measure

Sort the geometric mass by first coincidence. Lay it along increasing
odd addresses, sharing a cell fractionally at a cut. The last portion
is exactly the normalized unmatched width. Reflection positivity orders
the integrated responses in the opposite direction.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested nested_mesh)
open UV.Recut UV.Recut.SpectralBalance
open PisotSpec.Subst PisotSpec.StaggeredReturnFamily PisotSpec.OverlapCoincidence
noncomputable section
namespace GridProduct
variable {g : GaugeGroup} {slope : ℝ} {N p i l r : ℕ}
  {m o : ℕ → ℕ} {hm : StrictMono m}
  {X : ℕ → ℝ → ℝ} {S : Row g slope m o hm X} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {P : Target}

/-- Rightmost fraction u of the cells in [l,r). -/
def share (l r : ℕ) (u : ℝ) (q : ℕ) :=
  min 1 (max 0 ((q:ℝ)+1-((r:ℝ)-u*((r:ℝ)-l))))

theorem share_sum (lr : l ≤ r) {u : ℝ} (un : 0 ≤ u) (up : u ≤ 1) :
    ∑ q ∈ Finset.Ico l r, share l r u q = ((r-l:ℕ):ℝ)*u := by
  let z := (r:ℝ)-u*((r:ℝ)-l)
  have h := sub_nonneg.mpr (show (l:ℝ) ≤ r by exact_mod_cast lr)
  have low : (l:ℝ) ≤ z := by unfold z; linarith only [mul_le_of_le_one_left h up]
  have high : z ≤ r := sub_le_self _ (mul_nonneg un h)
  have partialSum (s : ℕ) (le : l ≤ s) :
      ∑ q ∈ Finset.Ico l s, share l r u q = max 0 ((s:ℝ)-z) := by
    induction s,le using Nat.le_induction with
    | base => simp [max_eq_left (sub_nonpos.mpr low)]
    | succ s le ih =>
      rw [Finset.sum_Ico_succ_top le,ih,Nat.cast_add,Nat.cast_one]
      change max 0 ((s:ℝ)-z) + min 1 (max 0 ((s:ℝ)+1-z)) = _
      rcases le_total z (s:ℝ) with ge|lt
      · rw [max_eq_right (by linarith : 0 ≤ (s:ℝ)-z),
          max_eq_right (by linarith : 0 ≤ (s:ℝ)+1-z),min_eq_left (by linarith)]
        ring
      rw [max_eq_left (sub_nonpos.mpr lt),min_eq_right (max_le (by norm_num) (by linarith)),zero_add]
  rw [partialSum _ lr,max_eq_right (sub_nonneg.mpr high),Nat.cast_sub lr]
  unfold z
  ring

def unpaidPart (g : GaugeGroup) (slope : ℝ) (N p l r : ℕ) (u : ℝ) :=
  ∑ q ∈ Finset.Ico l r, share l r u q * hazard g slope N p q

theorem tail_comparison (hs : 0 < slope) (low : 1 ≤ l) (lr : l ≤ r)
    (high : 2*r+1 ≤ (p+1)*(N+2)) {u : ℝ} (un : 0 ≤ u) (up : u ≤ 1) :
    0 ≤ unpaidPart g slope N p l r u ∧
    unpaidPart g slope N p l r u ≤ u * ∑ q ∈ Finset.Ico l r, hazard g slope N p q := by
  have mono : Monotone (share l r u) := by
    intro q s le
    unfold share
    gcongr
  have anti : AntitoneOn (hazard g slope N p) (↑(Finset.Ico l r) : Set ℕ) := by
    intro q hq s hS le
    obtain ⟨lo,_⟩ := Finset.mem_Ico.mp hq
    have sr := (Finset.mem_Ico.mp hS).2
    clear hS
    induction s,le using Nat.le_induction with
    | base => exact le_rfl
    | succ s qs ih => exact (hazard_step hs (by omega : 1 ≤ s) (by omega)).trans (ih (by omega))
  constructor
  · apply Finset.sum_nonneg
    intro q hq
    obtain ⟨a,b⟩ := Finset.mem_Ico.mp hq
    exact mul_nonneg (le_min zero_le_one (le_max_left _ _))
      (hazard_range hs (low.trans a) (by omega)).1
  rcases lr.eq_or_lt with eq|lt
  · simp [unpaidPart,eq]
  have c := ((mono.monotoneOn _).antivaryOn anti).card_mul_sum_le_sum_mul_sum
  rw [Nat.card_Ico,share_sum lr un up,mul_assoc] at c
  exact le_of_mul_le_mul_left c (by exact_mod_cast Nat.sub_pos_of_lt lt : (0:ℝ) < ↑(r-l:ℕ))

def residual (g : GaugeGroup) (slope : ℝ) (N p l r : ℕ) (u : ℝ)
    (U : Config g slope N p) :=
  ∑ q ∈ Finset.Ico l r, share l r u q * response g slope N p q U

theorem residual_integral (g : GaugeGroup) (slope : ℝ) (low : 2 ≤ l)
    (high : 2*r+1 ≤ (p+1)*(N+2)) (u : ℝ) :
    (∫ U, residual g slope N p l r u U ∂law g slope N p) = unpaidPart g slope N p l r u := by
  unfold residual unpaidPart
  rw [integral_finsetSum _ (fun q _ => (response_integrable g slope N p q).const_mul _)]
  refine Finset.sum_congr rfl fun q h => ?_
  obtain ⟨a,b⟩ := Finset.mem_Ico.mp h
  rw [integral_const_mul,(conditional_exit g slope (low.trans a)
    (N := N) (p := p) (by omega)).2]

def fraction (F : Forest P) (b : Fin F.roots) (d : ℕ) :=
  F.liveWidth b d / ovLen P.ell (F.seed b)

def leftOn (F : Forest P) (b : Fin F.roots) (d : ℕ)
    (g : GaugeGroup) (slope : ℝ) (N p i : ℕ) (w : ℕ × ℕ) :=
  ∫ U, residual g slope N p (oddScale (radius (i+(w.1+w.2-2))) N)
    (oddScale (middle (i+w.1+1) (i+(w.1+w.2-2))) N)
    (fraction F b d) U ∂law g slope N p

end GridProduct
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
