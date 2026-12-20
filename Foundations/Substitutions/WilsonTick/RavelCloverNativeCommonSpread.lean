import Foundations.Substitutions.WilsonTick.RavelCloverNativeCommonFields

/-! # One common high-gain band covers a positive fraction of the shifted tails -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}

variable {d H k : ℕ}



def shifts (y : Fin n → Site l) (t : ℕ) (i : Fin (25*t+1)) : Chain l :=
  ⟨n,advance y i.val⟩

def Shared (g : GaugeGroup) (slope : ℝ) (N p c m t : ℕ) (A γ : ℝ)
    (x : Site (ravelLattice g slope N p)) (y : Sites g slope N p n) : Prop :=
  let K := columnKernel g slope N p c x (shifts y t)
  ∃ D : ℕ, ∃ r : Fin D → ℝ, ∃ u : Fin (25*t+1) → Fin D → ℝ,
    Resolves K m r u ∧ (∀ i, K i i 0 ≤ A) ∧
    128*γ*A < K 0 0 1 ∧ ∃ S : Finset ℕ, S.card = t ∧ ∀ j ∈ S, 4*t < j ∧ ∃ hj : j < 25*t+1,
      K 0 0 1 / 64 < |K ⟨j,hj⟩ 0 1| ∧
      γ*A < |∑ a ∈ Finset.univ.filter (fun a => γ < r a), u ⟨j,hj⟩ a * u 0 a * r a|

theorem spread_finite (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    {x : Site (ravelLattice g slope N p)} {y : Sites g slope N p n} {t m : ℕ}
    {A γ B : ℝ} (gp : 0 ≤ γ) (bp : 0 ≤ B) (hm : 1 ≤ m)
    (hd : 1 ≤ d) (hx : Strip d c (fun _ : Fin 1 => x))
    (fit : 2*m*c+H ≤ half N p)
    (hy : ∀ i : Fin (25*t+1), Strip d H (shifts y t i).sites)
    (bd : ∀ i : Fin (25*t+1), diag g slope N p (shifts y t i).sites ≤ A)
    (large : 4 + 128 * γ * A < cost g slope N p (inserted g slope N p c x y 0))
    (ap : 0 ≤ A) (small : (5*(t:ℝ))^10*B ≤ 1)
    (motion : ∀ j ≤ 25*t, cost g slope N p (traceDiff (inserted g slope N p c x y) 5 j) ≤ B) :
    Shared g slope N p c m t A γ x y := by
  let Y := shifts y t
  let K := columnKernel g slope N p c x Y
  let X := inserted g slope N p c x y
  obtain ⟨D,r,u,res⟩ := common_column hs hz hd hx hy hm fit
  have cap (i : Fin (25*t+1)) : K i i 0 ≤ A := by
    unfold K
    rw [column_diag hz]
    exact bd i
  have cx (i) : Continuous (X i) := word_cont _ _ _ _ _
  have f (i : Fin (25*t+1)) : Fits g slope N p (walk c x (Y i) 1).sites :=
    walk_fit hd hx (hy i) ((Nat.add_le_add_right
      (Nat.mul_le_mul_right c (show 1 ≤ 2*m by omega)) H).trans fit)
  have e (i : Fin (25*t+1)) : K i 0 1 = pairing g slope N p (X i.val) (X 0) := by
    unfold K
    rw [← mixed_walk (a := 1) (b := 1) hz i 0 (by decide : 1+1 = 2*1),overlap,
      joined_moment hz (f i) (f 0),Complex.ofReal_re]
    rfl
  have big : 4 ≤ cost g slope N p (X 0) :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ 128*γ*A)).trans large.le
  obtain ⟨S,sz,h⟩ := many_overlaps hs cx big bp small motion
  have base : K 0 0 1 = cost g slope N p (X 0) := e 0
  refine ⟨D,r,u,res,cap,by change 128*γ*A < K 0 0 1; rw [base]; linarith only [large],S,sz,fun j hj => ?_⟩
  obtain ⟨lo,hi,near⟩ := h j hj
  let i : Fin (25*t+1) := ⟨j,by omega⟩
  refine ⟨lo,i.isLt,?_⟩
  have q := shared_weight res hm i 0 gp (cap i) (cap 0)
  change |K i 0 1| ≤ _ at q
  rw [e] at q
  change 4+128*γ*A < cost g slope N p (X 0) at large
  change cost g slope N p (X 0) / 64 < |pairing g slope N p (X i.val) (X 0)| at near
  constructor
  · change K 0 0 1 / 64 < |K i 0 1|
    rw [base,e]
    exact near
  · change γ*A < |∑ a ∈ Finset.univ.filter (fun a => γ < r a), u i a * u 0 a * r a|
    linarith only [near,q,large]

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
