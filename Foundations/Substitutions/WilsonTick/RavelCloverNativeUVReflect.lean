import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVSplit

/-! # A reflected three-tick comparison on a full multiplicative neighborhood -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {ρ : Measure ℝ}

open CloverSplit (nested nested_limit nested_mesh)

variable {N p : ℕ} {s t : ℝ}


theorem bound_address (hn : 1 ≤ N) (ht : t ∈ Ioc (0:ℝ) traceRadius) :
    addressAt N t ≤ (p+1)*(N+2) := by
  have h := address_fit (N := N) ht.1 ht.2
  unfold oddAddress at h
  apply le_trans _ (Nat.le_mul_of_pos_left _ (show 0 < p+1 by omega))
  unfold addressAt
  omega

theorem reflect_three (hs : 0 < slope) {i j k : ℕ}
    (low : 1 ≤ i) (ij : i ≤ j) (jk : j ≤ k) (fit : 2*k+1 ≤ (p+1)*(N+2))
    (span : i+k ≤ 2*j) :
    read g slope N p (2*j+1)^2 ≤
      read g slope N p (2*i+1) * read g slope N p (2*k+1) := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  let l := 2*j-k
  have il : i ≤ l := by unfold l; omega
  have lk : l ≤ k := by unfold l; omega
  have e := CloverSplit.corr_convex true W.haar (ravel_lattice_even (g := g) slope N p)
    (ravel_h_ge N p) (ravel_beta_nonneg (g := g) hs.le N p)
    (i := l) (j := k) (by omega) (by omega) (by omega) (by omega)
  dsimp only at e
  rw [show l+k+1 = 2*j+1 by unfold l; omega] at e
  have b : read g slope N p (2*j+1)^2 ≤
      read g slope N p (2*l+1) * read g slope N p (2*k+1) := by
    unfold read
    rw [mul_pow,mul_mul_mul_comm (_^2) _ (_^2),← sq]
    exact mul_le_mul_of_nonneg_left e (sq_nonneg _)
  exact b.trans (mul_le_mul_of_nonneg_right
    (read_order hs.le _ _ low il (by omega)).2
    (read_order hs.le _ _ low (ij.trans jk) fit).1)

theorem room_for_reflection (st : s ≤ t) (nearby : t ≤ 5/4*s)
    (wide : 8 ≤ s*((N:ℝ)+2)) :
    max 1 (oddScale (s/4) N) + max 1 (oddScale t N) ≤ 2*max 1 (oddScale s N) := by
  let D := (N:ℝ)+2
  have dp : 0 < D := by unfold D; positivity
  change 8 ≤ s*D at wide
  have sp := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num : (0:ℝ)<8) wide) dp.le
  have tp := sp.trans_le st
  have l : 1 ≤ oddScale (s/4) N := Nat.le_floor (by
    change (↑(1:ℕ):ℝ) ≤ s/4*D/2
    push_cast
    linarith)
  have r := l.trans (show oddScale (s/4) N ≤ oddScale t N from
    Nat.floor_le_floor (by gcongr; linarith))
  rw [max_eq_right l,max_eq_right r]
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (le_max_right _ _))
  have a : (oddScale (s/4) N:ℝ) ≤ s/4*D/2 := Nat.floor_le (by positivity)
  have b : (oddScale t N:ℝ) ≤ t*D/2 := Nat.floor_le (by positivity)
  have c : s*D/2 < (oddScale s N:ℝ)+1 := Nat.lt_floor_add_one _
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  linarith only [a,b,c,wide,mul_le_mul_of_nonneg_right nearby dp.le]

theorem reflect_window (hs : 0 < slope) (hn : 1 ≤ N) (ht : t ∈ Ioc (0:ℝ) traceRadius)
    (st : s ≤ t) (nearby : t ≤ 5/4*s) (wide : 8 ≤ s*((N:ℝ)+2)) :
    let X := fun u => scale g slope N p ^ 2 * unscaled g slope N p u
    X s ^ 2 ≤ X (s/4) * X t := by
  have sp : 0 < s := by linarith [ht.1]
  have mono {a b : ℝ} (h : a ≤ b) :
      max 1 (oddScale a N) ≤ max 1 (oddScale b N) :=
    max_le_max le_rfl (Nat.floor_le_floor (by gcongr))
  exact reflect_three (g := g) hs (le_max_left _ _) (mono (show s/4 ≤ s by linarith)) (mono st)
    (bound_address hn ht) (room_for_reflection st nearby wide)

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
