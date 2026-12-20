import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordEstimate

/-! # Returning the reconstruction to the original pair of word positions -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

variable {N p n b : ℕ}



theorem recover_shift (M k i a : ℕ) (f : ℕ → ℝ) :
    recoverMean M f k (i+a) = recoverMean M (fun j => f (i+j)) k a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [recoverMean.eq_2,recoverMean.eq_2,ih]
    unfold meanAt
    simp only [Nat.add_assoc,ih]

theorem twice_shift (M k i : ℕ) (f : ℕ → ℝ) :
    twice M k f i = twice M k (fun j => f (i+j)) 0 := by
  unfold twice
  simpa only [Nat.add_zero,recover_shift M k i _ f] using
    recover_shift M k i 0 (recoverMean M f k)

theorem cut_retreat (x : Sites g slope N p n) (y : Sites g slope N p b)
    (M i j : ℕ) :
    cutRead g slope N p M (retreat x i) y (i+j) = cutRead g slope N p M x y j := by
  have e : meanHalf g slope N p M (retreat x i) (i+j) = meanHalf g slope N p M x j := by
    funext U
    unfold meanHalf meanAt
    apply congrArg (· / (M:ℝ))
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [movingHalf,Nat.add_assoc,← advance_add (retreat x i) i,centered]
  unfold cutRead
  rw [e]

def padding (N d : ℕ) (δ : ℝ) :=
  let k := stencilOrder d
  (2*k+1)*width N + ⌈δ*((N:ℝ)+2)⌉₊*k + 1

def responseConstant (C δ : ℝ) (d : ℕ) :=
  2^(stencilOrder d) * (Real.sqrt (2*C^d) / δ^stencilOrder d)

def rebuild (g : GaugeGroup) (slope : ℝ) (N p : ℕ)
    (x : Sites g slope N p n) (y : Sites g slope N p b) :=
  (moment g slope N p x).re * (moment g slope N p y).re +
    twice (width N) (stencilOrder (n+b)) (cutRead g slope N p (width N) x y) 0

theorem reconstruction (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N in atTop, ∀ p n b, ∀ x : Sites g slope N p n,
      ∀ y : Sites g slope N p b, ∀ δ : ℝ, 0 < δ →
      Padded g slope N p (padding N (n+b) δ) x → Room g slope N p y (width N) →
      ‖moment g slope N p (join x y) - (rebuild g slope N p x y : ℂ)‖ ≤
        responseConstant C δ (n+b) * (family g slope).mesh N := by
  obtain ⟨C,hc,h⟩ := connected_recovery hg hs
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  refine ⟨C,hc,?_⟩
  filter_upwards [h,env] with N bound e p n b x y δ hp px ry
  let i := padding N (n+b) δ
  have q := bound p n b (2*i) (retreat x i) y px.room ry δ hp
  dsimp only at q
  have hit := q i (by unfold i padding; dsimp only; omega)
    (by unfold i padding; dsimp only; omega)
  have hz := e.2.2.1
  have eq : moment g slope N p (retreat x i) = moment g slope N p x := by
    rw [← moment_shift hz _ i, centered]
  rw [cross,eq,centered,twice_shift] at hit
  simp only [cut_retreat] at hit
  have real : moment g slope N p (join x y) = ((moment g slope N p (join x y)).re : ℂ) := by
    rw [field_integral hz,Complex.ofReal_re]
  rw [real,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,rebuild,← sub_sub]
  exact hit

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.reconstruction
