import Foundations.Substitutions.WilsonTick.RavelCloverNativeWaitingRecut
import Foundations.Substitutions.Dynamics.NoRealTrap

/-! The closed return pair of NoRealTrap on the two coordinates of
a completed waiting window. A horizontal unit is a time edge and a
vertical unit is a mark slot. The chain includes all births. -/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair
open UV.Recut UV.Recut.SpectralBalance
open PisotSpec
open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance RareJointZero ResetBranching ForkPersistence ForkItinerary TileChains SlowSpan
open UnmatchedDecay RecurrentLoops LongLoops

open PisotSpec.NoRealTrap
noncomputable section
variable {n : ℕ} {sigma : PisotSpec.Subst n} {beta : ℝ} {ell : Fin n → ℝ}

/-- The closed chain in the first orientation of no_real_trap,
translated to the actual address of the occurrence. -/
theorem pair_closed (W y : List (Fin n)) (D : Fin n → ℤ) :
    bd (chain (W++y) D - chain (y++W) D) = 0 := by
  rw [bd_sub, bd_chain, bd_chain, ab_append, ab_append, add_comm (ab y)]; simp

def site (x y : Fin n) (k j : ℕ) : Fin n → ℤ :=
  Pi.single x (k:ℤ) + Pi.single y (j:ℤ)

def cell (x y : Fin n) (k j : ℕ) :=
  chain ([y]++[x]) (site x y k j) - chain ([x]++[y]) (site x y k j)

def sheet (x y : Fin n) (ν : History.Law) (i K : ℕ) :=
  ∑ k ∈ Finset.range K, ∑ j ∈ free ν i k, cell x y k j

def price (x : Fin n) (i : ℕ) (v : Fin n → ℤ) :=
  radius (i+(v x).toNat)

theorem cell_price {x y : Fin n} (ne : x ≠ y) (i k j : ℕ) :
    ev (price x i) (cell x y k j y) = tick (i+k) := by
  have h : site x y k j x = (k:ℤ) := by simp [site,ne]
  have e : (site x y k j + Pi.single x (1:ℤ) : Fin n → ℤ) x = (k:ℤ)+1 := by simp [h]
  simp only [cell,List.singleton_append,chain,Pi.sub_apply,Pi.add_apply,
    Pi.single_eq_same,Pi.single_eq_of_ne ne.symm,add_zero,zero_add,
    ev_sub,ev_mon]
  unfold price tick
  rw [h,e,Int.toNat_natCast,show ((k:ℤ)+1).toNat = k+1 by omega,Nat.add_assoc]

theorem sheet_closed (x y : Fin n) (ν : History.Law) (i K : ℕ) :
    bd (sheet x y ν i K) = 0 := by
  unfold sheet
  rw [bd_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [bd_sum]
  exact Finset.sum_eq_zero fun j _ => pair_closed [y] [x] (site x y k j)

theorem sheet_price {x y : Fin n} (ne : x ≠ y) (ν : History.Law) (i K : ℕ) :
    ev (price x i) (sheet x y ν i K y) = costAt ν i K := by
  change _ = ∑ k ∈ Finset.range K, tick (i+k) * count ν i k
  unfold sheet
  rw [Finset.sum_apply,ev_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_apply,ev_sum,population]
  simp only [cell_price ne,Finset.sum_const,nsmul_eq_mul,mul_comm]

/-- Cancellation of both internal vertical edges is literal coefficient
cancellation in the same Laurent algebra as NoRealTrap. -/
theorem vertical (x y : Fin n) (ne : x ≠ y) (k j : ℕ) :
    cell x y k j y = mon (site x y k j) - mon (site x y (k+1) j) := by
  have step : site x y k j + Pi.single x (1:ℤ) = site x y (k+1) j := by
    funext z
    by_cases zx : z = x
    · subst z
      simp [site,ne]
    · simp [site,zx]
  simp only [cell,List.singleton_append,chain,Pi.sub_apply,Pi.add_apply,
    Pi.single_eq_same,Pi.single_eq_of_ne ne.symm,add_zero,zero_add,step]

/-- The signed erasure step in UnmatchedDecay, before evaluation.
Both occurrences are removed from their original indexed rows. -/
theorem erase_shared (lengths : sigma.LengthVec beta ell)
    {K : ℕ} {T Q A : Tile n} (hP : Below sigma K T A) (hQ : Below sigma K Q A) :
    infl sigma K (tl T - tl Q) =
      chi ((desc sigma K T).erase A) - chi ((desc sigma K Q).erase A) := by
  classical
  rw [infl_sub,infl_tl lengths,infl_tl lengths]
  unfold chi
  have left := Finset.add_sum_erase (desc sigma K T) tl ((mem_desc _ _ _).mpr hP)
  have right := Finset.add_sum_erase (desc sigma K Q) tl ((mem_desc _ _ _).mpr hQ)
  rw [← left,← right]
  abel

/-- Keep the two trailing edges of the return words. Their starting
addresses differ even after erasing a shared first descendant. -/
def remainder (sigma : PisotSpec.Subst n) (m : ℕ) (x y : Fin n)
    (D : Fin n → ℤ) (A : Tile n) :=
  chi ((desc sigma m (y,D)).erase A) - chi ((desc sigma m (x,D)).erase A) +
    (chi (desc sigma m (x,D + Pi.single y 1)) -
      chi (desc sigma m (y,D + Pi.single x 1)))

theorem erased_cell (lengths : sigma.LengthVec beta ell)
    {m k j : ℕ} {x y : Fin n} {B : Tile n}
    (left : Below sigma m (y,site x y k j) B)
    (right : Below sigma m (x,site x y k j) B) :
    infl sigma m (cell x y k j) = remainder sigma m x y (site x y k j) B := by
  classical
  let D := site x y k j
  have split : cell x y k j =
      (tl (y,D) - tl (x,D)) +
      (tl (x,D + Pi.single y 1) - tl (y,D + Pi.single x 1)) := by
    simp only [cell,List.singleton_append,chain,add_zero,tl,D]
    abel
  rw [split,infl_add,erase_shared lengths left right,infl_sub,infl_tl lengths,infl_tl lengths]
  rfl

/-- Refine the two words of the cell first, then cancel at their shared
addresses. This is the two-order step of no_real_trap under infl_chain. -/
theorem refined_pair (sigma : PisotSpec.Subst n) (m : ℕ) (x y : Fin n) (k j : ℕ) :
    let W := sigma.iter m y
    let Y := sigma.iter m x
    let D := (sigma.mat^m) *ᵥ site x y k j
    infl sigma m (cell x y k j) =
      (chain W D - chain W (D + ab Y)) -
      (chain Y D - chain Y (D + ab W)) := by
  intro W Y D
  rw [cell,infl_sub,infl_chain,infl_chain]
  simp only [List.singleton_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [chain_append,chain_append]
  unfold W Y D
  abel

/-- Native Wilson read of a return word in its placed frame. -/
def readWord (x y : Fin n) (i : ℕ) (D : Fin n → ℤ) (W : List (Fin n)) :=
  ev (price x i) (chain W D y)

/-- Take both relative differences before summing over the sheet.
No bound on a separate positive word is introduced. -/
theorem refined_price (sigma : PisotSpec.Subst n) (m : ℕ) (x y : Fin n)
    (ν : History.Law) (i K : ℕ) :
    let W := sigma.iter m y
    let Y := sigma.iter m x
    let D := fun k j => (sigma.mat^m) *ᵥ site x y k j
    ev (price x i) (infl sigma m (sheet x y ν i K) y) =
      ∑ k ∈ Finset.range K, ∑ j ∈ free ν i k,
        ((readWord x y i (D k j) W - readWord x y i (D k j + ab Y) W) -
          (readWord x y i (D k j) Y - readWord x y i (D k j + ab W) Y)) := by
  intro W Y D
  rw [sheet,infl_sum,Finset.sum_apply,ev_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [infl_sum,Finset.sum_apply,ev_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [refined_pair]
  simp only [Pi.sub_apply,ev_sub,readWord,W,Y,D]

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair
