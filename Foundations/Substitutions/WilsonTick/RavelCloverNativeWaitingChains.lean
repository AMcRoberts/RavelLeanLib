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

theorem sheet_slow (hn : 2 ≤ n)
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) (x y : Fin n)
    (ν : History.Law) (i K : ℕ) :
    TileChains.Slow sigma beta (sheet x y ν i K) :=
  every_closed_slow hn pisot irreducible lengths _ (sheet_closed x y ν i K)

/-- The dichotomy used in NoRealTrap.no_real_trap, applied to the two
first letters of the transposed return pair. -/
theorem common_origin (hn : 2 ≤ n)
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) {x y : Fin n} (ne : x ≠ y) :
    ∃ m A, Below sigma m (y,0) A ∧ Below sigma m (x,0) A := by
  classical
  by_contra! no
  let lo := lft ell ((y,0) : Tile n)
  let hi := min (rgt ell ((y,0) : Tile n)) (rgt ell ((x,0) : Tile n))
  have eq : lft ell ((x,0) : Tile n) = lo := rfl
  have room : lo < hi := lt_min (lft_lt_rgt lengths _)
    (eq ▸ lft_lt_rgt lengths ((x,0) : Tile n))
  have sep : ((y,0) : Tile n) ≠ (x,0) :=
    fun e => ne (congrArg Prod.fst e).symm
  have F : Family sigma beta ell (fun a b => a = b) lo hi
      ({(y,0),(x,0)} : Finset (Tile n)) := by
    refine ⟨room,?_,?_⟩
    · intro P hP
      simp only [Finset.mem_insert,Finset.mem_singleton] at hP
      rcases hP with rfl|rfl
      · exact ⟨le_rfl,min_le_left _ _⟩
      · exact ⟨eq.le,min_le_right _ _⟩
    · intro P hp Q hq pq m A B ha hb _ _ same label
      have e : A = B := Prod.ext label same
      subst B
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp hq
      rcases hp with rfl|rfl <;> rcases hq with rfl|rfl
      · exact pq rfl
      · exact no m A ha hb
      · exact no m A hb ha
      · exact pq rfl
  exact not_slow lengths pisot.2.1 sep F
    (u₁ := [y]++[x]) (u₂ := [x]++[y]) (D₀ := 0)
    ⟨0,by simp⟩ ⟨0,by simp⟩ (by simp [cut,ab_nil]) (by simp [cut,ab_nil])
    (every_closed_slow hn pisot irreducible lengths _ (pair_closed [y] [x] 0))

/-- The displacement from one initial label to the other is zero at
every occupied site. Translate back only after choosing the common
descendant. Depth is independent of mark, edge, and horizon. -/
theorem all_sites (hn : 2 ≤ n)
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) {x y : Fin n} (ne : x ≠ y) :
    ∃ m A, ∀ k j : ℕ, ∃ B,
      B = shift ((sigma.mat^m) *ᵥ site x y k j) A ∧
      Below sigma m (y,site x y k j) B ∧ Below sigma m (x,site x y k j) B := by
  obtain ⟨m,A,left,right⟩ := common_origin hn pisot irreducible lengths ne
  refine ⟨m,A,fun k j => ⟨_,rfl,?_,?_⟩⟩
  · simpa only [ResetBranching.shift,zero_add] using below_shift (site x y k j) left
  · simpa only [ResetBranching.shift,zero_add] using below_shift (site x y k j) right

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

/-- One depth is chosen before the record, starting radius and horizon.
The two tails and the complementary descendants retain their signs. -/
theorem erased_sheet (hn : 2 ≤ n)
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) {x y : Fin n} (ne : x ≠ y) :
    ∃ (m : ℕ) (A : Tile n), ∀ (ν : History.Law) (i K : ℕ),
      infl sigma m (sheet x y ν i K) =
        ∑ k ∈ Finset.range K, ∑ j ∈ free ν i k,
          remainder sigma m x y (site x y k j)
            (ResetBranching.shift ((sigma.mat^m) *ᵥ site x y k j) A) := by
  obtain ⟨m,A,sites⟩ := all_sites hn pisot irreducible lengths ne
  refine ⟨m,A,fun ν i K => ?_⟩
  rw [sheet,infl_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [infl_sum]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨B,rfl,left,right⟩ := sites k j
  exact erased_cell lengths left right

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
