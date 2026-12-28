import research.CausalCylinderExit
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

variable (len : sigma.LengthVec beta ell) (ex : 1 < beta) (x y : Fin n)
  (ν : History.Law) (i : ℕ)

open MeasureTheory Filter Topology _root_.YangMills
open scoped Classical
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  (C : Record A W S row base rows)

open PisotSpec.AdelicSadic SadicGeomContext
variable {E : PisotSpec.AdelicSadic.Family n}

open Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Foundations.Substitutions.Model.PisotMassGap
local notation "V" => Fin n → ℤ


open Foundations.Substitutions.Model
variable (P : LatticePool E) (a : E.ι)
local notation "Packet" => P.packet a
variable (j : (P.packet a).NC)

theorem old_live {t k : ℕ} {b : ℕ} (hb : b ∈ oldMarks ν i t k)
    (r : ℕ) (rk : r ≤ k) : live ν i b r = 1 := by
  have no := (free_iff.mp (Finset.mem_filter.mp hb).1).2
  exact if_neg fun hit => no (ReCut.carry rk hit)

/-- Rows are successive cuts on a single record. No mark is relabeled
between the earlier and the later measurement. -/
def levelRead (t k : ℕ) : Matrix (↥(oldMarks ν i t k)) (↥(oldMarks ν i t k)) ℝ :=
  fun u b => entryRead x y ν i P a j t (u.val+t+1) b.val -
    entryRead x y ν i P a j t (u.val+t) b.val

theorem level_diagonal (t k : ℕ) :
    levelRead x y ν i P a j t k = releaseAt P a j t • 1 := by
  ext u b
  have age := (Finset.mem_filter.mp u.property).2
  have le : u.val+t+1 ≤ k := by omega
  rw [levelRead,entry_exact x y ν i P a j,entry_exact x y ν i P a j,
    old_live ν i b.property _ le,old_live ν i b.property _ (Nat.le_of_succ_le le),
    mul_one,Matrix.smul_apply,Matrix.one_apply]
  rcases lt_trichotomy u.val b.val with less|same|more
  · have diff : u ≠ b := fun e => less.ne (congrArg Subtype.val e)
    rw [if_neg diff,if_neg (by omega),if_neg (by omega),sub_zero,smul_zero]
  · have eq : u = b := Subtype.ext same
    rw [if_pos eq,if_pos (by omega),if_neg (by omega),sub_zero,smul_eq_mul,mul_one]
  have diff : u ≠ b := fun e => more.ne (congrArg Subtype.val e.symm)
  rw [if_neg diff,if_pos (by omega),if_pos (by omega),sub_self,smul_zero]

def levelIndex (t k : ℕ) : Matrix (↥(oldMarks ν i t k)) (↥(oldMarks ν i t k)) ℤ :=
  fun u b => if levelRead x y ν i P a j t k u b = 0 then 0 else 1

theorem full_block {t : ℕ} (pos : 0 < releaseAt P a j t) (k : ℕ) :
    levelIndex x y ν i P a j t k = 1 := by
  ext u b
  rw [levelIndex,level_diagonal x y ν i P a j,Matrix.smul_apply,
    Matrix.one_apply,Matrix.one_apply]
  by_cases eq : u = b
  · rw [if_pos eq,if_pos eq,smul_eq_mul,mul_one,if_neg pos.ne']
  rw [if_neg eq,if_neg eq,smul_zero,if_pos rfl]

theorem required_rank {t : ℕ} (pos : 0 < releaseAt P a j t) (k : ℕ)
    {d : ℤ} (hd : ¬ IsUnit d)
    (Z G R : Matrix (↥(oldMarks ν i t k)) (↥(oldMarks ν i t k)) ℤ)
    (split : levelIndex x y ν i P a j t k = Z + G + R)
    (div : ∀ u b, d ∣ G u b) :
    (oldMarks ν i t k).card ≤
      (Z.map (Int.castRingHom ℚ)).rank + (R.map (Int.castRingHom ℚ)).rank := by
  rw [← Fintype.card_coe]
  apply ExactATG.exact_cut_rank_int hd split div id id
  rw [full_block x y ν i P a j pos]
  rfl


theorem census_rank
    {t : ℕ} (pos : 0 < releaseAt P a j t) (k : ℕ) :
    ATG.census ν i k ≤
      ((levelIndex x y ν i P a j t k).map (Int.castRingHom ℚ)).rank + (t+1) := by
  rw [full_block x y ν i P a j pos,Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.rank_one,Fintype.card_coe]
  rw [← Nat.cast_le (α := ℝ),census_count ν i,
    Nat.cast_add,old_count ν i t k]
  exact sub_le_iff_le_add.mp (le_max_right _ _)

/-- The intermediate columns at a level may depend on the cut. Both
sides of the factorization must use the same columns at that level. -/
def FactorsAt (t k D : ℕ) :=
  ∃ (U : Matrix (↥(oldMarks ν i t k)) (Fin D) ℚ)
    (W : Matrix (Fin D) (↥(oldMarks ν i t k)) ℚ),
    (levelIndex x y ν i P a j t k).map (Int.castRingHom ℚ) = U * W

theorem level_payment
    {t : ℕ} (pos : 0 < releaseAt P a j t) (D : ℕ → ℕ)
    (columns : ∀ k, FactorsAt x y ν i P a j t k (D k))
    (finite : Summable (fun k => tick (i+k) * (D k : ℝ))) :
    BddAbove (Set.range (ATG.price ν i)) := by
  have total := finite.add ((ticks_sum i).mul_right ((t+1:ℕ):ℝ))
  let f (k : ℕ) := tick (i+k) * (D k : ℝ) + tick (i+k) * ((t+1:ℕ):ℝ)
  have nn (k : ℕ) : 0 ≤ f k := add_nonneg
    (mul_nonneg (tick_pos _).le (Nat.cast_nonneg _))
    (mul_nonneg (tick_pos _).le (Nat.cast_nonneg _))
  refine ⟨∑' k, f k,?_⟩
  rintro _ ⟨K,rfl⟩
  refine le_trans ?_ (total.sum_le_tsum (Finset.range K) (fun k _ => nn k))
  refine Finset.sum_le_sum fun k _ => ?_
  obtain ⟨U,W,eq⟩ := columns k
  have low := census_rank x y ν i P a j pos k
  rw [eq] at low
  have upper := (Matrix.rank_mul_le_left U W).trans (Matrix.rank_le_card_width U)
  rw [Fintype.card_fin] at upper
  have cast := Nat.cast_le (α := ℝ) |>.mpr (low.trans (Nat.add_le_add upper le_rfl))
  rw [Nat.cast_add] at cast
  unfold f
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left cast (tick_pos _).le


end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.level_diagonal
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.full_block
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.required_rank
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.census_rank
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.level_payment
