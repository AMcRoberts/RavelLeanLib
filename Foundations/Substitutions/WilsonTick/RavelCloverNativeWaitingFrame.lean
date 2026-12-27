import Foundations.Substitutions.WilsonTick.RavelCloverNativeWaitingChains


/-! Apply the physical length normalization in UnmatchedDecay.desc_len
before the erase step. The clock is attached to the original time edge.
All children in the two rows of a cell are priced in this same frame. -/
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


def framePrice (ell : Fin n → ℝ) (beta : ℝ) (y : Fin n) (m i k : ℕ)
    (A : Tile n) : ℝ :=
  (tick (i+k) / (beta^m * ell y)) * ell A.1

theorem frame_inside (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    {P A : Tile n} {m : ℕ} (h : Below sigma m P A) :
    lft ell P ≤ lft ell A / beta^m ∧ rgt ell A / beta^m ≤ rgt ell P := by
  obtain ⟨l,r⟩ := below_inside lengths h
  rw [le_div_iff₀ (pow_pos hb m),div_le_iff₀ (pow_pos hb m)]
  exact ⟨by rwa [mul_comm],by rwa [mul_comm (rgt ell P)]⟩

theorem frame_placed (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (m : ℕ) (D : Fin n → ℤ) (A : Tile n) :
    lft ell (ResetBranching.shift ((sigma.mat^m) *ᵥ D) A) / beta^m =
      lft ell A / beta^m + observedLength ell D ∧
    rgt ell (ResetBranching.shift ((sigma.mat^m) *ᵥ D) A) / beta^m =
      rgt ell A / beta^m + observedLength ell D := by
  rw [lft_shift,rgt_shift,length_pow lengths,add_div,add_div,
    mul_div_cancel_left₀ _ (pow_pos hb m).ne']
  exact ⟨rfl,rfl⟩

theorem frame_desc_len (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (y : Fin n) (m i k : ℕ) (D : Fin n → ℤ) :
    ∑ A ∈ desc sigma m (y,D), framePrice ell beta y m i k A = tick (i+k) := by
  classical
  unfold framePrice
  rw [← Finset.mul_sum,desc_len lengths]
  exact div_mul_cancel₀ _ (mul_pos (pow_pos hb m) (lengths.1 y)).ne'

theorem frame_sum (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (x y : Fin n) (m : ℕ) (ν : History.Law) (i K : ℕ) :
    (∑ k ∈ Finset.range K, ∑ j ∈ free ν i k,
      ∑ A ∈ desc sigma m (y,site x y k j), framePrice ell beta y m i k A) =
      costAt ν i K := by
  change _ = ∑ k ∈ Finset.range K, tick (i+k) * count ν i k
  apply Finset.sum_congr rfl
  intro k _
  simp only [frame_desc_len lengths hb,Finset.sum_const,nsmul_eq_mul,population,mul_comm]

def owned (ell : Fin n → ℝ) (beta : ℝ) (y : Fin n) (m : ℕ) (A : Tile n) :=
  ell A.1 / (beta^m * ell y)

theorem erase_price (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (y : Fin n) (m i k : ℕ) (D : Fin n → ℤ) (A : Tile n)
    (ha : Below sigma m (y,D) A) :
    (∑ B ∈ (desc sigma m (y,D)).erase A, framePrice ell beta y m i k B) =
      (1-owned ell beta y m A) * tick (i+k) := by
  classical
  have e := Finset.add_sum_erase (desc sigma m (y,D)) (framePrice ell beta y m i k)
    ((mem_desc _ _ _).mpr ha)
  rw [frame_desc_len lengths hb] at e
  rw [show (∑ B ∈ (desc sigma m (y,D)).erase A, framePrice ell beta y m i k B) =
    tick (i+k) - framePrice ell beta y m i k A by linarith only [e]]
  unfold framePrice owned
  ring

/-- Distribute the unnormalised length of each parent among its
descendants and evaluate the original clock at the parent's left cut.
Division by ell y fixes the units of the vertical read. -/
def placed (ell : Fin n → ℝ) (beta : ℝ) (y : Fin n) (m i k : ℕ)
    (A : Tile n) : ℝ :=
  radius (i+k) / (beta^m * ell y) * ell A.1

theorem placed_desc_len (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (y : Fin n) (m i k : ℕ) (T : Tile n) :
    (∑ A ∈ desc sigma m T, placed ell beta y m i k A) =
      radius (i+k) * (ell T.1 / ell y) := by
  have hp := lengths.1 y
  unfold placed
  rw [← Finset.mul_sum,desc_len lengths]
  field_simp

/-- The two leading letters are priced at one common start. This
cancellation holds for the same child in both original descendant sets. -/
theorem paired_erase {K : ℕ} {T Q A : Tile n}
    (left : Below sigma K T A) (right : Below sigma K Q A)
    (f : Tile n → ℝ) :
    (∑ B ∈ (desc sigma K T).erase A, f B) -
      (∑ B ∈ (desc sigma K Q).erase A, f B) =
    (∑ B ∈ desc sigma K T, f B) - (∑ B ∈ desc sigma K Q, f B) := by
  classical
  have p := Finset.add_sum_erase (desc sigma K T) f ((mem_desc _ _ _).mpr left)
  have q := Finset.add_sum_erase (desc sigma K Q) f ((mem_desc _ _ _).mpr right)
  linarith only [p,q]

/-- In yx the trailing x begins at the old time. In xy the trailing
y begins one clock step later. The horizontal charges cancel because
their two origins have the same time coordinate. -/
def placedRemainder (sigma : PisotSpec.Subst n) (ell : Fin n → ℝ)
    (beta : ℝ) (x y : Fin n) (m i k j : ℕ) (B : Tile n) :=
  let D := site x y k j
  let f := placed ell beta y m i k
  let g := placed ell beta y m i (k+1)
  ((∑ A ∈ (desc sigma m (y,D)).erase B, f A) -
   (∑ A ∈ (desc sigma m (x,D)).erase B, f A)) +
  ((∑ A ∈ desc sigma m (x,D + Pi.single y 1), f A) -
   (∑ A ∈ desc sigma m (y,D + Pi.single x 1), g A))

theorem placed_cell (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    {x y : Fin n} {m k j : ℕ} {B : Tile n} (i : ℕ)
    (left : Below sigma m (y,site x y k j) B)
    (right : Below sigma m (x,site x y k j) B) :
    placedRemainder sigma ell beta x y m i k j B = tick (i+k) := by
  unfold placedRemainder
  dsimp only
  rw [paired_erase left right]
  simp only [placed_desc_len lengths hb,div_self (lengths.1 y).ne',mul_one,tick,Nat.add_assoc]
  ring

def edgePrice (sigma : PisotSpec.Subst n) (ell : Fin n → ℝ)
    (beta : ℝ) (x y : Fin n) (m : ℕ) (A : Tile n) (ν : History.Law)
    (i k : ℕ) :=
  ∑ j ∈ free ν i k, placedRemainder sigma ell beta x y m i k j
    (ResetBranching.shift ((sigma.mat^m) *ᵥ site x y k j) A)

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair
