import research.CausalCylinderLevelRank
import Foundations.NumberTheory.AbelianSurfaces.ATG.Layer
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

open Foundations.NumberTheory.AbelianSurfaces.ATG
open Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti

section Group
variable {B : Type} [Group B] (K : Subgroup B) (u : B)
    [Fintype (Sheets K u)] {I : Type} [Fintype I] (e : I → B)

/-- The full ATG layer has one matrix column per sheet for a reading
that descends to the right cosets. Copies remain in the row index. -/
theorem layer_rank (transport : Transport K e) (Z : Matrix (Layer K e u) (Layer K e u) ℤ)
    (descends : ∀ i b c : Layer K e u, (QuotientGroup.mk (e b.val) : B ⧸ K) =
      QuotientGroup.mk (e c.val) → Z i b = Z i c) :
    (Z.map (Int.castRingHom ℚ)).rank ≤ Fintype.card (Sheets K u) := by
  obtain ⟨T,atCol⟩ := tile_layer K e u transport
  let pick := fun b => (T.symm b).1
  let A : Matrix (Layer K e u) (Sheets K u) ℚ := fun i s =>
    if h : ∃ b, pick b = s then (Z i h.choose : ℚ) else 0
  let W : Matrix (Sheets K u) (Layer K e u) ℚ := fun s b => if pick b = s then 1 else 0
  have read (b : Layer K e u) :
      (QuotientGroup.mk (e b.val) : B ⧸ K) = column K u (pick b) := by
    have h := atCol (T.symm b).1 (T.symm b).2
    rw [Prod.mk.eta,T.apply_symm_apply] at h
    exact h
  have factor : Z.map (Int.castRingHom ℚ) = A * W := by
    ext i b
    have h : ∃ c, pick c = pick b := ⟨b,rfl⟩
    rw [Matrix.mul_apply]
    simp only [W,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
      Finset.mem_univ,if_true,Matrix.map_apply]
    rw [show A i (pick b) = (Z i h.choose : ℚ) from dif_pos h]
    have eq := descends i b h.choose ((read b).trans
      ((congrArg (column K u) h.choose_spec.symm).trans (read h.choose).symm))
    rw [eq]
    rfl
  rw [factor]
  exact (Matrix.rank_mul_le_left A W).trans (Matrix.rank_le_card_width A)

theorem layer_capacity (transport : Transport K e)
    {t : ℕ} (pos : 0 < releaseAt P a j t) (k : ℕ)
    (labels : Layer K e u ↪ ↥(oldMarks ν i t k))
    {d : ℤ} (hd : ¬ IsUnit d)
    (Z G R : Matrix (Layer K e u) (Layer K e u) ℤ)
    (split : (levelIndex x y ν i P a j t k).submatrix labels labels = Z + G + R)
    (div : ∀ l b, d ∣ G l b)
    (descends : ∀ l b c : Layer K e u, (QuotientGroup.mk (e b.val) : B ⧸ K) =
      QuotientGroup.mk (e c.val) → Z l b = Z l c) :
    Fintype.card (Sheets K u) * Fintype.card (Copies K e u) ≤
      Fintype.card (Sheets K u) + (R.map (Int.castRingHom ℚ)).rank := by
  rw [← layer_card K e u transport]
  have block : ((levelIndex x y ν i P a j t k).submatrix labels labels).submatrix id id = 1 := by
    rw [full_block x y ν i P a j pos]
    ext b c
    simp [Matrix.one_apply]
  exact (ExactATG.exact_cut_rank_int hd split div id id block).trans
    (Nat.add_le_add (layer_rank K u e transport Z descends) le_rfl)

end Group


/-- Track the signed multiple of the same first exit for every birth.
The physical projection vanishes, including at nonzero multiplicity. -/
def projectedExit (l : ℕ) (u : V) (k b : ℕ) :=
  physicalHistory E l (boundarySite x y k b, -(stepsAcross k b • u))

theorem projection_vanishes {l : ℕ} {u : V} (path : P.FirstExit a j l u)
    (off : P.offset j.val = stepVector x y) (k b : ℕ) :
    projectedExit x y (E := E) l u k b = 0 := by
  change E.mat^l *ᵥ boundarySite x y k b + -(stepsAcross k b • u) = 0
  rw [P.exit_identity a path,off,boundary_step,mulVec_smul,add_neg_cancel]

theorem projection_cost {t : ℕ} (pos : 0 < releaseAt P a j t)
    {l : ℕ} {u : V} (path : P.FirstExit a j l u) (off : P.offset j.val = stepVector x y)
    (k : ℕ) (f : ↥(oldMarks ν i t k) → (V) → ℤ)
    {d : ℤ} (hd : ¬ IsUnit d)
    (G R : Matrix (↥(oldMarks ν i t k)) (↥(oldMarks ν i t k)) ℤ)
    (split : levelIndex x y ν i P a j t k =
      (Matrix.of fun r b : ↥(oldMarks ν i t k) => f r (projectedExit x y (E := E) l u k b.val)) + G + R)
    (div : ∀ r b, d ∣ G r b) :
    (oldMarks ν i t k).card ≤ 1 + (R.map (Int.castRingHom ℚ)).rank := by
  refine (required_rank x y ν i P a j pos k hd _ G R split div).trans
    (Nat.add_le_add ?_ le_rfl)
  let w : ↥(oldMarks ν i t k) → ℚ := fun r => f r 0
  refine le_trans (le_of_eq ?_) (Matrix.rank_vecMulVec_le w
    (fun _ : ↥(oldMarks ν i t k) => (1:ℚ)))
  apply congrArg Matrix.rank
  ext r b
  simp only [Matrix.map_apply,Matrix.of_apply,projection_vanishes x y P a j path off,
    Matrix.vecMulVec_apply,mul_one,w,Int.coe_castRingHom]


/-- Keep the finite layer, the reindexing of the measured births, and
the integral split together. Each cut may use its own matrix group. -/
def LayerBudget (t k D : ℕ) : Prop :=
  ∃ (B : Type) (_ : Group B) (K : Subgroup B) (u : B) (_ : Fintype (Sheets K u))
    (I : Type) (_ : Fintype I) (e : I → B),
    Transport K e ∧ ∃ labels : Layer K e u ≃ ↥(oldMarks ν i t k),
    ∃ (d : ℤ) (Z G R : Matrix (Layer K e u) (Layer K e u) ℤ),
      ¬ IsUnit d ∧ (levelIndex x y ν i P a j t k).submatrix labels labels = Z + G + R ∧
      (∀ l b, d ∣ G l b) ∧
      (∀ l b c : Layer K e u, (QuotientGroup.mk (e b.val) : B ⧸ K) =
        QuotientGroup.mk (e c.val) → Z l b = Z l c) ∧
      Fintype.card (Sheets K u) + (R.map (Int.castRingHom ℚ)).rank ≤ D

theorem layer_bound {t : ℕ} (pos : 0 < releaseAt P a j t)
    {k D : ℕ} (data : LayerBudget x y ν i P a j t k D) :
    (oldMarks ν i t k).card ≤ D := by
  obtain ⟨B,group,K,u,sheets,I,inst,e,tr,labels,d,Z,G,R,hd,split,div,desc,upper⟩ := data
  rw [← Fintype.card_coe,← Fintype.card_congr labels,layer_card K e u tr]
  exact (layer_capacity x y ν i P a j K u e tr pos k labels.toEmbedding hd
    Z G R split div desc).trans upper

theorem grouped_payment
    {t : ℕ} (pos : 0 < releaseAt P a j t) (D : ℕ → ℕ)
    (cost : Summable (fun k => tick (i+k) * (D k : ℝ)))
    (data : ∀ k, LayerBudget x y ν i P a j t k (D k)) :
    BddAbove (Set.range (ATG.price ν i)) := by
  rw [price_count]
  have total := cost.add ((ticks_sum i).mul_right ((t+1:ℕ):ℝ))
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (tick_pos _).le
    (Finset.sum_nonneg fun b _ => (bounds ν i b k).1)) (fun k => ?_) total
  have le := Nat.cast_le (α := ℝ) |>.mpr (layer_bound x y ν i P a j pos (data k))
  rw [old_count ν i t k] at le
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (sub_le_iff_le_add.mp ((le_max_right _ _).trans le)) (tick_pos _).le

theorem grouped_calibration (hg : g.IsSimple) (hs : 0 < slope)
    (fit : UV.Recut.radius i ≤ traceRadius) {t : ℕ} (pos : 0 < releaseAt P a j t)
    (D : ℕ → ℕ) (cost : Summable (fun k => tick (i+k) * (D k : ℝ)))
    (data : ∀ k, LayerBudget x y C.law i P a j t k (D k)) :
    ∃! b : ℝ, 0 < b ∧ UVRead S.timeRead b ∧
      ∀ c, S.Calibrated c ↔ c = Real.sqrt (target g / b) := by
  have pay := grouped_payment x y C.law i P a j pos D cost data
  obtain ⟨_,finite⟩ := (ATG.grid_iff C hs fit).mp pay
  obtain ⟨b,law,lo,hi⟩ := Passage.positive hg hs S.pair.axial S.pair.spectral fit finite
  have diag := (NativePisotInterface.Singular.Past.Wilson.diagonal_law C hg hs b).mpr law
  exact ⟨b,⟨lo.trans_le hi,law,
    NativePisotInterface.Singular.Past.Wilson.record_calibration C hg hs (lo.trans_le hi) diag⟩,
    fun _ h => tendsto_nhds_unique h.2.1 law⟩

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.layer_rank
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.layer_capacity
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.projection_vanishes
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.projection_cost
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.layer_bound
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.grouped_payment
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.grouped_calibration
