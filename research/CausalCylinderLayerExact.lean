import research.CausalCylinderLayer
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

/-- Allow a different representative of each group column. Subtracting
that representative kills exactly one independent column per sheet. -/
theorem exact_layer (tr : Transport K e) {t : ℕ}
    (pos : 0 < releaseAt P a j t) (k : ℕ)
    (labels : Layer K e u ≃ ↥(oldMarks ν i t k))
    (pick : Sheets K u → Copies K e u) :
    ∃ Z R : Matrix (Layer K e u) (Layer K e u) ℤ,
      (levelIndex x y ν i P a j t k).submatrix labels labels = Z + R ∧
      (∀ l b c : Layer K e u, (QuotientGroup.mk (e b.val) : B ⧸ K) =
        QuotientGroup.mk (e c.val) → Z l b = Z l c) ∧
      Fintype.card (Sheets K u) + (R.map (Int.castRingHom ℚ)).rank =
        (oldMarks ν i t k).card := by
  obtain ⟨T,hT⟩ := tile_layer K e u tr
  let rep (s : Sheets K u) := T (s,pick s)
  let col (b : Layer K e u) := (T.symm b).1
  have back (s : Sheets K u) : col (rep s) = s := by
    unfold col rep
    rw [T.symm_apply_apply]
  have inj : Function.Injective rep := Function.LeftInverse.injective back
  have read (b : Layer K e u) :
      (QuotientGroup.mk (e b.val) : B ⧸ K) = column K u (col b) := by
    have h := hT (T.symm b).1 (T.symm b).2
    rw [Prod.mk.eta,T.apply_symm_apply] at h
    exact h
  let Y := (levelIndex x y ν i P a j t k).submatrix labels labels
  let Z : Matrix (Layer K e u) (Layer K e u) ℤ := Matrix.of fun l b => Y l (rep (col b))
  let R := Y - Z
  have desc (l b c : Layer K e u) (eq : (QuotientGroup.mk (e b.val) : B ⧸ K) =
      QuotientGroup.mk (e c.val)) : Z l b = Z l c := by
    have h := column_injective K u ((read b).symm.trans (eq.trans (read c)))
    exact congrArg (fun s => Y l (rep s)) h
  have split : Y = Z + R := (add_sub_cancel _ _).symm
  refine ⟨Z,R,split,desc,le_antisymm ?_ ?_⟩
  · let U := Finset.univ.image rep
    have card : U.card = Fintype.card (Sheets K u) :=
      (Finset.card_image_of_injective _ inj).trans Finset.card_univ
    have upper : (R.map (Int.castRingHom ℚ)).rank ≤ (Finset.univ \ U).card := by
      rw [← Matrix.rank_transpose]
      apply Matrix.rank_le_card_of_support_subset
      intro b nz
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _,fun h => ?_⟩
      obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp h
      apply nz
      funext l
      change (Int.castRingHom ℚ) (Y l (rep s) - Y l (rep (col (rep s)))) = 0
      rw [back,sub_self,map_zero]
    refine (Nat.add_le_add le_rfl upper).trans ?_
    rw [← card,add_comm,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U),
      Finset.card_univ,Fintype.card_congr labels,Fintype.card_coe]
  · rw [← Fintype.card_coe,← Fintype.card_congr labels,layer_card K e u tr]
    exact layer_capacity x y ν i P a j K u e tr pos k labels.toEmbedding
      (d := 0) (by simp) Z 0 R (by rw [add_zero]; exact split) (fun _ _ => dvd_zero _) desc

end Group


/-- The common level may change with the cut. Even with this freedom
the exact least width is the number of old marks, or one at an empty cut. -/
theorem exact_budget {t : ℕ} (pos : 0 < releaseAt P a j t) (k D : ℕ) :
    LayerBudget x y ν i P a j t k D ↔ max 1 (oldMarks ν i t k).card ≤ D := by
  constructor
  · intro h
    refine max_le ?_ (layer_bound x y ν i P a j pos h)
    obtain ⟨B,grp,K,u,sheets,I,inst,e,tr,labels,d,Z,G,R,hd,split,div,desc,upper⟩ := h
    have existsSheet : Nonempty (Sheets K u) := ⟨QuotientGroup.mk (1 : K)⟩
    exact (Fintype.card_pos (α := Sheets K u)).trans_le
      ((Nat.le_add_right _ _).trans upper)
  intro cap
  let B := Multiplicative (Fin n → ℤ)
  let K : Subgroup B := ⊥
  let e : ↥(oldMarks ν i t k) → B := fun b =>
    Multiplicative.ofAdd (projectedExit x y (E := E) (t+1)
      (E.mat^(t+1) *ᵥ stepVector x y) k b.val)
  have same (b) : e b = 1 := by
    change Multiplicative.ofAdd (E.mat^(t+1) *ᵥ boundarySite x y k b.val +
      -(stepsAcross k b.val • (E.mat^(t+1) *ᵥ stepVector x y))) = 1
    rw [boundary_step,mulVec_smul,add_neg_cancel]
    rfl
  have sub : Subsingleton K := ⟨fun a b => Subtype.ext
    ((show a.val = 1 from a.property).trans (show b.val = 1 from b.property).symm)⟩
  let : Subsingleton (Sheets K 1) := by
    constructor
    intro s t
    induction s using QuotientGroup.induction_on with
    | _ a =>
      induction t using QuotientGroup.induction_on with
      | _ b => rw [sub.elim a b]
  let : Fintype (Sheets K 1) := Fintype.ofFinite _
  have tr : Transport K e := by
    intro h
    exact ⟨Equiv.refl _,fun b => ⟨h,by simp only [Equiv.refl_apply,same,mul_one,one_mul]⟩⟩
  let labels : Layer K e 1 ≃ ↥(oldMarks ν i t k) :=
    Equiv.subtypeUnivEquiv (fun b => congrArg (DoubleCoset.mk K K) (same b).symm)
  refine ⟨B,inferInstance,K,1,inferInstance,_,inferInstance,e,tr,labels,0,?_⟩
  cases isEmpty_or_nonempty (↥(oldMarks ν i t k)) with
  | inl empty =>
    let : IsEmpty (Layer K e 1) := ⟨fun z => empty.false (labels z)⟩
    refine ⟨0,0,0,by simp,?_,fun _ _ => dvd_zero _,fun _ _ _ _ => rfl,?_⟩
    · ext r
      exact isEmptyElim r
    simp only [Matrix.map_zero _ (map_zero _),Matrix.rank_zero,add_zero]
    exact (Fintype.card_le_one_iff_subsingleton.mpr inferInstance).trans
      ((le_max_left _ _).trans cap)
  | inr live =>
    let b := Classical.choice live
    obtain ⟨Z,R,split,desc,eq⟩ := exact_layer x y ν i P a j K 1 e tr pos k labels
      (fun _ => ⟨b,congrArg QuotientGroup.mk (same b)⟩)
    exact ⟨Z,0,R,by simp,by rw [add_zero]; exact split,fun _ _ => dvd_zero _,desc,
      eq.trans_le ((le_max_right _ _).trans cap)⟩


def exactWidth (ν : History.Law) (i t k : ℕ) := max 1 (oldMarks ν i t k).card

theorem width_paid_iff
    (t : ℕ) :
    Summable (fun k => tick (i+k) * (exactWidth ν i t k : ℝ)) ↔
      BddAbove (Set.range (ATG.price ν i)) := by
  constructor
  · intro finite
    rw [price_count]
    have total := finite.add ((ticks_sum i).mul_right ((t+1:ℕ):ℝ))
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (tick_pos _).le
      (Finset.sum_nonneg fun b _ => (bounds ν i b k).1)) (fun k => ?_) total
    have included : ((oldMarks ν i t k).card : ℝ) ≤ (exactWidth ν i t k : ℝ) :=
      Nat.cast_le.mpr (le_max_right _ _)
    rw [old_count ν i t k] at included
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (sub_le_iff_le_add.mp ((le_max_right _ _).trans included)) (tick_pos _).le
  intro paid
  rw [price_count] at paid
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (tick_pos _).le (Nat.cast_nonneg _))
    (fun k => mul_le_mul_of_nonneg_left ?_ (tick_pos _).le) paid
  rw [population,Nat.cast_le,exactWidth]
  refine max_le ?_ (Finset.card_le_card (Finset.filter_subset _ _))
  apply Finset.card_pos.mpr
  refine ⟨k,free_iff.mpr ⟨le_rfl,?_⟩⟩
  rintro ⟨h,lt,le,_⟩
  exact lt.not_ge le

theorem all_groups_iff
    {t : ℕ} (pos : 0 < releaseAt P a j t) :
    (∃ D : ℕ → ℕ, Summable (fun k => tick (i+k) * (D k : ℝ)) ∧
      ∀ k, LayerBudget x y ν i P a j t k (D k)) ↔
      BddAbove (Set.range (ATG.price ν i)) := by
  constructor
  · rintro ⟨D,small,layer⟩
    exact grouped_payment x y ν i P a j pos D small layer
  intro h
  exact ⟨exactWidth ν i t,(width_paid_iff ν i t).mpr h,
    fun k => (exact_budget x y ν i P a j pos k _).mpr le_rfl⟩

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.exact_layer
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.exact_budget
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.width_paid_iff
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.all_groups_iff
