import Foundations.Logic.FiniteSurvival
import Foundations.Substitutions.WilsonTick.RavelWilsonPrior
import Foundations.Substitutions.WilsonTick.RavelCloverNativePopulation
import Foundations.Substitutions.WilsonTick.RavelCloverNativeJointExistence

/-! One finite population for all retained Wilson rows, including signed
words and the axial pairs used to read the observer geometry. -/
namespace Foundations.Logic.Survival.WilsonSlots
open Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Bands Bands.Wordwise
open _root_.NativePisotInterface.Singular.Past.Wilson
open MeasureTheory Filter Topology _root_.YangMills
open scoped Classical
noncomputable section

def gridIndex : ℕ × ℕ × ℕ ≃ ℕ :=
  (Equiv.prodCongr (Equiv.refl ℕ) Nat.pairEquiv).trans Nat.pairEquiv

namespace Fine
open NativePisotInterface.Singular.Past.Wilson.Orbit.Cells.Refinement
variable (g : GaugeGroup) (s : ℝ)

/-- An index fixes the arity, mesh and volume. The entries retain every site
and every label of the original family. -/
abbrev Grid := ℕ × ℕ × ℕ
abbrev Values (z : Grid) :=
  (Fin z.1 → Bands.Token) → Sites g s z.2.1 z.2.2 z.1 → ℂ

abbrev ConfigStream (g : GaugeGroup) :=
  NativePisotInterface.Singular.Past.Wilson.Orbit.Cells.Refinement.Field g

def population {n : ℕ} (w : stdSimplex ℝ (Fin n)) (V : Fin n → ConfigStream g)
    (z : Grid) : FiniteRow g s z.2.1 z.2.2 n :=
  ⟨w,fun b => restrict g s z.2.1 z.2.2 (V b)⟩

/-- Only finite sums, products, the UV cell maximum and the original
trace coefficient are used to evaluate the entire retained row. -/
def evaluate {n : ℕ} (w : stdSimplex ℝ (Fin n)) (V : Fin n → ConfigStream g)
    (z : Grid) : Values g s z :=
  fun v x => (∏ i, FiniteRow.original (traceNormalization g s z.2.1) (v i)) *
    (population g s w V z).word 1 v x

theorem evaluate_word {n : ℕ} (w : stdSimplex ℝ (Fin n)) (V : Fin n → ConfigStream g)
    (z : Grid) (v : Fin z.1 → Bands.Token) (x : Sites g s z.2.1 z.2.2 z.1) :
    evaluate g s w V z v x =
      (population g s w V z).word (traceNormalization g s z.2.1) v x :=
  ((population g s w V z).factor_word _ v x).symm

/-- The finite tests identifying a population with the native source.
They are taken on the same field configurations as every word. -/
def recordsUV {n : ℕ} (w : stdSimplex ℝ (Fin n)) (V : Fin n → ConfigStream g) (z : Grid) :=
  let R := population g s w V z
  R.partition = wilsonPartition (ravelLattice g s z.2.1 z.2.2)
    ((ravelWilsonFamily g s).beta z.2.1 z.2.2) (ravelWilsonFamily g s).haar ∧
  R.center = sliceMean (nativeLaw g s z.2.1 z.2.2) ∧
  ∀ k ∈ UVCells.slots z.2.1, R.pair (2*k+1) = CloverNative.raw g s z.2.1 z.2.2 (2*k+1)

def agrees {n : ℕ} (w : stdSimplex ℝ (Fin n)) (V : Fin n → ConfigStream g) (z : Grid) :=
  recordsUV g s w V z ∧
  ∀ a : Letters z.1, ∀ x : Sites g s z.2.1 z.2.2 z.1,
    evaluate g s w V z (basis ∘ a) x =
      (family g s).finiteMoment z.2.1 z.2.2 (basis ∘ a) x

theorem evaluate_eq (hs : 0 < s) {n : ℕ} {w : stdSimplex ℝ (Fin n)} {V : Fin n → ConfigStream g}
    (z : Grid) (data : recordsUV g s w V z) (v : Fin z.1 → Bands.Token)
    (x : Sites g s z.2.1 z.2.2 z.1) :
    evaluate g s w V z v x =
      ∑ b, ((w.val b * Orbit.Cells.Refinement.density g s z.2.1 z.2.2 (V b) : ℝ) : ℂ) *
        ∏ j, (family g s).insertion z.2.1 z.2.2 (v j) (x j)
          (restrict g s z.2.1 z.2.2 (V b)) := by
  let R := population g s w V z
  have amp : R.amplitude = CloverNative.scale g s z.2.1 z.2.2 := by
    rw [FiniteRow.amplitude,UVCells.peak_congr data.2.2]
    rfl
  rw [evaluate_word,FiniteRow.word]
  refine Finset.sum_congr rfl fun b _ => ?_
  have wt : R.mass b = w.val b * Orbit.Cells.Refinement.density g s z.2.1 z.2.2 (V b) := by
    rw [FiniteRow.mass,data.1,Orbit.Cells.Refinement.density,← mul_div_assoc]
    rfl
  refine congrArg₂ (· * ·) (congrArg Complex.ofReal wt) (Finset.prod_congr rfl fun i _ => ?_)
  change R.insert _ (v i) (x i) b = _
  rcases hv : v i with ((a|c)|c)
  · cases a with
    | plaquette => rfl
    | zeroInDegree => rfl
    | trace => rw [FiniteRow.insert,data.2.1]; rfl
  · rw [FiniteRow.insert,data.2.1]
    rfl
  · rw [FiniteRow.insert,amp,data.2.1,← factor_at g s hs.le]
    simp only [family,cloverFamily,Complex.ofReal_mul,mul_assoc]
    exact mul_left_comm _ _ _

abbrev RowsAt (k : ℕ) := ∀ j : Fin (k+1), Values g s (gridIndex.symm j.val)

/-- The UV slots and the finite word basis use one population. The quadrature is shared within a cut. -/
abbrev Level (k : ℕ) := {rows : RowsAt g s k //
  ∃ n, ∃ w : stdSimplex ℝ (Fin n), ∃ V : Fin n → NativePisotInterface.Singular.Past.Wilson.Orbit.Cells.Refinement.Field g,
    ∀ j : Fin (k+1), agrees g s w V (gridIndex.symm j.val) ∧
      rows j = evaluate g s w V (gridIndex.symm j.val)}

def forgetGrid (k : ℕ) (a : Level g s (k+1)) : Level g s k := by
  refine ⟨fun j => a.val j.castSucc,?_⟩
  obtain ⟨n,w,V,h⟩ := a.property
  exact ⟨n,w,V,fun j => h j.castSucc⟩

theorem populated (hs : 0 < s) (k : ℕ) : Nonempty (Level g s k) := by
  let idx := fun j : Fin (k+1) => gridIndex.symm j.val
  let m := fun j => (idx j).2.1
  let o := fun j => (idx j).2.2
  let I := fun j => Letters (idx j).1 × Sites g s (m j) (o j) (idx j).1
  let J := fun j => Option (↥(UVCells.slots (m j))) ⊕ I j
  let μ := fun j => sliceMean (nativeLaw g s (m j) (o j))
  let F (j) (U : Configuration g (ravelLattice g s (m j) (o j))) : J j → ℂ
    | .inl none => (cloverEnergy 0 U : ℂ)
    | .inl (some h) => (((cloverEnergy 0 U - μ j) *
        (cloverEnergy (tsite _ (2*h.val+1)) U - μ j) : ℝ) : ℂ)
    | .inr q => ∏ i, (family g s).insertion (m j) (o j) (basis (q.1 i)) (q.2 i) U
  have cont (j) : Continuous (F j) := by
    apply continuous_pi
    rintro ((_ | h) | q)
    · exact Complex.continuous_ofReal.comp (clover_cont _)
    · exact Complex.continuous_ofReal.comp
        (((clover_cont _).sub continuous_const).mul ((clover_cont _).sub continuous_const))
    · exact continuous_finsetProd _ fun i _ =>
        (regular g hs).continuous (m j) (o j) (basis (q.1 i)) (q.2 i)
  obtain ⟨n,w,V,data⟩ := together g s m o J F cont
  refine ⟨⟨fun j => evaluate g s w V (idx j),n,w,V,fun j => ?_⟩⟩
  let R := population g s w V (idx j)
  obtain ⟨mass,test⟩ := data j
  have z : R.partition = wilsonPartition (ravelLattice g s (m j) (o j))
      ((ravelWilsonFamily g s).beta (m j) (o j)) (ravelWilsonFamily g s).haar := by
    let : IsProbabilityMeasure (ravelWilsonFamily g s).haar := (ravelWilsonFamily g s).probability
    simp only [Orbit.Cells.Refinement.density,← mul_div_assoc,← Finset.sum_div] at mass
    exact ((div_eq_iff (wilsonPartition_pos _ _ _).ne').mp mass).trans (one_mul _)
  have wt (b) : R.mass b = w.val b * Orbit.Cells.Refinement.density g s (m j) (o j) (V b) := by
    rw [FiniteRow.mass,z,Orbit.Cells.Refinement.density,← mul_div_assoc]
    rfl
  have mean : R.center = μ j := by
    have eq := test (.inl none)
    simp only [F,integral_complex_ofReal,native_mean,Complex.ofReal_mul] at eq
    apply Complex.ofReal_injective
    rw [FiniteRow.center,Complex.ofReal_sum]
    simp only [wt,Complex.ofReal_mul]
    exact eq.symm
  have recUV : recordsUV g s w V (idx j) := by
    refine ⟨z,mean,fun h hh => ?_⟩
    have eq := test (.inl (some ⟨h,hh⟩))
    simp only [F,integral_complex_ofReal] at eq
    apply Complex.ofReal_injective
    change (R.pair (2*h+1) : ℂ) = _
    rw [FiniteRow.pair,mean,Complex.ofReal_sum]
    simp only [wt,Complex.ofReal_mul]
    simp only [Complex.ofReal_mul] at eq
    exact eq.symm
  refine ⟨⟨recUV,fun a x => ?_⟩,rfl⟩
  rw [evaluate_eq g s hs _ recUV]
  exact (test (.inr (a,x))).symm

theorem exactValues (hs : 0 < s) {n : ℕ} {w : stdSimplex ℝ (Fin n)} {V : Fin n → NativePisotInterface.Singular.Past.Wilson.Orbit.Cells.Refinement.Field g}
    (z : Grid) (h : agrees g s w V z) (v : Fin z.1 → Bands.Token)
    (x : Sites g s z.2.1 z.2.2 z.1) :
    evaluate g s w V z v x = (family g s).finiteMoment z.2.1 z.2.2 v x := by
  let U := fun b => restrict g s z.2.1 z.2.2 (V b)
  have products (b : Fin n) :
      (∏ i, (family g s).insertion z.2.1 z.2.2 (v i) (x i) (U b)) =
        ∑ a : Letters z.1, Bands.weight v a *
          ∏ i, (family g s).insertion z.2.1 z.2.2 (basis (a i)) (x i) (U b) := by
    calc
      _ = ∏ i, ∑ l, coeff (v i) l * (family g s).insertion z.2.1 z.2.2 (basis l) (x i) (U b) :=
        Finset.prod_congr rfl fun _ _ => Bands.expand s _ _ _ _ _
      _ = _ := by
        rw [Fintype.prod_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib
  rw [Bands.expand_moment (g := g) hs]
  simp_rw [← h.2]
  simp_rw [evaluate_eq g s hs z h.1]
  unfold U at products
  simp_rw [products,Finset.mul_sum,Function.comp_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem level_exact (hs : 0 < s) {k} (a : Level g s k) (j : Fin (k+1)) :
    let z := gridIndex.symm j.val
    ∀ v x, a.val j v x = (family g s).finiteMoment z.2.1 z.2.2 v x := by
  obtain ⟨_,w,V,h⟩ := a.property
  intro z v x
  rw [(h j).2]
  exact exactValues g s hs z (h j).1 v x

/-- One finite population per prefix. Even when the next prefix chooses
new configurations, the partition, center, UV table and all signed word
entries at every retained grid agree. -/
theorem finite_prefix (k : ℕ) (a : Level g s k) :
    ∃ n, ∃ w : stdSimplex ℝ (Fin n), ∃ V : Fin n → ConfigStream g,
      ∀ j : Fin (k+1), let z := gridIndex.symm j.val
        let R := population g s w V z
        recordsUV g s w V z ∧
        R.amplitude = CloverNative.scale g s z.2.1 z.2.2 ∧
        (∀ v x, a.val j v x = R.word (traceNormalization g s z.2.1) v x) ∧
        (∀ i : Fin (k+1), ∀ b, let y := gridIndex.symm i.val
          let T := population g s w V y
          R.mass b * R.partition *
            Real.exp (-(ravelWilsonFamily g s).beta y.2.1 y.2.2 * wilsonEnergy (T.field b)) =
          T.mass b * T.partition *
            Real.exp (-(ravelWilsonFamily g s).beta z.2.1 z.2.2 * wilsonEnergy (R.field b))) := by
  obtain ⟨n,w,V,h⟩ := a.property
  refine ⟨n,w,V,fun j => ?_⟩
  intro z R
  obtain ⟨⟨recUV,_⟩,val⟩ := h j
  refine ⟨recUV,?_,fun v x => ?_,?_⟩
  · rw [FiniteRow.amplitude,UVCells.peak_congr recUV.2.2]
    rfl
  · exact (congrFun (congrFun val v) x).trans (evaluate_word g s w V z v x)
  · intro i b y T
    rw [FiniteRow.mass,FiniteRow.mass,div_mul_cancel₀ _ R.partition_pos.ne',
      div_mul_cancel₀ _ T.partition_pos.ne',FiniteRow.charge,FiniteRow.charge]
    exact mul_right_comm _ _ _

theorem uniqueLevel (hs : 0 < s) (k : ℕ) : Subsingleton (Level g s k) := by
  constructor
  intro a b
  apply Subtype.ext
  funext j v x
  exact (level_exact g s hs a j v x).trans (level_exact g s hs b j v x).symm

theorem survive (hs : 0 < s) :
    ∃! b : Thread (forgetGrid g s), ∀ k j,
      let z := gridIndex.symm (j : Fin (k+1)).val
      ∀ v x, (b.val k).val j v x = (family g s).finiteMoment z.2.1 z.2.2 v x := by
  let : ∀ k, Nonempty (Level g s k) := populated g s hs
  let : ∀ k, Finite (Level g s k) := fun k =>
    Finite.of_injective (fun _ => ()) (fun _ _ _ => (uniqueLevel g s hs k).elim _ _)
  obtain ⟨⟨a,ha⟩,_,_,_,_⟩ := finite_compatibilist_survival.{0,0} (forgetGrid g s)
  exact ⟨⟨a,ha⟩,fun k => level_exact g s hs (a k),
    fun b _ => Subtype.ext (funext fun k => (uniqueLevel g s hs k).elim _ _)⟩


def moments (z : Grid) : Values g s z :=
  fun v x => (family g s).finiteMoment z.2.1 z.2.2 v x

def read (b : Thread (forgetGrid g s)) (z : Grid) : Values g s z :=
  (congrArg (Values g s) (gridIndex.symm_apply_apply z)).mp
    ((b.val (gridIndex z)).val (Fin.last (gridIndex z)))

theorem read_eq (hs : 0 < s) (b : Thread (forgetGrid g s)) (z : Grid) :
    read g s b z = moments g s z := by
  have atLast : (b.val (gridIndex z)).val (Fin.last (gridIndex z)) =
      moments g s (gridIndex.symm (gridIndex z)) :=
    funext fun v => funext fun x => level_exact g s hs _ _ v x
  have transport (a c : Grid) (e : a = c) :
      (congrArg (Values g s) e).mp (moments g s a) = moments g s c := by
    subst c
    rfl
  rw [read,atLast]
  exact transport _ _ (gridIndex.symm_apply_apply z)

def axialReading (b : Thread (forgetGrid g s)) (c : ℝ) (N p k : ℕ) :=
  (read g s b (2,N,p) (CloverNative.labels c) ![tsite (ravelLattice g s N p) k,0]).re

/-- A level numbered k has k+1 entries. A grid first appears at its
pairing index, independently of its labels, test and displacement. -/
def entry {k : ℕ} (a : Level g s k) (z : Grid) (present : gridIndex z ≤ k) :
    Values g s z :=
  (congrArg (Values g s) (gridIndex.symm_apply_apply z)).mp
    (a.val ⟨gridIndex z,Nat.lt_succ_of_le present⟩)

theorem entry_exact (hs : 0 < s) {k : ℕ} (a : Level g s k) (z : Grid)
    (present : gridIndex z ≤ k) : entry g s a z present = moments g s z := by
  let j : Fin (k+1) := ⟨gridIndex z,Nat.lt_succ_of_le present⟩
  have value : a.val j = moments g s (gridIndex.symm (gridIndex z)) :=
    funext fun v => funext fun x => level_exact g s hs a j v x
  have transport (u v : Grid) (e : u = v) :
      (congrArg (Values g s) e).mp (moments g s u) = moments g s v := by
    subst v
    rfl
  unfold entry
  rw [show a.val ⟨gridIndex z,Nat.lt_succ_of_le present⟩ = _ from value]
  exact transport _ _ (gridIndex.symm_apply_apply z)

theorem axial_exact (hs : 0 < s) (b : Thread (forgetGrid g s)) (c : ℝ) (N p i : ℕ) :
    axialReading g s b c N p i = CloverNative.axial g s c N p i := by
  rw [axialReading, read_eq g s hs]
  rfl

end Fine
end
end Foundations.Logic.Survival.WilsonSlots
