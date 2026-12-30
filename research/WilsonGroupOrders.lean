import research.WilsonExitTotals

/-! Signed Wilson groups on the selected mesh and volume orders. Their
densities are successive differences of the clipped densities in one record. -/
namespace Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection
open Foundations.Logic.Survival WilsonSlots
open Foundations.NumberTheory.AbelianSurfaces Scalar
open Foundations.Substitutions.WilsonTick CloverNative Bands Bands.Wordwise
open CloverNative.Assembly Filter Topology MeasureTheory _root_.YangMills
open NativePisotInterface.Singular.Past.Wilson
open scoped Classical
noncomputable section

variable {X : Surface.Variety} {M : PointCounts.Model X} {bad : Finset PointCounts.Place}
  (D : MarkedSection M bad) {g : GaugeGroup} {s : ℝ} {d : ℕ}
  (b : Thread (Fine.forgetGrid g s))

/-- Applying the mask to the original table gives exactly the combination
of signed group totals, for any word and any test on lattice tuples. -/
theorem masked_read (hs : 0 < s) (N p extra e : ℕ) (v : Fin d → Token)
    (f : Sites g s N p d → ℂ) (mask : ℕ →₀ ℂ) :
    D.testRead b N p extra v f (fun z => mask ⌈‖z‖⌉₊ * z) =
      ∑ q ∈ mask.support, mask q * D.exitTotal b N p e v f q := by
  have same : D.weight N d extra = D.weight N d e := by
    rw [D.mesh_weight g s,D.mesh_weight g s]
  rw [← D.testRead_projection b hs N p extra e v f,testRead,
    SignedCapacity.unchanged,same,Finset.mul_sum]
  simp only [exitTotal,exitGroup,Finset.sum_filter,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq]
  by_cases hy : exitAt b N p v y ∈ mask.support
  · rw [if_pos hy,exitPart,exitAt,mul_left_comm (D.translationProjection e f y) (mask _),
      mul_left_comm (D.weight N d e) (mask _)]
  · have nil := Finsupp.notMem_support_iff.mp hy
    rw [exitAt] at nil
    rw [if_neg hy,nil,zero_mul,mul_zero,mul_zero]

/-- The full smear cancels between adjacent tails. At level zero every
member of the group has zero moment. -/
theorem exitTotal_clip (hs : 0 < s) (a : Letters d) (t : WilsonFamily.SeparatedTest d)
    (q N p e extra : ℕ) :
    D.exitTotal b N p e (basis ∘ a) (fun y => t (locate (family g s) N p y)) q =
      tableClipSmear g s b a q N p t extra - tableClipSmear g s b a (q-1) N p t extra := by
  cases q with
  | zero =>
    rw [Nat.zero_sub,sub_self,exitTotal]
    refine Finset.sum_eq_zero fun y hy => ?_
    have low : ⌈‖Fine.read g s b (d,N,p) (basis ∘ a) y‖⌉₊ ≤ 0 :=
      le_of_eq (Finset.mem_filter.mp hy).2
    have zero : Fine.read g s b (d,N,p) (basis ∘ a) y = 0 := by
      simpa only [Nat.cast_zero,norm_le_zero_iff] using Nat.ceil_le.mp low
    rw [exitPart,zero,mul_zero,mul_zero]
  | succ q =>
    rw [← D.exitRecovered b N p e _ _ hs q extra extra,
      ← D.tableTail_exitTail b N p hs a t q extra,
      ← D.tableTail_exitTail b N p hs a t (q+1) extra,
      tableTail,tableTail,sub_sub_sub_cancel_left,Nat.succ_sub_one]

def exitRow (R : Bands.Rows) (a : Letters d) (t : WilsonFamily.SeparatedTest d) (q p : ℕ) :=
  R ⟨d,a,q⟩ (Bands.probe t) p - R ⟨d,a,q-1⟩ (Bands.probe t) p

def exitDensity (H : Bands.Densities) (a : Letters d) (q : ℕ) (x : Points d) :=
  H ⟨d,a,q⟩ x - H ⟨d,a,q-1⟩ x

variable {m o : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
  {S : Row g s m o hm F} {A : History.Family g s} {W : Recut.Tables}
  {row base : ℕ → History.Law} {rows : Bands.Rows}
  (K : Record A W S row base rows)

theorem one_group_orders (hs : 0 < s) (a : Letters d) (t : WilsonFamily.SeparatedTest d)
    (q : ℕ) :
    (∀ᶠ l in atTop, (family g s).suitable (o l) t) ∧
    (∀ p, (family g s).suitable p t → ∀ e : ℕ → ℕ,
      Tendsto (fun j => D.exitTotal b (m j) p (e j) (basis ∘ a)
        (fun y => t (locate (family g s) (m j) p y)) q)
        atTop (𝓝 (exitRow rows a t q p))) ∧
    Integrable (fun x => t x * exitDensity K.densities a q x) volume ∧
    Tendsto (fun l => exitRow rows a t q (o l)) atTop
      (𝓝 (∫ x, t x * exitDensity K.densities a q x)) := by
  obtain ⟨fit,inner,outer⟩ := allArities_clipped_orders g s hs b K (r := id) strictMono_id d a q t
  obtain ⟨_,prev,last⟩ := allArities_clipped_orders g s hs b K (r := id) strictMono_id d a (q-1) t
  have int (k : ℕ) : Integrable (fun x => t x * K.densities ⟨d,a,k⟩ x) volume :=
    ((K.clipped d a k).2 (Bands.probe t)).1
  refine ⟨fit,fun p hp e => ?_,?_,?_⟩
  · exact ((inner p hp e).sub (prev p hp e)).congr fun j =>
      (D.exitTotal_clip b hs a t q (m j) p (e j) (e j)).symm
  · simp only [exitDensity,mul_sub]
    exact (int q).sub (int (q-1))
  · simp only [exitDensity,mul_sub]
    rw [integral_sub (int q) (int (q-1))]
    exact outer.sub last

/-- A fixed finite complex mask can select any groups, at every arity.
The recovery depth may vary independently with each group and each mesh. -/
def GroupOrders : Prop :=
  ∀ d, ∀ a : Letters d, ∀ t : WilsonFamily.SeparatedTest d, ∀ mask : ℕ →₀ ℂ,
    (∀ᶠ l in atTop, (family g s).suitable (o l) t) ∧
    (∀ p, (family g s).suitable p t → ∀ e : ℕ → ℕ → ℕ,
      Tendsto (fun j => ∑ q ∈ mask.support, mask q *
        D.exitTotal b (m j) p (e q j) (basis ∘ a)
          (fun y => t (locate (family g s) (m j) p y)) q)
        atTop (𝓝 (∑ q ∈ mask.support, mask q * exitRow rows a t q p))) ∧
    Integrable (fun x => t x * ∑ q ∈ mask.support, mask q * exitDensity K.densities a q x) volume ∧
    Tendsto (fun l => ∑ q ∈ mask.support, mask q * exitRow rows a t q (o l))
      atTop (𝓝 (∫ x, t x * ∑ q ∈ mask.support, mask q * exitDensity K.densities a q x))

theorem group_orders (hs : 0 < s) : D.GroupOrders b K := by
  intro d a t mask
  have one := D.one_group_orders b K hs a t
  have hi (q : ℕ) :
      Integrable (fun x => t x * (mask q * exitDensity K.densities a q x)) volume := by
    simp_rw [mul_left_comm (t _) (mask q)]
    exact (one q).2.2.1.const_mul _
  refine ⟨(one 0).1,fun p hp e => ?_,?_,?_⟩
  · exact tendsto_finsetSum _ fun q _ => ((one q).2.1 p hp (e q)).const_mul _
  · simp_rw [Finset.mul_sum]
    exact integrable_finsetSum _ fun q _ => hi q
  · simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ (fun q _ => hi q)]
    refine tendsto_finsetSum _ fun q _ => ?_
    simp_rw [mul_left_comm (t _) (mask q),integral_const_mul]
    exact (one q).2.2.2.const_mul _

/-- Both orders on the original unaveraged test with the complex mask
applied to the moment itself. -/
theorem masked_orders (hs : 0 < s) (a : Letters d) (t : WilsonFamily.SeparatedTest d)
    (mask : ℕ →₀ ℂ) :
    (∀ᶠ l in atTop, (family g s).suitable (o l) t) ∧
    (∀ p, (family g s).suitable p t → ∀ extra : ℕ → ℕ,
      Tendsto (fun j => D.testRead b (m j) p (extra j) (basis ∘ a)
        (fun y => t (locate (family g s) (m j) p y)) (fun z => mask ⌈‖z‖⌉₊ * z))
        atTop (𝓝 (∑ q ∈ mask.support, mask q * exitRow rows a t q p))) ∧
    Integrable (fun x => t x * ∑ q ∈ mask.support, mask q * exitDensity K.densities a q x) volume ∧
    Tendsto (fun l => ∑ q ∈ mask.support, mask q * exitRow rows a t q (o l))
      atTop (𝓝 (∫ x, t x * ∑ q ∈ mask.support, mask q * exitDensity K.densities a q x)) := by
  obtain ⟨fit,inner,hi,outer⟩ := D.group_orders b K hs d a t mask
  refine ⟨fit,fun p hp extra => ?_,hi,outer⟩
  exact (inner p hp (fun _ => extra)).congr fun j =>
    (D.masked_read b hs (m j) p (extra j) (extra j) _ _ mask).symm

end
end Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection

#print axioms Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection.masked_read
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection.exitTotal_clip
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection.one_group_orders
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection.group_orders
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection.masked_orders
