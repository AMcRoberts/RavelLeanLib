import Foundations.Substitutions.WilsonTick.RavelCloverNativeWaitingFrontier

/-! # Unpaid marks, their ages and matching depth -/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting
open MeasureTheory Filter Topology YangMills Set
open Bands.Wordwise
open UV.Recut UV.Recut.SpectralBalance
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {ν : History.Law} {i j k B : ℕ}

open scoped Classical in
def free (ν : History.Law) (i k : ℕ) :=
  (Finset.range (k+1)).filter (fun j => ¬ caught ν i j k)

theorem free_iff : j ∈ free ν i k ↔ j ≤ k ∧ ¬ caught ν i j k := by
  simp [free]

/-- Membership in the unpaid suffix classifies an earlier decision.
It gives no insertion or forced-match argument. -/
theorem outside_unpaid (le : j ≤ k) :
    j ∉ free ν i k ↔ caught ν i j k := by
  simp [free_iff,le]

theorem population (ν : History.Law) (i k : ℕ) :
    count ν i k = ((free ν i k).card : ℝ) := by
  classical
  have e (j : ℕ) : live ν i j k = if ¬ caught ν i j k then (1:ℝ) else 0 := by
    by_cases h : caught ν i j k <;> simp [live,h]
  simp only [count,e,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,free]

def displacements (ν : History.Law) (i : ℕ) : Set ℕ :=
  {d | ∃ k, ∃ j ∈ free ν i k, k-j=d}

theorem displacement_iff {d : ℕ} :
    d ∈ displacements ν i ↔ ∃ j, ¬ caught ν i j (j+d) := by
  constructor
  · rintro ⟨k,j,h,rfl⟩
    obtain ⟨le,miss⟩ := free_iff.mp h
    exact ⟨j,by rwa [Nat.add_sub_of_le le]⟩
  · rintro ⟨j,h⟩
    exact ⟨j+d,j,free_iff.mpr ⟨by omega,h⟩,by omega⟩

theorem displacement_prefix {d e : ℕ} (le : d ≤ e)
    (h : e ∈ displacements ν i) : d ∈ displacements ν i := by
  obtain ⟨j,miss⟩ := displacement_iff.mp h
  refine displacement_iff.mpr ⟨j,?_⟩
  rintro ⟨a,ha,p⟩
  exact miss ⟨a,by omega,p⟩

theorem depth_iff :
    displacements ν i ⊆ Set.Iic B ↔ ∀ j, caught ν i j (j+B+1) := by
  constructor
  · intro finite j
    by_contra miss
    have h := finite ((displacement_iff (d := B+1)).mpr
      ⟨j,by rwa [← Nat.add_assoc]⟩)
    exact (Nat.not_succ_le_self B) h
  · intro hit d hd
    change d ≤ B
    by_contra! h
    obtain ⟨j,miss⟩ := displacement_iff.mp (displacement_prefix h hd)
    exact miss (by simpa only [Nat.add_assoc] using hit j)

theorem exact_depth (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) :
    displacements C.law i ⊆ Set.Iic B ↔
      ∀ j, threshold (i+j+1) < observed C.law i (j+B) := by
  rw [depth_iff]
  apply forall_congr'
  intro j
  rw [last_edge C hs fit,and_iff_right (Nat.le_add_right j B)]

theorem depth_count (h : displacements ν i ⊆ Set.Iic B) (k : ℕ) :
    count ν i k ≤ (B:ℝ)+1 := by
  have sub : free ν i k ⊆ Finset.Icc (k-B) k := by
    intro j hj
    have p : k-j ≤ B := h (show k-j ∈ displacements ν i from ⟨k,j,hj,rfl⟩)
    exact Finset.mem_Icc.mpr ⟨by omega,(free_iff.mp hj).1⟩
  have sz := Finset.card_le_card sub
  rw [Nat.card_Icc] at sz
  rw [population]
  exact_mod_cast (show (free ν i k).card ≤ B+1 by omega)

theorem finite_depth_payment (fin : (displacements ν i).Finite) :
    ∃ B : ℕ, (∀ j, caught ν i j (j+B+1)) ∧
      ∀ K, costAt ν i K ≤ radius i * ((B:ℝ)+1) := by
  obtain ⟨B,h⟩ := fin.bddAbove
  exact ⟨B,depth_iff.mp h,pay_of_count ν i (by positivity) (depth_count h)⟩

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting
