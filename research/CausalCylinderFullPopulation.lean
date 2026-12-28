import research.CausalCylinderDualClock

namespace NativePisotInterface.Singular.Past.Wilson.Orbit.Cells.Refinement
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative Bands CloverNative.Assembly Waiting
open Ravel.LevelCarrier
open scoped Classical
noncomputable section
namespace Population

variable (ν : History.Law) (i : ℕ)
local notation "G" k:max => ATG.geometry ν i k

theorem newborn (k : ℕ) : k ∈ free ν i k := by
  apply free_iff.mpr
  exact ⟨le_rfl,fun ⟨_,lt,le,_⟩ => lt.not_ge le⟩

/-- All incoming columns, keeping both the original cut and each distinct birth.
The scalar assigned to a birth is read from one sequence at every cut. -/
theorem column (x : ℕ → ℂ) (k r : ℕ) {j : ℕ} (live : j ∈ free ν i (k+r)) :
    (∑ b ∈ free ν i k, (((G k).path (List.replicate r ()) b j : ℕ) : ℂ) * x b) =
      if j ≤ k then x j else 0 := by
  have row (b : ℕ) (hb : b ∈ free ν i k) :
      (G k).path (List.replicate r ()) b j = if b = j then 1 else 0 :=
    ATG.history_entry ν i k (free_iff.mp hb).1 _ _ (by rw [List.length_replicate]; exact live)
  calc
    _ = ∑ b ∈ free ν i k, if b = j then x b else 0 := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [row b hb]
      split <;> simp
    _ = _ := by
      rw [Finset.sum_ite_eq']
      by_cases old : j ≤ k
      · rw [if_pos old,if_pos (ATG.earlier ν i old live)]
      rw [if_neg old,if_neg (fun h => old (free_iff.mp h).1)]

theorem all_cuts (x : ℕ → ℂ) (k r : ℕ) :
    (∑ j ∈ free ν i (k+r), x j) =
      (∑ j ∈ free ν i (k+r), ∑ b ∈ free ν i k,
        (((G k).path (List.replicate r ()) b j : ℕ) : ℂ) * x b) +
        ∑ j ∈ (free ν i (k+r)).filter (k < ·), x j := by
  rw [Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [column ν i x k r hj]
  by_cases h : j ≤ k
  · rw [if_pos h,if_neg (not_lt.mpr h),add_zero]
  rw [if_neg h,if_pos (lt_of_not_ge h),zero_add]

/-- The incoming mass and the sum over *all* first exits plus all survivors
agree at each cut. This holds simultaneously at every choice of horizon. -/
theorem all_births (x : ℕ → ℂ) (K : ℕ) :
    (∑ j ∈ free ν i K, x j) +
      (∑ k ∈ Finset.range K, ∑ j ∈ ReCut.exits ν i k, x j) =
      ∑ j ∈ Finset.range (K+1), x j := by
  induction K with
  | zero =>
    have root : free ν i 0 = {0} := by
      ext j
      rw [Finset.mem_singleton]
      exact ⟨fun h => Nat.eq_zero_of_le_zero (free_iff.mp h).1,fun e => e.symm ▸ newborn ν i 0⟩
    simp [root]
  | succ k ih =>
    have fresh : k+1 ∉ free ν i k \ ReCut.exits ν i k :=
      fun h => (Nat.not_succ_le_self k) (free_iff.mp (Finset.mem_sdiff.mp h).1).1
    have sub : ReCut.exits ν i k ⊆ free ν i k := Finset.sdiff_subset
    rw [Survivor.erase_actual,Finset.sum_insert fresh,Finset.sum_range_succ,
      Finset.sum_range_succ _ (k+1),← ih,← Finset.sum_sdiff sub]
    abel

#print axioms column
#print axioms all_cuts
#print axioms all_births

/-- Evaluate against the same birth label throughout its descendants.
No minimizing reading is chosen separately at different levels. -/
theorem energy (x : ℕ → ℝ) (k r : ℕ) (u : (G k).X []) :
    (G k).levelEnergy r u.val (x u.val) (fun _ j _ => x j) =
      (G k).capacity r u u * (x u.val)^2 := by
  have born := (free_iff.mp (show u.val ∈ free ν i k from u.property)).1
  have zero (h : List Unit) :
      (G k).variation u.val h (x u.val) (fun _ j _ => x j) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    refine Finset.sum_eq_zero fun a _ => ?_
    have pos := Nat.zero_lt_of_lt a.isLt
    rw [ATG.history_entry ν i k born h j hj] at pos
    have eq : u.val = j := by
      by_contra ne
      rw [if_neg ne] at pos
      exact (Nat.lt_irrefl 0 pos)
    simp [eq]
  simp only [Geometry.levelEnergy,Geometry.split_response,zero,add_zero,
    Geometry.capacity,Matrix.diagonal_apply_eq,Finset.sum_mul]

theorem simultaneously_minimal (x : ℕ → ℝ) (k r : ℕ) (u : (G k).X []) :
    IsLeast (Set.range ((G k).levelEnergy r u.val (x u.val)))
      ((G k).levelEnergy r u.val (x u.val) (fun _ j _ => x j)) := by
  rw [energy]
  exact (G k).eliminate_readings r u (x u.val)

/-- The discrepancy between any two actual mesh/volume readings, with every
intervening birth accounted for once, including those that already exited. -/
theorem wilson_changes {g : GaugeGroup} {s : ℝ} (hs : 0 < s)
    {d : ℕ} {J : ℕ → Type} [∀ n, Fintype (J n)] (e : ∀ n, J n ≃ Fin d)
    (m o : ℕ → ℕ) (v : Fin d → Token) (t : WilsonFamily.SeparatedTest d) (K : ℕ) :
    let R := fun j => ∫ V, combined g s (m j) (o j) (e j) v t V ∂prior g s
    let Δ := fun j => R (j+1) - R j
    (∑ j ∈ free ν i K, Δ j) + (∑ k ∈ Finset.range K, ∑ j ∈ ReCut.exits ν i k, Δ j) =
      (lattice g s).smear (m (K+1)) (o (K+1)) v t - (lattice g s).smear (m 0) (o 0) v t := by
  intro R Δ
  rw [all_births]
  exact (Finset.sum_range_sub R (K+1)).trans
    (congrArg₂ (· - ·) (combined_integral hs _ _ (e (K+1)) v t) (combined_integral hs _ _ (e 0) v t))

#print axioms energy
#print axioms simultaneously_minimal
#print axioms wilson_changes

/-- Test of the capacity inference only. This sequence is a reading on the
actual mark geometry. It is not asserted to arise from a Wilson test. -/
def bit (n : ℕ) : ℝ := if Even n then 0 else 1

def signedBirth (n : ℕ) := bit (n+1) - bit n

def total (n : ℕ) :=
  (∑ j ∈ free ν i n, (signedBirth j : ℂ)) +
    ∑ k ∈ Finset.range n, ∑ j ∈ ReCut.exits ν i k, (signedBirth j : ℂ)

theorem total_value (n : ℕ) : total ν i n = (bit (n+1) : ℂ) := by
  unfold total
  rw [all_births]
  simp only [signedBirth,← Complex.ofReal_sum,Finset.sum_range_sub]
  simp [bit]

theorem signs (n : ℕ) : signedBirth n = 1 ∨ signedBirth n = -1 := by
  by_cases h : Even n <;> simp [signedBirth,bit,Nat.even_add_one,h]

theorem capacity_test :
    (∀ k r, ∀ u : (G k).X [],
      (G k).levelEnergy r u.val (signedBirth u.val) (fun _ j _ => signedBirth j) =
        (G k).capacity r u u ∧
      IsLeast (Set.range ((G k).levelEnergy r u.val (signedBirth u.val)))
        ((G k).capacity r u u)) ∧
    (∀ n, total ν i n = 0 ∨ total ν i n = 1) ∧
    (∀ n, ‖total ν i (n+1) - total ν i n‖ = 1) ∧
    ¬ ∃ z, Tendsto (total ν i) atTop (𝓝 z) := by
  have jump (n : ℕ) : ‖total ν i (n+1) - total ν i n‖ = 1 := by
    rw [total_value,total_value,← Complex.ofReal_sub,Complex.norm_real]
    change ‖signedBirth (n+1)‖ = 1
    rcases signs (n+1) with a|a <;> simp [a]
  refine ⟨?_,?_,jump,?_⟩
  · intro k r u
    have eq := energy ν i signedBirth k r u
    have min := simultaneously_minimal ν i signedBirth k r u
    have sq : signedBirth u.val ^ 2 = 1 := by
      rcases signs u.val with a|a <;> rw [a] <;> norm_num
    rw [sq,mul_one] at eq
    rw [eq] at min
    exact ⟨eq,min⟩
  · intro n
    rw [total_value,bit]
    split <;> simp
  rintro ⟨z,h⟩
  have vanish := ((h.comp (tendsto_add_atTop_nat 1)).sub h).norm
  rw [sub_self,norm_zero] at vanish
  have constant : Tendsto (fun n => ‖total ν i (n+1) - total ν i n‖) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun n => (jump n).symm
  exact one_ne_zero (tendsto_nhds_unique constant vanish)

#print axioms capacity_test
end Population
end
end NativePisotInterface.Singular.Past.Wilson.Orbit.Cells.Refinement
