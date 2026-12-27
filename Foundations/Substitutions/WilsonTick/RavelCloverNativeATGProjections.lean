import Foundations.Substitutions.WilsonTick.RavelCloverNativeATGPayment

namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly
open MeasureTheory Filter Topology YangMills Set Bands.Wordwise
open UV.Recut UV.Recut.SpectralBalance

open scoped InnerProductSpace
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ}
  {A : History.Family g slope} {S : Row g slope m o hm F} {W : Recut.Tables}
  {row base : ℕ → History.Law} {rows : Bands.Rows}

namespace Waiting.ATG
open Ravel.LevelCarrier
open scoped Classical
variable (ν : History.Law) (i k : ℕ)

theorem unique_history (r : ℕ) :
    (geometry ν i k).level r = {List.replicate r ()} := by
  ext h
  rw [Geometry.mem_level,Finset.mem_singleton,and_iff_right (admitted ν i k h)]
  constructor
  · intro e
    rw [← e]
    exact List.eq_replicate_length.mpr (fun a _ => Subsingleton.elim a ())
  · rintro rfl
    exact List.length_replicate

/-- With the birth index retained, each entry is the indicator of an
actual exit by the final cut. -/
theorem capacity_formula (r : ℕ) :
    (geometry ν i k).capacity r =
      Matrix.diagonal (fun j : ↥((geometry ν i k).X []) =>
        if caught ν i j.val (k+r) then (1:ℝ) else 0) := by
  rw [Geometry.capacity,unique_history]
  apply congrArg Matrix.diagonal
  funext j
  have birth := (free_iff.mp (show j.val ∈ free ν i k from j.property)).1
  rw [Finset.sum_singleton,lost ν i k birth,List.length_replicate]
  by_cases hit : caught ν i j.val (k+r)
  · rw [if_neg (fun h => (free_iff.mp h).2 hit),if_pos hit]
  · rw [if_pos (free_iff.mpr ⟨birth.trans (Nat.le_add_right _ _),hit⟩),if_neg hit]

/-- The capacity operator on an arbitrary starting population is a
projection at every depth, including before the last mark exits. -/
theorem projection (r : ℕ) :
    (geometry ν i k).capacity r * (geometry ν i k).capacity r =
      (geometry ν i k).capacity r := by
  rw [capacity_formula,Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext j
  split <;> first | exact one_mul _ | exact zero_mul _

theorem exact_spectrum (r : ℕ) {ev : ℝ}
    (x : ↥((geometry ν i k).X []) → ℝ) (nz : x ≠ 0)
    (eig : ((geometry ν i k).capacity r).mulVec x = ev • x) :
    ev = 0 ∨ ev = 1 := by
  have same : (ev * ev) • x = ev • x := by
    rw [mul_smul,← eig,← Matrix.mulVec_smul,← eig,Matrix.mulVec_mulVec,projection]
  have e := smul_left_injective ℝ nz same
  exact or_iff_not_imp_left.mpr fun h =>
    mul_left_cancel₀ h (e.trans (mul_one ev).symm)

theorem paid_identity (r : ℕ) (clear : ((geometry ν i k).capacity r).det ≠ 0) :
    ∀ s ≥ r, (geometry ν i k).capacity s = 1 := by
  intro s rs
  rw [capacity_formula]
  have paid (j : ↥((geometry ν i k).X [])) : caught ν i j.val (k+s) := by
    apply ReCut.carry (Nat.add_le_add_left rs k)
    by_contra miss
    exact clear (((geometry ν i k).det_capacity_eq_zero_iff r).mpr
      ⟨j.val,(surviving ν i k r j.val).mpr
        ⟨(free_iff.mp (show j.val ∈ free ν i k from j.property)).1,miss⟩⟩)
  simp only [paid,if_true,Matrix.diagonal_one]

/-- The native population cannot be presented by a fixed finite table
of literal birth indices. At depth d, the new index k+d is present. -/
theorem fresh_indices {Q : Type*} [Fintype Q] :
    IsEmpty ((geometry ν i k).FiniteState Q) := by
  refine ⟨fun F => ?_⟩
  let all := Finset.univ.biUnion F.XQ
  let n := all.sup id + 1
  let h := List.replicate n ()
  have mem : k+n ∈ (geometry ν i k).X h := by
    change k+n ∈ free ν i (k+h.length)
    rw [show h.length = n from List.length_replicate,free_iff]
    refine ⟨le_rfl,?_⟩
    rintro ⟨t,sm,le,_⟩
    exact sm.not_ge le
  rw [F.X_eq] at mem
  have hit : k+n ∈ all := Finset.mem_biUnion.mpr ⟨F.q h,Finset.mem_univ _,mem⟩
  have upper : k+n ≤ all.sup id := Finset.le_sup (f := id) hit
  exact (Nat.not_succ_le_self (all.sup id)) ((Nat.le_add_left n k).trans upper)

/-- Comparing two cuts of the same population retains exactly the earlier
exits. New births after the starting cut do not enter the product. -/
theorem nested_capacity {r s : ℕ} (rs : r ≤ s) :
    (geometry ν i k).capacity r * (geometry ν i k).capacity s =
      (geometry ν i k).capacity r := by
  rw [capacity_formula,capacity_formula,Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext j
  by_cases early : caught ν i j.val (k+r)
  · have late := ReCut.carry (Nat.add_le_add_left rs k) early
    simp only [early,late,if_true,one_mul]
  · simp only [early,if_false,zero_mul]

/-- At the actual payment cut the diagonal changes once, by exactly one.
The result uses the Wilson first-passage predicate on the same mark. -/
theorem exit_entry (r : ℕ) (j : ↥((geometry ν i k).X [])) :
    ((geometry ν i k).capacity (r+1) - (geometry ν i k).capacity r) j j =
      if j.val ∈ ReCut.exits ν i (k+r) then (1:ℝ) else 0 := by
  rw [capacity_formula,capacity_formula,Matrix.sub_apply,Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_eq,← Nat.add_assoc]
  by_cases early : caught ν i j.val (k+r)
  · have late := ReCut.carry (Nat.le_succ _) early
    simp only [ReCut.exits_iff,early,late,if_true,not_true_eq_false,false_and,if_false,sub_self]
  · simp only [ReCut.exits_iff,early,not_false_eq_true,true_and,if_false,sub_zero]

/-- The charged exit projections have pairwise disjoint images. -/
theorem orthogonal_payments {r s : ℕ} (lt : r < s) :
    ((geometry ν i k).capacity (r+1) - (geometry ν i k).capacity r) *
      ((geometry ν i k).capacity (s+1) - (geometry ν i k).capacity s) = 0 := by
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    nested_capacity ν i k (Nat.succ_le_succ lt.le),nested_capacity ν i k lt,
    nested_capacity ν i k (Nat.le_succ_of_le lt.le),nested_capacity ν i k lt.le,
    sub_self,sub_self,sub_zero]

/-- A fixed starting population has an exact resolution of the identity
as soon as its last nonzero direction has exited. -/
theorem exact_payment (r : ℕ) (clear : ((geometry ν i k).capacity r).det ≠ 0) :
    ∑ j ∈ Finset.range r,
      ((geometry ν i k).capacity (j+1) - (geometry ν i k).capacity j) = 1 := by
  have zero : (geometry ν i k).capacity 0 = 0 := by
    rw [capacity_formula]
    have none (j : ↥((geometry ν i k).X [])) : ¬ caught ν i j.val (k+0) :=
      (free_iff.mp (show j.val ∈ free ν i k from j.property)).2
    simp only [none,if_false,Matrix.diagonal_zero]
  rw [Finset.sum_range_sub,paid_identity ν i k r clear r le_rfl,zero,sub_zero]

/-- Sum the diagonal entries on the literal birth population, keeping
the weights of the individual entries. -/
theorem weighted_exit (w : ℕ → ℝ) :
    (∑ j : ↥((geometry ν i k).X []), w j.val * (geometry ν i k).capacity 1 j j) =
      ∑ j ∈ ReCut.exits ν i k, w j := by
  let f (j : ℕ) := if j ∈ ReCut.exits ν i k then w j else 0
  calc
    _ = ∑ j : ↥(free ν i k), f j.val := by
      apply Finset.sum_congr rfl
      intro j _
      have originally := (free_iff.mp (show j.val ∈ free ν i k from j.property)).2
      rw [capacity_formula,Matrix.diagonal_apply_eq]
      unfold f
      by_cases paid : caught ν i j.val (k+1)
      · have member := ReCut.exits_iff.mpr ⟨originally,paid⟩
        rw [if_pos paid,if_pos member,mul_one]
      · have missing : j.val ∉ ReCut.exits ν i k := fun h => paid (ReCut.exits_iff.mp h).2
        rw [if_neg paid,if_neg missing,mul_zero]
    _ = ∑ j ∈ free ν i k, f j := (Finset.sum_attach _ _)
    _ = _ := by
      unfold f
      rw [← Finset.sum_filter]
      have sub : (free ν i k).filter (fun j => j ∈ ReCut.exits ν i k) = ReCut.exits ν i k := by
        ext j
        rw [Finset.mem_filter]
        exact ⟨And.right,fun h => ⟨(Finset.mem_sdiff.mp h).1,h⟩⟩
      rw [sub]

/-- Across all cuts, the first-exit part of the price is summable on
every history, including those with permanent survivors. -/
theorem total_exits :
    Summable (fun d => tick (i+d) * ((geometry ν i d).capacity 1).trace) ∧
    (∑' d, tick (i+d) * ((geometry ν i d).capacity 1).trace) ≤ radius i := by
  have eq : (fun d => tick (i+d) * ((geometry ν i d).capacity 1).trace) =
      Survivor.released ν i := by
    funext d
    rw [Matrix.trace,Finset.mul_sum]
    exact weighted_exit ν i d (fun _ => tick (i+d))
  rw [eq]
  exact Survivor.released_sum ν i

theorem closed_population (C : Record A W S row base rows) (hs : 0 < slope)
    {i : ℕ} (fit : radius i ≤ traceRadius) (live : ¬ UVRead S.timeRead 0) (d : ℕ) :
    ∃ r, ∀ s ≥ r, (geometry C.law i d).capacity s = 1 ∧
      ∑ j ∈ Finset.range s, ((geometry C.law i d).capacity (j+1) -
        (geometry C.law i d).capacity j) = 1 := by
  obtain ⟨r,ready⟩ := exit_of_signal C hs live fit d
  refine ⟨r,fun s le => ?_⟩
  have full := paid_identity C.law i d r ready s le
  exact ⟨full,exact_payment C.law i d s (by rw [full,Matrix.det_one]; exact one_ne_zero)⟩

/-- Each exit receives the part of its price incurred before this cut.
This uses exactly the same diagonal entries as the final edge charges. -/
theorem previous_charges :
    (∑ j : ↥((geometry ν i k).X []),
      (radius (i+j.val) - radius (i+k)) * (geometry ν i k).capacity 1 j j) =
      Survivor.waitingBefore ν i k :=
  weighted_exit ν i k (fun j => radius (i+j) - radius (i+k))

/-- Read the net charge of any interval from its two endpoint inventories
and the traces of the actual first-exit projections in between. -/
theorem interval_balance (C : Record A W S row base rows) (hs : 0 < slope)
    {i : ℕ} (fit : radius i ≤ traceRadius) (s r : ℕ) :
    price C.law i (s+r) - price C.law i s + ReCut.inventory C.law i (s+r) =
      ReCut.inventory C.law i s + ∑ j ∈ Finset.range r,
        radius (i+(s+j)+1) * (1 - ((geometry C.law i (s+j)).capacity 1).trace) := by
  rw [price_eq C hs fit,ReCut.recut]
  apply congrArg (ReCut.inventory C.law i s + ·)
  apply Finset.sum_congr rfl
  intro j _
  have total := weighted_exit C.law i (s+j) (fun _ => 1)
  simp only [one_mul,Finset.sum_const,nsmul_eq_mul,mul_one] at total
  rw [ReCut.flux,Matrix.trace]
  exact congrArg (fun x : ℝ => radius (i+(s+j)+1) * (1-x)) total.symm

end Waiting.ATG

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly

#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ATG.capacity_formula
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ATG.exact_spectrum
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ATG.orthogonal_payments
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ATG.total_exits
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ATG.closed_population
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ATG.interval_balance
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ATG.fresh_indices
