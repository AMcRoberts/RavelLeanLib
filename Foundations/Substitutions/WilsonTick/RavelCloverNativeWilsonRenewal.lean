import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonCanonical

/-! # First-entry accounting for the native Wilson conditioner

Use the Pisot unmatched widths at the two observed depths, so an
occurrence that has already paid cannot supply a new payment. At the
last rank keep every still-unmatched occurrence.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
open MeasureTheory Filter Topology YangMills
open CloverSplit (nested nested_mesh)
open UV.Recut UV.Recut.SpectralBalance
open PisotSpec.Subst PisotSpec.StaggeredReturnFamily PisotSpec.OverlapCoincidence
noncomputable section
open scoped Classical

variable {P : Target} {F : Forest P} {clock : Clock} {G : Grid}

namespace Forest
variable (F : Forest P)

theorem firstRank_le (z : F.Leaf (lastDepth clock G)) {r : ℕ}
    (hr : r < G.horizon) (seen : clock.depth r ≤ lastDepth clock G) :
    (F.firstRank clock G z).val ≤ r ↔ F.marked _ z.1 z.2 (clock.depth r) := by
  let hit := fun k => G.horizon ≤ k ∨ F.marked _ z.1 z.2 (clock.depth k)
  have ex : ∃ k, hit k := ⟨G.horizon,Or.inl le_rfl⟩
  change Nat.find ex ≤ r ↔ _
  constructor
  · intro le
    rcases Nat.find_spec ex with last|h
    · exact False.elim (hr.not_ge (last.trans le))
    exact F.marked_later _ _ _ (clock.ordered le) seen h
  · exact fun h => Nat.find_min' ex (Or.inr h)

private theorem index_sum {α : Type} (w : List α) (f : α → ℝ) :
    (∑ j : Fin w.length, f (w.get j)) = (w.map f).sum := by
  rw [← List.sum_ofFn]
  simp [List.get_eq_getElem,List.ofFn_getElem_eq_map]

/-- Descendants retaining an ancestor property still have exactly
that ancestor's normalized length, at any deeper terminal cut. -/
theorem nested_width (b : Fin F.roots) (s d : ℕ) (le : s ≤ d) :
    (∑ j : F.Index d b, if F.marked d b j s then 0 else F.length d b j) =
      P.beta^(d-s) * unmatchedWidth P.sigma P.beta P.ell s (F.seed b) := by
  induction d,le using Nat.le_induction with
  | base =>
    rw [Nat.sub_self,pow_zero,one_mul]
    refine Eq.trans ?_ (index_sum (F.row s b) (unmatchedWeight P.ell))
    apply Finset.sum_congr rfl
    intro j _
    simp only [F.marked_here,unmatchedWeight,length,node]
  | succ d le ih =>
    let v (j : F.Index (d+1) b) : ℝ :=
      if F.marked (d+1) b j s then 0 else F.length (d+1) b j
    have child_sum (j : F.Index d b) :
        ∑ k ∈ Finset.univ.filter (fun k => F.child d b j k), v k =
          P.beta * (if F.marked d b j s then 0 else F.length d b j) := by
      have e (k) (h : k ∈ Finset.univ.filter (fun k => F.child d b j k)) :
          v k = if F.marked d b j s then 0 else F.length (d+1) b k := by
        unfold v
        simp only [marked,if_neg (by omega : s ≠ d+1),
          (F.parent_iff _ _ _ _).mp (Finset.mem_filter.mp h).2]
      rw [Finset.sum_congr rfl e]
      by_cases hit : F.marked d b j s
      · simp [hit]
      · simpa [hit] using F.length_children d b j
    rw [← F.aggregate d b v,Finset.sum_congr rfl (fun j _ => child_sum j),
      ← Finset.mul_sum,ih,show d+1-s=d-s+1 by omega,pow_succ',mul_assoc]

theorem total_width (b : Fin F.roots) (d : ℕ) :
    (∑ j : F.Index d b, F.length d b j) = P.beta^d * ovLen P.ell (F.seed b) := by
  induction d with
  | zero =>
    rw [pow_zero,one_mul]
    refine Eq.trans (index_sum (F.row 0 b) (ovLen P.ell)) ?_
    simp [row,wordIter]
  | succ d ih =>
    rw [← F.aggregate d b (F.length (d+1) b),
      Finset.sum_congr rfl (fun j _ => F.length_children d b j),
      ← Finset.mul_sum,ih,pow_succ',mul_assoc]

/-- The number of layers tested is fixed before the mesh limit. -/
def liveWidth (b : Fin F.roots) (d : ℕ) :=
  unmatchedWidth P.sigma P.beta P.ell d (F.seed b) / P.beta^d

theorem unit_tail (clock : Clock) (G : Grid) (b : Fin F.roots)
    (wide : G.horizon ≤ G.denominator) {r : ℕ} (hr : r < G.horizon) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin (G.horizon+1) => r < k.val),
      F.unitBin clock G b k) = F.liveWidth b (clock.depth r) := by
  let d := lastDepth clock G
  let s := clock.depth r
  have le : s ≤ d := clock.ordered (by omega : r ≤ min G.denominator G.horizon - 1)
  unfold unitBin
  rw [Finset.sum_comm]
  have piece (j : F.Index d b) :
      (∑ k ∈ Finset.univ.filter (fun k : Fin (G.horizon+1) => r < k.val),
        if F.firstRank clock G ⟨b,j⟩ = k then F.length d b j / P.beta^d else 0) =
        (if F.marked d b j s then 0 else F.length d b j) / P.beta^d := by
    have e : r < (F.firstRank clock G ⟨b,j⟩).val ↔ ¬ F.marked d b j s :=
      lt_iff_not_ge.trans (not_congr (F.firstRank_le _ hr le))
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,e]
    by_cases h : F.marked d b j s <;> simp [h]
  rw [Finset.sum_congr rfl (fun j _ => piece j),← Finset.sum_div,F.nested_width b s d le]
  change _ = unmatchedWidth P.sigma P.beta P.ell s (F.seed b) / P.beta^s
  have bp := zero_lt_one.trans P.pisot.2.1
  have e := pow_add P.beta (d-s) s
  rw [Nat.sub_add_cancel le] at e
  rw [e]
  field_simp

theorem unit_total (clock : Clock) (G : Grid) (b : Fin F.roots) :
    ∑ k, F.unitBin clock G b k = ovLen P.ell (F.seed b) := by
  unfold unitBin
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [← Finset.sum_div,F.total_width,mul_div_cancel_left₀ _
    (pow_pos (zero_lt_one.trans P.pisot.2.1) _).ne']


/-- Survival before the requested rank, after the previous observation.
Rank zero has no previous observation. -/
def beforeRank (b : Fin F.roots) (clock : Clock) (r : ℕ) :=
  if r = 0 then ovLen P.ell (F.seed b) else F.liveWidth b (clock.depth (r-1))

theorem unit_before (clock : Clock) (G : Grid) (b : Fin F.roots)
    (wide : G.horizon ≤ G.denominator) (r : Fin (G.horizon+1)) :
    (∑ k ∈ Finset.Ici r, F.unitBin clock G b k) = F.beforeRank b clock r.val := by
  unfold beforeRank
  split
  · rename_i z
    have h : Finset.Ici r = Finset.univ := by
      ext j
      simp only [Finset.mem_Ici,Finset.mem_univ,iff_true]
      exact show r.val ≤ j.val from z ▸ Nat.zero_le _
    rw [h,F.unit_total]
  · rename_i nz
    have eq : Finset.Ici r =
        Finset.univ.filter (fun k : Fin (G.horizon+1) => r.val-1 < k.val) := by
      ext k
      simp only [Finset.mem_Ici,Finset.mem_filter,Finset.mem_univ,true_and,Fin.le_def]
      omega
    rw [eq,F.unit_tail clock G b wide (by omega : r.val-1 < G.horizon)]

/-- First-entry formula, with a distinct terminal bucket. -/
theorem unit_first (clock : Clock) (G : Grid) (b : Fin F.roots)
    (wide : G.horizon ≤ G.denominator) (r : Fin (G.horizon+1)) :
    F.unitBin clock G b r = F.beforeRank b clock r.val -
      (if r.val < G.horizon then F.liveWidth b (clock.depth r.val) else 0) := by
  let T := Finset.univ.filter (fun k : Fin (G.horizon+1) => r.val < k.val)
  have eq : Finset.Ici r = insert r T := by
    ext k
    simp only [T,Finset.mem_Ici,Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,
      true_and,Fin.le_def,Fin.ext_iff]
    omega
  have no : r ∉ T := by simp [T]
  have rest : ∑ k ∈ T, F.unitBin clock G b k =
      if r.val < G.horizon then F.liveWidth b (clock.depth r.val) else 0 := by
    split
    · rename_i h
      exact F.unit_tail clock G b wide h
    · rename_i h
      have empty : T = ∅ := by
        ext k
        simp only [T,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
        omega
      rw [empty,Finset.sum_empty]
  have total := F.unit_before clock G b wide r
  rw [eq,Finset.sum_insert no,rest] at total
  exact eq_sub_of_add_eq total

end Forest

def priorMass (F : Forest P) (s : Fin F.roots → ℝ) (clock : Clock) (r : ℕ) :=
  ∑ b, s b * F.beforeRank b clock r

theorem histogram_tail (F : Forest P) (s : Fin F.roots → ℝ)
    (clock : Clock) (G : Grid) (wide : G.horizon ≤ G.denominator) (r : Fin (G.horizon+1)) :
    (∑ k ∈ Finset.Ici r, histogram F s clock G k) = priorMass F s clock r.val := by
  simp_rw [histogram_linear]
  rw [Finset.sum_comm]
  unfold priorMass
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum,F.unit_before clock G b wide]

theorem histogram_first (F : Forest P) (s : Fin F.roots → ℝ)
    (clock : Clock) (G : Grid) (wide : G.horizon ≤ G.denominator) (r : Fin (G.horizon+1)) :
    histogram F s clock G r = priorMass F s clock r.val -
      (if r.val < G.horizon then priorMass F s clock (r.val+1) else 0) := by
  rw [histogram_linear,priorMass]
  split
  · rename_i small
    rw [priorMass,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [F.unit_first clock G b wide r,if_pos small,mul_sub]
    simp only [Forest.beforeRank,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
  · rename_i endpt
    rw [sub_zero]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [F.unit_first clock G b wide r,if_neg endpt,sub_zero]

/-- No terminal tree is needed to state the capacity inequalities.
Use the two consecutive survival readings and the total root mass. -/
theorem renewal_test (F : Forest P) (s : Fin F.roots → ℝ)
    (clock : Clock) (G : Grid) (wide : G.horizon ≤ G.denominator) :
    RankTest F s clock G ↔
      (∑ b, s b * ovLen P.ell (F.seed b)) = (G.denominator:ℝ) ∧
      (∀ r : Fin (G.horizon+1), (G.exactDemand r : ℝ) +
        (if r.val < G.horizon then priorMass F s clock (r.val+1) else 0)
          ≤ priorMass F s clock r.val) ∧
      ∀ r : Fin (G.horizon+1), (G.tailDemand r : ℝ) ≤ priorMass F s clock r.val := by
  have total : (∑ k, histogram F s clock G k) = ∑ b, s b * ovLen P.ell (F.seed b) := by
    simp_rw [histogram_linear]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.mul_sum,F.unit_total]
  unfold RankTest
  dsimp only
  simp only [total,histogram_tail F s clock G wide]
  refine and_congr_right fun _ => and_congr_left fun _ => forall_congr' fun r => ?_
  rw [histogram_first F s clock G wide,le_sub_iff_add_le]

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
